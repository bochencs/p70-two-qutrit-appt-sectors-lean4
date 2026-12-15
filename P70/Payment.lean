module
public import P70.Residual
import Mathlib.Tactic.Module
@[expose] public section
namespace P70
noncomputable section
open Matrix
open scoped Kronecker ComplexOrder

theorem two_parts {cut mat : Op} (hr : Rectangle cut) (hp : Projector mat 4)
    (hc : Commute cut mat) (rank : (cut*mat).rank = 2) :
    Projector (cut*mat) 2 ∧ cut*(cut*mat) = cut*mat ∧
    Projector (mat-cut*mat) 2 ∧ (1-cut)*(mat-cut*mat) = mat-cut*mat := by
  have rect := rect_proj hr
  have fixed : cut*(cut*mat) = cut*mat := by rw [← mul_assoc,rect.2.1]
  have lhs : mat*(cut*mat) = cut*mat := by rw [← mul_assoc,← hc.eq,mul_assoc,hp.2.1]
  have rhs : cut*mat*mat = cut*mat := by rw [mul_assoc,hp.2.1]
  have part : Projector (cut*mat) 2 := by
    refine ⟨?_,by rw [mul_assoc,lhs,fixed],rank⟩
    change (cut*mat)ᴴ = _; rw [conjTranspose_mul,hp.1.eq,rect.1.eq,← hc.eq]
  have idem : (mat-cut*mat)*(mat-cut*mat) = mat-cut*mat := by
    rw [sub_mul,mul_sub,mul_sub,hp.2.1,lhs,rhs,part.2.1,sub_self,sub_zero]
  refine ⟨part,fixed,⟨hp.1.sub part.1,idem,rank_of_trace idem _ ?_⟩,?_⟩
  · rw [trace_sub,proj_trace hp.2.1,proj_trace part.2.1,rank,hp.2.2]; norm_num
  · rw [sub_mul,one_mul,mul_sub,fixed,sub_self,sub_zero]

def reserve : ℝ := 29/25 * scale
def cornerCost (weight : ℝ) : ℝ := 4 * scale^2 * weight * (1-weight) /
  (1-reserve+scale*(1-weight))
def crossCost (weight : ℝ) : ℝ := 1-scale^2/(scale+1/2)*weight*(2-weight)

theorem payment_rates {weight : ℝ} (hw : weight ≤ 1) : ∃ rate share : ℝ,
    (1-reserve)*rate + strength*share = strength ∧
    (1-reserve)*rate^2*(weight*(1-weight)) + 2*strength*share^2*weight = cornerCost weight := by
  have pos : 0 < 1-reserve+scale*(1-weight) := by
    unfold reserve; nlinarith [scale_bounds.1,scale_bounds.2]
  let rate := strength/(1-reserve+scale*(1-weight))
  refine ⟨rate,rate*(1-weight)/2,?_,?_⟩ <;>
    unfold rate <;> simp only [cornerCost,strength] <;> field_simp
  ring

def wingBill (wing corner proj : Op) (weight rate share : ℝ) : Op :=
  (1-reserve) • wing + strength • (wing*proj*wing) +
  strength • (wing*proj*corner + corner*proj*wing) +
  ((1-reserve)*rate^2) • (corner*proj*wing*proj*corner) +
  (strength*share^2*weight) • corner

theorem wing_positive {wing corner proj : Op} (hh : wing.IsHermitian) (hi : wing*wing = wing)
    (hz : corner.IsHermitian) (hp : Projector proj 2) {weight rate share : ℝ}
    (he : corner*proj*corner = weight • corner)
    (hr : (1-reserve)*rate + strength*share = strength) :
    (wingBill wing corner proj weight rate share).PosSemidef := by
  have pos : 0 ≤ 1-reserve := by unfold reserve; linarith [scale_bounds.2]
  have first := (posSemidef_self_mul_conjTranspose (wing + rate • (corner*proj*wing))).smul pos
  have last := ((proj_psd hp).mul_mul_conjTranspose_same (wing + share • corner)).smul strength_spec.1.le
  rw [conjTranspose_add,conjTranspose_smul,star_trivial,conjTranspose_mul,conjTranspose_mul,
    hh.eq,hp.1.eq,hz.eq,add_mul,mul_add,mul_add,hi,mul_smul_comm,smul_mul_assoc,
    smul_mul_assoc,mul_smul_comm,← mul_assoc,← mul_assoc,hi,
    ← mul_assoc (corner*proj*wing),mul_assoc (corner*proj) wing wing,hi] at first
  rw [conjTranspose_add,conjTranspose_smul,star_trivial,hh.eq,hz.eq,add_mul,add_mul,mul_add,
    mul_add,smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,mul_smul_comm,he] at last
  convert first.add last using 1
  unfold wingBill
  rw [show strength • (wing*proj*corner + corner*proj*wing) =
    ((1-reserve)*rate + strength*share) • (wing*proj*corner + corner*proj*wing) by rw [hr]]
  simp only [Matrix.mul_assoc]; module

open scoped MatrixOrder in
theorem fixed_factor {block mat : Op} (hb : block.IsHermitian) (hm : mat.PosSemidef)
    (hf : block*mat = mat) (hs : ∀ vec, Sep (dyad (block *ᵥ vec))) : Sep mat := by
  have rev := congrArg Matrix.conjTranspose hf
  rw [conjTranspose_mul,hb.eq,hm.1.eq] at rev
  obtain ⟨root,eq⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hm.nonneg
  let basis := block*rootᴴ
  have gram : basis*basisᴴ = mat := by
    unfold basis
    rw [conjTranspose_mul,conjTranspose_conjTranspose,hb.eq,← mul_assoc,mul_assoc block,←
      show mat = rootᴴ*root from eq,hf,rev]
  have total : ∑ idx, dyad (basis.col idx) = mat := by
    rw [← gram]; ext row col : 2
    simp [Matrix.sum_apply,dyad,vecMulVec,Matrix.col,mul_apply]
  rw [← total]
  apply Finset.sum_induction _ Sep (fun _ _ => Sep.plus)
  · simpa [tensor] using Sep.prod (left := 0) (right := 0) PosSemidef.zero PosSemidef.zero
  · intro idx _; exact hs (rootᴴ.col idx)

theorem wing_supported {block wing corner proj : Op} (hw : block*wing = wing)
    (hz : block*corner = corner) (weight rate share : ℝ) :
    block * wingBill wing corner proj weight rate share = wingBill wing corner proj weight rate share := by
  simp only [wingBill,mul_add,mul_smul_comm,← Matrix.mul_assoc,hw,hz]

theorem corner_entry {corner proj : Op} (hz : Projector corner 1) (hp : Projector proj 2) :
    ∃ weight : ℝ, 0 ≤ weight ∧ weight ≤ 1 ∧ corner*proj*corner = weight • corner := by
  obtain ⟨vec,hn,rfl⟩ := pure_proj hz
  have total := mass_split hp.1 hp.2.1 vec
  refine ⟨mass (proj *ᵥ vec),mass_pos _,by linarith [mass_pos ((1-proj) *ᵥ vec)],?_⟩
  have eq : (mass (proj *ᵥ vec) : ℂ) = star vec ⬝ᵥ (proj *ᵥ vec) := by
    rw [mass_eq,star_mulVec,hp.1.eq,dotProduct_mulVec,vecMul_vecMul,hp.2.1,← dotProduct_mulVec]
  rw [mul_assoc,dyad,mul_vecMulVec,vecMulVec_mul_vecMulVec,← eq,Complex.coe_smul,vecMulVec_smul]

def crossBlock (cut part first last corner proj : Op) (weight : ℝ) : Op :=
  cut + strength • part + reserve • (first+last) + crossCost weight • corner +
    strength • (first*proj*last + last*proj*first)

set_option maxHeartbeats 800000 in
theorem payment_sum {cut part first last corner proj : Op} (hp : Projector proj 2)
    (hs : (1-cut)*proj = proj) (hh : cut.IsHermitian)
    (hd : first+last+corner = 1-cut) {weight rate share : ℝ}
    (he : corner*proj*corner = weight • corner)
    (hb : (1-reserve)*rate^2*(weight*(1-weight)) + 2*strength*share^2*weight = cornerCost weight) :
    crossBlock cut part first last corner proj weight + wingBill first corner proj weight rate share +
    wingBill last corner proj weight rate share +
    (1+strength*weight-crossCost weight-cornerCost weight) • corner =
    1 + strength • (part+proj) := by
  have rev := congrArg Matrix.conjTranspose hs
  rw [conjTranspose_mul,conjTranspose_sub,conjTranspose_one,hh.eq,hp.1.eq] at rev
  have energy : corner*proj*first*proj*corner + corner*proj*last*proj*corner =
      (weight*(1-weight)) • corner := by
    rw [← add_mul,← add_mul,← mul_add,show first+last = 1-cut-corner by rw [← hd,add_sub_cancel_right],
      mul_sub,mul_assoc corner proj (1-cut),rev,he,sub_mul,mul_assoc corner proj proj,hp.2.1,
      smul_mul_assoc,sub_mul,he,smul_mul_assoc,he]
    module
  have ident : (1:Op) = cut+(first+last+corner) := by rw [hd,add_sub_cancel]
  unfold crossBlock wingBill
  rw [← hb]
  rw [show (1:Op) + strength • (part+proj) = cut+(first+last+corner) +
    strength • (part+((first+last+corner)*proj*(first+last+corner))) by rw [← ident,hd,hs,rev]]
  simp only [add_mul,mul_add,he]
  rw [show corner*proj*first*proj*corner = _ from eq_sub_of_add_eq energy]
  module

end
end P70
