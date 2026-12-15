module
public import P70.Schmidt
import Mathlib.Tactic.Module
@[expose] public section
namespace P70
noncomputable section
open Matrix
open scoped Kronecker ComplexOrder

theorem unit_bound {block : LocalOp} {vec : Ket} (hh : block.IsHermitian)
    (hi : block*block = block) (hv : block *ᵥ vec = vec) (hm : mass vec ≤ 1) :
    (block-dyad vec).PosSemidef := by
  have pos := posSemidef_conjTranspose_mul_self block
  rw [hh.eq,hi] at pos
  have rest := (pos.smul (sub_nonneg.mpr hm)).add (dyad_bound hh hi hv)
  rwa [← add_sub_assoc,← add_smul,sub_add_cancel,one_smul] at rest

theorem orthogonal_budget {block : LocalOp} (hp : Projector block 2) {first last : Ket}
    (hf : block *ᵥ first = first) (hl : block *ᵥ last = last) (hm : mass last ≤ 1)
    (hn : 0 < mass first) (ho : star first ⬝ᵥ last = 0) :
    (block - (mass first)⁻¹ • dyad first - dyad last).PosSemidef := by
  let part := (mass first)⁻¹ • dyad first
  have herm : part.IsHermitian := by
    unfold part; change _ᴴ = _; rw [conjTranspose_smul,star_trivial,(dyad_pos first).1.eq]
  have left : block * part = part := by unfold part; rw [mul_smul_comm,dyad,mul_vecMulVec,hf]
  have right := congrArg Matrix.conjTranspose left
  rw [conjTranspose_mul,hp.1.eq,herm.eq] at right
  have idem : part * part = part := by
    unfold part
    rw [smul_mul_assoc,mul_smul_comm,dyad,vecMulVec_mul_vecMulVec,← mass_eq,Complex.coe_smul,
      vecMulVec_smul,smul_smul (mass first)⁻¹ (mass first),inv_mul_cancel₀ hn.ne',one_smul]
  apply unit_bound (hp.1.sub herm) _ _ hm
  · rw [sub_mul,mul_sub,mul_sub,hp.2.1,left,right,idem,sub_self,sub_zero]
  · rw [sub_mulVec,hl]; simp [part,dyad,smul_mulVec,vecMulVec_mulVec,ho]

theorem rectangle_minus {left right : LocalOp} (hl : Projector left 2) (hr : Projector right 2)
    {vec : JointKet} (hn : mass vec = 1) (hv : tensor left right *ᵥ vec = vec) :
    Sep (tensor left right - dyad vec) := by
  obtain ⟨first,last,upper,lower,eq,ev,total,hd,he,orth⟩ := schmidt hl hr hn hv
  have low := mass_pos lower
  have high := mass_pos last
  rw [eq,tensor,add_kronecker,ev]
  rcases low.eq_or_lt with hz | hp
  · rw [zero_mass hz.symm,show ketPair first 0 = 0 by funext idx; simp [ketPair],zero_add,dyad_pair,
      add_sub_assoc,← tensor_sub]
    exact (Sep.prod (dyad_pos first) (proj_psd hr)).plus
      (Sep.prod (dyad_pos upper) (unit_bound hr.1 hr.2.1 he (by linarith)))
  rcases high.eq_or_lt with hz | hq
  · rw [zero_mass hz.symm,show ketPair upper 0 = 0 by funext idx; simp [ketPair],add_zero,dyad_pair,
      add_sub_right_comm,← tensor_sub]
    exact (Sep.prod (dyad_pos first) (unit_bound hr.1 hr.2.1 hd (by linarith))).plus
      (Sep.prod (dyad_pos upper) (proj_psd hr))
  have rev : star last ⬝ᵥ lower = 0 := by rw [star_dotProduct,orth,star_zero]
  have rem := (Sep.prod (dyad_pos first) (orthogonal_budget hr hd he (by linarith) hp orth)).plus
    (Sep.prod (dyad_pos upper) (orthogonal_budget hr he hd (by linarith) hq rev))
  have mix := weighted_twirl first last upper lower (-1) (div_pos hq hp) zero_lt_one
  rw [show mass last / mass lower - -1 = (mass lower)⁻¹ by field_simp; linarith,
    show (-1:ℝ)^2 / (mass last/mass lower) - -1 = (mass last)⁻¹ by field_simp; linarith,
    neg_sq,one_pow,div_one] at mix
  convert rem.plus mix using 1
  simp only [tensor_sub,tensor,kronecker_smul]; module

theorem wings_plus {left right : LocalOp} (hl : Projector left 2) (hr : Projector right 2)
    {vec : JointKet} (hn : mass vec = 1) (hv : (1-tensor left right) *ᵥ vec = vec) :
    Sep (1 + strength • dyad vec) := by
  obtain ⟨first,last,upper,lower,hf,hd,hu,total,eq⟩ := wings hl hr hn hv
  have pos := strength_spec.1
  have mix := weighted_twirl first last upper lower strength pos (show (0:ℝ) < 2 by norm_num)
  rw [← eq,sub_self,show strength^2/strength-strength = 0 by field_simp; ring,
    zero_smul,add_zero,zero_smul,add_zero] at mix
  have comp : (1-dyad lower).PosSemidef := by rw [hd,sub_sub_cancel]; exact proj_psd hr
  have cap : strength^2/2 ≤ 1 := by rw [strength_spec.2]; unfold strength; linarith [scale_bounds.2]
  have hfirst := mass_pos first
  have hlast := mass_pos last
  have slack : 0 ≤ 1 - 2 * mass first * mass last := by nlinarith [sq_nonneg (mass first-mass last)]
  have ident := PosSemidef.one (n := Site) (R := ℂ)
  have lastBound := dyad_bound isHermitian_one (one_mul _) (one_mulVec last)
  have firstBound := dyad_bound hl.1 hl.2.1 hf.symm
  have rem := (((Sep.prod firstBound (dyad_pos last)).scaleBy (show (0:ℝ) ≤ 2 by norm_num)).plus
    ((Sep.prod (proj_psd hl) lastBound).scaleBy (show 0 ≤ 2 * mass first by positivity))).plus
    ((Sep.prod (proj_psd hl) ident).scaleBy slack)
  have rest := Sep.prod (dyad_pos upper) ((comp.smul (show 0 ≤ strength^2/2 by positivity)).add
    (ident.smul (sub_nonneg.mpr cap)))
  have unit : tensor left 1 + tensor (dyad upper) 1 = 1 := by
    rw [hu,sub_tensor,tensor,tensor,one_kronecker_one]; abel
  rw [← unit]
  convert (rem.plus rest).plus mix using 1
  simp only [sub_tensor,tensor_sub,tensor,kronecker_add,kronecker_smul,smul_kronecker,smul_sub]
  module

theorem remove_three {block part : Op} (hb : Projector block 4) (hp : Projector part 3)
    (he : block*part = part) : Projector (block-part) 1 := by
  have rev := congrArg Matrix.conjTranspose he
  rw [conjTranspose_mul,hb.1.eq,hp.1.eq] at rev
  have idem : (block-part)*(block-part) = block-part := by
    rw [sub_mul,mul_sub,mul_sub,hb.2.1,he,rev,hp.2.1,sub_self,sub_zero]
  refine ⟨hb.1.sub hp.1,idem,rank_of_trace idem _ ?_⟩
  rw [trace_sub,proj_trace hb.2.1,proj_trace hp.2.1,hb.2.2,hp.2.2]; norm_num

theorem three_rectangle {cut mat : Op} (hr : Rectangle cut) (hp : Projector mat 4)
    (hc : Commute cut mat) (rank : (cut*mat).rank = 3) : Sep (1 + strength • mat) := by
  have rect := rect_proj hr
  have fixed : cut*(cut*mat) = cut*mat := by rw [← mul_assoc,rect.2.1]
  have fixed' : mat*(cut*mat) = cut*mat := by rw [← mul_assoc,← hc.eq,mul_assoc,hp.2.1]
  have part : Projector (cut*mat) 3 := by
    refine ⟨?_,by rw [mul_assoc,fixed',fixed],rank⟩
    change (cut*mat)ᴴ = _; rw [conjTranspose_mul,hp.1.eq,rect.1.eq,← hc.eq]
  obtain ⟨vec,hn,eq⟩ := pure_proj (remove_three rect part fixed)
  obtain ⟨wing,hw,ew⟩ := pure_proj (remove_three hp part fixed')
  have hv := pure_support (block := cut) hn (by rw [← eq,mul_sub,rect.2.1,fixed])
  have hv' := pure_support (block := 1-cut) hw (by rw [← ew,sub_mul,one_mul,mul_sub,fixed,sub_self,sub_zero])
  obtain ⟨lhs,rhs,hl,hr,rfl⟩ := hr
  have mix := (wings_plus hl hr hw hv').plus ((rectangle_minus hl hr hn hv).scaleBy strength_spec.1.le)
  rwa [← ew,← eq,sub_sub_cancel,add_assoc,← smul_add,sub_add_cancel] at mix

end
end P70
