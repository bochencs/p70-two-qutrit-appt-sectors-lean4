module
public import P70.Hull
public import P70.Twirl
import Mathlib.Tactic.Module
@[expose] public section
namespace P70
noncomputable section
open Matrix
open scoped Kronecker ComplexOrder

theorem Sep.prod {left right : LocalOp} (hl : left.PosSemidef) (hr : right.PosSemidef) :
    Sep (tensor left right) := subset_convexHull ℝ products ⟨_,_,hl,hr,rfl⟩

theorem Sep.scaleBy {mat : Op} (hp : Sep mat) {val : ℝ} (hv : 0 ≤ val) : Sep (val • mat) := by
  refine convexHull_min (t := {state : Op | Sep (val • state)}) ?_ ?_ hp
  · rintro _ ⟨left,right,hl,hr,rfl⟩
    simpa only [Set.mem_ofPred_eq,tensor,smul_kronecker] using Sep.prod (hl.smul hv) hr
  · intro first hf second hs weight rest hw hr total
    change Sep _
    rw [smul_add,smul_comm val weight,smul_comm val rest]
    exact convex_convexHull ℝ products hf hs hw hr total

theorem Sep.plus {left right : Op} (hl : Sep left) (hr : Sep right) : Sep (left + right) := by
  have mix := (midpoint hl hr).scaleBy (show (0:ℝ) ≤ 2 by norm_num)
  rwa [smul_smul,show (2:ℝ)*(1/2) = 1 by norm_num,one_smul] at mix

variable {ι : Type} [Fintype ι]

def dyad (vec : ι → ℂ) := vecMulVec vec (star vec)
def mass (vec : ι → ℂ) := (dyad vec).trace.re

theorem dyad_pos (vec : ι → ℂ) : (dyad vec).PosSemidef := posSemidef_vecMulVec_self_star _

theorem mass_eq (vec : ι → ℂ) : (mass vec : ℂ) = star vec ⬝ᵥ vec := by
  have realTr := (Complex.nonneg_iff.mp (dyad_pos vec).trace_nonneg).2
  rw [show (mass vec : ℂ) = (dyad vec).trace from Complex.ext rfl realTr]
  simp [dyad,trace,dotProduct,mul_comm,vecMulVec]

theorem mass_pos (vec : ι → ℂ) : 0 ≤ mass vec :=
  (Complex.nonneg_iff.mp (dyad_pos vec).trace_nonneg).1

theorem dyad_bound {block : Matrix ι ι ℂ} {vec : ι → ℂ} (hb : block.IsHermitian)
    (hi : block * block = block) (hv : block *ᵥ vec = vec) :
    (mass vec • block - dyad vec).PosSemidef := by
  have left : block * dyad vec = dyad vec := by rw [dyad,mul_vecMulVec,hv]
  have right := congrArg Matrix.conjTranspose left
  rw [conjTranspose_mul,hb.eq,(dyad_pos vec).1.eq] at right
  have sq : dyad vec * dyad vec = mass vec • dyad vec := by
    rw [dyad,vecMulVec_mul_vecMulVec,← mass_eq,Complex.coe_smul,vecMulVec_smul]
  by_cases zero : mass vec = 0
  · have hz := (dyad_pos vec).trace_eq_zero_iff.mp (Complex.ext zero
      (Complex.nonneg_iff.mp (dyad_pos vec).trace_nonneg).2.symm)
    rw [zero,hz,zero_smul,sub_zero]; exact PosSemidef.zero
  have pos := posSemidef_conjTranspose_mul_self (mass vec • block - dyad vec)
  rw [conjTranspose_sub,conjTranspose_smul,star_trivial,hb.eq,(dyad_pos vec).1.eq,
    sub_mul,mul_sub,mul_sub,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,mul_smul_comm,
    hi,left,right,sq,sub_self,sub_zero,← smul_sub] at pos
  simpa [smul_smul,zero] using pos.smul (inv_nonneg.mpr (mass_pos vec))

theorem split_proj [DecidableEq ι] {block : Matrix ι ι ℂ} {size : ℕ} (hp : Projector block (size+1)) :
    ∃ vec, mass vec = 1 ∧ block *ᵥ vec = vec ∧ Projector (block - dyad vec) size := by
  have nz : block ≠ 0 := by intro eq; have := hp.2.2; simp [eq] at this
  obtain ⟨vec,hv⟩ : ∃ vec, block *ᵥ vec ≠ 0 := by
    by_contra! all
    exact nz (Matrix.ext_of_mulVec_single fun idx => by rw [all,zero_mulVec])
  let raw := block *ᵥ vec
  have pos : 0 < mass raw := by
    apply lt_of_le_of_ne (mass_pos raw)
    intro eq
    have hz := mass_eq raw
    rw [← eq,Complex.ofReal_zero] at hz
    exact hv (dotProduct_star_self_eq_zero.mp hz.symm)
  let unit := (Real.sqrt (mass raw) : ℂ)⁻¹ • raw
  have norm : mass unit = 1 := by
    apply Complex.ofReal_injective
    rw [mass_eq,Complex.ofReal_one]
    simp only [unit,star_smul,star_inv₀,Complex.star_def,Complex.conj_ofReal,smul_dotProduct,dotProduct_smul,
      smul_eq_mul,← mass_eq]
    have sq := congrArg Complex.ofReal (Real.sq_sqrt pos.le)
    push_cast at sq
    field_simp
    exact sq.symm
  have fixpoint : block *ᵥ unit = unit := by
    rw [show unit = (Real.sqrt (mass raw) : ℂ)⁻¹ • raw from rfl,
      mulVec_smul,show block *ᵥ raw = raw by rw [show raw = block *ᵥ vec from rfl,mulVec_mulVec,hp.2.1]]
  have left : block * dyad unit = dyad unit := by rw [dyad,mul_vecMulVec,fixpoint]
  have right := congrArg Matrix.conjTranspose left
  rw [conjTranspose_mul,hp.1.eq,(dyad_pos unit).1.eq] at right
  have idem : (block - dyad unit)*(block - dyad unit) = block - dyad unit := by
    rw [sub_mul,mul_sub,mul_sub,hp.2.1,left,right,dyad,vecMulVec_mul_vecMulVec,← mass_eq,norm,
      Complex.ofReal_one,one_smul,sub_self,sub_zero]
  refine ⟨unit,norm,fixpoint,hp.1.sub (dyad_pos unit).1,idem,rank_of_trace idem _ ?_⟩
  have tr : (dyad unit).trace = 1 := Complex.ext norm
    (Complex.nonneg_iff.mp (dyad_pos unit).trace_nonneg).2.symm
  rw [trace_sub,tr,proj_trace hp.2.1,hp.2.2]; push_cast; ring

theorem pure_proj [DecidableEq ι] {block : Matrix ι ι ℂ} (hp : Projector block 1) :
    ∃ vec, mass vec = 1 ∧ block = dyad vec := by
  obtain ⟨vec,norm,_,rest⟩ := split_proj (size := 0) hp
  exact ⟨vec,norm,sub_eq_zero.mp ((proj_psd rest).trace_eq_zero_iff.mp
    (by rw [proj_trace rest.2.1,rest.2.2,Nat.cast_zero]))⟩

theorem one_minus_plane {block : LocalOp} (hp : Projector block 2) : Projector (1-block) 1 := by
  have hi : (1-block)*(1-block) = 1-block := by
    rw [sub_mul,one_mul,mul_sub,mul_one,hp.2.1,sub_self,sub_zero]
  refine ⟨isHermitian_one.sub hp.1,hi,rank_of_trace hi _ ?_⟩
  rw [trace_sub,trace_one,proj_trace hp.2.1,hp.2.2]; norm_num [Site]

theorem mass_pair (first second : Ket) : mass (ketPair first second) = mass first * mass second := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul,mass_eq,mass_eq,mass_eq]
  simp only [dotProduct,Fintype.sum_prod_type,Pi.star_apply,ketPair,star_mul]
  rw [Finset.sum_mul]; simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro row _; apply Finset.sum_congr rfl; intro col _; ring

theorem dyad_pair (first second : Ket) : dyad (ketPair first second) = tensor (dyad first) (dyad second) := by
  ext row col : 2; simp [dyad,vecMulVec,ketPair,tensor]; ring

theorem mass_split {block : Op} (hh : block.IsHermitian) (hi : block*block = block)
    (vec : JointKet) : mass (block *ᵥ vec) + mass ((1-block) *ᵥ vec) = mass vec := by
  have calcMass {mat : Op} (hm : mat.IsHermitian) (he : mat*mat = mat) :
      (mass (mat *ᵥ vec) : ℂ) = star vec ⬝ᵥ (mat *ᵥ vec) := by
    rw [mass_eq,star_mulVec,hm.eq,dotProduct_mulVec,vecMul_vecMul,he,← dotProduct_mulVec]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add,calcMass hh hi,calcMass (complement hh hi).1 (complement hh hi).2,
    ← dotProduct_add,← add_mulVec,add_sub_cancel,one_mulVec,mass_eq]

end
end P70
