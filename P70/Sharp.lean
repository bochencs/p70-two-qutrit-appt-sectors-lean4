module
public import P70.Core
@[expose] public section
open Matrix
open scoped ComplexOrder Kronecker
namespace P70
noncomputable section
def plane : LocalOp := diagonal fun idx => if idx = 2 then 0 else 1
def rect : Op := diagonal fun idx => if idx.1 = 2 ∨ idx.2 = 2 then 0 else 1
def flipOp : Op := of fun row col => if row.swap = col then 1 else 0
def extra : Op := diagonal fun idx => if idx = (1,1) then 1 else 0
def exampleP : Op := (2⁻¹ : ℂ) • (1 - flipOp) + extra

theorem plane_projector : Projector plane 2 := by
  have idem : plane * plane = plane := by
    ext row col : 2
    simp [plane, diagonal_apply]; grind
  refine ⟨?_, idem, rank_of_trace idem 2 ?_⟩
  · ext row col : 2
    simp [plane, diagonal_apply, eq_comm]
    split_ifs <;> simp_all
  · norm_num [plane, trace, Fin.sum_univ_succ]

theorem rectangle : Rectangle rect := by
  refine ⟨plane, plane, plane_projector, plane_projector, ?_⟩
  ext ⟨row,col⟩ ⟨other,last⟩ : 2
  simp [rect, tensor, plane, diagonal_apply, Prod.ext_iff]
  split_ifs <;> simp_all

theorem flip_mul (mat : Op) (row col : Pair) : (flipOp * mat) row col = mat row.swap col := by
  simp [mul_apply, flipOp]

theorem example_idem : exampleP * exampleP = exampleP := by
  ext row col : 2
  rw [exampleP, add_mul, smul_mul_assoc, sub_mul, one_mul, Matrix.add_apply, Matrix.smul_apply,
    Matrix.sub_apply, flip_mul, extra, diagonal_mul]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, one_apply, flipOp, of_apply,
    Prod.swap_swap, diagonal_apply]
  by_cases hr : row = (1,1)
  · subst row; simp [Prod.swap]
  · have hs : row.swap ≠ (1,1) := fun he => hr (by simpa using congrArg Prod.swap he)
    simp [hr, hs]; ring

theorem example_hermitian : exampleP.IsHermitian := by
  ext row col : 2
  have he : col.swap = row ↔ row.swap = col := by
    constructor <;> intro hyp <;> simpa using (congrArg Prod.swap hyp).symm
  simp [exampleP, flipOp, extra, diagonal_apply, one_apply, he, eq_comm (a := col) (b := row)]
  split_ifs <;> simp_all

theorem example_trace : exampleP.trace = 4 := by
  norm_num [trace, Fintype.sum_prod_type, Fin.sum_univ_succ, exampleP, flipOp, extra,
    diagonal_apply, one_apply, Prod.swap]

theorem example_projector : Projector exampleP 4 :=
  ⟨example_hermitian, example_idem, rank_of_trace example_idem 4 (by simpa using example_trace)⟩

theorem example_contraction : Contraction exampleP := by
  have he : examplePᴴ = exampleP := example_hermitian
  have pos := posSemidef_conjTranspose_mul_self exampleP
  have rest := posSemidef_conjTranspose_mul_self (1 - exampleP)
  rw [he, example_idem] at pos
  rw [conjTranspose_sub, conjTranspose_one, he, sub_mul, one_mul, mul_sub, mul_one,
    example_idem, sub_self, sub_zero] at rest
  exact ⟨pos, rest, example_trace⟩

theorem example_commutes : Commute rect exampleP := by
  change rect * exampleP = exampleP * rect
  ext row col : 2
  rw [rect, diagonal_mul, mul_diagonal]
  by_cases hr : row = col
  · subst col; exact mul_comm _ _
  by_cases hs : row.swap = col
  · subst col; simp [or_comm, mul_comm]
  simp [exampleP, flipOp, extra, one_apply, hr, hs]

theorem sector_rank : (rect * exampleP).rank = 2 := by
  have idem : rect * rect = rect := by
    ext row col : 2
    simp [rect, diagonal_apply]; grind
  apply rank_of_trace
  · rw [mul_assoc, ← mul_assoc exampleP, ← example_commutes.eq, mul_assoc rect exampleP,
      example_idem, ← mul_assoc, idem]
  · norm_num [trace, Fintype.sum_prod_type, Fin.sum_univ_succ, rect, diagonal_mul,
      exampleP, flipOp, extra, diagonal_apply, one_apply, Prod.swap]

def pt (mat : Op) : Op := of fun row col => mat (row.1,col.2) (col.1,row.2)

theorem sep_ppt {mat : Op} (hs : Sep mat) : (pt mat).PosSemidef := by
  refine convexHull_min (t := {state : Op | (pt state).PosSemidef}) ?_ ?_ hs
  · rintro _ ⟨left, right, hl, hr, rfl⟩
    exact hl.kronecker hr.transpose
  · intro first hf second hs weight rest hw hr _
    exact PosSemidef.add (PosSemidef.smul hf hw) (PosSemidef.smul hs hr)

def test (param : ℝ) (idx : Pair) : ℂ :=
  if idx.1 = idx.2 then if idx.1 = 1 then param else 1 else 0

theorem evaluation (weight param : ℝ) :
    star (test param) ⬝ᵥ (pt (rho weight exampleP) *ᵥ test param) =
      (((weight / 9) * (2 + param^2) + ((1-weight)/4) * (param^2-2*param-1) : ℝ) : ℂ) := by
  norm_num [dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_succ, test, pt, rho,
    exampleP, flipOp, extra, diagonal_apply, one_apply, Prod.swap, Complex.real_smul]
  ring

theorem sharp {weight : ℝ} (hw : weight < threshold) : ¬ Sep (rho weight exampleP) := by
  intro hs
  have hn := (sep_ppt hs).dotProduct_mulVec_nonneg (test ((Real.sqrt 17 - 3)/2))
  rw [evaluation, Complex.zero_le_real] at hn
  unfold threshold at hw
  rw [lt_div_iff₀ (by positivity)] at hw
  have sq := Real.sq_sqrt (show (0:ℝ) ≤ 17 by norm_num)
  have neg := mul_neg_of_neg_of_pos (sub_neg.mpr hw) (show 5 * Real.sqrt 17 - 17 > 0 by
    nlinarith [Real.sqrt_nonneg 17])
  nlinarith [congrArg (fun val => weight * val) sq]

end
end P70
