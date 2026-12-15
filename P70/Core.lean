module

public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Convex.Hull
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

open Matrix Unitary
open scoped Kronecker
open scoped ComplexOrder
namespace P70
noncomputable section

abbrev Site := Fin 3
abbrev Pair := Site × Site
abbrev Op := Matrix Pair Pair ℂ
abbrev LocalOp := Matrix Site Site ℂ

abbrev tensor (left right : LocalOp) : Op := left ⊗ₖ right

def products : Set Op := {mat | ∃ left right : LocalOp,
  left.PosSemidef ∧ right.PosSemidef ∧ mat = tensor left right}

def Sep (state : Op) : Prop := state ∈ convexHull ℝ products

def Projector {ι : Type} [Fintype ι] (mat : Matrix ι ι ℂ) (size : ℕ) : Prop :=
  mat.IsHermitian ∧ mat * mat = mat ∧ mat.rank = size

def Rectangle (cut : Op) : Prop := ∃ left right : LocalOp,
  Projector left 2 ∧ Projector right 2 ∧ cut = tensor left right

def Contraction (mat : Op) : Prop := mat.PosSemidef ∧ (1 - mat).PosSemidef ∧ mat.trace = 4

theorem rank_of_trace {ι : Type} [Fintype ι] [DecidableEq ι] {mat : Matrix ι ι ℂ}
    (idem : mat * mat = mat) (size : ℕ) (tr : mat.trace = size) : mat.rank = size := by
  have hi : IsIdempotentElem mat.toLin' := by
    change mat.toLin' ∘ₗ mat.toLin' = mat.toLin'
    rw [← Matrix.toLin'_mul, idem]
  have he := ((LinearMap.isProj_range_iff_isIdempotentElem mat.toLin').mpr hi).trace
  rw [Matrix.trace_toLin'_eq, tr] at he
  exact_mod_cast he.symm

def threshold : ℝ := 9 / (10 + Real.sqrt 17)
def rho (weight : ℝ) (mat : Op) : Op := (weight / 9) • (1 : Op) + ((1 - weight) / 4) • mat

def scale : ℝ := (1 + Real.sqrt 17) / 8

theorem scale_bounds : 0.64 ≤ scale ∧ scale ≤ 0.641 := by
  unfold scale
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 17 by norm_num)
  have hn := Real.sqrt_nonneg 17
  constructor <;> nlinarith

theorem rankTwoBudget (corner : ℝ) (hl : 0 ≤ corner) (hr : corner ≤ 1) :
    1 - scale ^ 2 / (scale + 1/2) * corner * (2 - corner) +
      4 * scale ^ 2 * corner * (1 - corner) /
        (1 - 29/25 * scale + scale * (1 - corner)) ≤ 1 + 2 * scale * corner := by
  obtain ⟨lower, upper⟩ := scale_bounds
  have coeff : 0.35 ≤ scale ^ 2 / (scale + 1/2) := by
    rw [le_div_iff₀ (by linarith : 0 < scale + 1/2)]
    nlinarith
  have cap : 4 * scale ^ 2 ≤ 1.65 := by nlinarith
  have den : 0.25 + 0.64 * (1 - corner) ≤ 1 - 29/25 * scale + scale * (1 - corner) := by
    nlinarith
  rw [← le_sub_iff_add_le', div_le_iff₀ (by linarith)]
  calc
    _ ≤ 1.65 * corner * (1 - corner) := by gcongr
    _ ≤ ((1 + 2 * 0.64 * corner) - (1 - 0.35 * corner * (2 - corner))) *
        (0.25 + 0.64 * (1 - corner)) := by
      have poly : 0 ≤ 0.1122 + 0.0713 * corner + 0.224 * corner ^ 2 := by positivity
      nlinarith [mul_nonneg hl poly]
    _ ≤ _ := by
      have positive : 0 ≤ 1 + 2 * 0.64 * corner - (1 - 0.35 * corner * (2 - corner)) := by
        nlinarith
      have remaining : 0 ≤ 2 - corner := by linarith
      have factor : 0 ≤ 0.25 + 0.64 * (1 - corner) := by linarith
      refine (mul_le_mul_of_nonneg_left den positive).trans ?_
      apply mul_le_mul_of_nonneg_right _ (factor.trans den)
      gcongr

theorem otherBudget (corner : ℝ) (hl : 0 ≤ corner) (hr : corner ≤ 1) :
    scale ^ 2 + 4 * scale ^ 2 * corner * (1 - corner) / (1 - scale * corner) ≤
    1 + 2 * scale * corner := by
  obtain ⟨lower, upper⟩ := scale_bounds
  have cap : 4 * scale ^ 2 ≤ 1.65 := by nlinarith
  rw [← le_sub_iff_add_le', div_le_iff₀ (by nlinarith)]
  calc
    _ ≤ 1.65 * corner * (1 - corner) := by gcongr
    _ ≤ (0.58 + 1.28 * corner) * (1 - 0.65 * corner) := by nlinarith [sq_nonneg (corner - 0.5)]
    _ ≤ _ := by apply mul_le_mul <;> nlinarith

end
end P70
