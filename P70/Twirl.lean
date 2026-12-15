module
public import P70.Core
@[expose] public section
namespace P70
noncomputable section
open Matrix
open scoped Kronecker ComplexOrder

abbrev Ket := Site → ℂ
abbrev JointKet := Pair → ℂ

def ketPair (left right : Ket) : JointKet := fun idx => left idx.1 * right idx.2
def outer (vec : JointKet) : Op := vecMulVec vec (star vec)

theorem outer_product (left right : Ket) : Sep (outer (ketPair left right)) := by
  refine subset_convexHull ℝ products ⟨_,_,posSemidef_vecMulVec_self_star left,
    posSemidef_vecMulVec_self_star right,?_⟩
  ext row col : 2
  simp [outer,ketPair,tensor,vecMulVec]
  ring

theorem midpoint {first second : Op} (hf : Sep first) (hs : Sep second) :
    Sep ((1/2:ℝ) • (first + second)) := by
  rw [smul_add]
  exact convex_convexHull ℝ products hf hs (by norm_num) (by norm_num) (by norm_num)

theorem polarization (first second : JointKet) :
    (1/2:ℝ) • (outer (first + second) + outer (first - second)) = outer first + outer second := by
  ext row col : 2
  simp [outer,vecMulVec,Complex.real_smul]
  ring

theorem phase_pair (left right upper lower : Ket) (phase : ℂ) :
    Sep (outer (ketPair left right + phase^2 • ketPair upper lower) +
      outer (phase • (ketPair left lower + ketPair upper right))) := by
  rw [← polarization]
  apply midpoint
  · have eq : ketPair left right + phase^2 • ketPair upper lower +
        phase • (ketPair left lower + ketPair upper right) =
        ketPair (left + phase • upper) (right + phase • lower) := by
      funext idx; simp [ketPair]; ring
    rw [eq]; exact outer_product _ _
  · have eq : ketPair left right + phase^2 • ketPair upper lower -
        phase • (ketPair left lower + ketPair upper right) =
        ketPair (left - phase • upper) (right - phase • lower) := by
      funext idx; simp [ketPair]; ring
    rw [eq]; exact outer_product _ _

theorem twirl (left right upper lower : Ket) :
    Sep (outer (ketPair left right) + outer (ketPair upper lower) +
      outer (ketPair left lower + ketPair upper right)) := by
  have unit (vec : JointKet) : outer (Complex.I • vec) = outer vec := by
    ext row col : 2
    simp [outer,vecMulVec]
    ring_nf
    simp [Complex.I_sq]
  have avg := midpoint (phase_pair left right upper lower 1) (phase_pair left right upper lower Complex.I)
  rw [one_pow,one_smul,one_smul,Complex.I_sq,neg_smul,one_smul,← sub_eq_add_neg,unit,
    add_add_add_comm,smul_add,polarization,← two_smul ℝ,smul_smul,
    show (1/2:ℝ)*2 = 1 by norm_num,one_smul] at avg
  exact avg

end
end P70
