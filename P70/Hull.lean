module
public import P70.Spectral
public import P70.Rounding
public import Mathlib.Analysis.Convex.Combination
@[expose] public section
namespace P70
noncomputable section
open Matrix Unitary
open scoped Kronecker ComplexOrder

def vertices (cut : Op) : Set Op := {mat | Projector mat 4 ∧ Commute cut mat}

theorem contraction_hull {cut mat : Op} (hr : Rectangle cut) (hc : Commute cut mat)
    (hx : Contraction mat) : mat ∈ convexHull ℝ (vertices cut) := by
  obtain ⟨rot,vals,box,total,eq,comm⟩ := joint_basis hr hc hx
  let lift := fun vec => conjStarAlgAut ℂ Op rot (diagR vec)
  let target := lift ⁻¹' convexHull ℝ (vertices cut)
  rw [eq]
  refine round_spectrum target ?_ ?_ vals box total
  · intro first hf second hs left right hl hr he
    have lin : lift (left • first + right • second) = left • lift first + right • lift second := by
      have hd : diagR (left • first + right • second) = left • diagR first + right • diagR second := by
        ext row col : 2
        simp [diagR, diagonal_apply, Complex.real_smul]
        split <;> simp_all only [add_zero]
      unfold lift
      rw [hd, map_add,conjStarAlgAut_apply,conjStarAlgAut_apply,conjStarAlgAut_apply,
        conjStarAlgAut_apply,mul_smul_comm,mul_smul_comm,smul_mul_assoc,smul_mul_assoc]
    change lift (left • first + right • second) ∈ convexHull ℝ (vertices cut)
    rw [lin]
    exact convex_convexHull ℝ (vertices cut) hf hs hl hr he
  · intro vec binary mass
    have idem : diagR vec * diagR vec = diagR vec := by
      rw [diagR,diagonal_mul_diagonal]
      congr 1
      funext idx
      rcases binary idx with hz | hz <;> simp [hz]
    have hi : lift vec * lift vec = lift vec := by unfold lift; rw [← map_mul,idem]
    have pos : (diagR vec).PosSemidef := by
      apply posSemidef_diagonal_iff.mpr
      intro idx
      rcases binary idx with hz | hz <;> simp [hz]
    refine subset_convexHull ℝ (vertices cut) ⟨⟨(pos.mul_mul_conjTranspose_same rot.val).1,
      hi,rank_of_trace hi 4 ?_⟩,comm vec⟩
    unfold lift
    rw [conjStarAlgAut_apply, trace_mul_cycle, rot.property.1, one_mul,diagR,trace_diagonal]
    simpa using congrArg Complex.ofReal mass

theorem decomposition {cut mat : Op} (hr : Rectangle cut) (hc : Commute cut mat)
    (hx : Contraction mat) : ∃ (ι : Type) (_ : Fintype ι) (weights : ι → ℝ) (pieces : ι → Op),
      (∀ idx, 0 ≤ weights idx) ∧ ∑ idx, weights idx = 1 ∧
      (∀ idx, Projector (pieces idx) 4 ∧ Commute cut (pieces idx)) ∧
      ∑ idx, weights idx • pieces idx = mat :=
  mem_convexHull_iff_exists_fintype.mp (contraction_hull hr hc hx)

theorem sep_sum {mat : Op} (hs : Sep mat) : ∃ (ι : Type) (_ : Fintype ι) (left right : ι → LocalOp),
    (∀ idx, (left idx).PosSemidef ∧ (right idx).PosSemidef) ∧
    ∑ idx, tensor (left idx) (right idx) = mat := by
  obtain ⟨ι,fin,weights,pieces,hw,_,hp,eq⟩ := mem_convexHull_iff_exists_fintype.mp hs
  unfold products at hp
  simp only [Set.mem_ofPred_eq] at hp
  choose left right hl hr he using hp
  refine ⟨ι,fin,fun idx => weights idx • left idx,right,fun idx => ⟨(hl idx).smul (hw idx),hr idx⟩,?_⟩
  rw [← eq]
  apply Finset.sum_congr rfl
  intro idx _
  rw [he, tensor, smul_kronecker]

end
end P70
