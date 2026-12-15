module
public import P70.Zero
@[expose] public section
namespace P70
noncomputable section
open Matrix Unitary
open scoped Kronecker ComplexOrder

abbrev Frame := Matrix Site (Fin 2) ℂ
abbrev Rows := Matrix (Fin 2) Site ℂ

def assemble (vec : JointKet) : LocalOp := of fun row col => vec (row,col)

theorem frame_identity (basis : Frame) : basis*basisᴴ =
    dyad (basis.col 0) + dyad (basis.col 1) := by
  ext row col : 2; simp [mul_apply,Fin.sum_univ_two,dyad,vecMulVec,Matrix.col]

theorem rows_mass (rows : Rows) : (rows * rowsᴴ).trace.re = mass (rows 0) + mass (rows 1) := by
  simp [trace,Fin.sum_univ_two,mul_apply,mass,dyad,vecMulVec]

theorem row_factors {left right : LocalOp} (hl : Projector left 2) (hr : Projector right 2)
    {vec : JointKet} (hn : mass vec = 1) (hv : tensor left right *ᵥ vec = vec) :
    ∃ (basis : Frame) (rows : Rows), left = basis*basisᴴ ∧ assemble vec = basis*rows ∧
      (rows * rowsᴴ).trace.re = 1 ∧ rows * rightᵀ = rows := by
  obtain ⟨first,hf,_,rest⟩ := split_proj (size := 1) hl
  obtain ⟨upper,hu,eu⟩ := pure_proj rest
  have eq : left = dyad first + dyad upper := sub_eq_iff_eq_add'.mp eu
  obtain ⟨lower,hd,ed⟩ := left_column first right vec hr.2.1
  obtain ⟨last,he,el⟩ := left_column upper right vec hr.2.1
  have idem : tensor (dyad first) right * tensor (dyad first) right = tensor (dyad first) right := by
    rw [tensor,← mul_kronecker_mul,hr.2.1,dyad,vecMulVec_mul_vecMulVec,← mass_eq,hf,
      Complex.ofReal_one,one_smul]
  rw [eq,tensor,add_kronecker] at hv
  have both := split_vector ((dyad_pos first).kronecker (proj_psd hr)).1 idem hv
  rw [ed,el,mass_pair,mass_pair,hf,hu,one_mul,one_mul,hn] at both
  let basis : Frame := (of ![first,upper])ᵀ
  let rows : Rows := of ![lower,last]
  refine ⟨basis,rows,by rw [frame_identity]; exact eq,?_,by rw [rows_mass]; exact both.2,?_⟩
  · rw [both.1]; ext row col : 2; simp [assemble,ketPair,mul_apply,Fin.sum_univ_two,basis,rows]
  · have aux (idx : Fin 2) : right *ᵥ rows idx = rows idx := by
      fin_cases idx
      · exact hd
      · exact he
    ext idx col : 2
    simpa [mul_apply,mulVec,dotProduct,mul_comm] using congrFun (aux idx) col

theorem schmidt {left right : LocalOp} (hl : Projector left 2) (hr : Projector right 2)
    {vec : JointKet} (hn : mass vec = 1) (hv : tensor left right *ᵥ vec = vec) :
    ∃ first last upper lower : Ket, left = dyad first + dyad upper ∧
      vec = ketPair first lower + ketPair upper last ∧ mass lower + mass last = 1 ∧
      right *ᵥ lower = lower ∧ right *ᵥ last = last ∧ star lower ⬝ᵥ last = 0 := by
  obtain ⟨basis,rows,eq,prodEq,total,supp⟩ := row_factors hl hr hn hv
  have herm := (posSemidef_self_mul_conjTranspose rows).isHermitian
  let rot := herm.eigenvectorUnitary
  let newBasis := basis * rot.val
  let newRows := rot.valᴴ * rows
  have unit : rot.val * rot.valᴴ = 1 := rot.property.2
  have gram : newRows * newRowsᴴ = rot.valᴴ * (rows*rowsᴴ) * rot.val := by
    unfold newRows; rw [conjTranspose_mul,conjTranspose_conjTranspose]; simp only [Matrix.mul_assoc]
  have diagEq : newRows * newRowsᴴ = diagonal (RCLike.ofReal ∘ herm.eigenvalues) := by
    rw [gram]; exact (conjStarAlgAut ℂ _ rot).symm_apply_eq.mpr herm.spectral_theorem
  have fixed (idx : Fin 2) : right *ᵥ newRows idx = newRows idx := by
    have fixRows : newRows * rightᵀ = newRows := by unfold newRows; rw [Matrix.mul_assoc,supp]
    funext col
    simpa [mul_apply,mulVec,dotProduct,mul_comm] using congrArg (fun mat : Rows => mat idx col) fixRows
  refine ⟨newBasis.col 0,newRows 1,newBasis.col 1,newRows 0,?_,?_,?_,fixed _,fixed _,?_⟩
  · rw [← frame_identity,eq]; unfold newBasis
    rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc basis,unit,Matrix.mul_one]
  · have result : assemble vec = newBasis*newRows := by
      unfold newBasis newRows; rw [← Matrix.mul_assoc,Matrix.mul_assoc basis,unit,Matrix.mul_one,prodEq]
    funext idx
    simpa [assemble,mul_apply,Fin.sum_univ_two,ketPair,col] using
      congrArg (fun mat : LocalOp => mat idx.1 idx.2) result
  · rw [← rows_mass,gram,trace_mul_cycle,unit,one_mul,total]
  · have off := congrArg (fun mat : Matrix (Fin 2) (Fin 2) ℂ => mat 1 0) diagEq
    simpa [dotProduct,mul_apply,diagonal_apply,mul_comm] using off

end
end P70
