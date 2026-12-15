module
public import P70.Factors
@[expose] public section
namespace P70
noncomputable section
open Matrix
open scoped Kronecker ComplexOrder

theorem tensor_sub (left right last : LocalOp) :
    tensor left (right-last) = tensor left right - tensor left last := by
  ext row col : 2; simp [tensor,mul_sub]

theorem sub_tensor (left right last : LocalOp) :
    tensor (left-right) last = tensor left last - tensor right last := by
  ext row col : 2; simp [tensor,sub_mul]

theorem split_tensor (left right : LocalOp) :
    tensor left (1-right) + tensor (1-left) 1 = 1 - tensor left right := by
  rw [tensor_sub,sub_tensor,tensor, tensor, tensor,one_kronecker_one]; abel

theorem left_column (first : Ket) (block : LocalOp) (vec : JointKet) (hi : block*block = block) :
    ∃ second, block *ᵥ second = second ∧ tensor (dyad first) block *ᵥ vec = ketPair first second := by
  let raw := fun col : Site => ∑ row, star (first row) * vec (row,col)
  refine ⟨block *ᵥ raw,by rw [mulVec_mulVec,hi],?_⟩
  funext idx
  simp only [mulVec,dotProduct,tensor,kroneckerMap_apply,dyad,vecMulVec,Pi.star_apply,
    ketPair,Fintype.sum_prod_type,raw,Finset.mul_sum,of_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro col _; apply Finset.sum_congr rfl; intro row _; ring

theorem right_column (last : Ket) (block : LocalOp) (vec : JointKet) (hi : block*block = block) :
    ∃ first, block *ᵥ first = first ∧ tensor block (dyad last) *ᵥ vec = ketPair first last := by
  let raw := fun row : Site => ∑ col, star (last col) * vec (row,col)
  refine ⟨block *ᵥ raw,by rw [mulVec_mulVec,hi],?_⟩
  funext idx
  simp only [mulVec,dotProduct,tensor,kroneckerMap_apply,dyad,vecMulVec,Pi.star_apply,
    ketPair,Fintype.sum_prod_type,raw,Finset.mul_sum,Finset.sum_mul,of_apply]
  apply Finset.sum_congr rfl; intro row _; apply Finset.sum_congr rfl; intro col _; ring

theorem split_vector {first last : Op} {vec : JointKet} (hh : first.IsHermitian)
    (hi : first*first = first) (hv : (first+last) *ᵥ vec = vec) :
    vec = first *ᵥ vec + last *ᵥ vec ∧ mass (first *ᵥ vec) + mass (last *ᵥ vec) = mass vec := by
  rw [add_mulVec] at hv
  refine ⟨hv.symm,?_⟩
  have eq : (1-first) *ᵥ vec = last *ᵥ vec := by rw [sub_mulVec,one_mulVec,sub_eq_iff_eq_add',hv]
  rw [← eq,mass_split hh hi]

theorem pure_support {block : Op} {vec : JointKet} (hn : mass vec = 1)
    (he : block * dyad vec = dyad vec) : block *ᵥ vec = vec := by
  have fixVec : dyad vec *ᵥ vec = vec := by simp [dyad,vecMulVec_mulVec,← mass_eq,hn]
  calc
    _ = block *ᵥ (dyad vec *ᵥ vec) := by rw [fixVec]
    _ = _ := by rw [mulVec_mulVec,he,fixVec]

theorem wings {left right : LocalOp} (hl : Projector left 2) (hr : Projector right 2)
    {vec : JointKet} (hn : mass vec = 1) (hv : (1-tensor left right) *ᵥ vec = vec) :
    ∃ first last upper lower : Ket, first = left *ᵥ first ∧ dyad lower = 1-right ∧
      dyad upper = 1-left ∧ mass first + mass last = 1 ∧
      vec = ketPair first lower + ketPair upper last := by
  obtain ⟨upper,hu,eu⟩ := pure_proj (one_minus_plane hl)
  obtain ⟨lower,hd,ed⟩ := pure_proj (one_minus_plane hr)
  obtain ⟨first,hf,ef⟩ := right_column lower left vec hl.2.1
  obtain ⟨last,_,el⟩ := left_column upper 1 vec (one_mul _)
  have hem := ((proj_psd hl).kronecker (proj_psd (one_minus_plane hr))).1
  have idem : tensor left (1-right)*tensor left (1-right) = tensor left (1-right) := by
    rw [tensor,← mul_kronecker_mul,hl.2.1,(one_minus_plane hr).2.1]
  rw [← split_tensor] at hv
  have both := split_vector hem idem hv
  rw [ed,eu,ef,el,mass_pair,mass_pair,hu,hd,one_mul,mul_one,hn] at both
  exact ⟨first,last,upper,lower,hf.symm,ed.symm,eu.symm,both.2,both.1⟩


end
end P70
