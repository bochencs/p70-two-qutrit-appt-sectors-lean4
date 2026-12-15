module
public import P70.Sectors
public import P70.Sharp
import Mathlib.Tactic.Module
@[expose] public section
namespace P70
noncomputable section
open Matrix
open scoped Kronecker ComplexOrder

def axis (index : Site) : Ket := fun row => if row = index then 1 else 0
def cell (row col : Site) := dyad (ketPair (axis row) (axis col))
def edge (row col : Site) := dyad (ketPair (axis row) (axis col) - ketPair (axis col) (axis row))

theorem edge_payment (row col : Site) {cost : ℝ} (hc : 0 < cost) :
    Sep (cost • cell row row + (scale^2/cost) • cell col col +
      scale • edge row col + cell row col + cell col row) := by
  have pos : 0 < scale := by linarith [scale_bounds.1]
  have mix := weighted_twirl (axis row) (axis row) (-(axis col)) (axis col) scale pos hc
  have neg : dyad (-(axis col)) = dyad (axis col) := by ext idx key : 2; simp [dyad,vecMulVec]
  have minus : ketPair (-(axis col)) (axis row) = -ketPair (axis col) (axis row) := by
    funext idx; simp [ketPair]
  rw [neg,minus,← sub_eq_add_neg,sub_self,show scale^2/scale-scale = 0 by field_simp; ring,
    zero_smul,add_zero,zero_smul,add_zero,← dyad_pair,← dyad_pair] at mix
  exact (mix.plus (outer_product _ _)).plus (outer_product _ _)

set_option maxHeartbeats 1400000 in
theorem edge_identity : edge 0 1 + edge 2 1 + edge 0 2 + (2:ℝ) • cell 1 1 = (2:ℝ) • exampleP := by
  ext ⟨row,col⟩ ⟨idx,key⟩ : 2
  fin_cases row <;> fin_cases col <;> fin_cases idx <;> fin_cases key <;>
    norm_num [edge,cell,axis,dyad,vecMulVec,ketPair,exampleP,flipOp,extra,one_apply,
      diagonal_apply,Prod.swap,Complex.real_smul]

set_option maxHeartbeats 1400000 in
theorem cell_identity : cell 0 0 + cell 1 1 + cell 2 2 + cell 0 1 + cell 1 0 + cell 2 1 +
    cell 1 2 + cell 0 2 + cell 2 0 = 1 := by
  ext ⟨row,col⟩ ⟨idx,key⟩ : 2
  fin_cases row <;> fin_cases col <;> fin_cases idx <;> fin_cases key <;>
    norm_num [cell,axis,dyad,vecMulVec,ketPair,one_apply]

theorem sharp_endpoint : Sep (rho threshold exampleP) := by
  have pos : 0 < scale := by linarith [scale_bounds.1]
  have low : 0 < 1-scale := by linarith [scale_bounds.2]
  have div : scale^2/(1-scale) = scale+1/2 := by
    rw [div_eq_iff low.ne']; have sq := strength_spec.2; unfold strength at sq; nlinarith
  have mix := ((edge_payment 0 1 low).plus (edge_payment 2 1 low)).plus (edge_payment 0 2 pos)
  rw [div,show scale^2/scale = scale by field_simp] at mix
  rw [normalization]
  apply Sep.scaleBy _ (div_nonneg threshold_range.1.le (by norm_num))
  rw [mul_comm 2,← smul_smul,← edge_identity,← cell_identity]
  convert mix using 1; module

theorem sharp_iff {weight : ℝ} (hu : weight ≤ 1) : Sep (rho weight exampleP) ↔ threshold ≤ weight :=
  ⟨fun hs => le_of_not_gt fun hw => sharp hw hs,fun hl => above_threshold sharp_endpoint hl hu⟩

end
end P70
