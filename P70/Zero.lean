module
public import P70.Weighted
import Mathlib.Tactic.Module
@[expose] public section
namespace P70
noncomputable section
open Matrix
open scoped Kronecker ComplexOrder

theorem zero_mass {vec : Ket} (hz : mass vec = 0) : vec = 0 := by
  apply dotProduct_star_self_eq_zero.mp
  rw [← mass_eq,hz,Complex.ofReal_zero]

theorem wings_minus {left right : LocalOp} (hl : Projector left 2) (hr : Projector right 2)
    {vec : JointKet} (hn : mass vec = 1) (hv : (1-tensor left right) *ᵥ vec = vec) :
    Sep (1 + strength • (1-tensor left right-dyad vec)) := by
  obtain ⟨first,last,upper,lower,hf,hd,hu,total,eq⟩ := wings hl hr hn hv
  have unit : tensor left 1 + tensor (dyad upper) 1 = 1 := by
    rw [hu,sub_tensor,tensor,tensor,one_kronecker_one]; abel
  have cut : tensor left (dyad lower) + tensor (dyad upper) 1 = 1-tensor left right := by
    rw [hu,hd,split_tensor]
  have pos := strength_spec.1
  rcases (mass_pos first).eq_or_lt with hz | hp
  · have rest := dyad_bound (isHermitian_one (n := Site) (α := ℂ)) (one_mul _) (one_mulVec last)
    rw [show mass last = 1 by linarith,one_smul] at rest
    rw [zero_mass hz.symm,show ketPair 0 lower = 0 by funext idx; simp [ketPair],zero_add] at eq
    have mix := (Sep.prod (proj_psd hl) (dyad_pos lower)).plus (Sep.prod (dyad_pos upper) rest)
    rw [tensor_sub,← add_sub_assoc,cut,← dyad_pair,← eq] at mix
    have ident : Sep 1 := by
      simpa only [tensor,one_kronecker_one] using Sep.prod (left := 1) (right := 1) PosSemidef.one PosSemidef.one
    exact ident.plus (mix.scaleBy pos.le)
  obtain ⟨diagCost,crossCost,hdiag,hcross,hleft,hright⟩ := negative_costs hp total
  have comp : (1-dyad lower).PosSemidef := by rw [hd,sub_sub_cancel]; exact proj_psd hr
  have mix := ((left_budget hl hf.symm hdiag hcross comp hleft).plus
    (right_budget (upper := upper) hdiag hcross comp hright)).plus
    (weighted_twirl first last upper lower (-strength) hdiag hcross)
  rw [← eq,neg_sq,sub_neg_eq_add,sub_neg_eq_add] at mix
  rw [← cut,← unit]
  convert mix using 1; module

theorem empty_rectangle {cut mat : Op} (hr : Rectangle cut) (hp : Projector mat 4)
    (hc : Commute cut mat) (rank : (cut*mat).rank = 0) : Sep (1 + strength • mat) := by
  obtain ⟨hh,hi,size⟩ := rect_proj hr
  have hz : cut*mat = 0 := by
    have pos := compress hp.1 hp.2.1 hc.symm (proj_psd (rect_proj hr))
    have idem : cut*mat*(cut*mat) = cut*mat := by
      rw [← mul_assoc,mul_assoc cut mat,← hc.eq,← mul_assoc,hi,mul_assoc,hp.2.1]
    exact pos.trace_eq_zero_iff.mp (by rw [proj_trace idem,rank,Nat.cast_zero])
  obtain ⟨ch,ci⟩ := complement hh hi
  have left : (1-cut)*mat = mat := by rw [sub_mul,one_mul,hz,sub_zero]
  have right : mat*(1-cut) = mat := by rw [mul_sub,mul_one,← hc.eq,hz,sub_zero]
  have idem : (1-cut-mat)*(1-cut-mat) = 1-cut-mat := by
    rw [sub_mul,mul_sub,ci,left,mul_sub,right,hp.2.1,sub_self,sub_zero]
  have pure : Projector (1-cut-mat) 1 := by
    refine ⟨ch.sub hp.1,idem,rank_of_trace idem _ ?_⟩
    rw [trace_sub,trace_sub,trace_one,proj_trace hi,size,proj_trace hp.2.1,hp.2.2]
    norm_num [Pair,Site]
  obtain ⟨vec,hn,eq⟩ := pure_proj pure
  have fixVec := pure_support (block := 1-cut) hn (by rw [← eq,mul_sub,ci,left])
  obtain ⟨lhs,rhs,hl,hr,rfl⟩ := hr
  have mix := wings_minus hl hr hn fixVec
  rwa [← eq,sub_sub_cancel] at mix

end
end P70
