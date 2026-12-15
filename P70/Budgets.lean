module
public import P70.Filtered
import Mathlib.Tactic.Module
@[expose] public section
namespace P70
noncomputable section
open Matrix
open scoped ComplexOrder

theorem square_budget {plane : LocalOp} {first last : Ket}
    {alpha beta base cap rate tangent : ℝ} (hp : plane.PosSemidef)
    (hb : (base • plane - dyad first - dyad last).PosSemidef)
    (hc : (cap • plane - alpha^2 • dyad first - beta^2 • dyad last).PosSemidef)
    (hr : 0 < rate) (ht : 0 < tangent)
    (hs : rate * (base + tangent^2*cap) ≤ 2*tangent*reserve) :
    (reserve • plane - (rate*alpha) • dyad first - (rate*beta) • dyad last).PosSemidef := by
  have bound (val : ℝ) : 0 ≤ rate*(1-tangent*val)^2 := by positivity
  have sum := (((hb.smul hr.le).add (hc.smul (show 0 ≤ rate*tangent^2 by positivity))).add
    ((dyad_pos first).smul (bound alpha))).add ((dyad_pos last).smul (bound beta))
  have scaled : ((2*tangent) • (reserve • plane - (rate*alpha) • dyad first -
      (rate*beta) • dyad last)).PosSemidef := by
    convert sum.add (hp.smul (sub_nonneg.mpr hs)) using 1; module
  simpa only [smul_smul,inv_mul_cancel₀ (by positivity : 2*tangent ≠ 0),one_smul] using
    scaled.smul (show 0 ≤ (2*tangent)⁻¹ by positivity)

theorem filtered_squares {left right : LocalOp} {upper lower first last other final : Ket}
    {alpha beta weight high low : ℝ} (hl : Projector left 2) (hr : Projector right 2)
    (ha : 0 ≤ alpha) (hb : 0 ≤ beta) (hv : right = dyad last + dyad final)
    (hf : ((scale+1/2) • left - dyad first - dyad other).PosSemidef)
    (hc : (scale^2 • left - alpha^2 • dyad first - beta^2 • dyad other).PosSemidef)
    (hd : (scale • right - alpha^2 • dyad last - beta^2 • dyad final).PosSemidef)
    (hm : alpha^2+beta^2 = high/(scale+1/2) + low/scale)
    (hu : low ≤ scale^2) (ht : high+low ≤ scale^2*(2-weight*(2-weight))) :
    Sep (tensor (dyad first + dyad other) right +
      reserve • (tensor left (dyad lower) + tensor (dyad upper) right) +
      crossCost weight • tensor (dyad upper) (dyad lower) +
      (alpha • link first last upper lower + beta • link other final upper lower)) := by
  have lhs := square_budget (proj_psd hl) hf hc (rate := 27/25) (tangent := 5/3)
    (by norm_num) (by norm_num) (by unfold reserve; nlinarith [scale_bounds.1,scale_bounds.2])
  have base : ((1:ℝ) • right - dyad last - dyad final).PosSemidef := by
    rw [one_smul,hv,add_sub_cancel_left,sub_self]; exact PosSemidef.zero
  have rhs := square_budget (proj_psd hr) base hd (rate := (27/25)⁻¹) (tangent := 5/4)
    (by norm_num) (by norm_num) (by unfold reserve; linarith [scale_bounds.1])
  rw [← div_eq_inv_mul,← div_eq_inv_mul] at rhs
  exact filtered_payment (by norm_num : (0:ℝ) < 27/25) ha hb rfl hv lhs rhs
    (hm.trans_le (filtered_cost hu ht))

end
end P70
