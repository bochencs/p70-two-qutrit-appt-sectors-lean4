module
public import P70.Residual
import Mathlib.Tactic.Module
@[expose] public section
namespace P70
noncomputable section
open Matrix
open scoped Kronecker ComplexOrder

def coherence (first last : JointKet) := dyad (first+last) - dyad first - dyad last

theorem interpolate {base delta : Op} (low : Sep base) (high : Sep (base + scale • delta))
    {amount : ℝ} (ha : 0 ≤ amount) (hb : amount ≤ scale) : Sep (base + amount • delta) := by
  have pos : 0 < scale := by linarith [scale_bounds.1]
  have mix := (low.scaleBy (sub_nonneg.mpr ((div_le_one pos).mpr hb))).plus
    (high.scaleBy (div_nonneg ha pos.le))
  rw [smul_add,smul_smul,div_mul_cancel₀ _ pos.ne',← add_assoc,← add_smul,sub_add_cancel,one_smul] at mix
  exact mix

theorem parity_mix (first last upper lower : Ket) {even odd : ℝ}
    (he : 0 ≤ even) (hu : even ≤ scale) (ho : 0 ≤ odd) (hv : odd ≤ scale) :
    Sep (scale • (dyad (ketPair first last) + dyad (ketPair upper lower) +
      dyad (ketPair first lower) + dyad (ketPair upper last)) +
      even • coherence (ketPair first last) (ketPair upper lower) +
      odd • coherence (ketPair first lower) (ketPair upper last)) := by
  have pos : 0 ≤ scale := by linarith [scale_bounds.1]
  apply interpolate _ _ ho hv
  · apply interpolate _ _ he hu
    · exact ((((outer_product first last).plus (outer_product upper lower)).plus
        (outer_product first lower)).plus (outer_product upper last)).scaleBy pos
    · convert (twirl first lower upper last).scaleBy pos using 1
      unfold coherence dyad outer; module
  · rw [add_right_comm]
    apply interpolate _ _ he hu
    · convert (twirl first last upper lower).scaleBy pos using 1
      unfold coherence dyad outer; module
    · have mix := phase_pair first last upper lower 1
      rw [one_pow,one_smul,one_smul] at mix
      convert mix.scaleBy pos using 1
      unfold coherence dyad outer; module

def pairedCost (first last : JointKet) (cost amount : ℝ) :=
  cost • dyad first + (scale^2/cost) • dyad last + amount • coherence first last

theorem scale_pair (first last : JointKet) (alpha beta amount : ℝ) :
    scale • (dyad (alpha • first) + dyad (beta • last)) +
      amount • coherence (alpha • first) (beta • last) =
    (scale*alpha^2) • dyad first + (scale*beta^2) • dyad last +
      (amount*(alpha*beta)) • coherence first last := by
  ext row col : 2
  simp [coherence,dyad,vecMulVec,Complex.real_smul]; ring

theorem parity_cost (first last upper lower : Ket) {even odd lhs rhs : ℝ}
    (he : 0 ≤ even) (hu : even ≤ scale) (ho : 0 ≤ odd) (hv : odd ≤ scale)
    (hl : 0 < lhs) (hr : 0 < rhs) :
    Sep (pairedCost (ketPair first last) (ketPair upper lower) lhs even +
      pairedCost (ketPair first lower) (ketPair upper last) rhs odd) := by
  have pos : 0 < scale := by linarith [scale_bounds.1]
  let alpha := Real.sqrt (lhs/scale)
  let beta := Real.sqrt (rhs/scale)
  have ha : 0 < alpha := by unfold alpha; positivity
  have hb : 0 < beta := by unfold beta; positivity
  have ea : alpha^2 = lhs/scale := Real.sq_sqrt (by positivity)
  have eb : beta^2 = rhs/scale := Real.sq_sqrt (by positivity)
  have mix := parity_mix first (alpha • last) ((alpha*beta)⁻¹ • upper) (beta • lower) he hu ho hv
  have pair (vec other : Ket) (val : ℝ) : ketPair vec (val • other) = val • ketPair vec other := by
    funext idx; simp [ketPair,Complex.real_smul]; ring
  have both (vec other : Ket) (val : ℝ) : ketPair (val • vec) other = val • ketPair vec other := by
    funext idx; simp [ketPair,Complex.real_smul]; ring
  rw [pair,pair,pair,pair,both,both,smul_smul,smul_smul,
    show beta*(alpha*beta)⁻¹ = alpha⁻¹ by field_simp,
    show alpha*(alpha*beta)⁻¹ = beta⁻¹ by field_simp] at mix
  have eq (vec other : JointKet) (val coeff cost : ℝ) (hn : 0 < val) (hs : val^2 = cost/scale) :
      pairedCost vec other cost coeff = scale • (dyad (val • vec) + dyad (val⁻¹ • other)) +
        coeff • coherence (val • vec) (val⁻¹ • other) := by
    rw [scale_pair,inv_pow,hs,mul_inv_cancel₀ hn.ne',mul_one,pairedCost,
      show scale*(cost/scale) = cost by field_simp,show scale*(cost/scale)⁻¹ = scale^2/cost by
        rw [inv_div,← mul_div_assoc,sq]]
  rw [eq _ _ alpha _ _ ha ea,eq _ _ beta _ _ hb eb]
  convert mix using 1; module

def parityVector (first last : JointKet) (param : ℝ) :=
  Real.sqrt param • first + Real.sqrt (1-param) • last

def highCost (param : ℝ) := 1-(scale+1/2)+strength*param
def lowCost (param : ℝ) := 1-scale+strength*(1-param)
def parityAmount (param : ℝ) := strength*(Real.sqrt param*Real.sqrt (1-param))

theorem parity_bounds {param : ℝ} (hl : 1/2 ≤ param) (hr : param ≤ 1) :
    0 < highCost param ∧ scale^2/highCost param ≤ lowCost param ∧
    0 ≤ parityAmount param ∧ parityAmount param ≤ scale := by
  have pos : 0 < scale := by linarith [scale_bounds.1]
  have sq := strength_spec.2
  unfold strength at sq
  have high : 0 < highCost param := by unfold highCost strength; nlinarith
  refine ⟨high,(div_le_iff₀ high).mpr ?_,?_,?_⟩
  · unfold lowCost highCost strength
    have bound := mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hl)
    nlinarith [mul_nonneg (sq_nonneg scale) bound,
      mul_nonneg (sub_nonneg.mpr hr) (show 0 ≤ scale-scale^2 by nlinarith [scale_bounds.2])]
  · unfold parityAmount strength; positivity
  · unfold parityAmount strength
    have bound : Real.sqrt param*Real.sqrt (1-param) ≤ 1/2 := by
      nlinarith [sq_nonneg (Real.sqrt param - Real.sqrt (1-param)),
        Real.sq_sqrt (show 0 ≤ param by linarith),Real.sq_sqrt (sub_nonneg.mpr hr)]
    nlinarith

theorem parity_expand (first last : JointKet) {param : ℝ} (hl : 1/2 ≤ param) (hr : param ≤ 1) :
    strength • dyad (parityVector first last param) =
      (strength*param) • dyad first + (strength*(1-param)) • dyad last +
      parityAmount param • coherence first last := by
  have eq (alpha beta : ℝ) : strength • dyad (alpha • first + beta • last) =
      (strength*alpha^2) • dyad first + (strength*beta^2) • dyad last +
      (strength*(alpha*beta)) • coherence first last := by
    ext row col : 2; simp [coherence,dyad,vecMulVec,Complex.real_smul]; ring
  rw [parityVector,eq,Real.sq_sqrt (by linarith : 0 ≤ param),Real.sq_sqrt (sub_nonneg.mpr hr)]
  rfl

def filterPlane (first upper : Ket) := (scale+1/2) • dyad first + scale • dyad upper
def parityPlane (first last upper lower : Ket) (even odd : ℝ) :=
  dyad (parityVector (ketPair first last) (ketPair upper lower) even) +
  dyad (parityVector (ketPair first lower) (ketPair upper last) odd)

set_option maxHeartbeats 600000 in
theorem parity_residual (first last upper lower : Ket) {even odd : ℝ}
    (he : 1/2 ≤ even) (hu : even ≤ 1) (ho : 1/2 ≤ odd) (hv : odd ≤ 1) :
    Sep (tensor (dyad first + dyad upper) (dyad last + dyad lower) +
      strength • parityPlane first last upper lower even odd -
      tensor (filterPlane first upper) (dyad last + dyad lower)) := by
  obtain ⟨hl,el,al,bl⟩ := parity_bounds he hu
  obtain ⟨hr,er,ar,br⟩ := parity_bounds ho hv
  have mix := ((parity_cost first last upper lower al bl ar br hl hr).plus
    ((outer_product upper lower).scaleBy (sub_nonneg.mpr el))).plus
    ((outer_product upper last).scaleBy (sub_nonneg.mpr er))
  rw [parityPlane,smul_add,parity_expand _ _ he hu,parity_expand _ _ ho hv]
  convert mix using 1
  simp only [filterPlane,pairedCost,highCost,lowCost,tensor,add_kronecker,kronecker_add,
    smul_kronecker,← show ∀ vec other, dyad (ketPair vec other) = dyad vec ⊗ₖ dyad other from dyad_pair]
  unfold dyad outer; module

end
end P70
