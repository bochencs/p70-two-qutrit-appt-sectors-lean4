module
public import P70.Blocks
import Mathlib.Tactic.Module
@[expose] public section
namespace P70
noncomputable section
open Matrix
open scoped Kronecker ComplexOrder

theorem scaled_twirl (first last upper lower : Ket) (alpha beta gamma : ℝ) :
    Sep (beta^2 • tensor (dyad first) (dyad last) +
      (gamma * alpha)^2 • tensor (dyad upper) (dyad lower) +
      (alpha^2 - alpha*beta*gamma) • tensor (dyad first) (dyad lower) +
      ((gamma*beta)^2 - alpha*beta*gamma) • tensor (dyad upper) (dyad last) +
      (alpha*beta*gamma) • dyad (ketPair first lower + ketPair upper last)) := by
  convert twirl first (beta • last) (gamma • upper) (alpha • lower) using 1
  ext row col : 2
  simp [outer,dyad,vecMulVec,tensor,ketPair,Complex.real_smul]
  ring

theorem weighted_twirl (first last upper lower : Ket) (coeff : ℝ)
    {diagCost crossCost : ℝ} (hd : 0 < diagCost) (hc : 0 < crossCost) :
    Sep (crossCost • tensor (dyad first) (dyad last) +
      (coeff^2/crossCost) • tensor (dyad upper) (dyad lower) +
      (diagCost-coeff) • tensor (dyad first) (dyad lower) +
      (coeff^2/diagCost-coeff) • tensor (dyad upper) (dyad last) +
      coeff • dyad (ketPair first lower + ketPair upper last)) := by
  let alpha := Real.sqrt diagCost
  let beta := Real.sqrt crossCost
  let gamma := coeff / (alpha * beta)
  have ha : 0 < alpha := by unfold alpha; positivity
  have hb : 0 < beta := by unfold beta; positivity
  have ea : alpha^2 = diagCost := Real.sq_sqrt hd.le
  have eb : beta^2 = crossCost := Real.sq_sqrt hc.le
  have eq : alpha*beta*gamma = coeff := by unfold gamma; field_simp
  have firstEq : (gamma*alpha)^2 = coeff^2/crossCost := by rw [← eb]; unfold gamma; field_simp
  have lastEq : (gamma*beta)^2 = coeff^2/diagCost := by rw [← ea]; unfold gamma; field_simp
  have mix := scaled_twirl first last upper lower alpha beta gamma
  rwa [firstEq,lastEq,eq,ea,eb] at mix

def strength := 2 * scale

theorem strength_spec : 0 < strength ∧ strength^2 = 1 + strength/2 := by
  constructor
  · unfold strength; linarith [scale_bounds.1]
  · unfold strength scale; nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 17 by norm_num)]

theorem negative_costs {rowMass colMass : ℝ} (hr : 0 < rowMass)
    (ht : rowMass + colMass = 1) : ∃ diagCost crossCost : ℝ, 0 < diagCost ∧ 0 < crossCost ∧
      rowMass * ((diagCost+strength)/(1+strength) + crossCost*colMass) ≤ 1 ∧
      strength^2/crossCost + (strength^2/diagCost + strength)*colMass ≤ 1+strength := by
  obtain ⟨pos,sq⟩ := strength_spec
  have upper : strength ≤ 1.3 := by unfold strength; linarith [scale_bounds.2]
  rcases le_total rowMass (1/2) with small | large
  · refine ⟨strength^2,strength^2/((1+strength)*rowMass),by positivity,by positivity,?_,?_⟩
    · field_simp
      rw [show colMass = 1-rowMass by linarith]
      nlinarith [mul_le_mul_of_nonneg_right small pos.le]
    · field_simp; nlinarith [congrArg (fun val => strength*val) ht]
  · refine ⟨1,1/rowMass,by norm_num,by positivity,?_,?_⟩
    · rw [div_self (by positivity : 1+strength ≠ 0)]; field_simp; linarith
    · rw [div_one,div_div_eq_mul_div,div_one,sq]; nlinarith [congrArg (fun val => strength*val) ht]

theorem right_budget {upper lower last : Ket} {diagCost crossCost : ℝ}
    (hd : 0 < diagCost) (hc : 0 < crossCost) (hl : (1-dyad lower).PosSemidef)
    (bound : strength^2/crossCost + (strength^2/diagCost + strength)*mass last ≤ 1+strength) :
    Sep ((1+strength) • tensor (dyad upper) 1 -
      (strength^2/crossCost) • tensor (dyad upper) (dyad lower) -
      (strength^2/diagCost + strength) • tensor (dyad upper) (dyad last)) := by
  have pos := strength_spec.1
  have lastBound := dyad_bound (isHermitian_one (n := Site) (α := ℂ)) (one_mul _) (one_mulVec last)
  have rem := ((hl.smul (show 0 ≤ strength^2/crossCost by positivity)).add
    (lastBound.smul (show 0 ≤ strength^2/diagCost + strength by positivity))).add
    ((PosSemidef.one (n := Site) (R := ℂ)).smul (sub_nonneg.mpr bound))
  convert Sep.prod (dyad_pos upper) rem using 1
  simp only [tensor_sub, tensor,kronecker_add,kronecker_smul,smul_sub]
  module

theorem left_budget {first lower last : Ket} {left : LocalOp} (hp : Projector left 2)
    (hf : left *ᵥ first = first) {diagCost crossCost : ℝ} (hd : 0 < diagCost) (hc : 0 < crossCost)
    (hl : (1-dyad lower).PosSemidef)
    (bound : mass first * ((diagCost+strength)/(1+strength) + crossCost*mass last) ≤ 1) :
    Sep (tensor left 1 + strength • tensor left (dyad lower) -
      (diagCost+strength) • tensor (dyad first) (dyad lower) -
      crossCost • tensor (dyad first) (dyad last)) := by
  have pos := strength_spec.1
  have hfirst := mass_pos first
  have hlast := mass_pos last
  let ratio := (diagCost+strength)/(1+strength)
  change mass first * (ratio + crossCost*mass last) ≤ 1 at bound
  have eq : ratio*(1+strength) = diagCost+strength := div_mul_cancel₀ _ (by positivity)
  have rp : 0 ≤ ratio := by unfold ratio; positivity
  have lastBound := dyad_bound (isHermitian_one (n := Site) (α := ℂ)) (one_mul _) (one_mulVec last)
  have ident := PosSemidef.one (n := Site) (R := ℂ)
  have base := ident.add ((dyad_pos lower).smul pos.le)
  have rest := (((hl.smul (mul_nonneg hfirst rp)).add
    (lastBound.smul (mul_nonneg hfirst hc.le))).add
    ((dyad_pos lower).smul (show 0 ≤ mass first * crossCost * mass last * strength by positivity))).add
    (base.smul (sub_nonneg.mpr bound))
  have diff := Sep.prod (dyad_bound hp.1 hp.2.1 hf)
    (((dyad_pos lower).smul (add_nonneg hd.le pos.le)).add ((dyad_pos last).smul hc.le))
  convert diff.plus (Sep.prod (proj_psd hp) rest) using 1
  simp only [← eq,sub_tensor,
    tensor_sub,tensor,kronecker_add,kronecker_smul,smul_kronecker,smul_sub]
  module

end
end P70
