module
public import P70.Parity
public import P70.Two
public import P70.Cross
import Mathlib.Tactic.Module
@[expose] public section
namespace P70
noncomputable section
open Matrix
open scoped Kronecker ComplexOrder

theorem filtered_cost {high low weight : ℝ} (hl : low ≤ scale^2)
    (ht : high+low ≤ scale^2*(2-weight*(2-weight))) :
    high/(scale+1/2) + low/scale ≤ crossCost weight := by
  have pos : 0 < scale := by linarith [scale_bounds.1]
  have sq := strength_spec.2
  unfold strength at sq
  have sat : scale^2/(scale+1/2) + scale^2/scale = 1 := by field_simp; nlinarith
  unfold crossCost
  rw [← sat]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left ht pos.le]

def link (first last upper lower : Ket) :=
  coherence (ketPair first lower) (ketPair upper last)

theorem filtered_twirl (first last upper lower : Ket) {rate amount : ℝ}
    (hr : 0 < rate) (ha : 0 ≤ amount) :
    Sep (tensor (dyad first) (dyad last) + amount^2 • tensor (dyad upper) (dyad lower) +
      (rate*amount) • tensor (dyad first) (dyad lower) +
      (amount/rate) • tensor (dyad upper) (dyad last) + amount • link first last upper lower) := by
  rcases ha.eq_or_lt with hz | hp
  · rw [← hz]; simpa using Sep.prod (dyad_pos first) (dyad_pos last)
  have mix := weighted_twirl first last upper lower amount (mul_pos hr hp) zero_lt_one
  rw [div_one,show amount^2/(rate*amount) = amount/rate by field_simp] at mix
  convert mix using 1
  rw [link,coherence,dyad_pair,dyad_pair]; module

set_option maxHeartbeats 800000 in
theorem filtered_payment {left right filter : LocalOp} {upper lower first last other final : Ket}
    {rate alpha beta budget : ℝ} (hr : 0 < rate) (ha : 0 ≤ alpha) (hb : 0 ≤ beta)
    (hf : filter = dyad first + dyad other) (hv : right = dyad last + dyad final)
    (hm : (reserve • left - (rate*alpha) • dyad first - (rate*beta) • dyad other).PosSemidef)
    (hn : (reserve • right - (alpha/rate) • dyad last - (beta/rate) • dyad final).PosSemidef)
    (hs : alpha^2+beta^2 ≤ budget) :
    Sep (tensor filter right + reserve • (tensor left (dyad lower) + tensor (dyad upper) right) +
      budget • tensor (dyad upper) (dyad lower) +
      (alpha • link first last upper lower + beta • link other final upper lower)) := by
  have twirls := (filtered_twirl first last upper lower hr ha).plus
    (filtered_twirl other final upper lower hr hb)
  have rest := (Sep.prod (dyad_pos first) (dyad_pos final)).plus
    (Sep.prod (dyad_pos other) (dyad_pos last))
  have wings := (Sep.prod hm (dyad_pos lower)).plus (Sep.prod (dyad_pos upper) hn)
  have spare := (Sep.prod (dyad_pos upper) (dyad_pos lower)).scaleBy (sub_nonneg.mpr hs)
  convert ((twirls.plus rest).plus wings).plus spare using 1
  simp only [hf,hv,sub_tensor,tensor_sub,tensor,smul_kronecker,kronecker_smul,add_kronecker,kronecker_add]
  module

theorem parity_two {left right : LocalOp} {proj : Op} (hl : Projector left 2) (hr : Projector right 2)
    (hp : Projector proj 2) (hs : (1-tensor left right)*proj = proj)
    {weight : ℝ} (hw : 0 ≤ weight) (hu : weight ≤ 1)
    (he : tip left right*proj*tip left right = weight • tip left right)
    {first last upper lower : Ket} {even odd : ℝ}
    (ha : left = dyad first + dyad upper) (hb : right = dyad last + dyad lower)
    (hel : 1/2 ≤ even) (heu : even ≤ 1) (hol : 1/2 ≤ odd) (hou : odd ≤ 1)
    (paid : Sep (tensor (filterPlane first upper) right + reserve • (firstWing left right + lastWing left right) +
      crossCost weight • tip left right + strength • (firstWing left right*proj*lastWing left right +
        lastWing left right*proj*firstWing left right))) :
    Sep (rho threshold (parityPlane first last upper lower even odd + proj)) := by
  have rem := parity_residual first last upper lower hel heu hol hou
  rw [← ha,← hb] at rem
  have cross := rem.plus paid
  rw [← add_assoc,← add_assoc,← add_assoc,sub_add_cancel] at cross
  have mix := (wing_remainder hl hr hp hs hw hu he (parityPlane first last upper lower even odd)).plus cross
  unfold crossBlock at mix
  rw [sub_add_cancel] at mix
  rw [normalization]
  exact mix.scaleBy (div_nonneg threshold_range.1.le (by norm_num))

theorem aligned_term (first last upper lower : Ket) {price amount : ℝ} (hp : 0 < price)
    (ha : 0 ≤ amount) (hu : amount ≤ scale) :
    Sep (price • tensor (dyad first) (dyad last) + (amount^2/price) • tensor (dyad upper) (dyad lower) +
      reserve • (tensor (dyad first) (dyad lower) + tensor (dyad upper) (dyad last)) +
      amount • link first last upper lower) := by
  have bound : amount ≤ reserve := by unfold reserve; linarith
  have extra := ((Sep.prod (dyad_pos first) (dyad_pos lower)).plus
    (Sep.prod (dyad_pos upper) (dyad_pos last))).scaleBy (sub_nonneg.mpr bound)
  rcases ha.eq_or_lt with hz | pos
  · subst amount
    simpa using ((Sep.prod (dyad_pos first) (dyad_pos last)).scaleBy hp.le).plus extra
  have mix := weighted_twirl first last upper lower amount pos hp
  rw [show amount^2/amount = amount by field_simp] at mix
  convert mix.plus extra using 1
  rw [link,coherence,dyad_pair,dyad_pair]; module

set_option maxHeartbeats 800000 in
theorem aligned_two {left right : LocalOp} {proj : Op} (hl : Projector left 2) (hr : Projector right 2)
    (hp : Projector proj 2) (hs : (1-tensor left right)*proj = proj)
    {weight : ℝ} (hw : 0 ≤ weight) (hu : weight ≤ 1)
    (he : tip left right*proj*tip left right = weight • tip left right)
    {first last upper lower outLeft outRight major minor : Ket} {even odd alpha beta : ℝ}
    (ha : left = dyad first + dyad upper) (hb : right = dyad last + dyad lower)
    (hel : 1/2 ≤ even) (heu : even ≤ 1) (hol : 1/2 ≤ odd) (hou : odd ≤ 1)
    (hx : 1-left = dyad outLeft) (hy : 1-right = dyad outRight)
    (hv : right = dyad major + dyad minor)
    (hal : 0 ≤ alpha) (hau : alpha ≤ scale) (hbl : 0 ≤ beta) (hbu : beta ≤ scale)
    (ht : alpha^2+beta^2 ≤ scale^2*(2-weight*(2-weight)))
    (hc : strength • (firstWing left right*proj*lastWing left right +
      lastWing left right*proj*firstWing left right) =
      alpha • link first major outLeft outRight + beta • link upper minor outLeft outRight) :
    Sep (rho threshold (parityPlane first last upper lower even odd + proj)) := by
  apply parity_two hl hr hp hs hw hu he ha hb hel heu hol hou
  have pos : 0 < scale := by linarith [scale_bounds.1]
  have high : 0 < scale+1/2 := by linarith
  have pair := (aligned_term first major outLeft outRight high hal hau).plus
    (aligned_term upper minor outLeft outRight pos hbl hbu)
  have extra := ((Sep.prod (dyad_pos first) (dyad_pos minor)).scaleBy high.le).plus
    ((Sep.prod (dyad_pos upper) (dyad_pos major)).scaleBy pos.le)
  have slack := filtered_cost (show beta^2 ≤ scale^2 by nlinarith) ht
  have spare := (Sep.prod (dyad_pos outLeft) (dyad_pos outRight)).scaleBy (sub_nonneg.mpr slack)
  rw [hc,firstWing,lastWing,tip,hx,hy,ha,hv]
  convert (pair.plus extra).plus spare using 1
  simp only [filterPlane,tensor,add_kronecker,kronecker_add,smul_kronecker]; module

end
end P70
