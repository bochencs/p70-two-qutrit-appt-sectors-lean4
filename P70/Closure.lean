module
public import P70.Exchange
import Mathlib.Tactic.IntervalCases
@[expose] public section
namespace P70
noncomputable section
open Matrix
open scoped Kronecker ComplexOrder

theorem combined (titov : Sector 1)
    {cut mat : Op} (hr : Rectangle cut) (hc : Commute cut mat) (hx : Contraction mat) :
    Sep (rho threshold mat) := by
  refine convexHull_min (t := {state | Sep (rho threshold state)}) ?_ ?_ (contraction_hull hr hc hx)
  · rintro state ⟨hp,comm⟩
    have bound := (rank_mul_le_right cut state).trans_eq hp.2.2
    change Sep _
    interval_cases val : (cut * state).rank
    · exact rank_zero hr hp comm val
    · exact titov hr hp comm val
    · exact rank_two hr hp comm val
    · exact rank_three hr hp comm val
    · exact rank_four hr hp comm val
  · intro first hf second hs left right hl hr he
    have lin : rho threshold (left • first + right • second) =
        left • rho threshold first + right • rho threshold second := by
      unfold rho
      simp only [smul_add,smul_smul]
      rw [add_add_add_comm ((left * (threshold / 9)) • (1:Op)), ← add_smul, ← add_mul,he,one_mul,
        mul_comm left, mul_comm right]
    change Sep _
    rw [lin]
    exact convex_convexHull ℝ products hf hs hl hr he

theorem combined_pinching (titov : Sector 1)
    {cut mat : Op} (hr : Rectangle cut) (hp : Projector mat 4) {weight : ℝ}
    (hl : threshold ≤ weight) (hu : weight ≤ 1) : Sep (rho weight (pinch cut mat)) :=
  above_threshold (combined titov hr (pinched hr hp).1 (pinched hr hp).2) hl hu

end
end P70
