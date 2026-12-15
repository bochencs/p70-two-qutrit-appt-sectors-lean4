module
public import P70.Core
@[expose] public section
namespace P70
noncomputable section
open Finset

def fractional (vals : Pair → ℝ) := univ.filter fun idx => vals idx ≠ 0 ∧ vals idx ≠ 1

def move (vals : Pair → ℝ) (first second : Pair) (step : ℝ) (idx : Pair) :=
  vals idx + (if idx = first then step else 0) - (if idx = second then step else 0)

theorem round_spectrum (target : Set (Pair → ℝ)) (conv : Convex ℝ target)
    (base : ∀ vals : Pair → ℝ, (∀ idx, vals idx = 0 ∨ vals idx = 1) →
      ∑ idx, vals idx = 4 → vals ∈ target)
    (vals : Pair → ℝ) (bounds : ∀ idx, 0 ≤ vals idx ∧ vals idx ≤ 1)
    (total : ∑ idx, vals idx = 4) : vals ∈ target := by
  classical
  by_cases whole : ∀ idx, vals idx = 0 ∨ vals idx = 1
  · exact base vals whole total
  push Not at whole
  obtain ⟨first,hf,hf'⟩ := whole
  have pair : ∃ second, second ≠ first ∧ vals second ≠ 0 ∧ vals second ≠ 1 := by
    by_contra! lone
    let ones := univ.filter fun idx => vals idx = 1
    have he : (∑ idx, vals idx) = (ones.card : ℝ) + vals first := by
      calc
        _ = ∑ idx, ((if vals idx = 1 then (1:ℝ) else 0) +
            if idx = first then vals first else 0) := by
          apply sum_congr rfl
          intro idx _
          by_cases eq : idx = first
          · simp [eq, hf']
          by_cases hz : vals idx = 0
          · simp [hz, eq]
          simp [lone idx eq hz, eq]
        _ = _ := by rw [sum_add_distrib, ← sum_filter]; simp [ones]
    rcases Nat.lt_or_ge ones.card 4 with small | large
    · have low : (ones.card : ℝ) ≤ 3 := by exact_mod_cast (show ones.card ≤ 3 by omega)
      exact hf' (by linarith [(bounds first).2])
    · have high : (4:ℝ) ≤ ones.card := by exact_mod_cast large
      exact hf (by linarith [(bounds first).1])
  obtain ⟨second,ne,hs,hs'⟩ := pair
  have strictF : 0 < vals first ∧ vals first < 1 :=
    ⟨lt_of_le_of_ne (bounds first).1 (Ne.symm hf), lt_of_le_of_ne (bounds first).2 hf'⟩
  have strictS : 0 < vals second ∧ vals second < 1 :=
    ⟨lt_of_le_of_ne (bounds second).1 (Ne.symm hs), lt_of_le_of_ne (bounds second).2 hs'⟩
  have branch (left right : Pair) (hne : right ≠ left)
      (hl : 0 < vals left ∧ vals left < 1) (hr : 0 < vals right ∧ vals right < 1) :
      move vals left right (min (1-vals left) (vals right)) ∈ target := by
    let step := min (1-vals left) (vals right)
    have pos : 0 < step := lt_min (by linarith) hr.1
    have capped : step ≤ 1 - vals left := min_le_left _ _
    have capped' : step ≤ vals right := min_le_right _ _
    have box : ∀ idx, 0 ≤ move vals left right step idx ∧ move vals left right step idx ≤ 1 := by
      intro idx
      by_cases hleft : idx = left
      · simp [move,hleft,Ne.symm hne]; constructor <;> linarith
      by_cases hright : idx = right
      · simp [move,hright,hne]; constructor <;> linarith
      simpa [move,hleft,hright] using bounds idx
    have mass : ∑ idx, move vals left right step idx = 4 := by
      simp [move, sum_sub_distrib, sum_add_distrib, total]
    have shrink : (fractional (move vals left right step)).card < (fractional vals).card := by
      apply card_lt_card
      constructor
      · intro idx hidx
        simp only [fractional, mem_filter, mem_univ, true_and] at hidx ⊢
        by_cases hleft : idx = left
        · exact hleft.symm ▸ ⟨hl.1.ne', hl.2.ne⟩
        by_cases hright : idx = right
        · exact hright.symm ▸ ⟨hr.1.ne', hr.2.ne⟩
        simpa [move,hleft,hright] using hidx
      · intro sub
        rcases le_total (1-vals left) (vals right) with low | high
        · have hh := sub (show left ∈ fractional vals by simp [fractional,hl.1.ne',hl.2.ne])
          simp [fractional,move,step,min_eq_left low,Ne.symm hne] at hh
        · have hh := sub (show right ∈ fractional vals by simp [fractional,hr.1.ne',hr.2.ne])
          simp [fractional,move,step,min_eq_right high,hne] at hh
    exact round_spectrum target conv base _ box mass
  let up := min (1-vals first) (vals second)
  let down := min (1-vals second) (vals first)
  have hu : 0 < up := lt_min (by linarith) strictS.1
  have hd : 0 < down := lt_min (by linarith) strictF.1
  have den : 0 < up + down := by positivity
  have mix := conv (branch first second ne strictF strictS) (branch second first ne.symm strictS strictF)
    (div_nonneg hd.le den.le) (div_nonneg hu.le den.le) (by rw [← add_div, add_comm down, div_self den.ne'])
  convert mix using 1
  funext idx
  change vals idx = down / (up + down) * move vals first second up idx +
    up / (up + down) * move vals second first down idx
  unfold move
  split_ifs <;> field_simp <;> ring
termination_by (fractional vals).card
decreasing_by exact shrink

end
end P70
