module
public import P70.Core
@[expose] public section
open Matrix Unitary
open scoped ComplexOrder Kronecker
namespace P70
noncomputable section

theorem proj_trace {ι : Type} [Fintype ι] [DecidableEq ι] {mat : Matrix ι ι ℂ}
    (idem : mat * mat = mat) : mat.trace = mat.rank := by
  have hi : IsIdempotentElem mat.toLin' := by
    change mat.toLin' ∘ₗ mat.toLin' = mat.toLin'
    rw [← Matrix.toLin'_mul, idem]
  have he := ((LinearMap.isProj_range_iff_isIdempotentElem mat.toLin').mpr hi).trace
  rw [Matrix.trace_toLin'_eq] at he
  exact he

theorem proj_psd {ι : Type} [Fintype ι] {mat : Matrix ι ι ℂ} {size : ℕ}
    (hyp : Projector mat size) : mat.PosSemidef := by
  have pos := posSemidef_conjTranspose_mul_self mat
  rwa [hyp.1.eq, hyp.2.1] at pos

theorem rect_proj {cut : Op} (hr : Rectangle cut) : Projector cut 4 := by
  obtain ⟨left,right,hl,hr,rfl⟩ := hr
  have idem : tensor left right * tensor left right = tensor left right := by
    rw [tensor, ← mul_kronecker_mul, hl.2.1, hr.2.1]
  refine ⟨((proj_psd hl).kronecker (proj_psd hr)).1, idem, rank_of_trace idem 4 ?_⟩
  rw [tensor, trace_kronecker, proj_trace hl.2.1, proj_trace hr.2.1, hl.2.2, hr.2.2]
  norm_num

theorem complement {cut : Op} (hh : cut.IsHermitian) (hi : cut * cut = cut) :
    (1-cut).IsHermitian ∧ (1-cut)*(1-cut) = 1-cut := by
  refine ⟨isHermitian_one.sub hh, ?_⟩
  rw [sub_mul, one_mul, mul_sub, mul_one, hi, sub_self, sub_zero]

theorem compress {cut mat : Op} (hh : cut.IsHermitian) (hi : cut * cut = cut)
    (hc : Commute cut mat) (hp : mat.PosSemidef) : (mat * cut).PosSemidef := by
  have pos := hp.conjTranspose_mul_mul_same cut
  rwa [hh.eq, hc.eq, mul_assoc, hi] at pos

theorem zero_row {cut : Op} (hh : cut.IsHermitian) (hi : cut * cut = cut)
    (row : Pair) (hz : cut row row = 0) (col : Pair) : cut row col = 0 := by
  have he : ∑ idx, cut row idx * star (cut row idx) = 0 := by
    change (cut * cutᴴ) row row = 0
    rw [hh.eq, hi, hz]
  simpa using (Finset.sum_eq_zero_iff_of_nonneg (fun idx _ => mul_star_self_nonneg (cut row idx))).mp
    he col (Finset.mem_univ _)

def diagR (vals : Pair → ℝ) : Op := diagonal fun idx => (vals idx : ℂ)

theorem separated {cut mat : Op} (hh : cut.IsHermitian) (hi : cut * cut = cut)
    (hc : Commute cut mat) (hp : mat.PosSemidef) (hq : (1-mat).PosSemidef)
    (vals : Pair → ℝ) (hd : mat + (2:ℂ) • cut = diagR vals) :
    ∀ row col, row ≠ col → cut row col = 0 := by
  obtain ⟨ch,ci⟩ := complement hh hi
  have hp' := compress hh hi hc hp
  have hq' := compress ch ci ((Commute.one_right _).sub_right ((Commute.one_left mat).sub_left hc)) hq
  have cp := posSemidef_conjTranspose_mul_self cut
  have cq := posSemidef_conjTranspose_mul_self (1-cut)
  rw [hh.eq, hi] at cp
  rw [ch.eq, ci] at cq
  have first : mat * cut = diagR vals * cut - (2:ℂ) • cut := by
    rw [← hd, add_mul, smul_mul_assoc, hi, add_sub_cancel_right]
  have second : (1-mat)*(1-cut) = (1-cut) - diagR vals * (1-cut) := by
    rw [← hd, add_mul, smul_mul_assoc, mul_sub cut, mul_one, hi, sub_self, smul_zero,
      add_zero, sub_mul, one_mul]
  intro row col hne
  by_cases hr : cut row row = 0
  · exact zero_row hh hi row hr col
  by_cases hs : (1-cut) row row = 0
  · simpa [one_apply, hne] using zero_row ch ci row hs col
  have ha := hp'.diag_nonneg (i := row)
  have hb := hq'.diag_nonneg (i := row)
  rw [first, Matrix.sub_apply, diagR, diagonal_mul, Matrix.smul_apply, smul_eq_mul, ← sub_mul] at ha
  rw [second, Matrix.sub_apply, diagR, diagonal_mul, ← one_sub_mul] at hb
  have aux (val : ℝ) (num : ℂ) (hn : 0 ≤ num) (hne : num ≠ 0)
      (hm : 0 ≤ (val : ℂ) * num) : 0 ≤ val := by
    have hpos : 0 < num.re := by
      obtain ⟨hle, him⟩ := Complex.nonneg_iff.mp hn
      exact lt_of_le_of_ne hle fun he => hne (Complex.ext he.symm him.symm)
    have he := (Complex.nonneg_iff.mp hm).1
    simp at he
    exact nonneg_of_mul_nonneg_left he hpos
  have lower := aux (vals row - 2) _ cp.diag_nonneg hr (by push_cast; exact ha)
  have upper := aux (1 - vals row) _ cq.diag_nonneg hs (by push_cast; exact hb)
  linarith

theorem joint_basis {cut mat : Op} (hr : Rectangle cut) (hc : Commute cut mat)
    (hx : Contraction mat) : ∃ (rot : unitary Op) (vals : Pair → ℝ),
      (∀ idx, 0 ≤ vals idx ∧ vals idx ≤ 1) ∧ (∑ idx, vals idx = 4) ∧
      mat = conjStarAlgAut ℂ Op rot (diagR vals) ∧
      ∀ vec, Commute cut (conjStarAlgAut ℂ Op rot (diagR vec)) := by
  obtain ⟨hh,hi,_⟩ := rect_proj hr
  have herm := hx.1.isHermitian.add (hh.smul (show IsSelfAdjoint (2:ℂ) by simp [IsSelfAdjoint]))
  let rot := herm.eigenvectorUnitary
  let changeBasis := conjStarAlgAut ℂ Op rot
  let block := changeBasis.symm cut
  let state := changeBasis.symm mat
  have bh : block.IsHermitian := by
    change star (changeBasis.symm cut) = _
    rw [← map_star, show star cut = cut from hh.eq]
  have bi : block * block = block := by unfold block; rw [← map_mul,hi]
  have bp : state.PosSemidef := hx.1.conjTranspose_mul_mul_same rot.val
  have bq : (1-state).PosSemidef := by
    unfold state
    rw [← map_one changeBasis.symm, ← map_sub]
    exact hx.2.1.conjTranspose_mul_mul_same rot.val
  have hd : state + (2:ℂ) • block = diagR herm.eigenvalues := by
    unfold state block
    rw [← map_smul, ← map_add]
    exact changeBasis.symm_apply_eq.mpr herm.spectral_theorem
  have off := separated bh bi (hc.map changeBasis.symm) bp bq _ hd
  let vals := fun idx => (state idx idx).re
  have realDiag (idx : Pair) : (vals idx : ℂ) = state idx idx := by
    exact Complex.ext rfl (Complex.nonneg_iff.mp (bp.diag_nonneg (i := idx))).2
  have ds : state = diagR vals := by
    ext row col : 2
    by_cases he : row = col
    · subst col; rw [diagR, diagonal_apply_eq, realDiag]
    have em := congrArg (fun op : Op => op row col) hd
    simpa [diagR,diagonal_apply,he,off row col he] using em
  refine ⟨rot,vals,?_,?_,changeBasis.symm_apply_eq.mp ds,?_⟩
  · intro idx
    have upper := (Complex.nonneg_iff.mp (bq.diag_nonneg (i := idx))).1
    exact ⟨(Complex.nonneg_iff.mp bp.diag_nonneg).1, by simpa [vals,sub_nonneg] using upper⟩
  · have tr : state.trace = 4 := by
      unfold state changeBasis
      rw [conjStarAlgAut_symm_apply, trace_mul_cycle, rot.property.2, one_mul, hx.2.2]
    simpa [trace,vals] using congrArg Complex.re tr
  · intro vec
    apply changeBasis.symm.injective
    change changeBasis.symm (cut * changeBasis (diagR vec)) = changeBasis.symm (changeBasis (diagR vec) * cut)
    rw [map_mul,map_mul,changeBasis.symm_apply_apply]
    change block * diagR vec = diagR vec * block
    ext row col : 2
    rw [diagR,mul_diagonal,diagonal_mul]
    by_cases he : row = col
    · subst col; exact mul_comm _ _
    simp [off row col he]

end
end P70
