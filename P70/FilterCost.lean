module
public import P70.Budgets
public import P70.Singular
import Mathlib.Tactic.Module
@[expose] public section
namespace P70
noncomputable section
open Matrix
open scoped ComplexOrder

abbrev Injection := Matrix Pair Site ℂ

def raised (lhs rhs : Injection) (mat : LocalOp) : Op :=
  lhs * mat * rhsᴴ + (lhs * mat * rhsᴴ)ᴴ

theorem raised_pair {lhs rhs : Injection} {upper lower : Ket}
    (hl : ∀ vec, lhs *ᵥ vec = ketPair vec lower) (hr : ∀ vec, rhs *ᵥ vec = ketPair upper vec)
    (first last : Ket) : raised lhs rhs (vecMulVec first (star last)) = link first last upper lower := by
  rw [raised,mul_vecMulVec,vecMulVec_mul,← star_mulVec,hl,hr,link,coherence]
  ext row col : 2; simp [dyad,vecMulVec]; ring

theorem inverse_budget {left right mat inv : LocalOp}
    (hs : left * mat = mat) (hi : (left - scale • inv).PosSemidef)
    (hb : (scale^2 • right - matᴴ*mat).PosSemidef) :
    (scale • right - matᴴ*inv*mat).PosSemidef := by
  have pos : 0 < scale := by linarith [scale_bounds.1]
  have bound := hb.add (hi.conjTranspose_mul_mul_same mat)
  rw [mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,Matrix.mul_assoc _ left,hs,
    ← add_sub_assoc,sub_add_cancel,sq,mul_smul,← smul_sub] at bound
  simpa only [smul_smul,inv_mul_cancel₀ pos.ne',one_smul] using bound.smul (inv_nonneg.mpr pos.le)

theorem filter_trace {left mat top bottom : LocalOp} {weight : ℝ}
    (he : left = top + bottom) (hs : left * mat = mat)
    (hi : bottom * bottom = bottom) (hh : bottom.IsHermitian)
    (hf : bottom * left = bottom) (ht : bottom.trace = 1)
    (hb : (scale^2 • left - mat*matᴴ).PosSemidef)
    (hc : (mat*matᴴ).trace.re ≤ scale^2*(2-weight*(2-weight))) :
    ∃ high low : ℝ, (matᴴ*((scale+1/2)⁻¹ • top + scale⁻¹ • bottom)*mat).trace.re =
      high/(scale+1/2) + low/scale ∧ low ≤ scale^2 ∧ high+low ≤ scale^2*(2-weight*(2-weight)) := by
  refine ⟨(top*(mat*matᴴ)).trace.re,(bottom*(mat*matᴴ)).trace.re,?_,?_,?_⟩
  · rw [trace_mul_cycle,trace_mul_comm,add_mul,trace_add,smul_mul_assoc,smul_mul_assoc,
      trace_smul,trace_smul]
    simp only [Complex.add_re,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,div_eq_inv_mul]
  · have bound := (Complex.nonneg_iff.mp (hb.conjTranspose_mul_mul_same bottom).trace_nonneg).1
    rw [hh.eq,trace_mul_cycle,hi,mul_sub,mul_smul_comm,hf,trace_sub,trace_smul,ht] at bound
    rw [Complex.sub_re,Complex.real_smul,mul_one,Complex.ofReal_re] at bound
    exact sub_nonneg.mp bound
  · rw [← Complex.add_re,← trace_add,← add_mul,← he,← Matrix.mul_assoc,hs]; exact hc

theorem filter_inverse {top bottom : LocalOp} (ht : top*top = top) (hb : bottom*bottom = bottom)
    (hz : top*bottom = 0) (hr : bottom*top = 0) :
    ((scale+1/2) • top + scale • bottom) * ((scale+1/2)⁻¹ • top + scale⁻¹ • bottom) = top+bottom := by
  have pos : 0 < scale := by linarith [scale_bounds.1]
  rw [add_mul,mul_add,mul_add]
  simp only [smul_mul_assoc,mul_smul_comm,ht,hb,hz,hr,smul_zero,zero_add,add_zero,smul_smul]
  field_simp
  simp

set_option maxHeartbeats 900000 in
theorem filter_payment {left right mat : LocalOp} {weight : ℝ} {first other upper lower : Ket}
    {lhs rhs : Injection} (hl : Projector left 2) (hr : Projector right 2)
    (ha : left = dyad first + dyad other) (hu : mass other = 1) (hv : left *ᵥ other = other)
    (hj : ∀ vec, lhs *ᵥ vec = ketPair vec lower) (hk : ∀ vec, rhs *ᵥ vec = ketPair upper vec)
    (hs : left * mat = mat) (hf : mat * right = mat)
    (hb : (scale^2 • left - mat*matᴴ).PosSemidef)
    (hd : (scale^2 • right - matᴴ*mat).PosSemidef)
    (hc : (mat*matᴴ).trace.re ≤ scale^2*(2-weight*(2-weight))) :
    Sep (tensor (filterPlane first other) right +
      reserve • (tensor left (dyad lower) + tensor (dyad upper) right) +
      crossCost weight • tensor (dyad upper) (dyad lower) + raised lhs rhs mat) := by
  have pos : 0 < scale := by linarith [scale_bounds.1]
  have top := remove_unit hl hu hv
  rw [ha,add_sub_cancel_right] at top
  have bi : dyad other * dyad other = dyad other := by
    rw [dyad,vecMulVec_mul_vecMulVec,← mass_eq,hu,Complex.ofReal_one,one_smul]
  have fixB : left * dyad other = dyad other := by rw [dyad,mul_vecMulVec,hv]
  have rev := congrArg Matrix.conjTranspose fixB
  rw [conjTranspose_mul,hl.1.eq,(dyad_pos other).1.eq] at rev
  have hz : dyad first * dyad other = 0 := by
    have eq := fixB; rw [ha,add_mul,bi] at eq; exact add_right_cancel (eq.trans (zero_add _).symm)
  have hz' : dyad other * dyad first = 0 := by
    have eq := rev; rw [ha,mul_add,bi] at eq; exact add_right_cancel (eq.trans (zero_add _).symm)
  let inv := (scale+1/2)⁻¹ • dyad first + scale⁻¹ • dyad other
  have ih : invᴴ = inv := by
    simp only [inv,conjTranspose_add,conjTranspose_smul,star_trivial,top.1.eq,(dyad_pos other).1.eq]
  have ie : filterPlane first other * inv = left := (filter_inverse top.2.1 bi hz hz').trans ha.symm
  have bound : (left - scale • inv).PosSemidef := by
    have small : scale*(scale+1/2)⁻¹ ≤ 1 := by rw [← div_eq_mul_inv]; exact (div_le_one (by positivity)).mpr (by linarith)
    rw [ha,show inv = _ from rfl,smul_add,smul_smul,smul_smul,mul_inv_cancel₀ pos.ne',one_smul,
      add_sub_add_right_eq_sub]
    simpa only [sub_smul,one_smul] using (dyad_pos first).smul (sub_nonneg.mpr small)
  let basis : Frame := (of ![Real.sqrt (scale+1/2) • first,Real.sqrt scale • other])ᵀ
  have base : basis*basisᴴ = filterPlane first other := by
    rw [frame_identity]
    change dyad (Real.sqrt (scale+1/2) • first) + dyad (Real.sqrt scale • other) = _
    rw [dyad_scale,dyad_scale,Real.sq_sqrt (by positivity),Real.sq_sqrt pos.le]; rfl
  let rows := matᴴ * inv * basis
  have fixed : right * rows = rows := by
    have adj := congrArg Matrix.conjTranspose hf
    rw [conjTranspose_mul,hr.1.eq] at adj
    unfold rows; rw [← Matrix.mul_assoc,← Matrix.mul_assoc,adj]
  have recov : basis*rowsᴴ = mat := by
    unfold rows; rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,ih,
      ← Matrix.mul_assoc,base,← Matrix.mul_assoc,ie,hs]
  have gram : rows*rowsᴴ = matᴴ*inv*mat := by
    change matᴴ*inv*basis*rowsᴴ = _
    rw [Matrix.mul_assoc,recov]
  obtain ⟨one,two,major,minor,alpha,beta,aa,ab,hm,hn,eq,ef,eg,em,ec⟩ := singular_frame hr basis rows fixed
  rw [base] at ef
  rw [gram] at eg
  rw [recov] at em ec
  have tr : (dyad other).trace = 1 := Complex.ext hu (Complex.nonneg_iff.mp (dyad_pos other).trace_nonneg).2.symm
  obtain ⟨high,low,he,lo,total⟩ := filter_trace ha hs bi (dyad_pos other).1 rev tr hb hc
  change (matᴴ*inv*mat).trace.re = _ at he
  rw [eg,trace_add,trace_smul,trace_smul] at he
  simp only [Complex.add_re,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,show (dyad major).trace.re = 1 from hm,show (dyad minor).trace.re = 1 from hn,mul_one] at he
  have payment := inverse_budget hs bound hd
  rw [eg,← sub_sub] at payment
  rw [ec,← sub_sub] at hb
  have slack : ((scale+1/2) • left - dyad one - dyad two).PosSemidef := by
    rw [sub_sub,← ef,ha,filterPlane]
    convert (dyad_pos other).smul (by norm_num : (0:ℝ) ≤ 1/2) using 1; module
  have paid := filtered_squares (upper := upper) (lower := lower) hl hr aa ab eq slack hb payment he lo total
  rw [ef,em,raised,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,
    conjTranspose_add,conjTranspose_smul,conjTranspose_smul,star_trivial alpha,star_trivial beta]
  rw [← raised_pair hj hk,← raised_pair hj hk] at paid
  unfold raised at paid
  convert paid using 1; module

end
end P70
