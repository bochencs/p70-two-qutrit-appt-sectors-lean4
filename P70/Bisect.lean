module
public import P70.ProductPoint
import Mathlib.Tactic.Module
@[expose] public section
namespace P70
noncomputable section
open Matrix
open scoped ComplexOrder

theorem axes_of_orth {ι : Type} [Fintype ι] [DecidableEq ι] {plane : Matrix ι ι ℂ}
    (hp : Projector plane 2) {first other : ι → ℂ} (hn : mass first = 1) (hu : mass other = 1)
    (hf : plane *ᵥ first = first) (hg : plane *ᵥ other = other) (ho : star first ⬝ᵥ other = 0) :
    Axes plane first other := by
  have rest := remove_unit hp hn hf
  have fixed : (plane - dyad first) *ᵥ other = other := by
    rw [sub_mulVec,hg,dyad,vecMulVec_mulVec,ho]; simp
  have pos := dyad_bound rest.1 rest.2.1 fixed
  rw [hu,one_smul] at pos
  have tr : (dyad other).trace = 1 := Complex.ext hu
    (Complex.nonneg_iff.mp (dyad_pos other).trace_nonneg).2.symm
  have eq := pos.trace_eq_zero_iff.mp (by rw [trace_sub,proj_trace rest.2.1,rest.2.2,tr]; norm_num)
  exact ⟨hn,hu,ho,sub_eq_iff_eq_add'.mp (sub_eq_zero.mp eq)⟩

theorem polar_coeff (coeff : ℂ) : ∃ phase : ℂ, star phase * phase = 1 ∧ coeff = (‖coeff‖ : ℂ) * phase := by
  by_cases hz : coeff = 0
  · exact ⟨1,by simp,by simp [hz]⟩
  have nz : (‖coeff‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  refine ⟨coeff / ‖coeff‖,?_,by field_simp⟩
  rw [star_div₀,Complex.star_def,Complex.conj_ofReal,div_mul_div_comm,
    mul_comm _ coeff,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_pow,sq,div_self (mul_ne_zero nz nz)]

theorem mass_phase {phase : ℂ} (hp : star phase * phase = 1) {vec : Ket} (hn : mass vec = 1) :
    mass (phase • vec) = 1 := by
  apply Complex.ofReal_injective
  rw [mass_eq,star_smul,smul_dotProduct,dotProduct_smul,unit_dot hn,smul_eq_mul,smul_eq_mul,
    mul_one,hp,Complex.ofReal_one]

theorem phase_axis {plane : LocalOp} {first other : Ket} (ha : Axes plane first other) (coeff : ℂ) :
    ∃ vec : Ket, Axes plane first vec ∧ coeff • other = (‖coeff‖ : ℂ) • vec := by
  obtain ⟨phase,hp,eq⟩ := polar_coeff coeff
  refine ⟨phase • other,⟨ha.unit,mass_phase hp ha.second,?_,?_⟩,by rw [smul_smul,← eq]⟩
  · rw [dotProduct_smul,ha.orth,smul_zero]
  · rw [ha.sum]; congr 1
    ext row col : 2
    simp only [dyad,vecMulVec,of_apply,Pi.smul_apply,smul_eq_mul,Pi.star_apply,star_mul]
    linear_combination -other row * star (other col) * hp

theorem bisect_unit {plane : LocalOp} (hp : Projector plane 2) {first vec : Ket}
    (hf : plane *ᵥ first = first) (hg : plane *ᵥ vec = vec) (hn : mass first = 1) (hu : mass vec = 1)
    {overlap : ℝ} (ho : star first ⬝ᵥ vec = overlap) (hl : 0 ≤ overlap) (hz : first - vec ≠ 0) :
    ∃ (major minor : Ket) (alpha beta : ℝ), Axes plane major minor ∧ 0 < beta ∧ beta ≤ alpha ∧
      first + vec = (alpha : ℂ) • major ∧ first - vec = (beta : ℂ) • minor := by
  have rev : star vec ⬝ᵥ first = overlap := by
    simpa [dotProduct,star_sum,mul_comm] using congrArg star ho
  have nz : first + vec ≠ 0 := by
    intro eq
    have bad := congrArg (fun raw => star first ⬝ᵥ raw) eq
    simp only [dotProduct_add,unit_dot hn,ho,dotProduct_zero] at bad
    have := congrArg Complex.re bad; simp at this; linarith
  obtain ⟨major,alpha,hm,pa,ea⟩ := normalize_ket nz
  obtain ⟨minor,beta,hv,pb,eb⟩ := normalize_ket hz
  rw [← Complex.coe_smul] at ea eb
  have na := Complex.ofReal_ne_zero.mpr pa.ne'
  have nb := Complex.ofReal_ne_zero.mpr pb.ne'
  have ortho : star (first+vec) ⬝ᵥ (first-vec) = 0 := by
    rw [star_add,add_dotProduct,dotProduct_sub,dotProduct_sub,unit_dot hn,unit_dot hu,ho,rev]; ring
  rw [ea,eb,star_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul] at ortho
  have ax := axes_of_orth hp hm hv
    (smul_right_injective _ na (by dsimp only; rw [← mulVec_smul,← ea,mulVec_add,hf,hg]))
    (smul_right_injective _ nb (by dsimp only; rw [← mulVec_smul,← eb,mulVec_sub,hf,hg]))
    ((mul_eq_zero.mp ((mul_eq_zero.mp ortho).resolve_left (star_ne_zero.mpr na))).resolve_left nb)
  refine ⟨major,minor,alpha,beta,ax,pb,?_,ea,eb⟩
  have eq : (alpha:ℂ)^2 - (beta:ℂ)^2 = 4*(overlap:ℂ) := by
    have diff : star (first+vec) ⬝ᵥ (first+vec) - star (first-vec) ⬝ᵥ (first-vec) = 4*(overlap:ℂ) := by
      simp only [star_add,star_sub,add_dotProduct,sub_dotProduct,dotProduct_add,dotProduct_sub,ho,rev]; ring
    rw [ea,eb] at diff
    simpa [star_smul,smul_dotProduct,dotProduct_smul,unit_dot hm,unit_dot hv,sq] using diff
  have eq' : alpha^2-beta^2 = 4*overlap := by exact_mod_cast eq
  nlinarith

theorem bisect_ray {plane : LocalOp} (hp : Projector plane 2) {first other : Ket}
    (ha : Axes plane first other) (coeff off : ℂ) (hz : off ≠ 0) :
    ∃ (major minor : Ket) (alpha beta : ℝ) (ray : ℂ), Axes plane major minor ∧ 0 < beta ∧ beta ≤ alpha ∧
      first + ray • (coeff • first + off • other) = (alpha : ℂ) • major ∧
      first - ray • (coeff • first + off • other) = (beta : ℂ) • minor := by
  let raw := coeff • first + off • other
  have entry : star other ⬝ᵥ raw = off := by
    rw [show raw = _ from rfl,dotProduct_add,dotProduct_smul,dotProduct_smul,ha.flip.orth,unit_dot ha.second]; simp
  have nz : raw ≠ 0 := by intro eq; rw [eq,dotProduct_zero] at entry; exact hz entry.symm
  obtain ⟨vec,amount,hn,pa,eq⟩ := normalize_ket nz
  rw [← Complex.coe_smul] at eq
  have na := Complex.ofReal_ne_zero.mpr pa.ne'
  have fixed : plane *ᵥ raw = raw := by
    unfold raw; rw [mulVec_add,mulVec_smul,mulVec_smul,ha.fixed,ha.flip.fixed]
  rw [eq,mulVec_smul] at fixed
  obtain ⟨phase,unit,phaseEq⟩ := polar_coeff (star first ⬝ᵥ vec)
  have overlap : star first ⬝ᵥ (star phase • vec) = (‖star first ⬝ᵥ vec‖ : ℂ) := by
    rw [dotProduct_smul,smul_eq_mul]; conv_lhs => rw [phaseEq,mul_left_comm,unit,mul_one]
  have diff : first - star phase • vec ≠ 0 := by
    intro bad
    have dot := ha.flip.orth
    rw [sub_eq_zero.mp bad,dotProduct_smul,smul_eq_mul] at dot
    rw [eq,dotProduct_smul,(mul_eq_zero.mp dot).resolve_left (left_ne_zero_of_mul_eq_one unit),smul_zero] at entry
    exact hz entry.symm
  have hv : plane *ᵥ (star phase • vec) = star phase • vec := by
    rw [mulVec_smul,smul_right_injective _ na fixed]
  have norm : mass (star phase • vec) = 1 := mass_phase (by rw [star_star,mul_comm,unit]) hn
  obtain ⟨major,minor,alpha,beta,ax,pb,le,ea,eb⟩ := bisect_unit hp ha.fixed hv ha.unit norm overlap (norm_nonneg _) diff
  unfold raw at eq
  refine ⟨major,minor,alpha,beta,star phase / amount,ax,pb,le,?_,?_⟩
  all_goals rwa [eq,smul_smul,div_mul_cancel₀ _ na]

end
end P70
