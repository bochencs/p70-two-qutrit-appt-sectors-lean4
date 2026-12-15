module
public import P70.RawParity
public import P70.Parity
@[expose] public section
namespace P70
noncomputable section
open Matrix

theorem parity_normalize {part : Op} {first other : JointKet} {alpha beta : ℝ}
    (ha : 0 ≤ alpha) (hb : 0 ≤ beta) (hs : 0 < alpha+beta)
    (hf : InPlane part ((alpha:ℂ) • first + (beta:ℂ) • other)) :
    ∃ param : ℝ, 0 ≤ param ∧ param ≤ 1 ∧ (beta ≤ alpha → 1/2 ≤ param) ∧
      InPlane part (parityVector first other param) := by
  have pos : 0 < alpha^2+beta^2 := by nlinarith [sq_nonneg (alpha-beta)]
  refine ⟨alpha^2/(alpha^2+beta^2),by positivity,(div_le_one pos).mpr (by nlinarith),
    fun le => (le_div_iff₀ pos).mpr (by nlinarith),?_⟩
  have eq : 1-alpha^2/(alpha^2+beta^2) = beta^2/(alpha^2+beta^2) := by field_simp; ring
  rw [parityVector,eq,Real.sqrt_div (sq_nonneg _),Real.sqrt_div (sq_nonneg _),Real.sqrt_sq ha,
    Real.sqrt_sq hb,div_eq_inv_mul,div_eq_inv_mul,mul_smul,mul_smul,← smul_add]
  unfold InPlane at *
  rw [mulVec_smul,← Complex.coe_smul alpha,← Complex.coe_smul beta,hf]

theorem parity_unit {first other : JointKet} (ha : mass first = 1) (hb : mass other = 1)
    (ho : star first ⬝ᵥ other = 0) {param : ℝ} (hl : 0 ≤ param) (hu : param ≤ 1) :
    mass (parityVector first other param) = 1 := by
  apply Complex.ofReal_injective
  rw [mass_eq,parityVector,← Complex.coe_smul,← Complex.coe_smul]
  simp only [star_add,star_smul,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,
    unit_dot ha,unit_dot hb,ho,reverse_dot ho,smul_eq_mul,Complex.star_def,Complex.conj_ofReal,
    mul_zero,mul_one,add_zero,zero_add,← sq,← Complex.ofReal_pow,Real.sq_sqrt hl,
    Real.sq_sqrt (sub_nonneg.mpr hu),← Complex.ofReal_add,add_sub_cancel]

def ParityForm (left right : LocalOp) (part : Op) (lower : ℝ) :=
  ∃ (first last other final : Ket) (even odd : ℝ), Axes left first other ∧ Axes right last final ∧
    1/2 ≤ even ∧ even ≤ 1 ∧ lower ≤ odd ∧ odd ≤ 1 ∧ part = parityPlane first last other final even odd

theorem normal_form {left right : LocalOp} {part : Op} (hl : Projector left 2) (hr : Projector right 2)
    (hp : Projector part 2) (hs : tensor left right * part = part) : ParityForm left right part 0 := by
  obtain ⟨first,last,other,final,aa,bb,ab,ba,ha,hb,nb,le,pa,nc,nd,pos,fe,fo⟩ := raw_parity hl hr hp hs
  obtain ⟨even,ne,ue,he,fixE⟩ := parity_normalize pa.le nb (by linarith) fe
  obtain ⟨odd,no,uo,_,fixO⟩ := parity_normalize nc nd pos fo
  have normE := parity_unit (first := ketPair first last) (other := ketPair other final)
    (by rw [mass_pair,ha.unit,hb.unit,one_mul]) (by rw [mass_pair,ha.second,hb.second,one_mul])
    (by rw [pair_dot,ha.orth,zero_mul]) ne ue
  have normO := parity_unit (first := ketPair first final) (other := ketPair other last)
    (by rw [mass_pair,ha.unit,hb.second,one_mul]) (by rw [mass_pair,ha.second,hb.unit,one_mul])
    (by rw [pair_dot,ha.orth,zero_mul]) no uo
  refine ⟨first,last,other,final,even,odd,ha,hb,he le,ue,no,uo,
    (axes_of_orth hp normE normO fixE fixO ?_).sum⟩
  simp only [parityVector,← Complex.coe_smul,star_add,star_smul,add_dotProduct,dotProduct_add,
    smul_dotProduct,dotProduct_smul,pair_dot,ha.orth,hb.orth,ha.flip.orth,hb.flip.orth,
    zero_mul,mul_zero,smul_zero,add_zero]

end
end P70
