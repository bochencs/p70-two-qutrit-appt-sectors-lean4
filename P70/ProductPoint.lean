module
public import P70.Singular
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
@[expose] public section
namespace P70
noncomputable section
open Matrix
open scoped Kronecker

variable {ι : Type} [Fintype ι]

structure Axes (plane : Matrix ι ι ℂ) (first other : ι → ℂ) : Prop where
  unit : mass first = 1
  second : mass other = 1
  orth : star first ⬝ᵥ other = 0
  sum : plane = dyad first + dyad other

theorem unit_dot {vec : ι → ℂ} (hn : mass vec = 1) : star vec ⬝ᵥ vec = 1 := by
  rw [← mass_eq,hn,Complex.ofReal_one]

theorem reverse_dot {first other : ι → ℂ} (ho : star first ⬝ᵥ other = 0) :
    star other ⬝ᵥ first = 0 := by
  simpa [dotProduct,star_sum,mul_comm] using congrArg star ho

theorem Axes.flip {plane : Matrix ι ι ℂ} {first other : ι → ℂ} (axes : Axes plane first other) :
    Axes plane other first := ⟨axes.second,axes.unit,reverse_dot axes.orth,axes.sum.trans (add_comm _ _)⟩

theorem Axes.fixed {plane : Matrix ι ι ℂ} {first other : ι → ℂ} (axes : Axes plane first other) :
    plane *ᵥ first = first := by
  rw [axes.sum,add_mulVec,dyad,dyad,vecMulVec_mulVec,vecMulVec_mulVec,unit_dot axes.unit,
    reverse_dot axes.orth]; simp

theorem complete_axes [DecidableEq ι] {plane : Matrix ι ι ℂ} (hp : Projector plane 2)
    {first : ι → ℂ} (hn : mass first = 1) (hf : plane *ᵥ first = first) :
    ∃ other, Axes plane first other := by
  obtain ⟨other,hu,eq⟩ := pure_proj (remove_unit hp hn hf)
  refine ⟨other,hn,hu,?_,sub_eq_iff_eq_add'.mp eq⟩
  have hz : dyad other *ᵥ first = 0 := by
    rw [← eq,sub_mulVec,hf,dyad,vecMulVec_mulVec,unit_dot hn]; simp
  apply reverse_dot
  rw [dyad,vecMulVec_mulVec] at hz
  have ht := congrArg (fun vec => star other ⬝ᵥ vec) hz
  simpa [dotProduct_smul,unit_dot hu] using ht

theorem any_axes [DecidableEq ι] {plane : Matrix ι ι ℂ} (hp : Projector plane 2) :
    ∃ first other, Axes plane first other := by
  obtain ⟨first,hn,hf,_⟩ := split_proj (size := 1) hp
  exact ⟨first,complete_axes hp hn hf⟩

theorem pair_dot (first last other final : Ket) :
    star (ketPair first last) ⬝ᵥ ketPair other final =
      (star first ⬝ᵥ other) * (star last ⬝ᵥ final) := by
  simp only [dotProduct,ketPair,Pi.star_apply,star_mul,Fintype.sum_prod_type]
  rw [Finset.sum_mul]; simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro row _; apply Finset.sum_congr rfl; intro col _; ring

def boxVec (first last other final : Ket) (aa ab ba bb : ℂ) :=
  aa • ketPair first last + ab • ketPair first final + ba • ketPair other last + bb • ketPair other final

theorem box_coords {left right : LocalOp} {first last other final : Ket}
    (ha : Axes left first other) (hb : Axes right last final) {vec : JointKet}
    (hs : tensor left right *ᵥ vec = vec) : ∃ aa ab ba bb, vec = boxVec first last other final aa ab ba bb := by
  have aux (raw : JointKet) : dyad raw *ᵥ vec = (star raw ⬝ᵥ vec) • raw := by
    ext idx; simp [dyad,vecMulVec_mulVec,mul_comm]
  rw [ha.sum,hb.sum,tensor,add_kronecker,kronecker_add,kronecker_add,← add_assoc] at hs
  simp only [add_mulVec,← show ∀ lhs rhs, dyad (ketPair lhs rhs) = dyad lhs ⊗ₖ dyad rhs from dyad_pair,aux] at hs
  exact ⟨_,_,_,_,hs.symm⟩

theorem pencil_root (aa ab ba bb cc cd dc dd : ℂ) :
    ∃ lhs rhs : ℂ, (lhs ≠ 0 ∨ rhs ≠ 0) ∧
      (lhs*aa+rhs*cc)*(lhs*bb+rhs*dd) = (lhs*ab+rhs*cd)*(lhs*ba+rhs*dc) := by
  by_cases hz : cc*dd-cd*dc = 0
  · exact ⟨0,1,Or.inr one_ne_zero,by simpa using sub_eq_zero.mp hz⟩
  let base := cc*dd-cd*dc
  let mid := aa*dd+bb*cc-ab*dc-ba*cd
  let disc := mid^2-4*base*(aa*bb-ab*ba)
  let root := disc ^ ((2:ℂ)⁻¹)
  have sq : root^2 = disc := Complex.cpow_ofNat_inv_pow disc 2
  refine ⟨2*base,root-mid,Or.inl (mul_ne_zero (by norm_num) hz),?_⟩
  unfold disc at sq
  unfold base mid at sq ⊢
  linear_combination (cc*dd-cd*dc) * sq

theorem factor_box (first last other final : Ket) (aa ab ba bb : ℂ) (he : aa*bb = ab*ba) :
    ∃ lhs rhs, boxVec first last other final aa ab ba bb = ketPair lhs rhs := by
  by_cases hn : aa = 0
  · subst aa; rw [zero_mul,eq_comm,mul_eq_zero] at he
    rcases he with rfl | rfl
    · exact ⟨other,ba • last + bb • final,by funext idx; simp [boxVec,ketPair]; ring⟩
    · exact ⟨ab • first + bb • other,final,by funext idx; simp [boxVec,ketPair]; ring⟩
  refine ⟨aa • first + ba • other,last + (ab/aa) • final,?_⟩
  funext idx; simp [boxVec,ketPair]; field_simp
  linear_combination other idx.1 * final idx.2 * he

theorem product_point {left right : LocalOp} {part : Op}
    (hl : Projector left 2) (hr : Projector right 2) (hp : Projector part 2)
    (hs : tensor left right * part = part) :
    ∃ first last : Ket, mass first = 1 ∧ mass last = 1 ∧ left *ᵥ first = first ∧ right *ᵥ last = last ∧
      part *ᵥ ketPair first last = ketPair first last := by
  obtain ⟨first,other,ha⟩ := any_axes hl
  obtain ⟨last,final,hb⟩ := any_axes hr
  obtain ⟨vec,raw,axes⟩ := any_axes hp
  have support {state : JointKet} (hf : part *ᵥ state = state) : tensor left right *ᵥ state = state := by
    calc
      _ = tensor left right *ᵥ (part *ᵥ state) := by rw [hf]
      _ = state := by rw [mulVec_mulVec,hs,hf]
  obtain ⟨aa,ab,ba,bb,eq⟩ := box_coords ha hb (support axes.fixed)
  obtain ⟨cc,cd,dc,dd,eq'⟩ := box_coords ha hb (support axes.flip.fixed)
  obtain ⟨lhs,rhs,hn,he⟩ := pencil_root aa ab ba bb cc cd dc dd
  obtain ⟨upper,lower,prod⟩ := factor_box first last other final _ _ _ _ he
  have pair : lhs • vec + rhs • raw = ketPair upper lower := by
    rw [eq,eq',← prod]; unfold boxVec; module
  have nz : ketPair upper lower ≠ 0 := by
    rw [← pair]; intro hz
    rcases hn with hn | hn
    · apply hn; simpa [dotProduct_add,dotProduct_smul,axes.orth,unit_dot axes.unit] using
        congrArg (fun state => star vec ⬝ᵥ state) hz
    · apply hn; simpa [dotProduct_add,dotProduct_smul,axes.flip.orth,unit_dot axes.second] using
        congrArg (fun state => star raw ⬝ᵥ state) hz
  have fixed : part *ᵥ ketPair upper lower = ketPair upper lower := by
    rw [← pair,mulVec_add,mulVec_smul,mulVec_smul,axes.fixed,axes.flip.fixed]
  obtain ⟨unit,alpha,hu,pa,rfl⟩ := normalize_ket (vec := upper) (by
    intro hz; apply nz; rw [hz]; funext idx; simp [ketPair])
  obtain ⟨second,beta,hv,pb,rfl⟩ := normalize_ket (vec := lower) (by
    intro hz; apply nz; rw [hz]; funext idx; simp [ketPair])
  have scaled : ketPair (alpha • unit) (beta • second) = ((alpha*beta : ℝ) : ℂ) • ketPair unit second := by
    funext idx; simp [ketPair,Complex.real_smul]; ring
  rw [scaled,mulVec_smul] at fixed
  have fixPair := smul_right_injective _ (Complex.ofReal_ne_zero.mpr (mul_pos pa pb).ne') fixed
  have supp := support fixPair
  have split : tensor left 1 *ᵥ ketPair unit second = ketPair unit second ∧
      tensor 1 right *ᵥ ketPair unit second = ketPair unit second := by
    constructor <;> conv_lhs => rhs; rw [← supp]
    all_goals rw [mulVec_mulVec,tensor,tensor,← mul_kronecker_mul]; simp [hl.2.1,hr.2.1,supp]
  have eqL : ketPair (left *ᵥ unit) second = ketPair unit second := by
    rw [← split.1]; funext idx; simp [ketPair,tensor,mulVec,dotProduct,Fintype.sum_prod_type,
      one_apply,mul_ite,ite_mul,Finset.sum_mul,mul_assoc]
  have eqR : ketPair unit (right *ᵥ second) = ketPair unit second := by
    rw [← split.2]; funext idx; simp [ketPair,tensor,mulVec,dotProduct,Fintype.sum_prod_type,
      one_apply,mul_ite,ite_mul,Finset.mul_sum,mul_left_comm]
  refine ⟨unit,second,hu,hv,?_,?_,fixPair⟩
  · obtain ⟨col,hcol⟩ := Function.ne_iff.mp (show second ≠ 0 by intro hz; simpa [hz] using unit_dot hv)
    funext row; exact mul_right_cancel₀ hcol (congrFun eqL (row,col))
  · obtain ⟨row,hrow⟩ := Function.ne_iff.mp (show unit ≠ 0 by intro hz; simpa [hz] using unit_dot hu)
    funext col; exact mul_left_cancel₀ hrow (congrFun eqR (row,col))

end
end P70
