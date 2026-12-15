module
public import P70.FilterCost
@[expose] public section
namespace P70
noncomputable section
open Matrix
open scoped ComplexOrder Kronecker

def injectFirst (lower : Ket) : Injection := of fun idx col => if idx.1 = col then lower idx.2 else 0
def injectLast (upper : Ket) : Injection := of fun idx col => if idx.2 = col then upper idx.1 else 0

theorem first_embedding {lower : Ket} (hn : mass lower = 1) (left : LocalOp) :
    (∀ vec, injectFirst lower *ᵥ vec = ketPair vec lower) ∧
    (injectFirst lower)ᴴ * injectFirst lower = 1 ∧
    injectFirst lower * left * (injectFirst lower)ᴴ = tensor left (dyad lower) := by
  have eq := mass_eq lower
  rw [hn,Complex.ofReal_one,dotProduct] at eq
  refine ⟨?_,?_,?_⟩
  · intro vec; funext idx; simp [injectFirst,ketPair,mulVec,dotProduct,mul_comm]
  · ext row col : 2
    simp [injectFirst,mul_apply,Fintype.sum_prod_type,mul_ite,one_apply]
    split <;> simp_all [eq_comm]
  · ext row col : 2
    simp [injectFirst,mul_apply,ite_mul,mul_ite,apply_ite (starRingEnd ℂ),tensor,dyad,vecMulVec]; ring

theorem last_embedding {upper : Ket} (hn : mass upper = 1) (right : LocalOp) :
    (∀ vec, injectLast upper *ᵥ vec = ketPair upper vec) ∧
    (injectLast upper)ᴴ * injectLast upper = 1 ∧
    injectLast upper * right * (injectLast upper)ᴴ = tensor (dyad upper) right := by
  have eq := mass_eq upper
  rw [hn,Complex.ofReal_one,dotProduct] at eq
  refine ⟨?_,?_,?_⟩
  · intro vec; funext idx; simp [injectLast,ketPair,mulVec,dotProduct,ite_mul]
  · ext row col : 2
    rw [mul_apply,Fintype.sum_prod_type,Finset.sum_comm]
    simp [injectLast,mul_ite,one_apply]
    split <;> simp_all [eq_comm]
  · ext row col : 2
    simp [injectLast,mul_apply,ite_mul,mul_ite,apply_ite (starRingEnd ℂ),tensor,dyad,vecMulVec]; ring

theorem wing_projector {left right : LocalOp} {size other : ℕ}
    (hl : Projector left size) (hr : Projector right other) :
    Projector (tensor left right) (size*other) := by
  have idem : tensor left right * tensor left right = tensor left right := by
    rw [tensor,← mul_kronecker_mul,hl.2.1,hr.2.1]
  refine ⟨((proj_psd hl).kronecker (proj_psd hr)).1,idem,rank_of_trace idem _ ?_⟩
  rw [tensor,trace_kronecker,proj_trace hl.2.1,proj_trace hr.2.1,hl.2.2,hr.2.2,Nat.cast_mul]

theorem wing_gram {lhs rhs : Injection} (hk : rhsᴴ*rhs = 1) (mat : LocalOp) :
    (lhs*mat*rhsᴴ)*(lhs*mat*rhsᴴ)ᴴ = lhs*(mat*matᴴ)*lhsᴴ := by
  rw [conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc,
    Matrix.mul_assoc _ rhsᴴ,hk,Matrix.mul_one]; simp only [Matrix.mul_assoc]

theorem wing_bound {lhs rhs : Injection} (hj : lhsᴴ*lhs = 1) (hk : rhsᴴ*rhs = 1)
    {left mat : LocalOp} (hb : (scale^2 • (lhs*left*lhsᴴ) -
      (lhs*mat*rhsᴴ)*(lhs*mat*rhsᴴ)ᴴ).PosSemidef) : (scale^2 • left - mat*matᴴ).PosSemidef := by
  rw [wing_gram hk] at hb
  have bound := hb.conjTranspose_mul_mul_same lhs
  simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,← Matrix.mul_assoc,hj,
    Matrix.one_mul] at bound
  rwa [Matrix.mul_assoc _ lhsᴴ,hj,Matrix.mul_one,Matrix.mul_assoc _ lhsᴴ,hj,Matrix.mul_one] at bound

set_option maxHeartbeats 800000 in
theorem wing_filter {left right : LocalOp} {proj : Op} {weight : ℝ} {first other : Ket}
    (hl : Projector left 2) (hr : Projector right 2) (hp : Projector proj 2)
    (hs : (1-tensor left right)*proj = proj)
    (he : tip left right*proj*tip left right = weight • tip left right)
    (ha : left = dyad first + dyad other) (hu : mass other = 1) (hv : left *ᵥ other = other) :
    Sep (tensor (filterPlane first other) right + reserve • (firstWing left right + lastWing left right) +
      crossCost weight • tip left right + strength • (firstWing left right*proj*lastWing left right +
        lastWing left right*proj*firstWing left right)) := by
  obtain ⟨upper,hx,ex⟩ := pure_proj (one_minus_plane hl)
  obtain ⟨lower,hy,ey⟩ := pure_proj (one_minus_plane hr)
  obtain ⟨hj,uj,ej⟩ := first_embedding hy left
  obtain ⟨hk,uk,ek⟩ := last_embedding hx right
  let lhs := injectFirst lower
  let rhs := injectLast upper
  let mat := strength • (left * (lhsᴴ * proj * rhs) * right)
  have fixed : left * mat = mat := by unfold mat; rw [mul_smul_comm,← mul_assoc,← mul_assoc,hl.2.1]
  have supp : mat * right = mat := by unfold mat; rw [smul_mul_assoc,mul_assoc _ right,hr.2.1]
  have ja : lhs*left*lhsᴴ = firstWing left right := by rw [firstWing,ey]; exact ej
  have kb : rhs*right*rhsᴴ = lastWing left right := by rw [lastWing,ex]; exact ek
  have recov : lhs*mat*rhsᴴ = strength • (firstWing left right*proj*lastWing left right) := by
    unfold mat; rw [← ja,← kb,Matrix.mul_smul,Matrix.smul_mul]; simp only [Matrix.mul_assoc]
  have hf : Projector (firstWing left right) 2 := wing_projector hl (one_minus_plane hr)
  have hg : Projector (lastWing left right) 2 := wing_projector (one_minus_plane hl) hr
  have orth : firstWing left right * lastWing left right = 0 := by
    rw [firstWing,lastWing,tensor,tensor,← mul_kronecker_mul,mul_sub,mul_one,hl.2.1,sub_self,zero_kronecker]
  have rev := congrArg Matrix.conjTranspose orth
  rw [conjTranspose_mul,hf.1.eq,hg.1.eq,conjTranspose_zero] at rev
  have adj : rhs*matᴴ*lhsᴴ = strength • (lastWing left right*proj*firstWing left right) := by
    rw [Matrix.mul_assoc,← conjTranspose_mul,← conjTranspose_conjTranspose rhs,← conjTranspose_mul,
      recov,conjTranspose_smul,star_trivial,conjTranspose_mul,conjTranspose_mul,hg.1.eq,hp.1.eq,
      hf.1.eq,← Matrix.mul_assoc]
  have bound := cross_bound hf hg hp orth
  have dual := cross_bound hg hf hp rev
  have total : firstWing left right + lastWing left right + tip left right = 1-tensor left right := by
    rw [firstWing,lastWing,tip,tensor_sub (1-left),add_assoc,add_sub_cancel,split_tensor]
  have cost := cross_trace hf hg hp (tip_projector hl hr) (by rw [total,hs]) he
  rw [← recov,← ja] at bound
  rw [← adj,← kb] at dual
  rw [← recov,wing_gram uk,trace_mul_cycle,uj,one_mul] at cost
  have dual' := wing_bound uk uj dual
  rw [conjTranspose_conjTranspose] at dual'
  have paid := filter_payment hl hr ha hu hv hj hk fixed supp (wing_bound uj uk bound) dual' cost
  rw [raised,conjTranspose_mul,conjTranspose_mul,conjTranspose_conjTranspose,← Matrix.mul_assoc,
    recov,adj,← smul_add,← ey,← ex] at paid
  exact paid

theorem parity_cross {left right : LocalOp} {proj : Op} {weight : ℝ}
    (hl : Projector left 2) (hr : Projector right 2) (hp : Projector proj 2)
    (hs : (1-tensor left right)*proj = proj)
    (he : tip left right*proj*tip left right = weight • tip left right)
    {first last other final : Ket} {even odd : ℝ}
    (ha : left = dyad first + dyad other) (hb : right = dyad last + dyad final)
    (hu : mass other = 1) (hv : left *ᵥ other = other)
    (hel : 1/2 ≤ even) (heu : even ≤ 1) (hol : 1/2 ≤ odd) (hou : odd ≤ 1) :
    Sep (crossBlock (tensor left right) (parityPlane first last other final even odd)
      (firstWing left right) (lastWing left right) (tip left right) proj weight) := by
  have rem := parity_residual first last other final hel heu hol hou
  rw [← ha,← hb] at rem
  have paid := rem.plus (wing_filter hl hr hp hs he ha hu hv)
  rw [← add_assoc,← add_assoc,← add_assoc,sub_add_cancel] at paid
  exact paid

end
end P70
