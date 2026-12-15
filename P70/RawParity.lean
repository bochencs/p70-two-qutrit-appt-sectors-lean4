module
public import P70.Bisect
@[expose] public section
namespace P70
noncomputable section
open Matrix

def InPlane (part : Op) (vec : JointKet) := part *ᵥ vec = vec

theorem InPlane.linear {part : Op} {first other : JointKet} (hf : InPlane part first)
    (hg : InPlane part other) (alpha beta : ℂ) : InPlane part (alpha • first + beta • other) := by
  unfold InPlane at *; rw [mulVec_add,mulVec_smul,mulVec_smul,hf,hg]

def RawParity (left right : LocalOp) (part : Op) :=
  ∃ (first last other final : Ket) (aa bb ab ba : ℝ), Axes left first other ∧ Axes right last final ∧
    0 ≤ bb ∧ bb ≤ aa ∧ 0 < aa ∧ 0 ≤ ab ∧ 0 ≤ ba ∧ 0 < ab+ba ∧
    InPlane part ((aa:ℂ) • ketPair first last + (bb:ℂ) • ketPair other final) ∧
    InPlane part ((ab:ℂ) • ketPair first final + (ba:ℂ) • ketPair other last)

theorem two_rays {left right : LocalOp} {part : Op} {first last other final : Ket}
    (hl : Projector left 2) (hr : Projector right 2) (ha : Axes left first other) (hb : Axes right last final)
    (hf : InPlane part (ketPair first last)) {ab ba bb : ℂ} (hz : bb ≠ 0)
    (hg : InPlane part (ab • ketPair first final + ba • ketPair other last + bb • ketPair other final)) :
    RawParity left right part := by
  obtain ⟨major,minor,alpha,beta,lhs,ax,pb,le,ea,eb⟩ := bisect_ray hl ha ab bb hz
  obtain ⟨upper,lower,gamma,delta,rhs,ay,pd,ge,ec,ed⟩ := bisect_ray hr hb ba bb hz
  let vec := lhs • (ab • first + bb • other)
  let raw := rhs • (ba • last + bb • final)
  have point : InPlane part (ketPair vec raw) := by
    convert hf.linear hg (lhs*rhs*ab*ba) (lhs*rhs*bb) using 1
    funext idx; simp [vec,raw,ketPair]; ring
  have pa := pb.trans_le le
  have pc := pd.trans_le ge
  refine ⟨major,upper,minor,lower,alpha*gamma,beta*delta,alpha*delta,beta*gamma,ax,ay,
    by positivity,mul_le_mul le ge pd.le pa.le,by positivity,by positivity,by positivity,by positivity,?_,?_⟩
  · have eq : ((alpha*gamma : ℝ):ℂ) • ketPair major upper + ((beta*delta : ℝ):ℂ) • ketPair minor lower =
        ketPair (first+vec) (last+raw) + ketPair (first-vec) (last-raw) := by
      unfold vec raw; rw [ea,eb,ec,ed]; funext idx; simp [ketPair]; ring
    rw [eq]; convert hf.linear point 2 2 using 1
    funext idx; simp [ketPair]; ring
  · have eq : ((alpha*delta : ℝ):ℂ) • ketPair major lower + ((beta*gamma : ℝ):ℂ) • ketPair minor upper =
        ketPair (first+vec) (last-raw) + ketPair (first-vec) (last+raw) := by
      unfold vec raw; rw [ea,eb,ec,ed]; funext idx; simp [ketPair]; ring
    rw [eq]; convert hf.linear point 2 (-2) using 1
    funext idx; simp [ketPair]; ring

theorem raw_parity {left right : LocalOp} {part : Op} (hl : Projector left 2) (hr : Projector right 2)
    (hp : Projector part 2) (hs : tensor left right * part = part) : RawParity left right part := by
  obtain ⟨first,last,hn,hu,hf,hg,hpnt⟩ := product_point hl hr hp hs
  obtain ⟨other,ha⟩ := complete_axes hl hn hf
  obtain ⟨final,hb⟩ := complete_axes hr hu hg
  obtain ⟨vec,ax⟩ := complete_axes hp (by rw [mass_pair,hn,hu,one_mul]) hpnt
  have supp : tensor left right *ᵥ vec = vec := by
    calc
      _ = tensor left right *ᵥ (part *ᵥ vec) := by rw [ax.flip.fixed]
      _ = vec := by rw [mulVec_mulVec,hs,ax.flip.fixed]
  obtain ⟨aa,ab,ba,bb,eq⟩ := box_coords ha hb supp
  have orth := ax.orth
  rw [eq,boxVec] at orth
  simp only [dotProduct_add,dotProduct_smul,pair_dot,ha.orth,hb.orth,unit_dot hn,unit_dot hu,
    mul_zero,mul_one,smul_eq_mul,add_zero] at orth
  rw [boxVec,orth,zero_smul,zero_add] at eq
  have fixed := ax.flip.fixed
  rw [eq] at fixed
  by_cases hz : bb = 0
  · rw [hz,zero_smul,add_zero] at fixed eq
    obtain ⟨upper,lax,ea⟩ := phase_axis ha ba
    obtain ⟨lower,rax,eb⟩ := phase_axis hb ab
    have pos : 0 < ‖ab‖ + ‖ba‖ := by
      by_cases hzero : ab = 0
      · have nz : ba ≠ 0 := by
          intro bad
          have dot := unit_dot ax.second
          simp [eq,hzero,bad] at dot
        positivity
      positivity
    refine ⟨first,last,upper,lower,1,0,‖ab‖,‖ba‖,lax,rax,le_rfl,zero_le_one,zero_lt_one,
      norm_nonneg _,norm_nonneg _,pos,by simpa [InPlane] using hpnt,?_⟩
    have eq' : (‖ab‖:ℂ) • ketPair first lower + (‖ba‖:ℂ) • ketPair upper last =
        ab • ketPair first final + ba • ketPair other last := by
      funext idx
      have lhs := congrFun ea idx.1
      have rhs := congrFun eb idx.2
      simp only [ketPair,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at lhs rhs ⊢
      rw [mul_left_comm _ (first _),← rhs,← mul_assoc _ (upper _),← lhs]; ring
    rw [eq']; exact fixed
  exact two_rays hl hr ha hb hpnt hz fixed

end
end P70
