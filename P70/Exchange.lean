module
public import P70.Normal
public import P70.WingFilter
@[expose] public section
namespace P70
noncomputable section
open Matrix

def exchange (mat : Op) : Op := of fun row col => mat row.swap col.swap

theorem exchange_tensor (left right : LocalOp) : exchange (tensor left right) = tensor right left := by
  ext row col : 2; simp [exchange,tensor,mul_comm]

theorem exchange_mul (left right : Op) : exchange (left*right) = exchange left * exchange right := by
  ext row col : 2; simp only [exchange,of_apply,mul_apply,Fintype.sum_prod_type]; rw [Finset.sum_comm]; rfl

theorem exchange_proj {mat : Op} {size : ℕ} (hp : Projector mat size) : Projector (exchange mat) size := by
  have hi : exchange mat * exchange mat = exchange mat := by rw [← exchange_mul,hp.2.1]
  refine ⟨?_,hi,rank_of_trace hi _ ?_⟩
  · change exchange matᴴ = exchange mat; rw [hp.1.eq]
  · rw [← hp.2.2,← proj_trace hp.2.1]
    simp only [trace,diag_apply,exchange,of_apply,Fintype.sum_prod_type]; rw [Finset.sum_comm]; rfl

theorem exchange_sep {mat : Op} (hs : Sep mat) : Sep (exchange mat) := by
  refine convexHull_min (t := {state : Op | Sep (exchange state)}) ?_ ?_ hs
  · rintro _ ⟨left,right,hl,hr,rfl⟩
    change Sep _; rw [exchange_tensor]; exact Sep.prod hr hl
  · intro first hf second hg alpha beta ha hb he
    exact convex_convexHull ℝ products hf hg ha hb he

theorem exchange_parity (first last other final : Ket) (even odd : ℝ) :
    exchange (parityPlane first last other final even odd) = parityPlane last first final other even (1-odd) := by
  ext row col : 2
  rw [parityPlane,parityPlane,parityVector,parityVector,parityVector,parityVector,sub_sub_cancel]
  simp only [exchange,of_apply,Matrix.add_apply,dyad,vecMulVec,Pi.star_apply,Pi.add_apply,Pi.smul_apply,
    ketPair,Prod.fst_swap,Prod.snd_swap,Complex.real_smul,star_add,star_mul]
  ring

theorem parity_normal_form {left right : LocalOp} {part : Op} (hl : Projector left 2) (hr : Projector right 2)
    (hp : Projector part 2) (hs : tensor left right * part = part) :
    ParityForm left right part (1/2) ∨ ParityForm right left (exchange part) (1/2) := by
  obtain ⟨first,last,other,final,even,odd,ha,hb,he,hu,ho,hv,rfl⟩ := normal_form hl hr hp hs
  rcases le_total (1/2) odd with le | le
  · exact Or.inl ⟨first,last,other,final,even,odd,ha,hb,he,hu,le,hv,rfl⟩
  exact Or.inr ⟨last,first,final,other,even,1-odd,hb,ha,he,hu,by linarith,by linarith,exchange_parity ..⟩

theorem exchange_cross (left right : LocalOp) (part proj : Op) (weight : ℝ) :
    exchange (crossBlock (tensor left right) part (firstWing left right) (lastWing left right)
      (tip left right) proj weight) = crossBlock (tensor right left) (exchange part) (firstWing right left)
        (lastWing right left) (tip right left) (exchange proj) weight := by
  have add (first last : Op) : exchange (first+last) = exchange first + exchange last := rfl
  have scaleBy (amount : ℝ) (mat : Op) : exchange (amount • mat) = amount • exchange mat := rfl
  simp only [crossBlock,add,scaleBy,exchange_mul,firstWing,lastWing,tip,exchange_tensor]
  rw [add_comm (tensor (1-right) left),add_comm (tensor (1-right) left * exchange proj * tensor right (1-left))]

theorem normal_cross {left right : LocalOp} {part proj : Op} {weight : ℝ}
    (hl : Projector left 2) (hr : Projector right 2) (form : ParityForm left right part (1/2))
    (hp : Projector proj 2) (hs : (1-tensor left right)*proj = proj)
    (he : tip left right*proj*tip left right = weight • tip left right) :
    Sep (crossBlock (tensor left right) part (firstWing left right) (lastWing left right)
      (tip left right) proj weight) := by
  obtain ⟨first,last,other,final,even,odd,ha,hb,hel,heu,hol,hou,rfl⟩ := form
  exact parity_cross hl hr hp hs he ha.sum hb.sum ha.second ha.flip.fixed hel heu hol hou

theorem crossEstimate : CrossEstimate := by
  intro left right part proj weight hl hr hf fixed hp hs _ _ he
  rcases parity_normal_form hl hr hf fixed with direct | swapped
  · exact normal_cross hl hr direct hp hs he
  have supp : (1-tensor right left)*exchange proj = exchange proj := by
    have eq : exchange (1-tensor left right) = 1-tensor right left := by
      rw [← exchange_tensor left right]
      ext ⟨row,col⟩ ⟨idx,key⟩ : 2
      simp [exchange,one_apply]
    rw [← eq,← exchange_mul,hs]
  have corner : tip right left * exchange proj * tip right left = weight • tip right left := by
    have eq : exchange (tip left right) = tip right left := exchange_tensor ..
    rw [← eq,← exchange_mul,← exchange_mul,he]; rfl
  have paid := normal_cross hr hl swapped (exchange_proj hp) supp corner
  rw [← exchange_cross] at paid
  exact exchange_sep paid

theorem rank_two : Sector 2 := rank_two_of_cross crossEstimate

end
end P70
