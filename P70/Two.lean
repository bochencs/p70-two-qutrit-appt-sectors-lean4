module
public import P70.Payment
public import P70.Sectors
@[expose] public section
namespace P70
noncomputable section
open Matrix
open scoped Kronecker ComplexOrder

def firstWing (left right : LocalOp) := tensor left (1-right)
def lastWing (left right : LocalOp) := tensor (1-left) right
def tip (left right : LocalOp) := tensor (1-left) (1-right)

theorem tip_projector {left right : LocalOp} (hl : Projector left 2) (hr : Projector right 2) :
    Projector (tip left right) 1 := by
  have lhs := one_minus_plane hl
  have rhs := one_minus_plane hr
  have idem : tip left right * tip left right = tip left right := by
    rw [tip,tensor,← mul_kronecker_mul,lhs.2.1,rhs.2.1]
  refine ⟨((proj_psd lhs).kronecker (proj_psd rhs)).1,idem,rank_of_trace idem _ ?_⟩
  rw [tip,tensor,trace_kronecker,proj_trace lhs.2.1,proj_trace rhs.2.1,lhs.2.2,rhs.2.2]; norm_num

theorem pay_first {left right : LocalOp} (hl : Projector left 2) (hr : Projector right 2)
    {proj : Op} (hp : Projector proj 2) {weight rate share : ℝ}
    (he : tip left right*proj*tip left right = weight • tip left right)
    (hs : (1-reserve)*rate + strength*share = strength) :
    Sep (wingBill (firstWing left right) (tip left right) proj weight rate share) := by
  have rhs := one_minus_plane hr
  have pos := wing_positive ((proj_psd hl).kronecker (proj_psd rhs)).1
    (by rw [← mul_kronecker_mul,hl.2.1,rhs.2.1]) (tip_projector hl hr).1 hp he hs
  apply fixed_factor (block := tensor 1 (1-right)) (PosSemidef.one.kronecker (proj_psd rhs)).1 pos
  · apply wing_supported <;> simp only [tensor,tip,← mul_kronecker_mul,one_mul,rhs.2.1]
  · intro vec
    obtain ⟨lower,_,eq⟩ := pure_proj rhs
    obtain ⟨first,_,ev⟩ := right_column lower 1 vec (one_mul _)
    rw [eq,ev]; exact outer_product _ _

theorem pay_last {left right : LocalOp} (hl : Projector left 2) (hr : Projector right 2)
    {proj : Op} (hp : Projector proj 2) {weight rate share : ℝ}
    (he : tip left right*proj*tip left right = weight • tip left right)
    (hs : (1-reserve)*rate + strength*share = strength) :
    Sep (wingBill (lastWing left right) (tip left right) proj weight rate share) := by
  have lhs := one_minus_plane hl
  have pos := wing_positive ((proj_psd lhs).kronecker (proj_psd hr)).1
    (by rw [← mul_kronecker_mul,lhs.2.1,hr.2.1]) (tip_projector hl hr).1 hp he hs
  apply fixed_factor (block := tensor (1-left) 1) ((proj_psd lhs).kronecker PosSemidef.one).1 pos
  · apply wing_supported <;> simp only [tensor,tip,← mul_kronecker_mul,one_mul,lhs.2.1]
  · intro vec
    obtain ⟨upper,_,eq⟩ := pure_proj lhs
    obtain ⟨last,_,ev⟩ := left_column upper 1 vec (one_mul _)
    rw [eq,ev]; exact outer_product _ _

theorem wing_remainder {left right : LocalOp} (hl : Projector left 2) (hr : Projector right 2)
    {proj : Op} (hp : Projector proj 2) (hf : (1-tensor left right)*proj = proj)
    {weight : ℝ} (hw : 0 ≤ weight) (hu : weight ≤ 1)
    (he : tip left right*proj*tip left right = weight • tip left right) (part : Op) :
    Sep (1 + strength • (part+proj) - crossBlock (tensor left right) part (firstWing left right)
      (lastWing left right) (tip left right) proj weight) := by
  obtain ⟨rate,share,hs,hb⟩ := payment_rates hu
  have slack : 0 ≤ 1+strength*weight-crossCost weight-cornerCost weight := by
    unfold strength crossCost cornerCost reserve; linarith [rankTwoBudget weight hw hu]
  have spare := (Sep.prod (proj_psd (one_minus_plane hl)) (proj_psd (one_minus_plane hr))).scaleBy slack
  have hd : firstWing left right + lastWing left right + tip left right = 1-tensor left right := by
    rw [firstWing,lastWing,tip,tensor_sub (1-left),add_assoc,add_sub_cancel,split_tensor]
  have eq := payment_sum (part := part) hp hf ((proj_psd hl).kronecker (proj_psd hr)).1 hd he hb
  rw [← eq,add_assoc,add_assoc,add_sub_cancel_left]
  exact (pay_first hl hr hp he hs).plus ((pay_last hl hr hp he hs).plus spare)

def CrossEstimate : Prop := ∀ {left right : LocalOp} {part proj : Op} {weight : ℝ},
  Projector left 2 → Projector right 2 → Projector part 2 → tensor left right * part = part →
  Projector proj 2 → (1-tensor left right)*proj = proj → 0 ≤ weight → weight ≤ 1 →
  tip left right*proj*tip left right = weight • tip left right →
  Sep (crossBlock (tensor left right) part (firstWing left right) (lastWing left right)
    (tip left right) proj weight)

theorem rank_two_of_cross (estimate : CrossEstimate) : Sector 2 := by
  intro cut mat rect hp hc rank
  obtain ⟨part,fixed,proj,supp⟩ := two_parts rect hp hc rank
  obtain ⟨left,right,hl,hr,rfl⟩ := rect
  obtain ⟨weight,hw,hu,he⟩ := corner_entry (tip_projector hl hr) proj
  have mix := (wing_remainder hl hr proj supp hw hu he (tensor left right*mat)).plus
    (estimate hl hr part fixed proj supp hw hu he)
  rw [sub_add_cancel,add_sub_cancel] at mix
  rw [normalization]
  exact mix.scaleBy (div_nonneg threshold_range.1.le (by norm_num))

end
end P70
