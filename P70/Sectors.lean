module
public import P70.Residual
@[expose] public section
namespace P70
noncomputable section
open Matrix
open scoped Kronecker ComplexOrder

theorem proj_contraction {mat : Op} (hp : Projector mat 4) : Contraction mat := by
  obtain ⟨hh,hi⟩ := complement hp.1 hp.2.1
  refine ⟨proj_psd hp,proj_psd (size := (1-mat).rank) ⟨hh,hi,rfl⟩,?_⟩
  rw [proj_trace hp.2.1,hp.2.2]; norm_num

theorem threshold_range : 0 < threshold ∧ threshold < 1 := by
  unfold threshold
  exact ⟨by positivity, (div_lt_iff₀ (by positivity)).mpr (by linarith [Real.sqrt_nonneg 17])⟩

theorem rho_product {left right : LocalOp} (hl : left.PosSemidef) (hr : right.PosSemidef)
    {weight : ℝ} (hw : 0 ≤ weight) (hu : weight ≤ 1) : Sep (rho weight (tensor left right)) := by
  have ident : (1/9:ℝ) • (1:Op) ∈ products := by
    refine ⟨(1/9:ℝ) • (1:LocalOp),1,PosSemidef.one.smul (by norm_num),PosSemidef.one,?_⟩
    rw [tensor,smul_kronecker,one_kronecker_one]
  have prod : (1/4:ℝ) • tensor left right ∈ products := by
    exact ⟨(1/4:ℝ) • left,right,hl.smul (by norm_num),hr,(smul_kronecker _ _ _).symm⟩
  have mix := convex_convexHull ℝ products (subset_convexHull ℝ products ident)
    (subset_convexHull ℝ products prod) hw (sub_nonneg.mpr hu) (by ring)
  simpa [Sep,rho,smul_smul,div_eq_mul_inv] using mix

theorem full_block {cut mat : Op} (hr : Rectangle cut) (hc : Commute cut mat)
    (hx : Contraction mat) (full : (cut*mat).trace = 4) : mat = cut := by
  obtain ⟨hh,hi,rank⟩ := rect_proj hr
  obtain ⟨ch,ci⟩ := complement hh hi
  have first := compress hh hi ((Commute.one_right _).sub_right hc) hx.2.1
  have second := compress ch ci ((Commute.one_left _).sub_left hc) hx.1
  rw [sub_mul,one_mul,← hc.eq] at first
  rw [mul_sub,mul_one,← hc.eq] at second
  have eq := first.trace_eq_zero_iff.mp (by rw [trace_sub,full,proj_trace hi,rank]; norm_num)
  have eq' := second.trace_eq_zero_iff.mp (by rw [trace_sub,full,hx.2.2,sub_self])
  exact (sub_eq_zero.mp eq').trans (sub_eq_zero.mp eq).symm

def Sector (size : ℕ) : Prop := ∀ {cut mat : Op}, Rectangle cut → Projector mat 4 →
  Commute cut mat → (cut * mat).rank = size → Sep (rho threshold mat)

theorem rank_four : Sector 4 := by
  intro cut mat hr hp hc rank
  have idem : cut * mat * (cut * mat) = cut * mat := by
    rw [← mul_assoc,mul_assoc cut mat cut,← hc.eq,← mul_assoc,(rect_proj hr).2.1,mul_assoc,hp.2.1]
  have full : (cut * mat).trace = 4 := by rw [proj_trace idem,rank]; norm_num
  rw [full_block hr hc (proj_contraction hp) full]
  obtain ⟨left,right,hl,hr,rfl⟩ := hr
  exact rho_product (proj_psd hl) (proj_psd hr) threshold_range.1.le threshold_range.2.le

theorem normalization (mat : Op) : rho threshold mat =
    (threshold / 9) • ((1:Op) + (2 * scale) • mat) := by
  rw [rho,smul_add,smul_smul]
  have coeff : (1-threshold)/4 = threshold / 9 * (2 * scale) := by
    unfold threshold scale
    field_simp
    ring
  rw [coeff]

theorem rank_zero : Sector 0 := by
  intro cut mat hr hp hc rank
  rw [normalization]
  exact (empty_rectangle hr hp hc rank).scaleBy (div_nonneg threshold_range.1.le (by norm_num))

theorem rank_three : Sector 3 := by
  intro cut mat hr hp hc rank
  rw [normalization]
  exact (three_rectangle hr hp hc rank).scaleBy (div_nonneg threshold_range.1.le (by norm_num))

def pinch (cut mat : Op) := cut * mat * cut + (1-cut) * mat * (1-cut)

theorem pinched {cut mat : Op} (hr : Rectangle cut) (hp : Projector mat 4) :
    Commute cut (pinch cut mat) ∧ Contraction (pinch cut mat) := by
  obtain ⟨hh,hi,_⟩ := rect_proj hr
  obtain ⟨ch,ci⟩ := complement hh hi
  have pos {state : Op} (hs : state.PosSemidef) : (pinch cut state).PosSemidef := by
    have he := (hs.conjTranspose_mul_mul_same cut).add (hs.conjTranspose_mul_mul_same (1-cut))
    rwa [hh.eq,ch.eq] at he
  obtain ⟨ha,hb,tr⟩ := proj_contraction hp
  refine ⟨?_,pos ha,?_,?_⟩
  · change cut * pinch cut mat = pinch cut mat * cut
    have hz : cut*(1-cut) = 0 := by rw [mul_sub,mul_one,hi,sub_self]
    have hz' : (1-cut)*cut = 0 := by rw [sub_mul,one_mul,hi,sub_self]
    rw [pinch,mul_add,add_mul,← mul_assoc,← mul_assoc,hi,← mul_assoc cut,← mul_assoc cut,
      hz,zero_mul,zero_mul,mul_assoc _ cut cut,hi,mul_assoc _ (1-cut) cut,hz',mul_zero]
  · have he := pos hb
    rw [pinch,mul_sub,mul_one,sub_mul,hi,mul_sub (1-cut) 1 mat,mul_one,sub_mul _ _ (1-cut),ci,
      sub_add_sub_comm,add_sub_cancel] at he
    exact he
  · rw [pinch,trace_add,trace_mul_cycle,hi,trace_mul_cycle (1-cut),ci,← trace_add,← add_mul,
      add_sub_cancel,one_mul,tr]

theorem above_threshold {mat : Op} (hs : Sep (rho threshold mat)) {weight : ℝ}
    (hl : threshold ≤ weight) (hu : weight ≤ 1) : Sep (rho weight mat) := by
  have ident : (1/9:ℝ) • (1:Op) ∈ products := by
    refine ⟨(1/9:ℝ) • (1:LocalOp),1,PosSemidef.one.smul (by norm_num),PosSemidef.one,?_⟩
    rw [tensor,smul_kronecker,one_kronecker_one]
  let coeff := (1-weight)/(1-threshold)
  have den := sub_pos.mpr threshold_range.2
  have low : 0 ≤ coeff := div_nonneg (sub_nonneg.mpr hu) den.le
  have high : coeff ≤ 1 := (div_le_one den).mpr (by linarith)
  have mix := convex_convexHull ℝ products hs (subset_convexHull ℝ products ident)
    low (sub_nonneg.mpr high) (by ring)
  have eq : coeff • rho threshold mat + (1-coeff) • ((1/9:ℝ) • (1:Op)) = rho weight mat := by
    rw [rho,rho,smul_add,smul_smul,smul_smul,smul_smul,add_right_comm,← add_smul]
    congr 2 <;> unfold coeff <;> field_simp; ring
  rwa [eq] at mix

theorem full_contraction {cut mat : Op} (hr : Rectangle cut) (hc : Commute cut mat)
    (hx : Contraction mat) (full : (cut*mat).trace = 4) {weight : ℝ}
    (hl : 0 ≤ weight) (hu : weight ≤ 1) : Sep (rho weight mat) := by
  rw [full_block hr hc hx full]
  obtain ⟨left,right,hl',hr',rfl⟩ := hr
  exact rho_product (proj_psd hl') (proj_psd hr') hl hu

theorem trace_duality {cut witness : Op} (hr : Rectangle cut) (hc : Commute cut witness)
    (mat : Op) : (witness * pinch cut mat).trace = (witness * mat).trace := by
  obtain ⟨hh,hi,_⟩ := rect_proj hr
  have ci := (complement hh hi).2
  have cc := (Commute.one_left witness).sub_left hc
  have cycle (block : Op) (idem : block * block = block) (comm : Commute block witness) :
      (witness * (block * mat * block)).trace = (witness * (block * mat)).trace := by
    rw [← mul_assoc,trace_mul_cycle,← mul_assoc,comm.eq,mul_assoc,mul_assoc,← mul_assoc block,idem]
  rw [pinch,mul_add,trace_add,cycle cut hi hc,cycle (1-cut) ci cc,← trace_add,← mul_add,
    ← add_mul,add_sub_cancel,one_mul]

end
end P70
