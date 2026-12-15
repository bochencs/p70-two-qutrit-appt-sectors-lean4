module
public import P70.Payment
import Mathlib.Tactic.Module
@[expose] public section
namespace P70
noncomputable section
open Matrix
open scoped ComplexOrder

theorem cross_bound {first last proj : Op} (hf : Projector first 2) (hl : Projector last 2)
    (hp : Projector proj 2) (ho : first*last = 0) :
    (scale^2 • first - (strength • (first*proj*last)) * (strength • (first*proj*last))ᴴ).PosSemidef := by
  have rev := congrArg Matrix.conjTranspose ho
  rw [conjTranspose_mul,hf.1.eq,hl.1.eq,conjTranspose_zero] at rev
  obtain ⟨hh,hi⟩ := complement hl.1 hl.2.1
  have pos := (proj_psd (size := (1-last).rank) ⟨hh,hi,rfl⟩).mul_mul_conjTranspose_same
    (strength • (first*proj) - scale • first)
  rw [conjTranspose_sub,conjTranspose_smul,conjTranspose_smul,star_trivial,star_trivial,
    conjTranspose_mul,hf.1.eq,hp.1.eq,mul_sub _ (1:Op),mul_one] at pos
  simp only [sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,ho,smul_zero,sub_zero,
    ← Matrix.mul_assoc,hf.2.1] at pos
  rw [mul_assoc first proj proj,hp.2.1,mul_assoc (first*proj) last first,rev,mul_zero] at pos
  rw [conjTranspose_smul,star_trivial,conjTranspose_mul,conjTranspose_mul,hl.1.eq,hp.1.eq,hf.1.eq,
    smul_mul_assoc,mul_smul_comm,← mul_assoc,mul_assoc (first*proj) last last,hl.2.1]
  convert pos using 1
  simp only [strength,Matrix.mul_assoc,smul_zero]; module

theorem trace_balance {lhs rhs : Op} (hl : lhs.IsHermitian) (hr : rhs.IsHermitian) :
    4*(lhs*rhs).trace.re ≤ ((lhs+rhs)*(lhs+rhs)).trace.re := by
  have pos := (posSemidef_conjTranspose_mul_self (lhs-rhs)).trace_nonneg
  rw [(hl.sub hr).eq,sub_mul,mul_sub,mul_sub,trace_sub,trace_sub,trace_sub,trace_mul_comm rhs lhs] at pos
  have bound := (Complex.nonneg_iff.mp pos).1
  rw [add_mul,mul_add,mul_add,trace_add,trace_add,trace_add,trace_mul_comm rhs lhs]
  simp only [Complex.add_re,Complex.sub_re] at *
  linarith

theorem trace_deficit {proj corner : Op} (hp : Projector proj 2) (hz : Projector corner 1)
    {weight : ℝ} (he : corner*proj*corner = weight • corner) :
    ((proj-proj*corner*proj)*(proj-proj*corner*proj)).trace.re = 2-weight*(2-weight) := by
  have tr : (proj*corner*proj).trace = weight := by
    rw [trace_mul_cycle,hp.2.1,← hz.2.1,← mul_assoc,trace_mul_cycle,he,
      trace_smul,proj_trace hz.2.1,hz.2.2]; simp [Complex.real_smul]
  rw [sub_mul,mul_sub,mul_sub,hp.2.1,← mul_assoc,← mul_assoc,hp.2.1,mul_assoc _ proj proj,hp.2.1,
    ← mul_assoc,← mul_assoc,mul_assoc _ proj proj,hp.2.1,
    mul_assoc proj corner proj,mul_assoc proj (corner*proj) corner,he,mul_smul_comm,smul_mul_assoc,
    trace_sub,trace_sub,trace_sub,trace_smul,tr,proj_trace hp.2.1,hp.2.2]
  simp only [← Matrix.mul_assoc,tr]; simp [Complex.real_smul]; ring

theorem cross_trace {first last corner proj : Op} (hf : Projector first 2) (hl : Projector last 2)
    (hp : Projector proj 2) (hz : Projector corner 1) (hs : (first+last+corner)*proj = proj)
    {weight : ℝ} (he : corner*proj*corner = weight • corner) :
    ((strength • (first*proj*last)) * (strength • (first*proj*last))ᴴ).trace.re ≤
      scale^2*(2-weight*(2-weight)) := by
  have lhs := ((proj_psd hf).mul_mul_conjTranspose_same proj).1
  have rhs := ((proj_psd hl).mul_mul_conjTranspose_same proj).1
  rw [hp.1.eq] at lhs rhs
  have bound := trace_balance lhs rhs
  have total : proj*first*proj + proj*last*proj = proj-proj*corner*proj := by
    apply eq_sub_of_add_eq
    rw [← add_mul,← add_mul,← mul_add,← mul_add,mul_assoc,hs,hp.2.1]
  rw [total,trace_deficit hp hz he,← mul_assoc,← mul_assoc,mul_assoc _ proj proj,
    hp.2.1,trace_mul_cycle,← mul_assoc,← mul_assoc,hp.2.1] at bound
  rw [conjTranspose_smul,star_trivial,conjTranspose_mul,conjTranspose_mul,hl.1.eq,hp.1.eq,hf.1.eq,
    smul_mul_assoc,mul_smul_comm,← mul_assoc,mul_assoc (first*proj) last last,hl.2.1,
    trace_smul,trace_smul,← mul_assoc,trace_mul_cycle,← mul_assoc,← mul_assoc,hf.2.1,trace_mul_comm]
  simp only [Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,strength]
  simp only [← Matrix.mul_assoc]
  nlinarith [mul_le_mul_of_nonneg_left bound (sq_nonneg scale)]

end
end P70
