module
public import P70.Schmidt
@[expose] public section
namespace P70
noncomputable section
open Matrix Unitary
open scoped ComplexOrder

theorem normalize_ket {vec : Ket} (hn : vec ≠ 0) :
    ∃ unit : Ket, ∃ coeff : ℝ, mass unit = 1 ∧ 0 < coeff ∧ vec = coeff • unit := by
  have pos : 0 < mass vec := by
    apply lt_of_le_of_ne (mass_pos vec)
    intro eq
    have hz := mass_eq vec
    rw [← eq,Complex.ofReal_zero] at hz
    exact hn (dotProduct_star_self_eq_zero.mp hz.symm)
  let coeff := Real.sqrt (mass vec)
  have hc : 0 < coeff := Real.sqrt_pos.mpr pos
  refine ⟨(coeff : ℂ)⁻¹ • vec,coeff,?_,hc,?_⟩
  · apply Complex.ofReal_injective
    rw [mass_eq,Complex.ofReal_one]
    simp only [star_smul,star_inv₀,Complex.star_def,Complex.conj_ofReal,smul_dotProduct,
      dotProduct_smul,smul_eq_mul,← mass_eq]
    have sq := congrArg Complex.ofReal (Real.sq_sqrt pos.le)
    push_cast at sq
    field_simp
    exact sq.symm
  · rw [← Complex.coe_smul,smul_inv_smul₀ (by exact_mod_cast hc.ne')]

theorem remove_unit {ι : Type} [Fintype ι] [DecidableEq ι] {plane : Matrix ι ι ℂ}
    (hp : Projector plane 2) {unit : ι → ℂ}
    (hn : mass unit = 1) (hf : plane *ᵥ unit = unit) : Projector (plane - dyad unit) 1 := by
  have left : plane * dyad unit = dyad unit := by rw [dyad,mul_vecMulVec,hf]
  have right := congrArg Matrix.conjTranspose left
  rw [conjTranspose_mul,hp.1.eq,(dyad_pos unit).1.eq] at right
  have idem : (plane - dyad unit)*(plane - dyad unit) = plane - dyad unit := by
    rw [sub_mul,mul_sub,mul_sub,hp.2.1,left,right,dyad,vecMulVec_mul_vecMulVec,← mass_eq,hn,
      Complex.ofReal_one,one_smul,sub_self,sub_zero]
  refine ⟨hp.1.sub (dyad_pos unit).1,idem,rank_of_trace idem _ ?_⟩
  have tr : (dyad unit).trace = 1 := Complex.ext hn
    (Complex.nonneg_iff.mp (dyad_pos unit).trace_nonneg).2.symm
  rw [trace_sub,tr,proj_trace hp.2.1,hp.2.2]; norm_num

def RowResolution (plane : LocalOp) (first last : Ket) : Prop :=
  ∃ (major minor : Ket) (alpha beta : ℝ), 0 ≤ alpha ∧ 0 ≤ beta ∧
    mass major = 1 ∧ mass minor = 1 ∧ plane = dyad major + dyad minor ∧
    first = alpha • major ∧ last = beta • minor

theorem resolve_nonzero {plane : LocalOp} (hp : Projector plane 2) {first last : Ket}
    (hf : plane *ᵥ first = first) (hl : plane *ᵥ last = last)
    (ho : star first ⬝ᵥ last = 0) (hn : first ≠ 0) : RowResolution plane first last := by
  obtain ⟨major,alpha,hm,ha,rfl⟩ := normalize_ket hn
  rw [← Complex.coe_smul,mulVec_smul] at hf
  have nz : (alpha : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have fixMajor := smul_right_injective _ nz hf
  rw [← Complex.coe_smul,star_smul,smul_dotProduct,smul_eq_mul] at ho
  have orth := (mul_eq_zero.mp ho).resolve_left (star_ne_zero.mpr nz)
  have rest := remove_unit hp hm fixMajor
  by_cases hz : last = 0
  · obtain ⟨minor,hv,eq⟩ := pure_proj rest
    exact ⟨major,minor,alpha,0,ha.le,le_rfl,hm,hv,sub_eq_iff_eq_add'.mp eq,rfl,by simp [hz]⟩
  obtain ⟨minor,beta,hv,hb,rfl⟩ := normalize_ket hz
  have fixMinor : (plane - dyad major) *ᵥ minor = minor := by
    apply smul_right_injective Ket (show (beta : ℂ) ≠ 0 by exact_mod_cast hb.ne')
    dsimp only
    rw [← mulVec_smul,Complex.coe_smul,sub_mulVec,hl,dyad,vecMulVec_mulVec,orth,MulOpposite.op_zero,zero_smul,sub_zero]
  have pos := dyad_bound rest.1 rest.2.1 fixMinor
  rw [hv,one_smul] at pos
  have tr : (dyad minor).trace = 1 := Complex.ext hv
    (Complex.nonneg_iff.mp (dyad_pos minor).trace_nonneg).2.symm
  have eq := pos.trace_eq_zero_iff.mp (by rw [trace_sub,proj_trace rest.2.1,rest.2.2,tr]; norm_num)
  exact ⟨major,minor,alpha,beta,ha.le,hb.le,hm,hv,sub_eq_iff_eq_add'.mp (sub_eq_zero.mp eq),rfl,rfl⟩

theorem resolve_rows {plane : LocalOp} (hp : Projector plane 2) {first last : Ket}
    (hf : plane *ᵥ first = first) (hl : plane *ᵥ last = last)
    (ho : star first ⬝ᵥ last = 0) : RowResolution plane first last := by
  by_cases hn : first = 0
  · subst first
    by_cases hz : last = 0
    · obtain ⟨major,hm,_,rest⟩ := split_proj (size := 1) hp
      obtain ⟨minor,hv,eq⟩ := pure_proj rest
      exact ⟨major,minor,0,0,le_rfl,le_rfl,hm,hv,sub_eq_iff_eq_add'.mp eq,by simp,by simp [hz]⟩
    obtain ⟨major,minor,alpha,beta,ha,hb,hm,hv,eq,hd,he⟩ :=
      resolve_nonzero hp hl hf (by simp) hz
    exact ⟨minor,major,beta,alpha,hb,ha,hv,hm,eq.trans (add_comm _ _),he,hd⟩
  exact resolve_nonzero hp hf hl ho hn

theorem dyad_scale (coeff : ℝ) (vec : Ket) : dyad (coeff • vec) = coeff^2 • dyad vec := by
  ext row col : 2; simp [dyad,vecMulVec,Complex.real_smul]; ring

theorem singular_frame {plane : LocalOp} (hp : Projector plane 2)
    (basis rows : Frame) (hs : plane * rows = rows) :
    ∃ (first other major minor : Ket) (alpha beta : ℝ), 0 ≤ alpha ∧ 0 ≤ beta ∧
      mass major = 1 ∧ mass minor = 1 ∧ plane = dyad major + dyad minor ∧
      basis*basisᴴ = dyad first + dyad other ∧
      rows*rowsᴴ = alpha^2 • dyad major + beta^2 • dyad minor ∧
      basis*rowsᴴ = alpha • vecMulVec first (star major) + beta • vecMulVec other (star minor) ∧
      (basis*rowsᴴ)*(basis*rowsᴴ)ᴴ = alpha^2 • dyad first + beta^2 • dyad other := by
  have herm := (posSemidef_conjTranspose_mul_self rows).isHermitian
  let rot := herm.eigenvectorUnitary
  let lhs := basis * rot.val
  let rhs := rows * rot.val
  have unit : rot.val * rot.valᴴ = 1 := rot.property.2
  have prod (left right : Frame) : (left*rot.val)*(right*rot.val)ᴴ = left*rightᴴ := by
    rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc left,unit,Matrix.mul_one]
  have diagEq : rhsᴴ * rhs = diagonal (RCLike.ofReal ∘ herm.eigenvalues) := by
    unfold rhs; rw [conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc _ rowsᴴ]
    exact (conjStarAlgAut ℂ _ rot).symm_apply_eq.mpr herm.spectral_theorem
  have fixed (idx : Fin 2) : plane *ᵥ rhs.col idx = rhs.col idx := by
    have eq : plane * rhs = rhs := by unfold rhs; rw [← Matrix.mul_assoc,hs]
    funext row
    exact congrArg (fun mat : Frame => mat row idx) eq
  have orth : star (rhs.col 0) ⬝ᵥ rhs.col 1 = 0 := by
    change (rhsᴴ * rhs) 0 1 = 0
    rw [diagEq,diagonal_apply_ne _ (by decide)]
  obtain ⟨major,minor,alpha,beta,ha,hb,hm,hv,eq,ea,eb⟩ := resolve_rows hp (fixed 0) (fixed 1) orth
  refine ⟨lhs.col 0,lhs.col 1,major,minor,alpha,beta,ha,hb,hm,hv,eq,
    (prod basis basis).symm.trans (frame_identity lhs),?_,?_,?_⟩
  · rw [← prod rows rows,show rows*rot.val = rhs from rfl,frame_identity,ea,eb,dyad_scale,dyad_scale]
  · rw [← prod basis rows]
    change lhs*rhsᴴ = _
    ext row col : 2
    rw [mul_apply,Fin.sum_univ_two,conjTranspose_apply,conjTranspose_apply,
      show rhs col 0 = _ from congrFun ea col,show rhs col 1 = _ from congrFun eb col]
    simp [vecMulVec,Complex.real_smul]; ring
  · have entry (idx : Fin 2) : (rhsᴴ * rhs) idx idx = mass (rhs.col idx) := (mass_eq _).symm
    have diagMass : rhsᴴ * rhs = diagonal ![(alpha:ℂ)^2,(beta:ℂ)^2] := by
      have aux (coeff : ℝ) (vec : Ket) (hn : mass vec = 1) :
          (mass (coeff • vec) : ℂ) = (coeff:ℂ)^2 := by
        rw [mass_eq,← Complex.coe_smul,star_smul,smul_dotProduct,dotProduct_smul,← mass_eq,hn]
        simp [sq]
      ext row col : 2
      by_cases he : row = col
      · subst col; rw [entry,diagonal_apply_eq]; fin_cases row
        · exact ea ▸ aux alpha major hm
        · exact eb ▸ aux beta minor hv
      rw [diagEq,diagonal_apply_ne _ he,diagonal_apply_ne _ he]
    rw [← prod basis rows]
    change (lhs*rhsᴴ)*(lhs*rhsᴴ)ᴴ = _
    rw [conjTranspose_mul lhs rhsᴴ,conjTranspose_conjTranspose,← Matrix.mul_assoc,Matrix.mul_assoc lhs,diagMass]
    ext row col : 2
    simp [mul_apply,Fin.sum_univ_two,dyad,vecMulVec,Matrix.col,Complex.real_smul,diagonal_apply]; ring

end
end P70
