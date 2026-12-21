module

public import Desingularization.LogResolution.AdditivePolynomials.ResidueCharacteristic

@[expose] public section

section JacobianResiduePBasis

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.TwistedTaylor
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {p : ℕ} [hp : Fact p.Prime] [CharP P p]
  {j : ℕ} (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P)

lemma supNorm_lt_one_of_pow_mem_normLtOneAddSubgroup {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (h : f ^ p ∈ normLtOneAddSubgroup j P) : Desingularization.NonarchimedeanAnalysis.supNorm f < 1 := by
  have h1 := h.2
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_pow hf] at h1
  by_contra hc
  push_neg at hc
  exact absurd h1 (not_lt.2 (one_le_pow₀ hc))

lemma dualDerivation_pow_char_eq_zero {t : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : IsDerivationSystem (normLtOneAddSubgroup j P) t (dualDerivation t) p) (i : Fin j) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    dualDerivation t i (f ^ p) = 0 := by
  obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, (Nat.succ_pred_eq_of_pos hp.out.pos).symm⟩
  have e : f ^ p = f ^ (q + 1) := by rw [hq]
  rw [e, h.map_pow_succ]
  have e2 : ((q + 1 : ℕ) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0 := by rw [← hq]; exact polydiscSeries_natCast_char_eq_zero
  rw [e2, zero_mul, zero_mul]

theorem isPBasis_residue_of_norm_det_jacobian_eq_one (hbig : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) (t : Fin j → G.O)
    (ht : ∀ l, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (t l : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (h1 : ‖constantCoeff (jacobian fun l => (t l : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)).det‖ = 1) :
    WoundFrames.IsPBasis p (fun l => residue (G.ψ (t l))) := by
  classical
  have hx : WoundFrames.IsPBasis p (fun m => residue (G.ψ (G.u m))) := isPBasis_residue G.opb
  refine isPBasis_of_reducedMonomial_independent _ _ hx ?_
  intro c hc
  choose a b ha hb hab using fun I => exists_residue_eq_mul_inv G hbig (c I)
  have hb0 : ∀ J, residue (G.ψ (b J)) ≠ 0 := fun J h => by
    rw [residue_eq_zero_iff (hb J).le, hb J] at h; exact lt_irrefl _ h
  set d := ∏ J, residue (G.ψ (b J)) with hd
  have hd0 : d ≠ 0 := Finset.prod_ne_zero_iff.2 fun J _ => hb0 J
  set α : (Fin j → Fin p) → G.O := fun I => a I * ∏ J ∈ Finset.univ.erase I, b J with hα
  have hαn : ∀ I, ‖G.ψ (α I)‖ ≤ 1 := fun I => by
    simp only [hα, map_mul, map_prod, norm_mul, norm_prod, hb, Finset.prod_const_one, mul_one]
    exact ha I
  have hcd : ∀ I, c I * d = residue (G.ψ (α I)) := fun I => by
    simp only [hα, map_mul, map_prod]
    rw [residue_mul (ha I) (norm_prod_le_one _ _ fun J _ => (hb J).le),
      residue_prod _ _ fun J _ => (hb J).le, hab I, hd, ← Finset.mul_prod_erase _ _ (Finset.mem_univ I)]
    field_simp [hb0 I]
  have htn : ∀ l, ‖G.ψ (t l)‖ ≤ 1 := fun l => norm_embedding_le_one_of_hasIntegralCoeffs G (ht l)
  set Q : G.O := ∑ I, (∏ m, t m ^ (I m : ℕ)) * α I ^ p with hQ
  have hQ1 : ‖G.ψ Q‖ ≤ 1 := by
    rw [hQ, map_sum]
    refine norm_sum_le_one _ _ fun I _ => ?_
    rw [map_mul, map_pow, map_prod, norm_mul, norm_pow]
    refine mul_le_one₀ (norm_prod_le_one _ _ fun m _ => ?_) (by positivity)
      (pow_le_one₀ (norm_nonneg _) (hαn I))
    rw [map_pow, norm_pow]; exact pow_le_one₀ (norm_nonneg _) (htn m)
  have hQ0 : residue (G.ψ Q) = 0 := by
    have e : G.ψ Q = ∑ I, (∏ m, G.ψ (t m) ^ (I m : ℕ)) * G.ψ (α I) ^ p := by
      simp only [hQ, map_sum, map_mul, map_pow, map_prod]
    rw [e, residue_sum_prod_mul_pow htn _ hαn]
    have : ∑ I, reducedMonomial (fun l => residue (G.ψ (t l))) I * (c I * d) ^ p = 0 := by
      simp only [mul_pow, ← mul_assoc, ← Finset.sum_mul, hc, zero_mul]
    rw [← this]
    exact Finset.sum_congr rfl fun I _ => by rw [hcd]; rfl
  have hQs : (Q : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ∈ normLtOneAddSubgroup j P := by
    refine ⟨(G.O_eq _).1 Q.2, ?_⟩
    rw [← G.iso]; exact (residue_eq_zero_iff hQ1).1 hQ0
  have hind := forall_mem_of_sum_coordMonomial_mul_mem (p := p) (isDerivationSystem_dualDerivation (p := p) ht h1) (j * p) Finset.univ
    (fun (I : Fin j → Fin p) l => (I l : ℕ)) (fun I => ((α I : G.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ^ p)
    (fun I _ J _ h => funext fun l => Fin.ext (congrFun h l)) (fun I _ l => (I l).2)
    (fun I _ => by
      calc ∑ l, ((I l : ℕ)) ≤ ∑ _l : Fin j, p := Finset.sum_le_sum fun l _ => (I l).2.le
        _ = j * p := by simp)
    (fun i I _ => by
      rw [dualDerivation_pow_char_eq_zero (isDerivationSystem_dualDerivation (p := p) ht h1)]
      exact (normLtOneAddSubgroup j P).zero_mem)
    (by
      have e : ∑ I, coordMonomial (fun l => (t l : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (fun l => (I l : ℕ)) * ((α I : G.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ^ p =
          (Q : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
        simp only [hQ, coordMonomial]; push_cast; rfl
      rw [e]; exact hQs)
  funext I
  have hsI := supNorm_lt_one_of_pow_mem_normLtOneAddSubgroup ((G.O_eq _).1 (α I).2) (hind I (Finset.mem_univ I))
  have hr : residue (G.ψ (α I)) = 0 := (residue_eq_zero_iff (hαn I)).2 (by rw [G.iso]; exact hsI)
  have := hcd I
  rw [hr] at this
  exact (mul_eq_zero.1 this).resolve_right hd0

end

end Desingularization.LogResolution.AnalyticFrames.TwistedTaylor

end JacobianResiduePBasis

section TaylorBoundedSeries

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.TwistedTaylor
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [hp : Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FramedSeriesSetting k p η j)

lemma norm_ofBoundedSeries_le_iff (c : U.O) (ρ : ℝ) (hρ : 0 ≤ ρ) : ‖U.jO c‖ ≤ ρ ↔ Desingularization.NonarchimedeanAnalysis.supNorm (c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ≤ ρ := by
  have key := U.orthO 1 (fun _ => 1) (fun _ => by simp)
    (fun c' _ i => by simp [Subsingleton.elim i 0]) (fun _ => c) ρ hρ
  simpa [Fin.sum_univ_one] using key

lemma norm_ofBoundedSeries (c : U.O) : ‖U.jO c‖ = Desingularization.NonarchimedeanAnalysis.supNorm (c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :=
  le_antisymm ((norm_ofBoundedSeries_le_iff U c _ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)).2 le_rfl)
    ((norm_ofBoundedSeries_le_iff U c _ (norm_nonneg _)).1 le_rfl)

lemma ofBoundedSeries_injective : Function.Injective U.jO := by
  intro a b h
  have h0 : ‖U.jO (a - b)‖ = 0 := by rw [map_sub, h, sub_self, norm_zero]
  rw [norm_ofBoundedSeries] at h0
  have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs ((a - b : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := (U.O_eq _).1 (a - b).2
  have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_supNorm_eq_zero hb h0
  exact sub_eq_zero.1 (Subtype.ext (by simpa using this))

lemma supNorm_taylor (a : U.K') : Desingularization.NonarchimedeanAnalysis.supNorm (U.taylor a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = ‖(a : P)‖ := by
  apply le_antisymm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (norm_nonneg _) (U.norm_coeff_taylor_le a))
  have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (U.taylor a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := (U.O_eq _).1 (U.taylor a).2
  have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hb 0
  rwa [coeff_zero_eq_constantCoeff_apply, U.constantCoeff_taylor] at this

lemma hasIntegralCoeffs_taylor {a : U.K'} (ha : ‖(a : P)‖ ≤ 1) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (U.taylor a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :=
  fun I => (U.norm_coeff_taylor_le a I).trans ha

lemma exists_pow_char_pow_eq {P₀ : Subfield P} (hP₀ : ∀ x ∈ P₀, ∃ y ∈ P₀, y ^ p = x) (n : ℕ) :
    ∀ x ∈ P₀, ∃ y ∈ P₀, y ^ (p ^ n) = x := by
  induction n with
  | zero => exact fun x hx => ⟨x, hx, by simp⟩
  | succ n ih =>
    intro x hx
    obtain ⟨y, hy, rfl⟩ := ih x hx
    obtain ⟨z, hz, rfl⟩ := hP₀ y hy
    exact ⟨z, hz, by rw [pow_succ', pow_mul]⟩

lemma taylor_of_mem_perfectSubfield (c : P) (hc : c ∈ U.P₀) : (U.taylor ⟨c, U.le₁ hc⟩ : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = C c := by
  haveI : CharP (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) p :=
    charP_of_injective_algebraMap (R := P) (A := Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (MvPowerSeries.C_injective (σ := Fin j)) p
  ext I
  by_cases hI : I = 0
  · subst hI; rw [coeff_zero_eq_constantCoeff_apply, U.constantCoeff_taylor, coeff_zero_C]
  set n := I.degree
  obtain ⟨d, hd, rfl⟩ := exists_pow_char_pow_eq U.scal.1 n c hc
  have he : (⟨d ^ (p ^ n), U.le₁ hc⟩ : U.K') = (⟨d, U.le₁ hd⟩ : U.K') ^ (p ^ n) :=
    Subtype.ext (by simp)
  set T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := (U.taylor ⟨d, U.le₁ hd⟩ : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
  set g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := T - C d
  have hg : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast 1 g := by
    intro J hJ
    have hJ0 : J = 0 := by
      rw [Nat.lt_one_iff, Finsupp.degree_eq_zero_iff] at hJ; exact hJ
    subst hJ0
    simp [g, T, coeff_zero_eq_constantCoeff_apply, U.constantCoeff_taylor]
  have hT : (U.taylor ⟨d ^ (p ^ n), U.le₁ hc⟩ : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = C (d ^ (p ^ n)) + g ^ (p ^ n) := by
    rw [he, map_pow, SubmonoidClass.coe_pow]
    change T ^ (p ^ n) = _
    rw [show T = C d + g by simp [g], add_pow_char_pow, ← map_pow]
  rw [hT, map_add, coeff_C, if_neg hI, zero_add]
  have := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast.pow hg (p ^ n)) I (by rw [one_mul]; exact Nat.lt_pow_self hp.out.one_lt)
  exact this

lemma norm_ofAdjoinRange_le (y : U.AA) : ‖U.jA y‖ ≤ ‖(y : P)‖ := by
  by_cases hy : (y : P) = 0
  · have : y = 0 := Subtype.ext hy
    rw [this, map_zero, norm_zero]; exact norm_nonneg _
  obtain ⟨l, hl, hln⟩ := U.scal.2 ‖(y : P)‖⁻¹ (inv_nonneg.2 (norm_nonneg _))
  have hyn : ‖(y : P)‖ ≠ 0 := norm_ne_zero_iff.2 hy
  have hl0 : l ≠ 0 := by intro h; rw [h, norm_zero] at hln; exact inv_ne_zero hyn hln.symm
  have hlA : l ∈ U.AA := U.aff.2.2.1 (U.le₁ hl)
  have hliA : l⁻¹ ∈ U.AA := U.aff.2.2.1 (U.le₁ (inv_mem hl))
  set m : U.AA := ⟨l * y, mul_mem hlA y.2⟩
  have hm1 : ‖(m : P)‖ = 1 := by
    change ‖l * (y : P)‖ = 1; rw [norm_mul, hln, inv_mul_cancel₀ hyn]
  have hjm : ‖U.jA m‖ ≤ 1 := by
    have key := U.orthO 1 (fun _ => m) (fun _ => hm1.le)
      (fun c' _ i => by simp [Subsingleton.elim i 0, norm_mul, hm1]) (fun _ => 1) 1
      zero_le_one
    have h1 : Desingularization.NonarchimedeanAnalysis.supNorm ((1 : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ≤ 1 := by simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_one]
    simpa [Fin.sum_univ_one] using key.2 fun _ => h1
  have hyeq : y = ⟨l⁻¹, hliA⟩ * m := Subtype.ext (by
    change (y : P) = l⁻¹ * (l * y); rw [← mul_assoc, inv_mul_cancel₀ hl0, one_mul])
  have hc := U.compat ⟨l⁻¹, U.le₁ (inv_mem hl)⟩
  have hjy : U.jA y = U.jA ⟨l⁻¹, hliA⟩ * U.jA m := by rw [hyeq, map_mul]
  rw [hjy]
  calc ‖U.jA ⟨l⁻¹, hliA⟩ * U.jA m‖ ≤ ‖U.jA ⟨l⁻¹, hliA⟩‖ * ‖U.jA m‖ := norm_mul_le _ _
    _ ≤ ‖l⁻¹‖ * 1 := by
        refine mul_le_mul ?_ hjm (norm_nonneg _) (norm_nonneg _)
        rw [show (⟨l⁻¹, hliA⟩ : U.AA) =
            ⟨(⟨l⁻¹, U.le₁ (inv_mem hl)⟩ : U.K'), U.aff.2.2.1 (U.le₁ (inv_mem hl))⟩
          from rfl, hc, norm_ofBoundedSeries, supNorm_taylor]
    _ = ‖(y : P)‖ := by rw [mul_one, norm_inv, hln, inv_inv]

end

end Desingularization.LogResolution.AnalyticFrames.TwistedTaylor

end TaylorBoundedSeries

section TwistedTaylor

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.TwistedTaylor
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [hp : Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FramedSeriesSetting k p η j)

noncomputable def mapCoeffs (h : P →+* P) (hh : ∀ x, ‖h x‖ = ‖x‖) : U.O →+* U.O :=
  RingHom.codRestrict ((MvPowerSeries.map h).comp U.O.toSubring.subtype) U.O fun f => by
    refine (U.O_eq _).2 ?_
    obtain ⟨C₀, hC⟩ := (U.O_eq _).1 f.2
    exact ⟨C₀, fun I => by simp only [RingHom.coe_comp, Function.comp_apply, coeff_map, hh]; exact hC I⟩

lemma coe_mapCoeffs (h : P →+* P) (hh : ∀ x, ‖h x‖ = ‖x‖) (f : U.O) :
    (mapCoeffs U h hh f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = map h (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := rfl

noncomputable def substBounded (σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hσ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ) (h0 : ∀ i, constantCoeff (σ i) = 0) :
    U.O →+* U.O :=
  RingHom.codRestrict ((MvPowerSeries.substAlgHom (R := P) (hasSubst_of_constantCoeff_zero h0)).toRingHom.comp
    U.O.toSubring.subtype) U.O fun f => by
    refine (U.O_eq _).2 ?_
    have hA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 1 σ := fun m => ⟨(hσ.1 m).1, (hσ.1 m).2.le⟩
    have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hA zero_le_one le_rfl ((U.O_eq _).1 f.2)
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst h0] at this
    convert this using 1
    simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      coe_substAlgHom]
    rfl

lemma coe_substBounded (σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hσ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ) (h0 : ∀ i, constantCoeff (σ i) = 0) (f : U.O) :
    (substBounded U σ hσ h0 f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = subst σ (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  simp [substBounded]

noncomputable def twistedTaylor (h : P →+* P) (hh : ∀ x, ‖h x‖ = ‖x‖) (σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hσ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ)
    (h0 : ∀ i, constantCoeff (σ i) = 0) : U.K' →+* U.O :=
  (substBounded U σ hσ h0).comp ((mapCoeffs U h hh).comp U.taylor)

variable {U}

lemma coe_twistedTaylor {h : P →+* P} {hh : ∀ x, ‖h x‖ = ‖x‖} {σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {hσ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ}
    {h0 : ∀ i, constantCoeff (σ i) = 0} (a : U.K') :
    (twistedTaylor U h hh σ hσ h0 a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = subst σ (map h (U.taylor a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) := by
  simp [twistedTaylor, coe_substBounded, coe_mapCoeffs]

lemma twistedTaylor_baseCoords {h : P →+* P} {hh : ∀ x, ‖h x‖ = ‖x‖} {σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {hσ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ}
    {h0 : ∀ i, constantCoeff (σ i) = 0} (i : Fin j) :
    (twistedTaylor U h hh σ hσ h0 (U.u i) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = C (h (U.u i)) + σ i := by
  rw [coe_twistedTaylor, U.taylor_baseCoords, map_add, map_C, map_X, subst_add (hasSubst_of_constantCoeff_zero h0), subst_C,
    subst_X (hasSubst_of_constantCoeff_zero h0)]

lemma twistedTaylor_of_mem_perfectSubfield {h : P →+* P} {hh : ∀ x, ‖h x‖ = ‖x‖} {σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {hσ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ}
    {h0 : ∀ i, constantCoeff (σ i) = 0} (c : P) (hc : c ∈ U.P₀) :
    (twistedTaylor U h hh σ hσ h0 ⟨c, U.le₁ hc⟩ : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = C (h c) := by
  rw [coe_twistedTaylor, taylor_of_mem_perfectSubfield U c hc, map_C, subst_C]

lemma apply_ofBoundedSeries_taylor {h : P ≃ₐ[k] P} {H : U.OO ≃+* U.OO} {σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hact : U.IsInducedAction h H σ)
    (hh : ∀ x, ‖(h : P →+* P) x‖ = ‖x‖) (a : U.K') :
    H (U.jO (U.taylor a)) = U.jO (twistedTaylor U (h : P →+* P) hh σ hact.2.2.1 hact.2.2.2.1 a) :=
  hact.2.2.2.2 _ _ (coe_twistedTaylor a)

lemma supNorm_twistedTaylor {h : P ≃ₐ[k] P} {H : U.OO ≃+* U.OO} {σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hact : U.IsInducedAction h H σ)
    (hh : ∀ x, ‖(h : P →+* P) x‖ = ‖x‖) (a : U.K') :
    Desingularization.NonarchimedeanAnalysis.supNorm (twistedTaylor U (h : P →+* P) hh σ hact.2.2.1 hact.2.2.2.1 a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = ‖(a : P)‖ := by
  rw [← norm_ofBoundedSeries, ← apply_ofBoundedSeries_taylor hact hh, hact.1, norm_ofBoundedSeries, supNorm_taylor]

end

end Desingularization.LogResolution.AnalyticFrames.TwistedTaylor

end TwistedTaylor

section CoefficientMatrix

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.TwistedTaylor
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [hp : Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FramedSeriesSetting k p η j)

def subfieldToAffine : U.K' →+* U.AA where
  toFun c := ⟨c, U.aff.2.2.1 c.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

lemma ofAdjoinRange_subfieldToAffine (c : U.K') : U.jA (subfieldToAffine U c) = U.jO (U.taylor c) := U.compat c

def coeffMatrix : Matrix (Fin U.M) (Fin U.M) U.K' := Matrix.of fun a l => ⟨U.A a l, U.A_mem a l⟩

lemma blockTriangular_coeffMatrix : (coeffMatrix U).BlockTriangular OrderDual.toDual := fun i l hil =>
  Subtype.ext (U.tri i l (OrderDual.toDual_lt_toDual.1 hil))

lemma det_coeffMatrix_ne_zero : (coeffMatrix U).det ≠ 0 := by
  rw [Matrix.det_of_isLowerTriangular _ (blockTriangular_coeffMatrix U)]
  exact Finset.prod_ne_zero_iff.2 fun a _ h => (U.diag a).2 (congrArg Subtype.val h)

noncomputable def coeffMatrixInv : Matrix (Fin U.M) (Fin U.M) U.K' := (coeffMatrix U)⁻¹

lemma coeffMatrix_mul_coeffMatrixInv : coeffMatrix U * coeffMatrixInv U = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (det_coeffMatrix_ne_zero U))

lemma coeffMatrixInv_mul_coeffMatrix : coeffMatrixInv U * coeffMatrix U = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (det_coeffMatrix_ne_zero U))

lemma blockTriangular_coeffMatrixInv : (coeffMatrixInv U).BlockTriangular OrderDual.toDual := by
  letI := Matrix.invertibleOfIsUnitDet _ (isUnit_iff_ne_zero.2 (det_coeffMatrix_ne_zero U))
  exact Matrix.blockTriangular_inv_of_blockTriangular (blockTriangular_coeffMatrix U)

lemma coeffMatrix_eq_zero_of_lt {a l : Fin U.M} (h : a < l) : coeffMatrix U a l = 0 :=
  blockTriangular_coeffMatrix U (OrderDual.toDual_lt_toDual.2 h)

lemma coeffMatrixInv_eq_zero_of_lt {a l : Fin U.M} (h : a < l) : coeffMatrixInv U a l = 0 :=
  blockTriangular_coeffMatrixInv U (OrderDual.toDual_lt_toDual.2 h)

lemma coeffMatrixInv_diag (a : Fin U.M) : coeffMatrixInv U a a = (coeffMatrix U a a)⁻¹ := by
  have := congrFun (congrFun (coeffMatrix_mul_coeffMatrixInv U) a) a
  rw [Matrix.mul_apply, Matrix.one_apply_eq, Finset.sum_eq_single a] at this
  · exact eq_inv_of_mul_eq_one_right this
  · intro l _ hla
    rcases lt_or_gt_of_ne hla with h | h
    · rw [coeffMatrixInv_eq_zero_of_lt U h, mul_zero]
    · rw [coeffMatrix_eq_zero_of_lt U h, zero_mul]
  · simp

lemma map_generators_eq_sum_frame (l : Fin U.M) : η (U.h l) = ∑ b, ((coeffMatrixInv U l b : U.K') : P) * U.x b := by
  have hA : (coeffMatrix U).map (U.K'.subtype) = U.A := by ext a l; rfl
  have hx : U.x = U.A.mulVec fun m => η (U.h m) := funext fun a => by
    rw [U.x_eq a]; rfl
  have key : ((coeffMatrixInv U).map U.K'.subtype).mulVec U.x = fun m => η (U.h m) := by
    rw [hx, ← hA, Matrix.mulVec_mulVec, ← Matrix.map_mul, coeffMatrixInv_mul_coeffMatrix, Matrix.map_one _ (map_zero _)
      (map_one _), Matrix.one_mulVec]
  have := congrFun key l
  rw [← this]; rfl

end

end Desingularization.LogResolution.AnalyticFrames.TwistedTaylor

end CoefficientMatrix

section TransitionMatrix

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.TwistedTaylor
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [hp : Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  {U : FramedSeriesSetting k p η j} {g : P ≃ₐ[k] P} {H : U.OO ≃+* U.OO} {σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}

noncomputable def transitionMatrix (hact : U.IsInducedAction g H σ) (hh : ∀ x, ‖(g : P →+* P) x‖ = ‖x‖) :
    Matrix (Fin U.M) (Fin U.M) U.O :=
  (coeffMatrix U).map (twistedTaylor U (g : P →+* P) hh σ hact.2.2.1 hact.2.2.2.1) * (coeffMatrixInv U).map U.taylor

variable (hact : U.IsInducedAction g H σ) (hh : ∀ x, ‖(g : P →+* P) x‖ = ‖x‖)

lemma isLowerTriangular_transitionMatrix : IsLowerTriangular (transitionMatrix hact hh) := by
  intro a l hal
  rw [transitionMatrix, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun m _ => ?_
  simp only [Matrix.map_apply]
  rcases lt_or_ge a m with h | h
  · rw [coeffMatrix_eq_zero_of_lt U h, map_zero, zero_mul]
  · rw [coeffMatrixInv_eq_zero_of_lt U (lt_of_le_of_lt h hal), map_zero, mul_zero]

lemma transitionMatrix_diag (a : Fin U.M) : (transitionMatrix hact hh a a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = C (g (U.A a a) / U.A a a) := by
  rw [transitionMatrix, Matrix.mul_apply, Finset.sum_eq_single a]
  · simp only [Matrix.map_apply]
    have hc := (U.diag a).1
    have e1 : coeffMatrix U a a = ⟨U.A a a, U.le₁ hc⟩ := rfl
    have e2 : coeffMatrixInv U a a = ⟨(U.A a a)⁻¹, U.le₁ (inv_mem hc)⟩ := by
      rw [coeffMatrixInv_diag, e1]; rfl
    rw [MulMemClass.coe_mul, e1, e2, twistedTaylor_of_mem_perfectSubfield _ hc, taylor_of_mem_perfectSubfield U _ (inv_mem hc), ← map_mul, div_eq_mul_inv]
    rfl
  · intro l _ hla
    simp only [Matrix.map_apply]
    rcases lt_or_gt_of_ne hla with h | h
    · rw [coeffMatrixInv_eq_zero_of_lt U h, map_zero, mul_zero]
    · rw [coeffMatrix_eq_zero_of_lt U h, map_zero, zero_mul]
  · simp

def coordAffine (U : FramedSeriesSetting k p η j) (a : Fin U.M) : U.AA := ⟨U.x a, (U.aff.1 a).1⟩

lemma coordAffine_eq_sum (a : Fin U.M) : coordAffine U a = ∑ l, subfieldToAffine U (coeffMatrix U a l) * ⟨η (U.h l), U.hL (U.h l)⟩ := by
  apply Subtype.ext
  show U.x a = _
  rw [U.x_eq a]
  simp [subfieldToAffine, coeffMatrix]

lemma map_generators_eq_sum_coordAffine (l : Fin U.M) :
    (⟨η (U.h l), U.hL (U.h l)⟩ : U.AA) = ∑ b, subfieldToAffine U (coeffMatrixInv U l b) * coordAffine U b := by
  apply Subtype.ext
  show η (U.h l) = _
  rw [map_generators_eq_sum_frame U l]
  simp [subfieldToAffine, coordAffine]

lemma apply_ofAdjoinRange_coordAffine (a : Fin U.M) : H (U.jA (coordAffine U a)) = ∑ l, U.jO (transitionMatrix hact hh a l) * U.jA (coordAffine U l) := by
  rw [coordAffine_eq_sum, map_sum, map_sum]
  simp_rw [map_mul, ofAdjoinRange_subfieldToAffine, apply_ofBoundedSeries_taylor hact hh, hact.2.1, map_generators_eq_sum_coordAffine, map_sum, map_mul, ofAdjoinRange_subfieldToAffine, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [transitionMatrix, Matrix.mul_apply, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Matrix.map_apply, map_mul]
  ring

lemma hasIntegralCoeffs_transitionMatrix (a l : Fin U.M) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (transitionMatrix hact hh a l : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  have key := U.orthO U.M (coordAffine U) (fun l => (U.aff.1 l).2) (fun c hc i => U.orth c hc i)
    (fun l => transitionMatrix hact hh a l) 1 zero_le_one
  have hn : ‖∑ l, U.jO (transitionMatrix hact hh a l) * U.jA (coordAffine U l)‖ ≤ 1 := by
    rw [← apply_ofAdjoinRange_coordAffine hact hh, hact.1]
    exact (norm_ofAdjoinRange_le U _).trans (U.aff.1 a).2
  exact hasIntegralCoeffs_of_supNorm_le_one ((U.O_eq _).1 (transitionMatrix hact hh a l).2) (key.1 hn l)

end

end Desingularization.LogResolution.AnalyticFrames.TwistedTaylor

end TransitionMatrix

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.TwistedTaylor
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames

section
variable {F₁ F₂ : Type u} [NormedField F₁] [IsUltrametricDist F₁] [NormedField F₂] [IsUltrametricDist F₂]

def valuationSubringMap (θ : F₁ →+* F₂) (hθ : ∀ x, ‖θ x‖ = ‖x‖) :
    (NormedField.valuation (K := F₁)).valuationSubring →+* (NormedField.valuation (K := F₂)).valuationSubring where
  toFun a := ⟨θ a, mem_valuationSubring_iff.2 (by rw [hθ]; exact mem_valuationSubring_iff.1 a.2)⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' a b := Subtype.ext (by simp)

instance instIsLocalHomValuationSubringMap (θ : F₁ →+* F₂) (hθ : ∀ x, ‖θ x‖ = ‖x‖) : IsLocalHom (valuationSubringMap θ hθ) :=
  ⟨fun a ha => (isUnit_iff_norm_eq_one a).2 (by rw [← hθ]; exact (isUnit_iff_norm_eq_one _).1 ha)⟩

noncomputable def residueMap (θ : F₁ →+* F₂) (hθ : ∀ x, ‖θ x‖ = ‖x‖) : Desingularization.NonarchimedeanAnalysis.NormResidueField F₁ →+* Desingularization.NonarchimedeanAnalysis.NormResidueField F₂ :=
  IsLocalRing.ResidueField.map (valuationSubringMap θ hθ)

lemma residueMap_residue_valuationSubring (θ : F₁ →+* F₂) (hθ : ∀ x, ‖θ x‖ = ‖x‖)
    (a : (NormedField.valuation (K := F₁)).valuationSubring) :
    residueMap θ hθ (IsLocalRing.residue _ a) = residue (θ a) := by
  rw [residueMap, IsLocalRing.ResidueField.map_residue, ← residue_coe]; rfl

lemma residueMap_residue (θ : F₁ →+* F₂) (hθ : ∀ x, ‖θ x‖ = ‖x‖) {x : F₁} (hx : ‖x‖ ≤ 1) :
    residueMap θ hθ (residue x) = residue (θ x) := by
  rw [residue_of_norm_le_one hx, residueMap_residue_valuationSubring]
end

section
variable {E : Type*} [SeminormedAddCommGroup E] [IsUltrametricDist E]

lemma norm_sum_lt_of_forall_lt {ι : Type*} (s : Finset ι) (f : ι → E) {c : ℝ} (hc : 0 < c)
    (h : ∀ i ∈ s, ‖f i‖ < c) : ‖∑ i ∈ s, f i‖ < c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
      (max_lt (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma norm_add_lt_one {x y : E} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) : ‖x + y‖ < 1 :=
  (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hx hy)
end

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [hp : Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FramedSeriesSetting k p η j) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P)

lemma boundedSeries_le_boundedSubalgebra : U.O ≤ G.O := fun f hf => (G.O_eq f).2 ((U.O_eq f).1 hf)

noncomputable def psiRestrict : U.O →+* G.E := G.ψ.comp (Subalgebra.inclusion (boundedSeries_le_boundedSubalgebra U G)).toRingHom

lemma norm_psiRestrict (f : U.O) : ‖psiRestrict U G f‖ = Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := G.iso _

lemma norm_psiRestrict_le_one_of_hasIntegralCoeffs {f : U.O} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) : ‖psiRestrict U G f‖ ≤ 1 := by
  rw [norm_psiRestrict]; exact supNorm_le_one_of_hasIntegralCoeffs hf

end

end Desingularization.LogResolution.AnalyticFrames.TwistedTaylor
