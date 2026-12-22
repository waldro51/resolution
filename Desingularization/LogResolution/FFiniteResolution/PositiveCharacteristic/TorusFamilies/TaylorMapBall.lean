module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.LogCoordinateBall
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PDegree
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PGeneratingSets
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.RescaleRenameTranslation

@[expose] public section

section ExpansionVariables

section PthPowerGenerationSum

open scoped BigOperators
open MvPowerSeries IntermediateField
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BallTranslations
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem generatesOverPthPowers_sumElim (i : K →ₐ[k] K') (T : K') {σ : Type} (x : σ → K) (hv : IsAlgIndepGenerators i ![T]) (hs : GeneratesOverPthPowers k x) :
    GeneratesOverPthPowers k (Sum.elim (fun a => i (x a)) (fun _ : Unit => T)) :=
  Desingularization.LogResolution.FFiniteRings.PDegree.IsPGenerating.top_of_adjoin_eq_top i hs hv.2
    (by
      rintro _ ⟨a, rfl⟩
      exact ⟨Sum.inl a, rfl⟩)
    (by
      rintro _ ⟨a, rfl⟩
      rw [Fin.fin_one_eq_zero a]
      exact ⟨Sum.inr (), rfl⟩)

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BallTranslations

end PthPowerGenerationSum

section BallExpansionGroupLaw

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BallTranslations
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem exists_isGroupLaw_ball_expansion (hB : PowerSeriesHomExtensionLaws k) (i : K →ₐ[k] K') (T : K') {σ : Type} [Fintype σ] (x : σ → K) (ε : σ → Bool)
    (τ₀ : PowerSeriesHom k K σ) (hv : IsAlgIndepGenerators i ![T]) (hm : IsConstantCoeffSection τ₀) (ht : Translates τ₀ x ε X 1) (hs : GeneratesOverPthPowers k x) :
    ∃ (p : LocalPresentation k K') (e : Fin p.N ≃ σ), IsBallTranslation i x ε T p e ∧ (∀ a, p.ε a = ε (e a)) ∧ p.IsGroupLaw := by
  let e : Fin (Fintype.card σ) ≃ σ := (Fintype.equivFin σ).symm
  obtain ⟨τ, hτm, hτi, hτv⟩ := hB.ext i ![T] (rescaleRenameAlgHom i T e τ₀) (fun _ => C T) hv.1 hv.2
    (constantCoeff_rescaleRenameAlgHom i T e τ₀ hm) (by intro a; rw [Fin.fin_one_eq_zero a]; simp)
  have hTT : τ T = C T := by simpa using hτv 0
  let p : LocalPresentation k K' := ⟨Fintype.card σ, τ, hτm, T, fun a => ε (e a), hTT⟩
  have htr : Translates p.τ (fun a => i (x (e a))) (fun a => ε (e a)) X T := fun b => by
    show τ (i (x (e b))) = _
    rw [hτi]
    exact rescaleRenameAlgHom_apply_of_translates i T e τ₀ x ε ht b
  refine ⟨p, e, ⟨rfl, htr⟩, fun a => rfl, ?_⟩
  exact hB.grp p (fun a => i (x (e a))) (fun _ : Unit => T)
    (generatesOverPthPowers_of_range_eq (range_sumElim_reindex e (fun a => i (x a)) T).symm (generatesOverPthPowers_sumElim i T x hv hs)) htr (fun _ => hTT)

theorem expansion_comp_eq_rescaleRenameAlgHom (hB : PowerSeriesHomExtensionLaws k) (i : K →ₐ[k] K') (T : K') {σ : Type} (x : σ → K) (ε : σ → Bool)
    (τ₀ : PowerSeriesHom k K σ) (p : LocalPresentation k K') (e : Fin p.N ≃ σ) (hm : IsConstantCoeffSection τ₀) (ht : Translates τ₀ x ε X 1)
    (hs : GeneratesOverPthPowers k x) (hb : IsBallTranslation i x ε T p e) : p.τ.comp (i.restrictScalars (⊥ : Subfield k)) = rescaleRenameAlgHom i T e τ₀ := by
  refine hB.uniq x (p.τ.comp (i.restrictScalars (⊥ : Subfield k))) (rescaleRenameAlgHom i T e τ₀) hs (fun f => ?_) (fun a => ?_)
  · rw [AlgHom.comp_apply, p.id0, constantCoeff_rescaleRenameAlgHom i T e τ₀ hm]
    rfl
  · show p.τ (i (x a)) = _
    have h1 := hb.2 (e.symm a)
    have h2 := rescaleRenameAlgHom_apply_of_translates i T e τ₀ x ε ht (e.symm a)
    simp only [Equiv.apply_symm_apply] at h1 h2
    rw [h1, h2]

theorem coeff_expansion_eq_pow_degree_mul (hB : PowerSeriesHomExtensionLaws k) (i : K →ₐ[k] K') (T : K') {σ : Type} (x : σ → K) (ε : σ → Bool)
    (τ₀ : PowerSeriesHom k K σ) (p : LocalPresentation k K') (e : Fin p.N ≃ σ) (hm : IsConstantCoeffSection τ₀) (ht : Translates τ₀ x ε X 1)
    (hs : GeneratesOverPthPowers k x) (hb : IsBallTranslation i x ε T p e) (f : K) (d : Fin p.N →₀ ℕ) :
    coeff d (p.τ (i f)) = T ^ Finsupp.degree d * i (coeff (Finsupp.equivMapDomain e d) (τ₀ f)) := by
  have h := expansion_comp_eq_rescaleRenameAlgHom hB i T x ε τ₀ p e hm ht hs hb
  rw [← coeff_rescaleRenameAlgHom i T e τ₀ f d, ← h, AlgHom.comp_apply]
  rfl

theorem isBallPresentation_iff_exists_isBallTranslation (i : K →ₐ[k] K') (T : K') (π : IdealSheaf k K) (y : Subalgebra k K) (p : LocalPresentation k K') :
    IsBallPresentation i π y ![T] T p ↔
      ∃ (c : LogCoordinates y (π y)) (e : Fin p.N ≃ _), IsBallTranslation i (logCoords c.e c.y c.W) (logCoordFlags c.r c.c c.d) T p e := by
  constructor
  · rintro ⟨hT, -, c, e', he, hy, hW⟩
    refine ⟨c, e'.symm, hT, fun a => ?_⟩
    obtain ⟨s, rfl⟩ := e'.surjective a
    simp only [Equiv.symm_apply_apply]
    rcases s with j | j | j <;> simp [logCoords, logCoordFlags, he, hy, hW]
  · rintro ⟨c, e, hT, htr⟩
    refine ⟨hT, fun a => ?_, c, e.symm, fun a => ?_, fun a => ?_, fun a => ?_⟩
    · rw [Fin.fin_one_eq_zero a]
      simp only [Matrix.cons_val_zero]
      rw [← hT]
      exact p.apply_radius
    · simpa [logCoords, logCoordFlags] using htr (e.symm (Sum.inl a))
    · simpa [logCoords, logCoordFlags] using htr (e.symm (Sum.inr (Sum.inl a)))
    · simpa [logCoords, logCoordFlags] using htr (e.symm (Sum.inr (Sum.inr a)))

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BallTranslations

end BallExpansionGroupLaw

section RescaleDivSeries

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BallTranslations
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

noncomputable def rescaleDivSeries (i : K →ₐ[k] K') (T : K') {σ' : Type} {N' : ℕ} (e' : Fin N' ≃ σ')
    (H : MvPowerSeries σ' K) : MvPowerSeries (Fin N') K' :=
  fun d => if d = 0 then 0 else T ^ (Finsupp.degree d - 1) * i (coeff (Finsupp.equivMapDomain e' d) H)

theorem coeff_rescaleDivSeries (i : K →ₐ[k] K') (T : K') {σ' : Type} {N' : ℕ} (e' : Fin N' ≃ σ')
    (H : MvPowerSeries σ' K) (d : Fin N' →₀ ℕ) : coeff d (rescaleDivSeries i T e' H) =
      if d = 0 then 0 else T ^ (Finsupp.degree d - 1) * i (coeff (Finsupp.equivMapDomain e' d) H) := rfl

theorem coeff_C_mul_rescaleDivSeries (i : K →ₐ[k] K') (T : K') {σ' : Type} {N' : ℕ} (e' : Fin N' ≃ σ')
    (H : MvPowerSeries σ' K) (d : Fin N' →₀ ℕ) : coeff d (C T * rescaleDivSeries i T e' H) =
      if d = 0 then 0 else T ^ Finsupp.degree d * i (coeff (Finsupp.equivMapDomain e' d) H) := by
  rw [coeff_C_mul, coeff_rescaleDivSeries]
  split_ifs with hd
  · simp
  · have h1 : 1 ≤ Finsupp.degree d := by
      rcases Nat.eq_zero_or_pos (Finsupp.degree d) with h | h
      · exact absurd ((Finsupp.degree_eq_zero_iff d).1 h) hd
      · exact h
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel h1]

theorem constantCoeff_rescaleDivSeries (i : K →ₐ[k] K') (T : K') {σ' : Type} {N' : ℕ} (e' : Fin N' ≃ σ')
    (H : MvPowerSeries σ' K) : constantCoeff (rescaleDivSeries i T e' H) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescaleDivSeries]; simp

theorem hasCoeffsIn_rescaleDivSeries (i : K →ₐ[k] K') (T : K') {σ' : Type} {N' : ℕ} (e' : Fin N' ≃ σ')
    (H : MvPowerSeries σ' K) (y : Subalgebra k K) (z : Subalgebra k K') (hH : HasCoeffsIn (y : Set K) H)
    (hyz : y.map i ≤ z) (hT : T ∈ z) : HasCoeffsIn (z : Set K') (rescaleDivSeries i T e' H) := by
  intro d
  rw [coeff_rescaleDivSeries]
  split_ifs
  · exact z.zero_mem
  · exact z.mul_mem (z.pow_mem hT _) (hyz ⟨_, hH _, rfl⟩)

theorem eq_C_mul_one_add_C_mul_rescaleDivSeries (i : K →ₐ[k] K') (T : K') {σ' : Type} {N' : ℕ} (e' : Fin N' ≃ σ') (f : K)
    (U : MvPowerSeries σ' K) (hU : constantCoeff U = 1) (F : MvPowerSeries (Fin N') K')
    (hF : ∀ d, coeff d F = T ^ Finsupp.degree d * i (coeff (Finsupp.equivMapDomain e' d) (C f * U))) :
    F = C (i f) * (1 + C T * rescaleDivSeries i T e' U) := by
  classical
  ext d
  rw [hF, coeff_C_mul, coeff_C_mul, map_add, coeff_C_mul_rescaleDivSeries, coeff_one]
  by_cases hd : d = 0
  · subst hd
    simp [coeff_zero_eq_constantCoeff_apply, hU]
  · simp only [hd, if_false, zero_add, map_mul]
    ring

theorem eq_C_add_C_mul_rescaleDivSeries (i : K →ₐ[k] K') (T : K') {σ' : Type} {N' : ℕ} (e' : Fin N' ≃ σ') (f : K)
    (H : MvPowerSeries σ' K) (hH : constantCoeff H = f) (F : MvPowerSeries (Fin N') K')
    (hF : ∀ d, coeff d F = T ^ Finsupp.degree d * i (coeff (Finsupp.equivMapDomain e' d) H)) :
    F = C (i f) + C T * rescaleDivSeries i T e' H := by
  classical
  ext d
  rw [hF, map_add, coeff_C_mul_rescaleDivSeries, coeff_C]
  by_cases hd : d = 0
  · subst hd
    simp [coeff_zero_eq_constantCoeff_apply, hH]
  · simp [hd]

theorem exists_unit_series_div_of_isUnitMultiple {σ' : Type} (τ : PowerSeriesHom k K σ') (y : Subalgebra k K) (m m' : K) (hm' : m' ≠ 0)
    (h1 : IsUnitMultiple (y : Set K) τ m) (h2 : IsUnitMultiple (y : Set K) τ m') :
    ∃ U, HasCoeffsIn (y : Set K) U ∧ constantCoeff U = 1 ∧ τ (m / m') = C (m / m') * U := by
  obtain ⟨u, hu, hu1, hum⟩ := h1
  obtain ⟨u', hu', hu1', hum'⟩ := h2
  have hU' : IsUnitIn y (constantCoeff u') := by
    rw [hu1']; exact ⟨y.one_mem, one_ne_zero, by simpa using y.one_mem⟩
  obtain ⟨hinv, hmul⟩ := FlattenedPowerSeries.hasCoeffsIn_inv_of_isUnitIn_constantCoeff hu' hU'
  refine ⟨u * u'⁻¹, ?_, ?_, ?_⟩
  · intro d
    have := (FlattenedPowerSeries.hasCoeffsIn_iff_mem_coeffSeries y (u * u'⁻¹)).2
      (Subring.mul_mem _ ((FlattenedPowerSeries.hasCoeffsIn_iff_mem_coeffSeries y u).1 hu) ((FlattenedPowerSeries.hasCoeffsIn_iff_mem_coeffSeries y _).1 hinv))
    exact this d
  · rw [map_mul, hu1, MvPowerSeries.constantCoeff_inv, hu1']; simp
  · have hx : m / m' * m' = m := div_mul_cancel₀ m hm'
    have h3 : τ (m / m') * (C m' * u') = C m * u := by rw [← hum', ← map_mul, hx, hum]
    have h4 : (C m' * u') * (C m'⁻¹ * u'⁻¹) = 1 := by
      rw [show (C m' * u') * (C m'⁻¹ * u'⁻¹) = C (m' * m'⁻¹) * (u' * u'⁻¹) by rw [map_mul]; ring,
        mul_inv_cancel₀ hm', hmul, map_one, one_mul]
    calc τ (m / m') = τ (m / m') * ((C m' * u') * (C m'⁻¹ * u'⁻¹)) := by rw [h4, mul_one]
      _ = (C m * u) * (C m'⁻¹ * u'⁻¹) := by rw [← mul_assoc, h3]
      _ = C (m / m') * (u * u'⁻¹) := by rw [div_eq_mul_inv, map_mul]; ring

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BallTranslations

end RescaleDivSeries

section ExpansionSubstitution

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BallTranslations
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem exists_subst_hasCoeffsIn_expansion_eq (hB : PowerSeriesHomExtensionLaws k) (i : K →ₐ[k] K') (T : K') (π : IdealSheaf k K) (y : Subalgebra k K)
    (z : Subalgebra k K') {σ σ' : Type} [Fintype σ] [Fintype σ'] (x : σ → K) (ε : σ → Bool) (τ₀ : PowerSeriesHom k K σ)
    (x' : σ' → K) (ε' : σ' → Bool) (τ₀' : PowerSeriesHom k K σ') (p p' : LocalPresentation k K') (e : Fin p.N ≃ σ) (e' : Fin p'.N ≃ σ')
    (hv : IsAlgIndepGenerators i ![T]) (hL : IsLogCoordinateSystem π y x ε τ₀) (hL' : IsLogCoordinateSystem π y x' ε' τ₀') (hb : IsBallTranslation i x ε T p e)
    (hb' : IsBallTranslation i x' ε' T p' e') (hyz : y.map i ≤ z) (hT : T ∈ z) :
    ∃ g : Fin p.N → MvPowerSeries (Fin p'.N) K', (∀ a, HasCoeffsIn (z : Set K') (g a) ∧ constantCoeff (g a) = 0) ∧
      ∀ f, p'.τ f = subst g (p.τ f) := by
  have hg : ∀ a : Fin p.N, ∃ G, HasCoeffsIn (z : Set K') G ∧ constantCoeff G = 0 ∧
      p'.τ (i (x (e a))) = if ε (e a) then C (i (x (e a))) * (1 + C T * G) else C (i (x (e a))) + C T * G := by
    intro a
    have hcoef := coeff_expansion_eq_pow_degree_mul hB i T x' ε' τ₀' p' e' hL'.move hL'.tr hL'.sep hb' (x (e a))
    have hmem := hL.mem (e a)
    split_ifs at hmem ⊢ with hε
    · obtain ⟨m, hm, m', hm', hxm⟩ := hmem
      obtain ⟨U, hU, hU1, hτ⟩ := exists_unit_series_div_of_isUnitMultiple τ₀' y m m' hm'.2.1 (hL'.scales m hm) (hL'.scales m' hm')
      rw [← hxm] at hτ
      exact ⟨rescaleDivSeries i T e' U, hasCoeffsIn_rescaleDivSeries i T e' U y z hU hyz hT, constantCoeff_rescaleDivSeries i T e' U,
        eq_C_mul_one_add_C_mul_rescaleDivSeries i T e' _ U hU1 _ (fun d => by rw [hcoef d, hτ])⟩
    · exact ⟨rescaleDivSeries i T e' (τ₀' (x (e a))), hasCoeffsIn_rescaleDivSeries i T e' _ y z (hL'.keeps _ hmem) hyz hT,
        constantCoeff_rescaleDivSeries i T e' _, eq_C_add_C_mul_rescaleDivSeries i T e' _ _ (hL'.move _) _ hcoef⟩
  choose g hgz hg0 hgτ using hg
  refine ⟨g, fun a => ⟨hgz a, hg0 a⟩, ?_⟩
  exact hB.fac p.τ p'.τ (fun a => i (x (e a))) (fun a => ε (e a)) (fun _ : Unit => T) T g p.id0 p'.id0
    (generatesOverPthPowers_of_range_eq (range_sumElim_reindex e (fun a => i (x a)) T).symm (generatesOverPthPowers_sumElim i T x hv hL.sep)) hb.2
    (fun _ => ⟨by rw [← hb.1]; exact p.apply_radius, by rw [← hb'.1]; exact p'.apply_radius⟩) hg0 hgτ

theorem det_mem_of_forall_mem {n : Type} [Fintype n] [DecidableEq n] (z : Subalgebra k K') (M : Matrix n n K')
    (h : ∀ a b, M a b ∈ z) : M.det ∈ z := by
  let M' : Matrix n n z := fun a b => ⟨M a b, h a b⟩
  have hM : M = (z.val.toRingHom).mapMatrix M' := by
    ext a b
    rfl
  rw [hM, ← RingHom.map_det]
  exact (M'.det).2

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BallTranslations

end ExpansionSubstitution

section ExpansionVariables

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BallTranslations
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem ne_zero_of_isAlgIndepGenerators (i : K →ₐ[k] K') (T : K') (hv : IsAlgIndepGenerators i ![T]) : T ≠ 0 := by
  simpa using hv.1.ne_zero 0

theorem apply_ne_zero_of_isLogCoordinateSystem (i : K →ₐ[k] K') (π : IdealSheaf k K) (y : Subalgebra k K) {σ : Type} [Fintype σ] (x : σ → K)
    (ε : σ → Bool) (τ₀ : PowerSeriesHom k K σ) (hL : IsLogCoordinateSystem π y x ε τ₀) (a : σ) (hε : ε a = true) : i (x a) ≠ 0 := by
  have hmem := hL.mem a
  rw [if_pos hε] at hmem
  obtain ⟨m, hm, m', hm', hxm⟩ := hmem
  intro h
  apply div_ne_zero hm.2.1 hm'.2.1
  rw [← hxm]
  exact (map_eq_zero i).1 h

theorem eq_X_of_expansion_eq_subst (i : K →ₐ[k] K') (T : K') (π : IdealSheaf k K) (y : Subalgebra k K) {σ : Type} [Fintype σ]
    (x : σ → K) (ε : σ → Bool) (τ₀ : PowerSeriesHom k K σ) (p : LocalPresentation k K') (e : Fin p.N ≃ σ) (hv : IsAlgIndepGenerators i ![T])
    (hL : IsLogCoordinateSystem π y x ε τ₀) (hb : IsBallTranslation i x ε T p e) (G : Fin p.N → MvPowerSeries (Fin p.N) K')
    (hG0 : ∀ a, constantCoeff (G a) = 0) (hG : ∀ f, p.τ f = subst G (p.τ f)) (a : Fin p.N) : G a = X a := by
  have ha : HasSubst G := hasSubst_of_constantCoeff_zero hG0
  have hT : (C T : MvPowerSeries (Fin p.N) K') ≠ 0 := fun h => ne_zero_of_isAlgIndepGenerators i T hv (by
    simpa using congrArg constantCoeff h)
  have h := hG (i (x (e a)))
  rw [hb.2 a] at h
  split_ifs at h with hε
  · have hc : (C (i (x (e a))) : MvPowerSeries (Fin p.N) K') ≠ 0 := fun h' =>
      apply_ne_zero_of_isLogCoordinateSystem i π y x ε τ₀ hL (e a) hε (by simpa using congrArg constantCoeff h')
    rw [subst_mul ha, subst_add ha, subst_mul ha, subst_C, subst_C, subst_X ha,
      ← map_one (C (σ := Fin p.N) (R := K')), subst_C] at h
    have h2 := mul_left_cancel₀ hc h
    rw [map_one] at h2
    exact (mul_left_cancel₀ hT (add_left_cancel h2)).symm
  · rw [subst_add ha, subst_mul ha, subst_C, subst_C, subst_X ha] at h
    exact (mul_left_cancel₀ hT (add_left_cancel h)).symm

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BallTranslations

end ExpansionVariables

end ExpansionVariables

section BallPresentation

section BallReparametrization

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BallTranslations
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem exists_isReparametrization_expansion_eq_subst (hB : PowerSeriesHomExtensionLaws k) (i : K →ₐ[k] K') (T : K') (π : IdealSheaf k K) (y : Subalgebra k K)
    (z : Subalgebra k K') {σ σ' : Type} [Fintype σ] [Fintype σ'] (x : σ → K) (ε : σ → Bool) (τ₀ : PowerSeriesHom k K σ)
    (x' : σ' → K) (ε' : σ' → Bool) (τ₀' : PowerSeriesHom k K σ') (p p' : LocalPresentation k K') (e : Fin p.N ≃ σ) (e' : Fin p'.N ≃ σ')
    (hv : IsAlgIndepGenerators i ![T]) (hL : IsLogCoordinateSystem π y x ε τ₀) (hL' : IsLogCoordinateSystem π y x' ε' τ₀') (hb : IsBallTranslation i x ε T p e)
    (hb' : IsBallTranslation i x' ε' T p' e') (hyz : y.map i ≤ z) (hT : T ∈ z) :
    ∃ c, IsReparametrization z c ∧ ∀ f, p'.τ f = subst c (p.τ f) := by
  classical
  obtain ⟨g, hg, hgτ⟩ := exists_subst_hasCoeffsIn_expansion_eq hB i T π y z x ε τ₀ x' ε' τ₀' p p' e e' hv hL hL' hb hb' hyz hT
  obtain ⟨g', hg', hgτ'⟩ := exists_subst_hasCoeffsIn_expansion_eq hB i T π y z x' ε' τ₀' x ε τ₀ p' p e' e hv hL' hL hb' hb hyz hT
  have hN : p'.N = p.N := by
    have h1 : Fintype.card σ = Fintype.card σ' := Desingularization.LogResolution.FFiniteRings.PDegree.IsPDegree.unique hL.card hL'.card
    have h2 := Fintype.card_congr e
    have h3 := Fintype.card_congr e'
    simp only [Fintype.card_fin] at h2 h3
    omega
  have ha : HasSubst g := hasSubst_of_constantCoeff_zero (fun a => (hg a).2)
  have ha' : HasSubst g' := hasSubst_of_constantCoeff_zero (fun a => (hg' a).2)
  have hG : ∀ a, subst g' (g a) = X a := by
    intro a
    refine eq_X_of_expansion_eq_subst i T π y x ε τ₀ p e hv hL hb (fun a => subst g' (g a)) (fun b => ?_) (fun f => ?_) a
    · exact constantCoeff_subst_eq_zero ha' (fun l => (hg' l).2) (hg b).2
    · rw [← subst_comp_subst_apply ha ha', ← hgτ, ← hgτ']
  have hlin : ∀ a j : Fin p.N, ∑ l, coeff (Finsupp.single l 1) (g a) * coeff (Finsupp.single j 1) (g' l) =
      if a = j then 1 else 0 := by
    intro a j
    rw [← (FlattenedPowerSeries.constantCoeff_and_linearCoeff_subst (g a) j (fun l => (hg' l).2)).2, hG a, coeff_X]
    by_cases h : a = j
    · subst h; simp
    · have h' : Finsupp.single j 1 ≠ Finsupp.single a 1 := fun h'' =>
        h ((Finsupp.single_left_inj one_ne_zero).1 h'').symm
      simp [h, h']
  refine ⟨g, ⟨fun a => hg a, hN, ?_⟩, hgτ⟩
  let A := Matrix.of fun a l : Fin p.N => coeff (Finsupp.single (Fin.cast hN.symm l) 1) (g a)
  let B := Matrix.of fun l j : Fin p.N => coeff (Finsupp.single j 1) (g' (Fin.cast hN.symm l))
  have hAB : A * B = 1 := by
    ext a j
    rw [Matrix.mul_apply, Matrix.one_apply, ← hlin a j]
    exact Fintype.sum_equiv (finCongr hN.symm) _ _ (fun l => rfl)
  have hdet : A.det * B.det = 1 := by rw [← Matrix.det_mul, hAB, Matrix.det_one]
  have hAz : A.det ∈ z := det_mem_of_forall_mem z A (fun a l => (hg a).1 _)
  have hBz : B.det ∈ z := det_mem_of_forall_mem z B (fun l j => (hg' _).1 _)
  exact ⟨hAz, left_ne_zero_of_mul_eq_one hdet, by rw [inv_eq_of_mul_eq_one_right hdet]; exact hBz⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BallTranslations

end BallReparametrization

section BallPresentation

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BallTranslations
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable (k : Type u) [Field k]

theorem forall_exists_isGroupLaw_ball_expansion (hB : PowerSeriesHomExtensionLaws k) : ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (T : K') {σ : Type} [Fintype σ]
    (x : σ → K) (ε : σ → Bool) (τ₀ : PowerSeriesHom k K σ), IsAlgIndepGenerators i ![T] → IsConstantCoeffSection τ₀ → Translates τ₀ x ε X 1 → GeneratesOverPthPowers k x →
    ∃ (p : LocalPresentation k K') (e : Fin p.N ≃ σ), IsBallTranslation i x ε T p e ∧ (∀ a, p.ε a = ε (e a)) ∧ p.IsGroupLaw := by
  intro K K' _ _ _ _ i T σ _ x ε τ₀ hv hm ht hs
  exact exists_isGroupLaw_ball_expansion hB i T x ε τ₀ hv hm ht hs

theorem forall_generatesOverPthPowers_sumElim : ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (T : K') {σ : Type}
    (x : σ → K), IsAlgIndepGenerators i ![T] → GeneratesOverPthPowers k x → GeneratesOverPthPowers k (Sum.elim (fun a => i (x a)) (fun _ : Unit => T)) := by
  intro K K' _ _ _ _ i T σ x hv hs
  exact generatesOverPthPowers_sumElim i T x hv hs

theorem forall_coeff_expansion_eq_pow_degree_mul (hB : PowerSeriesHomExtensionLaws k) : ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (T : K') {σ : Type} [Fintype σ]
    (x : σ → K) (ε : σ → Bool) (τ₀ : PowerSeriesHom k K σ) (p : LocalPresentation k K') (e : Fin p.N ≃ σ), IsConstantCoeffSection τ₀ → Translates τ₀ x ε X 1 →
    GeneratesOverPthPowers k x → IsBallTranslation i x ε T p e → ∀ f d,
      coeff d (p.τ (i f)) = T ^ Finsupp.degree d * i (coeff (Finsupp.equivMapDomain e d) (τ₀ f)) := by
  intro K K' _ _ _ _ i T σ _ x ε τ₀ p e hm ht hs hb f d
  exact coeff_expansion_eq_pow_degree_mul hB i T x ε τ₀ p e hm ht hs hb f d

theorem forall_isBallPresentation_iff_exists_isBallTranslation : ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (T : K') (π : IdealSheaf k K)
    (y : Subalgebra k K) (p : LocalPresentation k K'), IsBallPresentation i π y ![T] T p ↔
      ∃ (c : LogCoordinates y (π y)) (e : Fin p.N ≃ _), IsBallTranslation i (logCoords c.e c.y c.W) (logCoordFlags c.r c.c c.d) T p e := by
  intro K K' _ _ _ _ i T π y p
  exact isBallPresentation_iff_exists_isBallTranslation i T π y p

theorem forall_exists_isReparametrization_expansion_eq_subst (hB : PowerSeriesHomExtensionLaws k) : ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (T : K') (π : IdealSheaf k K)
    (y : Subalgebra k K) (z : Subalgebra k K') {σ σ' : Type} [Fintype σ] [Fintype σ'] (x : σ → K) (ε : σ → Bool) τ₀
    (x' : σ' → K) (ε' : σ' → Bool) τ₀' (p p' : LocalPresentation k K') e e', IsAlgIndepGenerators i ![T] → IsLogCoordinateSystem π y x ε τ₀ → IsLogCoordinateSystem π y x' ε' τ₀' →
    IsBallTranslation i x ε T p e → IsBallTranslation i x' ε' T p' e' → y.map i ≤ z → T ∈ z →
    ∃ c, IsReparametrization z c ∧ ∀ f, p'.τ f = subst c (p.τ f) := by
  intro K K' _ _ _ _ i T π y z σ σ' _ _ x ε τ₀ x' ε' τ₀' p p' e e' hv hL hL' hb hb' hyz hT
  exact exists_isReparametrization_expansion_eq_subst hB i T π y z x ε τ₀ x' ε' τ₀' p p' e e' hv hL hL' hb hb' hyz hT

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.BallTranslations

end BallPresentation

end BallPresentation

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem ballProperties_of_taylorMap_logChart (hTP : LogCharts.TaylorMapExistsUniqueAtPoint k) (hLogCoordIsPBasis : LogCharts.LogCoordIsPBasis k) (hMonomialDivUnitMulMonomial : LogCharts.MonomialDivisorEqUnitMulMonomial k) (hLogChartTaylorMapExistsUnique : LogCharts.LogChartTaylorMapExistsUnique k)
    (hCG : LogCharts.LogChartPointHasLogCoord k) (hB : SubalgebraSpecProperties k) (hK : PreservationProperties k) (hSerB : PowerSeriesHomExtensionLaws k) : BallTranslationProperties k where
  pt := LogCoordinateSystems.forall_exists_isLogCoordinateSystem_and_isLogTaylorTranslation_iff k hTP hLogCoordIsPBasis hMonomialDivUnitMulMonomial
  chart := LogCoordinateSystems.exists_preserves_isLogCoordinateSystem_of_isLogChart k hLogChartTaylorMapExistsUnique hCG hTP hMonomialDivUnitMulMonomial hB hK
  into := LogCoordinateSystems.forall_hasCoeffsIn_of_mem_spec_normalization k hK hB
  deg := LogCoordinateSystems.forall_coeff_subst_mem_spanIn_coeff_degree_le k
  ex := BallTranslations.forall_exists_isGroupLaw_ball_expansion k hSerB
  sep := BallTranslations.forall_generatesOverPthPowers_sumElim k
  coef := BallTranslations.forall_coeff_expansion_eq_pow_degree_mul k hSerB
  pres_iff := BallTranslations.forall_isBallPresentation_iff_exists_isBallTranslation k
  rel := BallTranslations.forall_exists_isReparametrization_expansion_eq_subst k hSerB

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
