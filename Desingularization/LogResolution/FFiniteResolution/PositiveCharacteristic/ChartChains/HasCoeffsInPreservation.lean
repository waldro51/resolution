import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ChartChains.UnitMultipleConstant

section CoordinateTranslationExtension

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.CubeCoordinateDataExists
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k K' Kc : Type u} [Field k] [Field K'] [Algebra k K'] [Field Kc] [Algebra k Kc] {σ : Type}

theorem apply_map_of_isExtensionFixing {ι : Type} {κ : Kc →ₐ[k] K'} {w : ι → K'} {αc : PowerSeriesHom k Kc σ} {α' : PowerSeriesHom k K' σ}
    (h : IsExtensionFixing κ w αc α') (f : Kc) : α' (κ f) = MvPowerSeries.map (κ : Kc →+* K') (αc f) := by
  ext d
  rw [coeff_map]
  exact h.1 f d

theorem exists_isCoordinateTranslation_extension (hGE : GaussExtensionProperties k) {ζ : SeminormPoint k Kc} {η₁ : SeminormPoint k K'} (Cr : LogRegularLocalRing ζ) (C' : LogRegularLocalRing η₁) (em : Cr.CoordinateIndex ↪ C'.CoordinateIndex)
    {s : ℕ} (nv : Fin s → C'.CoordinateIndex) (κ : Kc →ₐ[k] K') (w : Fin s → K') {ι' : Type} (w' : ι' → K') (hw' : IsPureTranscendentalBy κ w')
    (hww : ∀ b, ∃ a, w b = w' a) (hem : ∀ a, C'.coord (em a) = κ (Cr.coord a) ∧ C'.isLogCoord (em a) = Cr.isLogCoord a)
    (hnv : ∀ b, C'.coord (nv b) = w b) (hdis : ∀ a b, em a ≠ nv b) (hcov : ∀ l, (∃ a, l = em a) ∨ ∃ b, l = nv b)
    (l : Cr.CoordinateIndex) (αc : PowerSeriesHom k Kc Unit) (hax : Cr.IsCoordinateTranslation l αc) :
    ∃ α' : PowerSeriesHom k K' Unit, IsConstantCoeffSection α' ∧ IsExtensionFixing κ w' αc α' ∧ C'.IsCoordinateTranslation (em l) α' := by
  obtain ⟨α', hmove, hext⟩ := (hGE.extM hw').1 αc hax.1
  refine ⟨α', hmove, hext, hmove, fun i => ?_⟩
  rcases hcov i with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · rw [(hem a).1, apply_map_of_isExtensionFixing hext, hax.2 a, (hem a).2]
    by_cases h : a = l
    · subst h
      simp only [if_true]
      split_ifs <;> simp [map_mul, map_add]
    · rw [if_neg h, if_neg (fun h' => h (em.injective h'))]
      simp
  · obtain ⟨a, ha⟩ := hww b
    rw [hnv b, ha, hext.2 a, if_neg (fun h' => hdis l b h'.symm)]

theorem exists_isCoordinateTranslation_one_add_X (hB : PowerSeriesHomExtensionLaws k) {ζ : SeminormPoint k Kc} {η₁ : SeminormPoint k K'} (Cr : LogRegularLocalRing ζ) (C' : LogRegularLocalRing η₁) (em : Cr.CoordinateIndex ↪ C'.CoordinateIndex)
    {s : ℕ} (nv : Fin s → C'.CoordinateIndex) (κ : Kc →ₐ[k] K') (w : Fin s → K') (hV : IsPureTranscendentalBy κ w)
    (hem : ∀ a, C'.coord (em a) = κ (Cr.coord a)) (hnv : ∀ b, C'.coord (nv b) = w b ∧ C'.isLogCoord (nv b) = true)
    (hnvinj : Function.Injective nv) (hdis : ∀ a b, em a ≠ nv b) (hcov : ∀ l, (∃ a, l = em a) ∨ ∃ b, l = nv b)
    (b : Fin s) : ∃ τ : PowerSeriesHom k K' Unit, IsConstantCoeffSection τ ∧ (∀ f, τ (κ f) = C (κ f)) ∧
      (∀ a, τ (w a) = if a = b then C (w a) * (1 + X ()) else C (w a)) ∧ C'.IsCoordinateTranslation (nv b) τ := by
  classical
  let ψ : Kc →ₐ[(⊥ : Subfield k)] MvPowerSeries Unit K' :=
    (((Algebra.ofId K' (MvPowerSeries Unit K')).restrictScalars k).comp κ).restrictScalars (⊥ : Subfield k)
  have hψ : ∀ f, ψ f = C (κ f) := fun f => rfl
  obtain ⟨τ, hmove, hτ1, hτ2⟩ := hB.ext κ w ψ (fun a => if a = b then C (w a) * (1 + X ()) else C (w a)) hV.1 hV.2
    (fun f => by rw [hψ]; simp) (fun a => by split_ifs <;> simp)
  have h1 : ∀ f, τ (κ f) = C (κ f) := fun f => by rw [hτ1, hψ]
  refine ⟨τ, hmove, h1, hτ2, hmove, fun i => ?_⟩
  rcases hcov i with ⟨a, rfl⟩ | ⟨b', rfl⟩
  · rw [hem a, h1, if_neg (hdis a b)]
  · rw [(hnv b').1, hτ2, (hnv b').2]
    by_cases h : b' = b
    · subst h
      simp
    · rw [if_neg h, if_neg (fun h' => h (hnvinj h'))]
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.CubeCoordinateDataExists

end CoordinateTranslationExtension

section HasCoeffsInPreservation

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.CubeCoordinateDataExists
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type} {j : ℕ}

theorem hasCoeffsIn_C_mul_of_hasCoeffsIn_bot {S : Subalgebra k K} {m : K} {u : MvPowerSeries σ K} (hm : m ∈ S)
    (hu : HasCoeffsIn ((⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K) : Set K) u) : HasCoeffsIn (S : Set K) (C m * u) := by
  intro d
  rw [coeff_C_mul]
  exact S.mul_mem hm (GlobalPresentations.mem_of_mem_primeSubfield_bot S (hu d))

theorem hasCoeffsIn_apply_of_isUnitMultiple_bot {S : Subalgebra k K} {t : K → MvPowerSeries σ K} {m : K} (hm : m ∈ S)
    (h : IsUnitMultiple ((⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K) : Set K) t m) : HasCoeffsIn (S : Set K) (t m) := by
  obtain ⟨u, hu, -, hτ⟩ := h
  rw [hτ]
  exact hasCoeffsIn_C_mul_of_hasCoeffsIn_bot hm hu

theorem hasCoeffsIn_sum {S : Subalgebra k K} {ι : Type} (s : Finset ι) (F : ι → MvPowerSeries σ K)
    (h : ∀ i ∈ s, HasCoeffsIn (S : Set K) (F i)) : HasCoeffsIn (S : Set K) (∑ i ∈ s, F i) := by
  intro d
  rw [map_sum]
  exact Subalgebra.sum_mem _ fun i hi => h i hi d

theorem preserves_of_isUnitMultiple_of_isHomogeneous (hGrad : GradedSubalgebraProperties k) (G : TorusGrading k K j) (t : PowerSeriesHom k K σ)
    (hsc : ∀ f, Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous G f → IsUnitMultiple ((⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K) : Set K) t f) {A : Subalgebra k K} (hA : G.IsGradedSubalgebra A) :
    Preserves t A := by
  intro f hf
  obtain ⟨s, c, hc, rfl⟩ := hGrad.decomp hA hf
  rw [map_sum]
  exact hasCoeffsIn_sum s _ fun l _ => hasCoeffsIn_apply_of_isUnitMultiple_bot (hc l).2 (hsc _ ⟨l, (hc l).1⟩)

theorem preserves_of_mem_spec (hGrad : GradedSubalgebraProperties k) (hBase : SubalgebraSpecProperties k) (hKeep : PreservationProperties k) (G : TorusGrading k K j) (t : PowerSeriesHom k K σ)
    (hmove : IsConstantCoeffSection t) (hsc : ∀ f, Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous G f → IsUnitMultiple ((⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K) : Set K) t f) {A R : Subalgebra k K}
    (hA : G.IsGradedSubalgebra A) (hR : R ∈ spec A) : Preserves t R :=
  hKeep.kloc t hmove (preserves_of_isUnitMultiple_of_isHomogeneous hGrad G t hsc hA) (hBase.spec_iff.1 hR).2

theorem hasCoeffsIn_of_mul_eq (hA : PowerSeriesMapProperties k) {S : Subalgebra k K} {F G H : MvPowerSeries σ K} (hF : HasCoeffsIn (S : Set K) F)
    (hG : HasCoeffsIn (S : Set K) G) (hU : IsUnitIn S (constantCoeff G)) (h : H * G = F) : HasCoeffsIn (S : Set K) H := by
  obtain ⟨hinv, hmul⟩ := hA.coefIn_inv hG hU
  have hH : H = F * G⁻¹ := by rw [← h, mul_assoc, hmul, mul_one]
  rw [hH]
  exact hasCoeffsIn_mul hF hinv
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.CubeCoordinateDataExists

end HasCoeffsInPreservation
