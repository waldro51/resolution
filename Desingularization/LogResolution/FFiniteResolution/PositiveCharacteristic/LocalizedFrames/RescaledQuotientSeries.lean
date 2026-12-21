module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.FamilyHypotheses
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.RescaleRenameTranslation
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.TaylorCoordinates
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.TaylorCoeffValueBound

@[expose] public section

section UnitsUnderDominance

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.BallPresentationCoeffInvariant
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k : Type u} [Field k]

section
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K')

theorem isLocalSubalgebra_comap {z : Subalgebra k K'} (hz : BirationalSubalgebras.IsLocalSubalgebra z) : BirationalSubalgebras.IsLocalSubalgebra (z.comap i) := by
  intro x hx
  have hx' : i x ∈ z := hx
  rcases hz (i x) hx' with ⟨-, h2, h3⟩ | ⟨h1, h2, h3⟩
  · left
    refine ⟨hx, fun h => h2 (by simp [h]), ?_⟩
    show i x⁻¹ ∈ z
    rwa [map_inv₀]
  · right
    refine ⟨?_, fun h => h2 ?_, ?_⟩
    · show i (1 - x) ∈ z
      rwa [map_sub, map_one]
    · rw [← map_one i, ← map_sub, h, map_zero]
    · show i (1 - x)⁻¹ ∈ z
      rwa [map_inv₀, map_sub, map_one]

theorem isUnitIn_of_isUnitIn_map {R : Subalgebra k K} {x : K} (hx : x ∈ R) (h : IsUnitIn (R.map i) (i x)) : IsUnitIn R x := by
  obtain ⟨-, h2, h3⟩ := h
  refine ⟨hx, fun h => h2 (by simp [h]), ?_⟩
  obtain ⟨r, hr, hr'⟩ := Subalgebra.mem_map.1 h3
  have : r = x⁻¹ := i.toRingHom.injective (by simpa [map_inv₀] using hr')
  rwa [← this]

theorem isUnitIn_comap_of_isUnitIn {z : Subalgebra k K'} {x : K} (h : IsUnitIn z (i x)) : IsUnitIn (z.comap i) x := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, fun h => h2 (by simp [h]), ?_⟩
  show i x⁻¹ ∈ z
  rwa [map_inv₀]

theorem isUnitIn_of_isUnitIn_comap {z : Subalgebra k K'} {x : K} (h : IsUnitIn (z.comap i) x) : IsUnitIn z (i x) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, fun h => h2 (i.toRingHom.injective (by simpa using h)), ?_⟩
  have : i x⁻¹ ∈ z := h3
  rwa [map_inv₀] at this

theorem isUnitIn_map_of_isUnitIn {R : Subalgebra k K} {x : K} (h : IsUnitIn R x) : IsUnitIn (R.map i) (i x) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨Subalgebra.mem_map.2 ⟨x, h1, rfl⟩, fun h => h2 (i.toRingHom.injective (by simpa using h)), ?_⟩
  rw [← map_inv₀]
  exact Subalgebra.mem_map.2 ⟨x⁻¹, h3, rfl⟩

theorem dominates_comap_of_dominates_map {z : Subalgebra k K'} {R : Subalgebra k K} (h : Dominates z (R.map i)) :
    Dominates (z.comap i) R := by
  refine ⟨fun x hx => h.1 (Subalgebra.mem_map.2 ⟨x, hx, rfl⟩), ?_⟩
  rintro x ⟨hx, hnu⟩
  have h1 : i x ∈ nonUnitsIn (R.map i) := ⟨Subalgebra.mem_map.2 ⟨x, hx, rfl⟩, fun hu => hnu (isUnitIn_of_isUnitIn_map i hx hu)⟩
  obtain ⟨h2, h3⟩ := h.2 h1
  exact ⟨h2, fun hu => h3 (isUnitIn_of_isUnitIn_comap i hu)⟩

theorem dominates_map_of_dominates_comap {z : Subalgebra k K'} {R : Subalgebra k K} (h : Dominates (z.comap i) R) :
    Dominates z (R.map i) := by
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨r, hr, rfl⟩ := Subalgebra.mem_map.1 hx
    exact h.1 hr
  · rintro x ⟨hx, hnu⟩
    obtain ⟨r, hr, rfl⟩ := Subalgebra.mem_map.1 hx
    have h1 : r ∈ nonUnitsIn R := ⟨hr, fun hu => hnu (isUnitIn_map_of_isUnitIn i hu)⟩
    obtain ⟨h2, h3⟩ := h.2 h1
    exact ⟨h2, fun hu => h3 (isUnitIn_comap_of_isUnitIn i hu)⟩
end

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.BallPresentationCoeffInvariant

end UnitsUnderDominance

section RescaledQuotientSeries

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.BallPresentationCoeffInvariant
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k : Type u} [Field k]

section
variable {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

noncomputable def rescaledQuotientSeries (i : K →ₐ[k] K') (T : K') {σ : Type} {N : ℕ} (e : Fin N ≃ σ) (G : MvPowerSeries σ K) :
    MvPowerSeries (Fin N) K' :=
  fun d => if d = 0 then 0 else T ^ (Finsupp.degree d - 1) * i (coeff (Finsupp.equivMapDomain e d) G)

theorem coeff_rescaledQuotientSeries (i : K →ₐ[k] K') (T : K') {σ : Type} {N : ℕ} (e : Fin N ≃ σ) (G : MvPowerSeries σ K)
    (d : Fin N →₀ ℕ) : coeff d (rescaledQuotientSeries i T e G) =
      if d = 0 then 0 else T ^ (Finsupp.degree d - 1) * i (coeff (Finsupp.equivMapDomain e d) G) := rfl

theorem rescaleRenameMap_eq_C_mul_rescaledQuotientSeries (i : K →ₐ[k] K') (T : K') {σ : Type} {N : ℕ} (e : Fin N ≃ σ) (G : MvPowerSeries σ K)
    (hG : constantCoeff G = 0) : BallTranslations.rescaleRenameMap i T e G = C T * rescaledQuotientSeries i T e G := by
  classical
  ext d
  rw [BallTranslations.coeff_rescaleRenameMap, coeff_C_mul, coeff_rescaledQuotientSeries]
  by_cases hd : d = 0
  · subst hd
    simp [coeff_zero_eq_constantCoeff_apply, hG]
  · rw [if_neg hd]
    have h1 : Finsupp.degree d ≠ 0 := by
      rwa [Ne, Finsupp.degree_eq_zero_iff]
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 h1)]

theorem hasCoeffsIn_rescaledQuotientSeries (i : K →ₐ[k] K') (T : K') {σ : Type} {N : ℕ} (e : Fin N ≃ σ) {G : MvPowerSeries σ K}
    {y : Subalgebra k K} {z : Subalgebra k K'} (hG : HasCoeffsIn (y : Set K) G) (hT : T ∈ z) (hyz : y.map i ≤ z) :
    HasCoeffsIn (z : Set K') (rescaledQuotientSeries i T e G) := by
  intro d
  rw [coeff_rescaledQuotientSeries]
  split_ifs
  · exact z.zero_mem
  · exact z.mul_mem (z.pow_mem hT _) (hyz (Subalgebra.mem_map.2 ⟨_, hG _, rfl⟩))

theorem constantCoeff_rescaledQuotientSeries (i : K →ₐ[k] K') (T : K') {σ : Type} {N : ℕ} (e : Fin N ≃ σ) (G : MvPowerSeries σ K) :
    constantCoeff (rescaledQuotientSeries i T e G) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescaledQuotientSeries, if_pos rfl]
end

theorem exists_mem_ne_zero_of_logCoordinates (hMonomialsMemMono : BirationalSubalgebras.LogCharts.MonomialsMemMono k) {K : Type u} [Field K] [Algebra k K] {π : IdealSheaf k K} {R : Subalgebra k K}
    (hPt : BirationalSubalgebras.IsPoint R) (hπR : π R ⊆ R) (c : LogCoordinates R (π R)) : ∃ f ∈ π R, f ≠ 0 := by
  obtain ⟨a₀, ha₀, -, hrad⟩ := c.bdry
  have hm : ((∏ i, c.e i ^ a₀ i : Kˣ) : K) ∈ R := (hMonomialsMemMono K π R hPt hπR c a₀ ha₀).1.1
  have hx : ((∏ i, c.e i ^ a₀ i : Kˣ) : K) ∈ radicalIn R (π R) := by
    rw [hrad]
    exact ⟨hm, 1, by rw [pow_one]; exact Submodule.subset_span rfl⟩
  obtain ⟨-, n, hn⟩ := hx
  by_contra hne
  push_neg at hne
  have hsub : spanIn R (π R) ⊆ {0} := by
    intro x hx
    have : Submodule.span R (π R) ≤ ⊥ := Submodule.span_le.2 (fun f hf => by simp [hne f hf])
    have := this hx
    simpa using this
  have h0 := hsub hn
  simp only [Set.mem_singleton_iff] at h0
  exact (pow_ne_zero n (Units.ne_zero _)) h0

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.BallPresentationCoeffInvariant

end RescaledQuotientSeries
