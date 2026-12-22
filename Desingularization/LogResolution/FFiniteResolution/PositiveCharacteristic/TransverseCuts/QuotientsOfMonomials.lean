module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.RestrictResidue
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.ResidueBasisWithExponent
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PDegreeTrdegFormula
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.SubalgebraSpecPropertiesHold

@[expose] public section

section EssentiallyFiniteResidueImage

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.TransverseCutProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.LiftsSncCoordinatesFromClosure
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {R ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'}

theorem isLocalSubalgebra_of_isEssentiallyFiniteType (hR : IsEssentiallyFiniteType R) : IsLocalSubalgebra R := by
  obtain ⟨A, _, _, hA⟩ := hR; exact (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.mem_spec_iff.1 hA).1

theorem mul_mem_nonUnitsIn {S : Subalgebra k K} (hS : IsLocalSubalgebra S) {a f : K} (ha : a ∈ S) (hf : f ∈ nonUnitsIn S) : a * f ∈ nonUnitsIn S := by
  rw [← Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.spanIn_nonUnitsIn_eq_self hS]
  have := Submodule.smul_mem (Submodule.span S (nonUnitsIn S)) (⟨a, ha⟩ : S) (Submodule.subset_span hf)
  rwa [Subalgebra.smul_def] at this

theorem add_mem_nonUnitsIn {S : Subalgebra k K} (hS : IsLocalSubalgebra S) {f g : K} (hf : f ∈ nonUnitsIn S) (hg : g ∈ nonUnitsIn S) :
    f + g ∈ nonUnitsIn S := by
  rw [← Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.spanIn_nonUnitsIn_eq_self hS]
  exact Submodule.add_mem _ (Submodule.subset_span hf) (Submodule.subset_span hg)

theorem spanIn_subset_nonUnitsIn {S : Subalgebra k K} (hS : IsLocalSubalgebra S) {T : Set K} (hT : T ⊆ nonUnitsIn S) : spanIn S T ⊆ nonUnitsIn S := by
  rw [← Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.spanIn_nonUnitsIn_eq_self hS]; exact Submodule.span_mono hT

theorem isLocalSubalgebra_residueImage (hR : IsLocalSubalgebra R) (hρ : IsResidueMap ξ ρ) (h : R ≤ ξ) : IsLocalSubalgebra (residueImage ρ R) := by
  intro x hx
  obtain ⟨b, rfl⟩ := (mem_residueImage_iff h).1 hx
  rcases hR _ b.2 with hb | hb
  · exact Or.inl (isUnitIn_restrictResidue hρ h b hb)
  · right
    have := isUnitIn_restrictResidue hρ h (1 - b) (by simpa using hb)
    simpa using this

theorem residueImage_eq_map {A : Subalgebra k K} (h : A ≤ ξ) : residueImage ρ A = (⊤ : Subalgebra k A).map (restrictResidue ρ h) := by
  ext z; rw [mem_residueImage_iff h, Subalgebra.mem_map]
  constructor
  · rintro ⟨b, rfl⟩; exact ⟨b, trivial, rfl⟩
  · rintro ⟨b, _, rfl⟩; exact ⟨b, rfl⟩

theorem map_ne_zero_of_isUnitIn (hρ : IsResidueMap ξ ρ) (f : ξ) (hf : IsUnitIn ξ (f : K)) : ρ f ≠ 0 := fun h0 => (hρ.2 f).1 h0 hf

theorem map_div_of_isUnitIn (hρ : IsResidueMap ξ ρ) (f a b : ξ) (hb : IsUnitIn ξ (b : K)) (hf : (f : K) = a / b) :
    ρ f = ρ a / ρ b := by
  have hb0 := map_ne_zero_of_isUnitIn hρ b hb
  rw [eq_div_iff hb0, ← map_mul]; congr 1; apply Subtype.ext
  show (f : K) * b = a
  rw [hf, div_mul_cancel₀ _ hb.2.1]

theorem isEssentiallyFiniteType_residueImage (hR : IsEssentiallyFiniteType R) (hξ : ξ ∈ spec R) (hρ : IsResidueMap ξ ρ) : IsEssentiallyFiniteType (residueImage ρ R) := by
  obtain ⟨A, hfg, hfr, hA⟩ := hR
  have hAR : A ≤ R := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.le_of_mem_spec hA
  have hRξ : R ≤ ξ := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.le_of_mem_spec hξ
  have hAξ : A ≤ ξ := hAR.trans hRξ
  have hξA : ξ ∈ spec A := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.mem_spec_trans hA hξ
  have hRloc := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.mem_spec_iff.1 hA
  refine ⟨residueImage ρ A, ?_, ?_, ?_⟩
  · rw [residueImage_eq_map hAξ]
    exact Subalgebra.FG.map _ (Subalgebra.fg_top A |>.2 hfg)
  · intro x
    obtain ⟨f, rfl⟩ := hρ.1 x
    obtain ⟨a, ha, b, hb, hbu, hf⟩ := (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.mem_spec_iff.1 hξA).2.2 f f.2
    refine ⟨restrictResidue ρ hAξ ⟨a, ha⟩, restrictResidue_mem_residueImage hAξ _, restrictResidue ρ hAξ ⟨b, hb⟩, restrictResidue_mem_residueImage hAξ _, map_ne_zero_of_isUnitIn hρ _ hbu, ?_⟩
    exact map_div_of_isUnitIn hρ f _ _ hbu hf
  · refine Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.mem_spec_iff.2 ⟨isLocalSubalgebra_residueImage hRloc.1 hρ hRξ, ?_, ?_⟩
    · intro z hz
      obtain ⟨a, rfl⟩ := (mem_residueImage_iff hAξ).1 hz
      exact (mem_residueImage_iff hRξ).2 ⟨⟨a, hAR a.2⟩, rfl⟩
    · intro z hz
      obtain ⟨f, rfl⟩ := (mem_residueImage_iff hRξ).1 hz
      obtain ⟨a, ha, b, hb, hbu, hf⟩ := hRloc.2.2 f f.2
      refine ⟨restrictResidue ρ hAξ ⟨a, ha⟩, restrictResidue_mem_residueImage hAξ _, restrictResidue ρ hAξ ⟨b, hb⟩, restrictResidue_mem_residueImage hAξ _, ?_, ?_⟩
      · exact isUnitIn_restrictResidue hρ hRξ ⟨b, hAR hb⟩ hbu
      · exact map_div_of_isUnitIn hρ _ _ _ (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.IsUnitIn.mono hRξ hbu) hf

theorem le_of_closureIdeal_subset {ξ' : Subalgebra k K} (hξ : ξ ∈ spec R) (hξ' : ξ' ∈ spec R) (hcl : closureIdeal ξ' R ⊆ closureIdeal ξ R) : ξ ≤ ξ' := by
  have hRξ' : R ≤ ξ' := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.le_of_mem_spec hξ'
  have hRξ : R ≤ ξ := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.le_of_mem_spec hξ
  intro x hx
  obtain ⟨a, ha, s, hs, hsu, rfl⟩ := (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.mem_spec_iff.1 hξ).2.2 x hx
  have hsu' : IsUnitIn ξ' s := by
    by_contra hn
    have : s ∈ closureIdeal ξ' R := ⟨hs, fun _ => ⟨hRξ' hs, hn⟩⟩
    exact ((hcl this).2 hRξ).2 hsu
  rw [div_eq_mul_inv]; exact mul_mem (hRξ' ha) hsu'.2.2

theorem eq_of_closureIdeal_eq {ξ' : Subalgebra k K} (hξ : ξ ∈ spec R) (hξ' : ξ' ∈ spec R) (hcl : closureIdeal ξ' R = closureIdeal ξ R) : ξ = ξ' :=
  le_antisymm (le_of_closureIdeal_subset hξ hξ' hcl.le) (le_of_closureIdeal_subset hξ' hξ hcl.ge)

theorem restrictResidue_mem_spanIn_residueImage (h : R ≤ ξ) (T : Set K) (hT : T ⊆ R) (T' : Set K')
    (hT' : ∀ t (ht : t ∈ R), t ∈ T → restrictResidue ρ h ⟨t, ht⟩ ∈ spanIn (residueImage ρ R) T') :
    ∀ x ∈ spanIn R T, ∃ hx : x ∈ R, restrictResidue ρ h ⟨x, hx⟩ ∈ spanIn (residueImage ρ R) T' := by
  intro x hx
  unfold spanIn at hx
  induction hx using Submodule.span_induction with
  | mem x hx => exact ⟨hT hx, hT' x _ hx⟩
  | zero => exact ⟨R.zero_mem, by rw [show (⟨0, R.zero_mem⟩ : R) = 0 from rfl, map_zero]; exact Submodule.zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨h1, e1⟩ := hx; obtain ⟨h2, e2⟩ := hy
    refine ⟨R.add_mem h1 h2, ?_⟩
    rw [show (⟨x + y, R.add_mem h1 h2⟩ : R) = ⟨x, h1⟩ + ⟨y, h2⟩ from rfl, map_add]
    exact Submodule.add_mem _ e1 e2
  | smul s x _ hx =>
    obtain ⟨h1, e1⟩ := hx
    have hm : s • x ∈ R := by rw [Subalgebra.smul_def]; exact R.mul_mem s.2 h1
    refine ⟨hm, ?_⟩
    rw [show (⟨s • x, hm⟩ : R) = s * ⟨x, h1⟩ from Subtype.ext (Subalgebra.smul_def s x), map_mul]
    have := Submodule.smul_mem (Submodule.span (residueImage ρ R) T') (⟨_, restrictResidue_mem_residueImage h s⟩ : residueImage ρ R) e1
    rwa [Subalgebra.smul_def] at this

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.TransverseCutProperties

end EssentiallyFiniteResidueImage

section ResiduePBasisLifts

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.TransverseCutProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.LiftsSncCoordinatesFromClosure
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {R ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'}

theorem prod_orderEmbOfFin {M : Type*} [CommMonoid M] {n : ℕ} (s : Finset (Fin n)) (f : Fin n → M) :
    ∏ j, f (s.orderEmbOfFin rfl j) = ∏ i ∈ s, f i := by
  conv_rhs => rw [← Finset.map_orderEmbOfFin_univ s rfl]
  rw [Finset.prod_map]
  rfl

theorem exists_orderEmbOfFin_eq {n : ℕ} (s : Finset (Fin n)) (i : Fin n) (hi : i ∈ s) :
    ∃ j, s.orderEmbOfFin rfl j = i := by
  have hmem : i ∈ Set.range (s.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]
    exact hi
  exact hmem

theorem isResiduePBasisLift_residueImage (hR : IsLocalSubalgebra R) (hρ : IsResidueMap ξ ρ) (h : R ≤ ξ) {d : ℕ} (WR : Fin d → R)
    (hres : IsResiduePBasisLift R (fun m => (WR m : K))) :
    IsResiduePBasisLift (residueImage ρ R) (fun m => restrictResidue ρ h (WR m)) :=
  Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.LiftsSncCoordinatesFromClosure.isResiduePBasisLift_residueImage hR hρ h WR hres
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.TransverseCutProperties

end ResiduePBasisLifts

section EssentiallyFiniteType

namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.TransverseCutProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem essFiniteType_of_mem_spec {A ξ : Subalgebra k K} (hA : A.FG) (hξ : ξ ∈ spec A) : Algebra.EssFiniteType k ξ := by
  have hB := subalgebraSpec_properties k
  have h : A ≤ ξ := (hB.spec_iff.1 hξ).2.1
  obtain ⟨p, _, -, -, hloc⟩ := hB.atPrime h hξ
  letI : Algebra A ξ := (Subalgebra.inclusion h).toRingHom.toAlgebra
  haveI : IsScalarTower k A ξ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).1 hA
  haveI : Algebra.EssFiniteType A ξ := Algebra.EssFiniteType.of_isLocalization ξ p.primeCompl
  exact Algebra.EssFiniteType.comp k A ξ

theorem essFiniteType_of_isResidueMap {R ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'} (hR : IsEssentiallyFiniteType R) (hξ : ξ ∈ spec R) (hρ : IsResidueMap ξ ρ) :
    Algebra.EssFiniteType k K' := by
  obtain ⟨A, hA, -, hRA⟩ := hR
  haveI := essFiniteType_of_mem_spec hA ((subalgebraSpec_properties k).trans hRA hξ)
  exact Algebra.EssFiniteType.of_surjective ρ hρ.1

theorem essFiniteType_of_isEssentiallyFiniteType {R : Subalgebra k K} (hR : IsEssentiallyFiniteType R) : Algebra.EssFiniteType k K := by
  obtain ⟨A, hA, hf, -⟩ := hR
  exact Desingularization.LogResolution.FFiniteRings.PDegree.essFiniteType_of_fg_of_isFractionSubalgebra hA hf
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.TransverseCutProperties

end EssentiallyFiniteType

section LogCoordinatesOfResidueImage

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.TransverseCutProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.LiftsSncCoordinatesFromClosure
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {R ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'}

theorem orderEmbOfFin_mem {n : ℕ} (s : Finset (Fin n)) (j : Fin s.card) : s.orderEmbOfFin rfl j ∈ s :=
  Finset.orderEmbOfFin_mem s rfl j

theorem trdeg_eq_and_exists_logCoordinates_residueImage [Desingularization.LogResolution.FFiniteCharPos k] (hS : RegularParameterProperties k) {πR : Set K} (C : LogCoordinates R πR) (hR : IsEssentiallyFiniteType R) (hsnc : IsSimpleNormalCrossings C)
    (hξ : ξ ∈ spec R) (hρ : IsResidueMap ξ ρ) (A : Finset (Fin C.r)) (B : Finset (Fin C.c))
    (hcl : closureIdeal ξ R = spanIn R ((fun i => (C.e i : K)) '' ↑A ∪ C.y '' ↑B))
    (hAu : ∀ i, i ∉ A → IsUnitIn ξ (C.e i)) (π' : Set K') (u : Fin C.r → ξ) (hu : ∀ i, (u i : K) = C.e i)
    (hrad : radicalIn (residueImage ρ R) π' = radicalIn (residueImage ρ R) {∏ i ∈ Aᶜ, ρ (u i)}) :
    Algebra.trdeg k K = (A.card + B.card : ℕ) + Algebra.trdeg k K' ∧
    ∃ (C' : LogCoordinates (residueImage ρ R) π') (σ : Fin C'.r → Fin C.r), IsSimpleNormalCrossings C' ∧ Function.Injective σ ∧
      Set.range σ = ↑Aᶜ ∧ ∀ j, (C'.e j : K') = ρ (u (σ j)) := by
  have hRξ : R ≤ ξ := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.le_of_mem_spec hξ
  have hRl : IsLocalSubalgebra R := isLocalSubalgebra_of_isEssentiallyFiniteType hR
  obtain ⟨he, hy, hW, hmax, -⟩ := hS.mem C hR hsnc
  obtain ⟨ξ₀, hξ₀, hcl₀, -, -, htr⟩ := hS.face C hR hsnc A B
  have heq : ξ = ξ₀ := eq_of_closureIdeal_eq hξ hξ₀ (hcl₀.trans hcl.symm)
  subst heq
  have htr' := htr K' ρ hρ
  refine ⟨htr', ?_⟩
  have hAc : A.card ≤ C.r := by simpa using A.card_le_univ
  have hBc : B.card ≤ C.c := by simpa using B.card_le_univ
  let eR : Fin C.r → R := fun i => ⟨C.e i, (he i).1⟩
  let yR : Fin C.c → R := fun l => ⟨C.y l, (hy l).1⟩
  let WR : Fin C.d → R := fun m => ⟨C.W m, hW m⟩
  have hρe : ∀ i, restrictResidue ρ hRξ (eR i) = ρ (u i) := fun i => by
    rw [restrictResidue_apply]; congr 1; exact Subtype.ext (hu i).symm
  have hne : ∀ j, ρ (u (Aᶜ.orderEmbOfFin rfl j)) ≠ 0 := fun j =>
    map_ne_zero_of_isUnitIn hρ _ (by rw [hu]; exact hAu _ (Finset.mem_compl.1 (orderEmbOfFin_mem Aᶜ j)))
  let e' : Fin Aᶜ.card → K'ˣ := fun j => Units.mk0 _ (hne j)
  let y' : Fin Bᶜ.card → K' := fun l => restrictResidue ρ hRξ (yR (Bᶜ.orderEmbOfFin rfl l))
  have hresS := isResiduePBasisLift_residueImage (ρ := ρ) hRl hρ hRξ WR C.res
  have hmaxS : nonUnitsIn (residueImage ρ R) = spanIn (residueImage ρ R) (Set.range (fun j => (e' j : K')) ∪ Set.range y') := by
    apply Set.Subset.antisymm
    · intro z hz
      obtain ⟨g, rfl⟩ := (mem_residueImage_iff hRξ).1 hz.1
      have hg := mem_nonUnitsIn_of_restrictResidue_mem hρ hRξ g hz
      rw [hmax] at hg
      have hT : Set.range (fun i => (C.e i : K)) ∪ Set.range C.y ⊆ R := by
        rintro _ (⟨i, rfl⟩ | ⟨l, rfl⟩)
        exacts [(he i).1, (hy l).1]
      refine (restrictResidue_mem_spanIn_residueImage (ρ := ρ) hRξ _ hT (Set.range (fun j => (e' j : K')) ∪ Set.range y') ?_ _ hg).2
      · rintro t ht (⟨i, rfl⟩ | ⟨l, rfl⟩)
        · by_cases hi : i ∈ A
          · have hc : (C.e i : K) ∈ closureIdeal ξ R := by
              rw [hcl]; exact Submodule.subset_span (Or.inl ⟨i, hi, rfl⟩)
            have : restrictResidue ρ hRξ ⟨C.e i, ht⟩ = 0 := (restrictResidue_eq_zero_iff hρ hRξ _).2 ((mem_closureIdeal_iff hRξ).1 hc).2
            rw [this]; exact Submodule.zero_mem _
          · obtain ⟨j, hj⟩ := exists_orderEmbOfFin_eq Aᶜ i (Finset.mem_compl.2 hi)
            apply Submodule.subset_span; left; refine ⟨j, ?_⟩
            show ρ (u (Aᶜ.orderEmbOfFin rfl j)) = _
            rw [hj, ← hρe]
        · by_cases hl : l ∈ B
          · have hc : C.y l ∈ closureIdeal ξ R := by
              rw [hcl]; exact Submodule.subset_span (Or.inr ⟨l, hl, rfl⟩)
            have : restrictResidue ρ hRξ ⟨C.y l, ht⟩ = 0 := (restrictResidue_eq_zero_iff hρ hRξ _).2 ((mem_closureIdeal_iff hRξ).1 hc).2
            rw [this]; exact Submodule.zero_mem _
          · obtain ⟨j, hj⟩ := exists_orderEmbOfFin_eq Bᶜ l (Finset.mem_compl.2 hl)
            apply Submodule.subset_span; right; refine ⟨j, ?_⟩
            show restrictResidue ρ hRξ (yR (Bᶜ.orderEmbOfFin rfl j)) = _
            simp only [yR, hj]
    · apply spanIn_subset_nonUnitsIn (isLocalSubalgebra_residueImage hRl hρ hRξ)
      rintro _ (⟨j, rfl⟩ | ⟨l, rfl⟩)
      · show ρ (u (Aᶜ.orderEmbOfFin rfl j)) ∈ _
        rw [← hρe]; exact restrictResidue_mem_nonUnitsIn hRl hρ hRξ _ (he _)
      · exact restrictResidue_mem_nonUnitsIn hRl hρ hRξ _ (hy _)
  have hdimS : HasPDegree (ringExpChar K') K' (Aᶜ.card + Bᶜ.card + C.d) := by
    haveI := essFiniteType_of_isEssentiallyFiniteType hR
    haveI := essFiniteType_of_isResidueMap hR hξ hρ
    have hc : A.card + B.card + (Aᶜ.card + Bᶜ.card + C.d) = C.r + C.c + C.d := by
      rw [Finset.card_compl, Finset.card_compl, Fintype.card_fin, Fintype.card_fin]; omega
    have h1 : HasPDegree (ringExpChar K) K (A.card + B.card + (Aᶜ.card + Bᶜ.card + C.d)) := by
      rw [hc]; exact C.dim
    exact ((Desingularization.LogResolution.FFiniteRings.PDegree.pDegreeEqTrdegAddPDegree k).hasPDegree_add_iff_of_trdeg_eq_add htr').1 h1
  have hradS : radicalIn (residueImage ρ R) π' = radicalIn (residueImage ρ R) {∏ j, (e' j : K')} := by
    rw [hrad]; congr 2
    simp only [e', Units.val_mk0]
    rw [prod_orderEmbOfFin Aᶜ (fun i => ρ (u i))]
  obtain ⟨C', hC', h1, h2, hCe, -⟩ := exists_logCoordinates_isSimpleNormalCrossings (R := residueImage ρ R) e' y' (fun m => restrictResidue ρ hRξ (WR m)) hmaxS hresS
    hdimS hradS
  refine ⟨C', fun j => Aᶜ.orderEmbOfFin rfl (Fin.cast h1 j), hC', ?_, ?_, ?_⟩
  · intro a b hab
    exact Fin.cast_injective h1 ((Aᶜ.orderEmbOfFin rfl).injective hab)
  · ext i; constructor
    · rintro ⟨j, rfl⟩; exact orderEmbOfFin_mem Aᶜ _
    · intro hi
      obtain ⟨j, hj⟩ := exists_orderEmbOfFin_eq Aᶜ i hi
      exact ⟨Fin.cast h1.symm j, by simp [hj]⟩
  · intro j; rw [hCe j]; rfl
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.TransverseCutProperties

end LogCoordinatesOfResidueImage

section ExtendByZero

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.TransverseCutProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.LiftsSncCoordinatesFromClosure
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {ξ : Subalgebra k K}

noncomputable def extendByZero (ρ : ξ →ₐ[k] K') (f : K) : K' := by
  classical exact if h : f ∈ ξ then ρ ⟨f, h⟩ else 0

variable {ρ : ξ →ₐ[k] K'}

theorem extendByZero_of_mem {f : K} (h : f ∈ ξ) : extendByZero ρ f = ρ ⟨f, h⟩ := by
  unfold extendByZero
  simp [h]

theorem extendByZero_add {f g : K} (hf : f ∈ ξ) (hg : g ∈ ξ) : extendByZero ρ (f + g) = extendByZero ρ f + extendByZero ρ g := by
  rw [extendByZero_of_mem hf, extendByZero_of_mem hg, extendByZero_of_mem (ξ.add_mem hf hg), ← map_add]
  rfl

theorem extendByZero_mul {f g : K} (hf : f ∈ ξ) (hg : g ∈ ξ) : extendByZero ρ (f * g) = extendByZero ρ f * extendByZero ρ g := by
  rw [extendByZero_of_mem hf, extendByZero_of_mem hg, extendByZero_of_mem (ξ.mul_mem hf hg), ← map_mul]
  rfl

theorem extendByZero_sum {n : ℕ} (f : Fin n → K) (hf : ∀ l, f l ∈ ξ) : extendByZero ρ (∑ l, f l) = ∑ l, extendByZero ρ (f l) := by
  have key : ∀ s : Finset (Fin n),
      extendByZero ρ (∑ l ∈ s, f l) = ∑ l ∈ s, extendByZero ρ (f l) ∧ (∑ l ∈ s, f l) ∈ ξ := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact ⟨by rw [extendByZero_of_mem ξ.zero_mem]; exact map_zero ρ, ξ.zero_mem⟩
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact ⟨by rw [extendByZero_add (hf a) ih.2, ih.1], ξ.add_mem (hf a) ih.2⟩
  exact (key Finset.univ).1

theorem extendByZero_eq_zero_of_mem_nonUnitsIn (hρ : IsResidueMap ξ ρ) {f : K} (hf : f ∈ nonUnitsIn ξ) : extendByZero ρ f = 0 := by
  rw [extendByZero_of_mem hf.1]
  exact (hρ.2 _).2 hf.2

theorem extendByZero_add_of_mem_nonUnitsIn (hξl : IsLocalSubalgebra ξ) (hρ : IsResidueMap ξ ρ) {f g : K} (hf : f ∈ ξ) (hg : g ∈ nonUnitsIn ξ) :
    extendByZero ρ (f + g) = extendByZero ρ f := by
  rw [extendByZero_add hf hg.1, extendByZero_eq_zero_of_mem_nonUnitsIn hρ hg, add_zero]

theorem extendByZero_one : extendByZero ρ (1 : K) = 1 := by
  rw [extendByZero_of_mem ξ.one_mem]
  exact map_one ρ

theorem extendByZero_eq_zero_iff (hρ : IsResidueMap ξ ρ) {f : K} (hf : f ∈ ξ) : extendByZero ρ f = 0 ↔ f ∈ nonUnitsIn ξ := by
  rw [extendByZero_of_mem hf, hρ.2]
  exact ⟨fun h => ⟨hf, h⟩, fun h => h.2⟩

theorem derivation_mem_nonUnitsIn_of_mem_sq (hξl : IsLocalSubalgebra ξ) (D : Derivation (Desingularization.LogResolution.primeSubfield k) K K) (hD : ∀ g ∈ ξ, D g ∈ ξ) {f : K}
    (hf : f ∈ ((Submodule.span ξ (nonUnitsIn ξ) * Submodule.span ξ (nonUnitsIn ξ) : Submodule ξ K) : Set K)) :
    D f ∈ nonUnitsIn ξ := by
  have hsp : ∀ x, x ∈ Submodule.span ξ (nonUnitsIn ξ) → x ∈ nonUnitsIn ξ := fun x hx => by
    rw [← Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.spanIn_nonUnitsIn_eq_self hξl]
    exact hx
  refine Submodule.mul_induction_on (C := fun f => D f ∈ nonUnitsIn ξ) hf ?_ ?_
  · intro m hm n hn
    have hm' := hsp m hm
    have hn' := hsp n hn
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    refine add_mem_nonUnitsIn hξl ?_ ?_
    · rw [mul_comm]
      exact mul_mem_nonUnitsIn hξl (hD n hn'.1) hm'
    · rw [mul_comm]
      exact mul_mem_nonUnitsIn hξl (hD m hm'.1) hn'
  · intro x y hx hy
    rw [map_add]
    exact add_mem_nonUnitsIn hξl hx hy

theorem extendByZero_derivation_sum (hξl : IsLocalSubalgebra ξ) (hρ : IsResidueMap ξ ρ) (D : Derivation (Desingularization.LogResolution.primeSubfield k) K K)
    (hD : ∀ g ∈ ξ, D g ∈ ξ) {n : ℕ}
    (a w : Fin n → K) (ha : ∀ l, a l ∈ ξ) (hw : ∀ l, w l ∈ nonUnitsIn ξ) :
    extendByZero ρ (D (∑ l, a l * w l)) = ∑ l, extendByZero ρ (a l) * extendByZero ρ (D (w l)) := by
  have e : D (∑ l, a l * w l) = ∑ l, a l * D (w l) + ∑ l, w l * D (a l) := by
    rw [map_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l _
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  have h1 : ∀ l, a l * D (w l) ∈ ξ := fun l => ξ.mul_mem (ha l) (hD _ (hw l).1)
  have h2 : ∑ l, w l * D (a l) ∈ nonUnitsIn ξ := by
    have : ∀ s : Finset (Fin n), ∑ l ∈ s, w l * D (a l) ∈ nonUnitsIn ξ := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        exact ⟨ξ.zero_mem, fun h => h.2.1 rfl⟩
      | insert b s hb ih =>
        rw [Finset.sum_insert hb]
        refine add_mem_nonUnitsIn hξl ?_ ih
        rw [mul_comm]
        exact mul_mem_nonUnitsIn hξl (hD _ (ha b)) (hw b)
    exact this _
  have hs1 : (∑ l, a l * D (w l)) ∈ ξ := ξ.sum_mem fun l _ => h1 l
  rw [e, extendByZero_add_of_mem_nonUnitsIn hξl hρ hs1 h2, extendByZero_sum _ h1]
  apply Finset.sum_congr rfl
  intro l _
  rw [extendByZero_mul (ha l) (hD _ (hw l).1)]

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.TransverseCutProperties

end ExtendByZero

section MinimalGeneratorsByDerivations

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.TransverseCutProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.LiftsSncCoordinatesFromClosure
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {R ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'}

theorem extendByZero_zero : extendByZero ρ (0 : K) = 0 := by rw [extendByZero_of_mem ξ.zero_mem]; exact map_zero ρ

theorem isMinimalGenerators_of_derivation (hξl : IsLocalSubalgebra ξ) (hρ : IsResidueMap ξ ρ) {n : ℕ} (z z0 : Fin n → K) (D : Fin n → Derivation (Desingularization.LogResolution.primeSubfield k) K K)
    (hz : nonUnitsIn ξ = spanIn ξ (Set.range z)) (hz0 : ∀ j, z0 j ∈ nonUnitsIn ξ) (hD : ∀ m, ∀ g ∈ ξ, D m g ∈ ξ)
    (hDz : ∀ m j, D m (z0 j) = if m = j then 1 else 0) : IsMinimalGenerators ξ z := by
  refine ⟨hz, fun g hg hsq l => ?_⟩
  have hzN : ∀ l, z l ∈ nonUnitsIn ξ := fun l => by rw [hz]; exact Submodule.subset_span ⟨l, rfl⟩
  let v : Fin n → (Fin n → K') := fun l m => extendByZero ρ (D m (z l))
  have hspan : ⊤ ≤ Submodule.span K' (Set.range v) := by
    rw [← (Pi.basisFun K' (Fin n)).span_eq, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have hj : z0 j ∈ Submodule.span ξ (Set.range z) := by
      have := hz0 j; rw [hz] at this; exact this
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ξ).1 hj
    have hc' : z0 j = ∑ l, (c l : K) * z l := by
      rw [← hc]; apply Finset.sum_congr rfl; intro l _; rw [Subalgebra.smul_def, smul_eq_mul]
    have : (Pi.basisFun K' (Fin n)) j = ∑ l, extendByZero ρ (c l : K) • v l := by
      ext m
      simp only [Pi.basisFun_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v]
      rw [← extendByZero_derivation_sum hξl hρ (D m) (hD m) (fun l => (c l : K)) z (fun l => (c l).2) hzN, ← hc', hDz]
      by_cases h : m = j
      · subst h; simp [extendByZero_one]
      · simp [h, extendByZero_zero]
    rw [this]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  have hli : LinearIndependent K' v := linearIndependent_of_top_le_span_of_card_eq_finrank hspan (by simp)
  have hsum : ∑ l, extendByZero ρ (g l) • v l = 0 := by
    ext m
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, v]
    rw [← extendByZero_derivation_sum hξl hρ (D m) (hD m) g z hg hzN]
    exact extendByZero_eq_zero_of_mem_nonUnitsIn hρ (derivation_mem_nonUnitsIn_of_mem_sq hξl (D m) (hD m) hsq)
  have := Fintype.linearIndependent_iff.1 hli _ hsum l
  exact (extendByZero_eq_zero_iff hρ (hg l)).1 this

theorem derivation_mem_of_mem_spec (hξ : ξ ∈ spec R) (D : Derivation (Desingularization.LogResolution.primeSubfield k) K K) (hDR : ∀ g ∈ R, D g ∈ R) : ∀ g ∈ ξ, D g ∈ ξ := by
  have hRξ : R ≤ ξ := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.le_of_mem_spec hξ
  intro g hg
  obtain ⟨a, ha, s, hs, hsu, rfl⟩ := (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.mem_spec_iff.1 hξ).2.2 g hg
  have hs0 : s ≠ 0 := hsu.2.1
  have e : D (a / s) = s⁻¹ * (D a - a / s * D s) := by
    have h1 : a = a / s * s := by rw [div_mul_cancel₀ _ hs0]
    have h2 : D a = a / s * D s + s * D (a / s) := by
      conv_lhs => rw [h1]
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    rw [h2]; field_simp; ring
  rw [e]
  exact ξ.mul_mem hsu.2.2 (ξ.sub_mem (hRξ (hDR a ha)) (ξ.mul_mem hg (hRξ (hDR s hs))))

theorem range_append {m n : ℕ} (x : Fin m → K) (y : Fin n → K) :
    Set.range (Fin.append x y) = Set.range x ∪ Set.range y := by
  ext w; constructor
  · rintro ⟨j, rfl⟩
    induction j using Fin.addCases with
    | left i => left; exact ⟨i, by simp⟩
    | right l => right; exact ⟨l, by simp⟩
  · rintro (⟨i, rfl⟩ | ⟨l, rfl⟩)
    · exact ⟨Fin.castAdd n i, by simp⟩
    · exact ⟨Fin.natAdd m l, by simp⟩
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.TransverseCutProperties

end MinimalGeneratorsByDerivations

section MinimalGeneratorsAppend

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.TransverseCutProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.LiftsSncCoordinatesFromClosure
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {R ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'}

theorem isMinimalGenerators_append_of_closureIdeal (hS : RegularParameterProperties k) {πR : Set K} (C : LogCoordinates R πR) (hR : IsEssentiallyFiniteType R) (hsnc : IsSimpleNormalCrossings C)
    (hξ : ξ ∈ spec R) (hρ : IsResidueMap ξ ρ) {c : ℕ} (b : Fin c ↪ Fin C.c)
    (hcl : closureIdeal ξ R = spanIn R (Set.range (fun i => (C.e i : K)) ∪ Set.range (fun l => C.y (b l))))
    (x : Fin C.r → K) (y : Fin c → K) (hgen : nonUnitsIn ξ = spanIn ξ (Set.range x ∪ Set.range y)) :
    IsMinimalGenerators ξ (Fin.append x y) := by
  have hRξ : R ≤ ξ := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.le_of_mem_spec hξ
  have hξl : IsLocalSubalgebra ξ := (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.mem_spec_iff.1 hξ).1
  obtain ⟨D, hD⟩ := hS.coord C hR hsnc
  obtain ⟨-, hDR, hDt, -⟩ := hD
  let P : Fin (C.r + c) → Fin (C.r + C.c + C.d) :=
    Fin.append (fun i => Fin.castAdd C.d (Fin.castAdd C.c i))
      (fun l => Fin.castAdd C.d (Fin.natAdd C.r (b l)))
  have hP : Function.Injective P := by
    rw [Fin.append_injective_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro i j h
      simpa using h
    · intro i j h
      exact b.injective (by simpa using h)
    · intro i l h
      have := congrArg Fin.val h
      simp at this
      omega
  let z0 : Fin (C.r + c) → K := Fin.append (fun i => (C.e i : K)) (fun l => C.y (b l))
  have ht : ∀ j, Fin.append (Fin.append (fun i => (C.e i : K)) C.y) C.W (P j) = z0 j := by
    intro j
    induction j using Fin.addCases with
    | left i => simp [P, z0]
    | right l => simp [P, z0]
  apply isMinimalGenerators_of_derivation hξl hρ _ z0 (fun m => D (P m))
  · rw [range_append]
    exact hgen
  · intro j
    have : z0 j ∈ closureIdeal ξ R := by
      rw [hcl, ← range_append]
      exact Submodule.subset_span ⟨j, rfl⟩
    exact ((mem_closureIdeal_iff hRξ).1 this).2
  · intro m
    exact derivation_mem_of_mem_spec hξ _ (hDR (P m))
  · intro m j
    rw [← ht, hDt]
    simp only [hP.eq_iff]

theorem isUnitIn_prod {S : Subalgebra k K} {ι : Type*} (s : Finset ι) (f : ι → K)
    (h : ∀ i ∈ s, IsUnitIn S (f i)) :
    IsUnitIn S (∏ i ∈ s, f i) :=
  Finset.prod_induction f (IsUnitIn S) (fun _ _ => Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.IsUnitIn.mul)
    (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.isUnitIn_one S) h

theorem isUnitIn_pow {S : Subalgebra k K} {x : K} (hx : IsUnitIn S x) (n : ℕ) : IsUnitIn S (x ^ n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    exact Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.IsUnitIn.mul ih hx

theorem isUnitIn_zpow {S : Subalgebra k K} {x : K} (hx : IsUnitIn S x) (n : ℤ) : IsUnitIn S (x ^ n) := by
  cases n with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast]
    exact isUnitIn_pow hx n
  | negSucc n =>
    rw [zpow_negSucc]
    exact Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.IsUnitIn.inv (isUnitIn_pow hx _)

theorem isUnitIn_of_pow {S : Subalgebra k K} {x : K} (hx : x ∈ S) {n : ℕ} (hn : 0 < n)
    (h : IsUnitIn S (x ^ n)) : IsUnitIn S x := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [pow_succ, mul_comm] at h
  exact Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.IsUnitIn.of_mul_left h hx (S.pow_mem hx m)

theorem isUnitIn_of_zpow {S : Subalgebra k K} {x : K} (hx : x ∈ S) {n : ℤ} (hn : n ≠ 0)
    (h : IsUnitIn S (x ^ n)) : IsUnitIn S x := by
  rcases lt_or_gt_of_ne hn with hn | hn
  · have e : x ^ n = ((x ^ (-n).toNat) : K)⁻¹ := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_neg, inv_inv]
    rw [e] at h
    have := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.IsUnitIn.inv h
    rw [inv_inv] at this
    exact isUnitIn_of_pow hx (by omega) this
  · have e : x ^ n = x ^ n.toNat := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
    rw [e] at h
    exact isUnitIn_of_pow hx (by omega) h

theorem isUnitIn_of_mul_isUnitIn {S : Subalgebra k K} {x y : K} (hxy : IsUnitIn S (x * y)) (hy : IsUnitIn S y) :
    IsUnitIn S x := by
  have : x = x * y * y⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hy.2.1, mul_one]
  rw [this]
  exact Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.IsUnitIn.mul hxy (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.IsUnitIn.inv hy)

theorem spanIn_subset_closureIdeal (hξ : ξ ∈ spec R) {T : Set K} (hT : T ⊆ closureIdeal ξ R) : spanIn R T ⊆ closureIdeal ξ R := by
  have hRξ : R ≤ ξ := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.le_of_mem_spec hξ
  have hξl : IsLocalSubalgebra ξ := (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.mem_spec_iff.1 hξ).1
  intro f hf
  unfold spanIn at hf
  induction hf using Submodule.span_induction with
  | mem x hx => exact hT hx
  | zero => exact (mem_closureIdeal_iff hRξ).2 ⟨R.zero_mem, ξ.zero_mem, fun h => h.2.1 rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨hx1, hx2⟩ := (mem_closureIdeal_iff hRξ).1 hx
    obtain ⟨hy1, hy2⟩ := (mem_closureIdeal_iff hRξ).1 hy
    exact (mem_closureIdeal_iff hRξ).2 ⟨R.add_mem hx1 hy1, add_mem_nonUnitsIn hξl hx2 hy2⟩
  | smul s x _ hx =>
    obtain ⟨hx1, hx2⟩ := (mem_closureIdeal_iff hRξ).1 hx
    rw [Subalgebra.smul_def]
    exact (mem_closureIdeal_iff hRξ).2 ⟨R.mul_mem s.2 hx1, mul_mem_nonUnitsIn hξl (hRξ s.2) hx2⟩
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.TransverseCutProperties

end MinimalGeneratorsAppend

section QuotientsOfMonomials

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.TransverseCutProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.LiftsSncCoordinatesFromClosure
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
variable {R ξ : Subalgebra k K}

theorem isUnitIn_div_monomials_of_mem_spec (hS : RegularParameterProperties k) {π : IdealSheaf k K} (C : LogCoordinates R (π R)) (hR : IsEssentiallyFiniteType R) (hsnc : IsSimpleNormalCrossings C)
    (hξ : ξ ∈ spec R) (hcl : ∀ i, (C.e i : K) ∈ closureIdeal ξ R) :
    ∀ a ∈ monomials π R, ∀ b ∈ monomials π R, IsUnitIn ξ (a / b) → IsUnitIn R (a / b) := by
  intro a ha b hb hab
  have hRξ : R ≤ ξ := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.le_of_mem_spec hξ
  obtain ⟨α, hα⟩ := hS.mono C hR hsnc a ha.1 ha.2.1 ha.2.2
  obtain ⟨β, hβ⟩ := hS.mono C hR hsnc b hb.1 hb.2.1 hb.2.2
  have he0 : ∀ i, (C.e i : K) ≠ 0 := fun i => (C.e i).ne_zero
  have hEa0 : (∏ i, (C.e i : K) ^ α i) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (he0 i)
  have hEb0 : (∏ i, (C.e i : K) ^ β i) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (he0 i)
  have hEE : IsUnitIn ξ ((∏ i, (C.e i : K) ^ α i) / ∏ i, (C.e i : K) ^ β i) := by
    have e : (∏ i, (C.e i : K) ^ α i) / (∏ i, (C.e i : K) ^ β i) =
        (a / b) * (b / ∏ i, (C.e i : K) ^ β i) * (a / ∏ i, (C.e i : K) ^ α i)⁻¹ := by
      field_simp [ha.2.1, hb.2.1]
    rw [e]
    exact Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.IsUnitIn.mul (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.IsUnitIn.mul hab (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.IsUnitIn.mono hRξ hβ))
      (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.IsUnitIn.inv (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.IsUnitIn.mono hRξ hα))
  have hδ : ∀ i, α i = β i := by
    intro i
    by_contra hne
    obtain ⟨ξi, hξi, hcli, hui, -, -⟩ := hS.face C hR hsnc {i} ∅
    have hRξi : R ≤ ξi := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.le_of_mem_spec hξi
    have hle : ξ ≤ ξi := by
      apply le_of_closureIdeal_subset hξ hξi
      rw [hcli]
      apply spanIn_subset_closureIdeal hξ
      rintro _ (⟨j, hj, rfl⟩ | ⟨l, hl, -⟩)
      · simp at hj
        subst hj
        exact hcl _
      · simp at hl
    have h1 : IsUnitIn ξi ((∏ i, (C.e i : K) ^ α i) / ∏ i, (C.e i : K) ^ β i) :=
      Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.IsUnitIn.mono hle hEE
    have e2 : (∏ i, (C.e i : K) ^ α i) / (∏ i, (C.e i : K) ^ β i) =
        ∏ j, (C.e j : K) ^ ((α j : ℤ) - β j) := by
      rw [← Finset.prod_div_distrib]
      apply Finset.prod_congr rfl
      intro j _
      rw [zpow_sub₀ (he0 j), zpow_natCast, zpow_natCast]
    rw [e2, Fintype.prod_eq_mul_prod_compl i] at h1
    have h2 : IsUnitIn ξi (∏ j ∈ {i}ᶜ, (C.e j : K) ^ ((α j : ℤ) - β j)) :=
      isUnitIn_prod _ _ fun j hj => isUnitIn_zpow (hui j (Finset.mem_compl.1 hj)) _
    have h3 := isUnitIn_of_mul_isUnitIn h1 h2
    have h4 : IsUnitIn ξi (C.e i) := isUnitIn_of_zpow (hRξi (hcl i).1) (by omega) h3
    have h5 : (C.e i : K) ∈ closureIdeal ξi R := by
      rw [hcli]
      exact Submodule.subset_span (Or.inl ⟨i, by simp, rfl⟩)
    exact ((mem_closureIdeal_iff hRξi).1 h5).2.2 h4
  have hEq : (∏ i, (C.e i : K) ^ α i) = ∏ i, (C.e i : K) ^ β i := by
    apply Finset.prod_congr rfl
    intro i _
    rw [hδ i]
  have e : a / b = (a / ∏ i, (C.e i : K) ^ α i) / (b / ∏ i, (C.e i : K) ^ β i) := by
    rw [hEq]
    field_simp
  rw [e, div_eq_mul_inv]
  exact Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.IsUnitIn.mul hα (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LocalSubalgebras.IsUnitIn.inv hβ)
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.TransverseCutProperties

end QuotientsOfMonomials
