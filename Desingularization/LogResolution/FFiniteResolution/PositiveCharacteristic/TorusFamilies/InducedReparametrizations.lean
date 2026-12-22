module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.BotSubalgebraHom
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.BallTranslation
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CompositionExpansion

@[expose] public section

section InducedSeriesMaps

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.InducedPresentationProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

def IsInducedSeriesMap (ξ : Subalgebra k K) (ρ : ξ →ₐ[k] K') {σ : Type} (τ : K → MvPowerSeries σ K)
    (τ' : K' → MvPowerSeries σ K') : Prop :=
  ∀ f : ξ, ∀ d, ∃ hf : coeff d (τ f) ∈ ξ, coeff d (τ' (ρ f)) = ρ ⟨_, hf⟩

theorem map_val_injective (ξ : Subalgebra k K) (σ : Type) :
    Function.Injective (map (σ := σ) ξ.val.toRingHom) := by
  intro F G h
  ext d
  have := congrArg (coeff d) h
  simp only [coeff_map] at this
  exact this

def liftCoeffs {ξ : Subalgebra k K} {σ : Type} {F : MvPowerSeries σ K} (hF : HasCoeffsIn (ξ : Set K) F) :
    MvPowerSeries σ ξ :=
  fun d => ⟨coeff d F, hF d⟩

theorem coeff_liftCoeffs {ξ : Subalgebra k K} {σ : Type} {F : MvPowerSeries σ K} (hF : HasCoeffsIn (ξ : Set K) F) (d) :
    coeff d (liftCoeffs hF) = ⟨coeff d F, hF d⟩ := rfl

theorem map_liftCoeffs {ξ : Subalgebra k K} {σ : Type} {F : MvPowerSeries σ K} (hF : HasCoeffsIn (ξ : Set K) F) :
    map ξ.val.toRingHom (liftCoeffs hF) = F := by
  ext d
  rw [coeff_map]
  rfl

theorem liftCoeffs_eq_of_map_eq {ξ : Subalgebra k K} {σ : Type} {F : MvPowerSeries σ K} (hF : HasCoeffsIn (ξ : Set K) F)
    {G : MvPowerSeries σ ξ} (h : map ξ.val.toRingHom G = F) : liftCoeffs hF = G :=
  map_val_injective ξ σ (by rw [map_liftCoeffs, h])

theorem hasCoeffsIn_map_val {ξ : Subalgebra k K} {σ : Type} (G : MvPowerSeries σ ξ) :
    HasCoeffsIn (ξ : Set K) (map ξ.val.toRingHom G) := by
  intro d
  rw [coeff_map]
  exact (coeff d G).2

theorem IsInducedSeriesMap.hasCoeffsIn {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'} {σ : Type} {τ : K → MvPowerSeries σ K}
    {τ' : K' → MvPowerSeries σ K'} (h : IsInducedSeriesMap ξ ρ τ τ') (f : ξ) : HasCoeffsIn (ξ : Set K) (τ f) :=
  fun d => (h f d).1

theorem IsInducedSeriesMap.apply_eq_map_liftCoeffs {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'} {σ : Type} {τ : K → MvPowerSeries σ K}
    {τ' : K' → MvPowerSeries σ K'} (h : IsInducedSeriesMap ξ ρ τ τ') (f : ξ) :
    τ' (ρ f) = map ρ.toRingHom (liftCoeffs (h.hasCoeffsIn f)) := by
  ext d
  rw [coeff_map, (h f d).2]
  rfl

theorem IsInducedSeriesMap.exists_mvPowerSeries_map_eq {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'} {σ : Type} {τ : K → MvPowerSeries σ K}
    {τ' : K' → MvPowerSeries σ K'} (h : IsInducedSeriesMap ξ ρ τ τ') (f : ξ) :
    ∃ G : MvPowerSeries σ ξ, map ξ.val.toRingHom G = τ f ∧ map ρ.toRingHom G = τ' (ρ f) :=
  ⟨liftCoeffs (h.hasCoeffsIn f), map_liftCoeffs _, (h.apply_eq_map_liftCoeffs f).symm⟩

theorem isInducedSeriesMap_of_exists {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'} {σ : Type} {τ : K → MvPowerSeries σ K}
    {τ' : K' → MvPowerSeries σ K'}
    (h : ∀ f : ξ, ∃ G : MvPowerSeries σ ξ, map ξ.val.toRingHom G = τ f ∧ map ρ.toRingHom G = τ' (ρ f)) :
    IsInducedSeriesMap ξ ρ τ τ' := by
  intro f d
  obtain ⟨G, h1, h2⟩ := h f
  have hc : coeff d (τ f) ∈ ξ := by rw [← h1]; exact hasCoeffsIn_map_val G d
  refine ⟨hc, ?_⟩
  rw [← h2, coeff_map]
  have : coeff d G = ⟨_, hc⟩ := Subtype.ext (by show _ = coeff d (τ f); rw [← h1, coeff_map]; rfl)
  rw [this]
  rfl

theorem IsInducedSeriesMap.compExpansion {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'} {σ₁ σ₂ : Type} {τ₁ : K → MvPowerSeries σ₁ K}
    {τ₁' : K' → MvPowerSeries σ₁ K'} {τ₂ : K → MvPowerSeries σ₂ K} {τ₂' : K' → MvPowerSeries σ₂ K'}
    (h1 : IsInducedSeriesMap ξ ρ τ₁ τ₁') (h2 : IsInducedSeriesMap ξ ρ τ₂ τ₂') : IsInducedSeriesMap ξ ρ (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.compExpansion τ₁ τ₂) (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.compExpansion τ₁' τ₂') := by
  intro f d
  obtain ⟨hc2, e2⟩ := h2 f (Finsupp.sumFinsuppEquivProdFinsupp d).2
  obtain ⟨hc1, e1⟩ := h1 ⟨_, hc2⟩ (Finsupp.sumFinsuppEquivProdFinsupp d).1
  refine ⟨hc1, ?_⟩
  show coeff _ (τ₁' (coeff _ (τ₂' (ρ f)))) = _
  rw [e2, e1]
  rfl

theorem map_subst_of_constantCoeff_eq_zero {ξ : Subalgebra k K} {S : Type u} [CommRing S] (φ : ξ →+* S) {σ τ : Type} [Finite σ]
    (c : σ → MvPowerSeries τ ξ) (hc : ∀ i, constantCoeff (c i) = 0) (G : MvPowerSeries σ ξ) :
    map φ (subst c G) = subst (fun i => map φ (c i)) (map φ G) :=
  map_subst (hasSubst_of_constantCoeff_zero hc) G

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.InducedPresentationProperties

end InducedSeriesMaps

section InducedAlgebraMaps

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.InducedPresentationProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem inducesPresentation_mk_iff {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'} {N : ℕ} {τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin N) K}
    {i0 : ∀ f, constantCoeff (τ f) = f} {T : K} {ε : Fin N → Bool} {fT : τ T = C T}
    {τ' : K' →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin N) K'} {i0' : ∀ f, constantCoeff (τ' f) = f} {T' : K'}
    {ε' : Fin N → Bool} {fT' : τ' T' = C T'} :
    InducesPresentation ξ ρ ⟨N, τ, i0, T, ε, fT⟩ ⟨N, τ', i0', T', ε', fT'⟩ ↔
      (∀ a, ε' a = ε a) ∧ (∃ hT : T ∈ ξ, T' = ρ ⟨T, hT⟩) ∧ IsInducedSeriesMap ξ ρ τ τ' := by
  have key : ∀ (h : N = N) (d : Fin N →₀ ℕ), Finsupp.equivMapDomain (finCongr h) d = d := by
    intro h d; ext a; simp
  constructor
  · rintro ⟨h, h1, h2, h3⟩
    refine ⟨fun a => by simpa using h1 a, h2, fun f d => ?_⟩
    obtain ⟨hf, e⟩ := h3 f d
    have hc : coeff d (τ f) ∈ ξ := by simpa only [key] using hf
    refine ⟨hc, ?_⟩
    rw [e]
    exact congrArg ρ (Subtype.ext (congrArg (fun d => coeff d (τ (f : K))) (key h d)))
  · rintro ⟨h1, h2, h3⟩
    refine ⟨rfl, fun a => by simpa using h1 a, h2, fun f d => ?_⟩
    obtain ⟨hf, e⟩ := h3 f d
    have hc : coeff (Finsupp.equivMapDomain (finCongr rfl) d) (τ f) ∈ ξ := by
      simpa only [key] using hf
    refine ⟨hc, ?_⟩
    rw [e]
    exact congrArg ρ (Subtype.ext (congrArg (fun d => coeff d (τ (f : K))) (key rfl d).symm))

noncomputable def restrictedRingHom (ξ : Subalgebra k K) {σ : Type} (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K) (hk : Preserves τ ξ) :
    ξ →+* MvPowerSeries σ ξ where
  toFun f := liftCoeffs (hk f f.2)
  map_one' := liftCoeffs_eq_of_map_eq _ (by simp)
  map_mul' f g := liftCoeffs_eq_of_map_eq _ (by rw [map_mul, map_liftCoeffs, map_liftCoeffs]; simp)
  map_zero' := liftCoeffs_eq_of_map_eq _ (by simp)
  map_add' f g := liftCoeffs_eq_of_map_eq _ (by rw [map_add, map_liftCoeffs, map_liftCoeffs]; simp)

theorem map_restrictedRingHom (ξ : Subalgebra k K) {σ : Type} (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K) (hk : Preserves τ ξ) (f : ξ) :
    map ξ.val.toRingHom (restrictedRingHom ξ τ hk f) = τ f := map_liftCoeffs _

theorem restrictedRingHom_eq_of_map_eq (ξ : Subalgebra k K) {σ : Type} (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K) (hk : Preserves τ ξ) (f : ξ)
    {G : MvPowerSeries σ ξ} (h : map ξ.val.toRingHom G = τ f) : restrictedRingHom ξ τ hk f = G := liftCoeffs_eq_of_map_eq _ h

noncomputable def inducedRingHom (ξ : Subalgebra k K) (ρ : ξ →ₐ[k] K') {σ : Type} (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K)
    (hk : Preserves τ ξ) (hs : Function.Surjective ρ)
    (hK : ∀ f : ξ, ρ f = 0 → map ρ.toRingHom (restrictedRingHom ξ τ hk f) = 0) : K' →+* MvPowerSeries σ K' :=
  RingHom.liftOfSurjective ρ.toRingHom hs
    ⟨(map ρ.toRingHom).comp (restrictedRingHom ξ τ hk), fun f hf => RingHom.mem_ker.mpr (hK f (RingHom.mem_ker.mp hf))⟩

theorem inducedRingHom_apply (ξ : Subalgebra k K) (ρ : ξ →ₐ[k] K') {σ : Type} (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K)
    (hk : Preserves τ ξ) (hs : Function.Surjective ρ)
    (hK : ∀ f : ξ, ρ f = 0 → map ρ.toRingHom (restrictedRingHom ξ τ hk f) = 0) (f : ξ) :
    inducedRingHom ξ ρ τ hk hs hK (ρ f) = map ρ.toRingHom (restrictedRingHom ξ τ hk f) :=
  RingHom.liftOfSurjective_comp_apply ρ.toRingHom hs _ f

noncomputable def inducedAlgHom (ξ : Subalgebra k K) (ρ : ξ →ₐ[k] K') {σ : Type} (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K)
    (hk : Preserves τ ξ) (hs : Function.Surjective ρ)
    (hK : ∀ f : ξ, ρ f = 0 → map ρ.toRingHom (restrictedRingHom ξ τ hk f) = 0) : K' →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K' :=
  { inducedRingHom ξ ρ τ hk hs hK with
    commutes' := Desingularization.LogResolution.FFiniteRings.PDegree.map_algebraMap_bot _ }

theorem inducedAlgHom_apply (ξ : Subalgebra k K) (ρ : ξ →ₐ[k] K') {σ : Type} (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K)
    (hk : Preserves τ ξ) (hs : Function.Surjective ρ)
    (hK : ∀ f : ξ, ρ f = 0 → map ρ.toRingHom (restrictedRingHom ξ τ hk f) = 0) (f : ξ) :
    inducedAlgHom ξ ρ τ hk hs hK (ρ f) = map ρ.toRingHom (restrictedRingHom ξ τ hk f) :=
  inducedRingHom_apply ξ ρ τ hk hs hK f

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.InducedPresentationProperties

end InducedAlgebraMaps

section InducedGroupLaws

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.InducedPresentationProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem exists_inducesPresentation_of_isResidueMap (ξ : Subalgebra k K) (ρ : ξ →ₐ[k] K') (p : LocalPresentation k K) : IsResidueMap ξ ρ → Preserves p.τ ξ →
    Preserves p.τ (nonUnitsIn ξ) → p.T ∈ ξ → ∃ p', InducesPresentation ξ ρ p p' := by
  rintro ⟨hs, hker⟩ hk hkn hT
  rcases p with ⟨N, τ, i0, T, ε, fT⟩
  have hk' : Preserves τ ξ := hk
  have hkn' : Preserves τ (nonUnitsIn ξ) := hkn
  have hK : ∀ f : ξ, ρ f = 0 → map ρ.toRingHom (restrictedRingHom ξ τ hk' f) = 0 := by
    intro f hf
    have hn : (f : K) ∈ nonUnitsIn ξ := ⟨f.2, (hker f).1 hf⟩
    ext d
    rw [coeff_map, map_zero]
    exact (hker _).2 (hkn' _ hn d).2
  have hτ' := inducedAlgHom_apply ξ ρ τ hk' hs hK
  refine ⟨⟨N, inducedAlgHom ξ ρ τ hk' hs hK, ?_, ρ ⟨T, hT⟩, ε, ?_⟩, ?_⟩
  · intro x
    obtain ⟨f, rfl⟩ := hs x
    rw [hτ', ← coeff_zero_eq_constantCoeff_apply, coeff_map]
    exact congrArg ρ (Subtype.ext (by
      show coeff 0 (τ f) = f
      rw [coeff_zero_eq_constantCoeff_apply]; exact i0 f))
  · rw [hτ', restrictedRingHom_eq_of_map_eq ξ τ hk' ⟨T, hT⟩ (G := C ⟨T, hT⟩) (by simp [fT]), map_C]
    rfl
  · rw [inducesPresentation_mk_iff]
    exact ⟨fun _ => rfl, ⟨hT, rfl⟩, isInducedSeriesMap_of_exists fun f => ⟨restrictedRingHom ξ τ hk' f, map_restrictedRingHom _ _ _ _, (hτ' f).symm⟩⟩

theorem isGroupLaw_of_inducesPresentation (ξ : Subalgebra k K) (ρ : ξ →ₐ[k] K') (p : LocalPresentation k K) (p' : LocalPresentation k K') :
    Function.Surjective ρ → InducesPresentation ξ ρ p p' → p.IsGroupLaw → p'.IsGroupLaw := by
  intro hs hind hg
  rcases p with ⟨N, τ, i0, T, ε, fT⟩
  rcases p' with ⟨N', τ', i0', T', ε', fT'⟩
  obtain ⟨h, -⟩ := id hind
  subst h
  rw [inducesPresentation_mk_iff] at hind
  obtain ⟨hε, ⟨hT, rfl⟩, hI⟩ := hind
  dsimp only [LocalPresentation.IsGroupLaw] at hg ⊢
  intro x
  obtain ⟨f, rfl⟩ := hs x
  let L : Fin N' → MvPowerSeries (Fin N' ⊕ Fin N') ξ := fun i => X (Sum.inl i) + X (Sum.inr i) +
    (if ε i then C ⟨T, hT⟩ * X (Sum.inl i) * X (Sum.inr i) else 0)
  have hL0 : ∀ i, constantCoeff (L i) = 0 := by
    intro i; by_cases hi : ε i <;> simp [L, hi]
  have hLv : (fun i => map ξ.val.toRingHom (L i)) = fun i => (X (Sum.inl i) + X (Sum.inr i) +
      (if ε i then C T * X (Sum.inl i) * X (Sum.inr i) else 0) : MvPowerSeries (Fin N' ⊕ Fin N') K) := by
    funext i; by_cases hi : ε i <;> simp [L, hi]
  obtain ⟨G, hG1, hG2⟩ := hI.exists_mvPowerSeries_map_eq f
  obtain ⟨H, hH1, hH2⟩ := (hI.compExpansion hI).exists_mvPowerSeries_map_eq f
  have hHG : H = subst L G := map_val_injective ξ _ (by
    rw [map_subst_of_constantCoeff_eq_zero _ L hL0, hH1, hG1, hLv]; exact hg f)
  rw [← hH2, hHG, map_subst_of_constantCoeff_eq_zero _ L hL0, hG2]
  congr 1
  funext i
  by_cases hi : ε i <;> simp [L, hi, hε i]

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.InducedPresentationProperties

end InducedGroupLaws

section InducedTorusPresentations

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.InducedPresentationProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem inducesPresentation_comp_inclusion_and_preserves (ξ : Subalgebra k K) (ρ : ξ →ₐ[k] K') (p : LocalPresentation k K) (p' : LocalPresentation k K') (A : Subalgebra k K)
    (h : A ≤ ξ) : InducesPresentation ξ ρ p p' → Preserves p.τ A → p.T ∈ A →
    InducesPresentation A (ρ.comp (Subalgebra.inclusion h)) p p' ∧ Preserves p'.τ (residueImage ρ A) := by
  intro hind hkA hTA
  rcases p with ⟨N, τ, i0, T, ε, fT⟩
  rcases p' with ⟨N', τ', i0', T', ε', fT'⟩
  obtain ⟨hN, -⟩ := id hind
  subst hN
  rw [inducesPresentation_mk_iff] at hind
  obtain ⟨hε, ⟨hT, hT'⟩, hI⟩ := hind
  have hkA' : Preserves τ A := hkA
  refine ⟨?_, ?_⟩
  · rw [inducesPresentation_mk_iff]
    refine ⟨hε, ⟨hTA, hT'⟩, fun f d => ?_⟩
    obtain ⟨_, e⟩ := hI (Subalgebra.inclusion h f) d
    exact ⟨hkA' f f.2 d, e⟩
  · intro y hy d
    obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.mp hy
    obtain ⟨hf, e⟩ := hI x d
    show coeff d (τ' (ρ x)) ∈ residueImage ρ A
    rw [e]
    exact Subalgebra.mem_map.mpr ⟨⟨_, hf⟩, hkA' x hx d, rfl⟩

theorem hasCoeffsIn_residueImageSet_of_inducesPresentation (ξ : Subalgebra k K) (ρ : ξ →ₐ[k] K') (p : LocalPresentation k K) (p' : LocalPresentation k K') (S : Set K) (f : ξ) :
    InducesPresentation ξ ρ p p' → HasCoeffsIn S (p.τ f) → HasCoeffsIn (residueImageSet ρ S) (p'.τ (ρ f)) := by
  intro hind hS
  rcases p with ⟨N, τ, i0, T, ε, fT⟩
  rcases p' with ⟨N', τ', i0', T', ε', fT'⟩
  obtain ⟨hN, -⟩ := id hind
  subst hN
  rw [inducesPresentation_mk_iff] at hind
  obtain ⟨-, -, hI⟩ := hind
  intro d
  obtain ⟨hf, e⟩ := hI f d
  show coeff d (τ' (ρ f)) ∈ residueImageSet ρ S
  rw [e]
  exact ⟨⟨_, hf⟩, hS d, rfl⟩

theorem isTorusPresentation_of_inducesPresentation (ξ : Subalgebra k K) (ρ : ξ →ₐ[k] K') {j : ℕ} (G : TorusGrading k K j) (G' : TorusGrading k K' j)
    (p : LocalPresentation k K) (p' : LocalPresentation k K') (hpc : ∀ l x, x ∈ G'.pc l ↔ ∃ f : ξ, (f : K) ∈ G.pc l ∧ ρ f = x) :
    InducesPresentation ξ ρ p p' → IsTorusPresentation G p → IsTorusPresentation G' p' := by
  intro hind htor
  rcases p with ⟨N, τ, i0, T, ε, fT⟩
  rcases p' with ⟨N', τ', i0', T', ε', fT'⟩
  obtain ⟨hN, -⟩ := id hind
  subst hN
  rw [inducesPresentation_mk_iff] at hind
  obtain ⟨hε, ⟨hT, hT'⟩, hI⟩ := hind
  obtain ⟨hT1, hε1, hj, hrel⟩ := htor
  refine ⟨?_, fun i => (hε i).trans (hε1 i), hj, ?_⟩
  · show T' = 1
    rw [hT']
    have : (⟨T, hT⟩ : ξ) = 1 := Subtype.ext hT1
    rw [this, map_one]
  · intro l x hx
    obtain ⟨f, hf, rfl⟩ := (hpc l x).1 hx
    obtain ⟨Gf, hG1, hG2⟩ := hI.exists_mvPowerSeries_map_eq f
    have hξ : Gf * ∏ i : Fin N', (1 + X i) ^ (-l (Fin.cast hj i)).toNat =
        C f * ∏ i : Fin N', (1 + X i) ^ (l (Fin.cast hj i)).toNat :=
      map_val_injective ξ _ (by
        simp only [map_mul, map_prod, map_pow, map_add, map_one, map_X, map_C, hG1]
        exact hrel l f hf)
    have := congrArg (map ρ.toRingHom) hξ
    simp only [map_mul, map_prod, map_pow, map_add, map_one, map_X, map_C, hG2] at this
    exact this

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.InducedPresentationProperties

end InducedTorusPresentations

section InducedReparametrizations

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.InducedPresentationProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem isUnitIn_map_of_residueImage_le {ξ : Subalgebra k K} (ρ : ξ →ₐ[k] K') {R : Subalgebra k K} {R' : Subalgebra k K'}
    (hR : R ≤ ξ) (hR' : residueImage ρ R ≤ R') (δ : ξ) (hδ : IsUnitIn R (δ : K)) : IsUnitIn R' (ρ δ) := by
  obtain ⟨h1, h2, h3⟩ := hδ
  let ε : ξ := ⟨(δ : K)⁻¹, hR h3⟩
  have hm : δ * ε = 1 := Subtype.ext (by simp [ε, mul_inv_cancel₀ h2])
  have hm' : ρ δ * ρ ε = 1 := by rw [← map_mul, hm, map_one]
  refine ⟨hR' (Subalgebra.mem_map.mpr ⟨δ, h1, rfl⟩), left_ne_zero_of_mul_eq_one hm', ?_⟩
  rw [inv_eq_of_mul_eq_one_right hm']
  exact hR' (Subalgebra.mem_map.mpr ⟨ε, h3, rfl⟩)

theorem hasCoeffsIn_map_liftCoeffs_of_residueImage_le {ξ : Subalgebra k K} (ρ : ξ →ₐ[k] K') {R : Subalgebra k K} {R' : Subalgebra k K'}
    (hR' : residueImage ρ R ≤ R') {σ : Type} {F : MvPowerSeries σ K} (hF : HasCoeffsIn (ξ : Set K) F)
    (hFR : HasCoeffsIn (R : Set K) F) : HasCoeffsIn (R' : Set K') (map ρ.toRingHom (liftCoeffs hF)) := by
  intro d
  rw [coeff_map, coeff_liftCoeffs]
  exact hR' (Subalgebra.mem_map.mpr ⟨_, hFR d, rfl⟩)

theorem constantCoeff_liftCoeffs_eq_zero {ξ : Subalgebra k K} {σ : Type} {F : MvPowerSeries σ K} (hF : HasCoeffsIn (ξ : Set K) F)
    (h0 : constantCoeff F = 0) : constantCoeff (liftCoeffs hF) = 0 :=
  Subtype.ext (by rw [← coeff_zero_eq_constantCoeff_apply, coeff_liftCoeffs]; simp [h0])

theorem exists_isReparametrization_of_inducesPresentation (ξ : Subalgebra k K) (ρ : ξ →ₐ[k] K') (p q : LocalPresentation k K) (p' q' : LocalPresentation k K')
    (R : Subalgebra k K) (R' : Subalgebra k K') : Function.Surjective ρ → R ≤ ξ → residueImage ρ R ≤ R' →
    InducesPresentation ξ ρ p p' → InducesPresentation ξ ρ q q' → (∃ c, IsReparametrization R c ∧ ∀ f, q.τ f = subst c (p.τ f)) →
      ∃ c, IsReparametrization R' c ∧ ∀ f, q'.τ f = subst c (p'.τ f) := by
  intro hs hR hR' hp hq hc
  rcases p with ⟨N, τ, i0, T, ε, fT⟩
  rcases p' with ⟨N', τ', i0', T', ε', fT'⟩
  rcases q with ⟨M, υ, j0, U, η, fU⟩
  rcases q' with ⟨M', υ', j0', U', η', fU'⟩
  obtain ⟨hN, -⟩ := id hp
  obtain ⟨hM, -⟩ := id hq
  subst hN hM
  rw [inducesPresentation_mk_iff] at hp hq
  obtain ⟨-, -, hp⟩ := hp
  obtain ⟨-, -, hq⟩ := hq
  obtain ⟨c, ⟨hc, hCoeffBound, hdet⟩, heq⟩ := hc
  have hcξ : ∀ i, HasCoeffsIn (ξ : Set K) (c i) := fun i d => hR ((hc i).1 d)
  let cξ : Fin N' → MvPowerSeries (Fin M') ξ := fun i => liftCoeffs (hcξ i)
  have hc0 : ∀ i, constantCoeff (cξ i) = 0 := fun i => constantCoeff_liftCoeffs_eq_zero _ (hc i).2
  refine ⟨fun i => map ρ.toRingHom (cξ i), ⟨fun i => ⟨hasCoeffsIn_map_liftCoeffs_of_residueImage_le ρ hR' _ (hc i).1, ?_⟩, hCoeffBound, ?_⟩, ?_⟩
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hc0 i, map_zero]
  · let Mξ : Matrix (Fin N') (Fin N') ξ :=
      Matrix.of fun i l => coeff (Finsupp.single (Fin.cast hCoeffBound.symm l) 1) (cξ i)
    have h1 : IsUnitIn R ((ξ.val.toRingHom) Mξ.det) := by
      rw [RingHom.map_det, RingHom.mapMatrix_apply]
      exact hdet
    have h2 : IsUnitIn R' (ρ.toRingHom Mξ.det) := isUnitIn_map_of_residueImage_le ρ hR hR' Mξ.det h1
    rw [RingHom.map_det, RingHom.mapMatrix_apply] at h2
    exact h2
  · intro x
    obtain ⟨f, rfl⟩ := hs x
    obtain ⟨Gp, hp1, hp2⟩ := hp.exists_mvPowerSeries_map_eq f
    obtain ⟨Gq, hq1, hq2⟩ := hq.exists_mvPowerSeries_map_eq f
    have key : Gq = subst cξ Gp := map_val_injective ξ _ (by
      rw [map_subst_of_constantCoeff_eq_zero _ cξ hc0, hq1, hp1]
      have : (fun i => map ξ.val.toRingHom (cξ i)) = c := funext fun i => map_liftCoeffs _
      rw [this]
      exact heq f)
    show υ' (ρ f) = subst (fun i => map ρ.toRingHom (cξ i)) (τ' (ρ f))
    rw [← hq2, ← hp2, key, map_subst_of_constantCoeff_eq_zero _ cξ hc0]

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.InducedPresentationProperties

end InducedReparametrizations
