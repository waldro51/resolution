module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.ResidueSeries
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

@[expose] public section

section AlgebraicOverAdjoin

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ResidueSeriesAlgebraicity

section
variable {κ L : Type*} [Field κ] [Field L] [Algebra κ L]

theorem le_of_algebraicIndependent_of_isAlgebraic_adjoin {ρ n : ℕ} (x : Fin ρ → L) (s : Fin n → L) (hx : AlgebraicIndependent κ x)
    (ha : ∀ i, IsAlgebraic (Algebra.adjoin κ (Set.range s)) (x i)) : ρ ≤ n := by
  classical
  let M := AlgebraicIndependent.matroid κ L
  have hI : M.Indep (Set.range x) := by
    rw [AlgebraicIndependent.matroid_indep_iff]
    exact hx.to_subtype_range
  have hsub : Set.range x ⊆ M.closure (Set.range s) := by
    rw [AlgebraicIndependent.matroid_closure_eq]
    rintro _ ⟨i, rfl⟩
    exact ha i
  have h1 := hI.encard_le_eRk_of_subset hsub
  rw [Matroid.eRk_closure_eq] at h1
  have h2 := h1.trans (M.eRk_le_encard _)
  rw [← Set.image_univ, hx.injective.encard_image, Set.encard_univ] at h2
  have h3 : (Set.range s).encard ≤ n := by
    rw [← Set.image_univ]
    exact (Set.encard_image_le _ _).trans (by simp)
  have h4 := h2.trans h3
  simpa using h4

variable {n : ℕ} (s : Fin n → L)

variable (κ) in
def IsAlgebraicOverAdjoin (y : L) : Prop := IsAlgebraic (Algebra.adjoin κ (Set.range s)) y

lemma isAlgebraicOverAdjoin_generator (j : Fin n) : IsAlgebraicOverAdjoin κ s (s j) :=
  isAlgebraic_algebraMap (⟨s j, Algebra.subset_adjoin ⟨j, rfl⟩⟩ : Algebra.adjoin κ (Set.range s))

lemma isAlgebraicOverAdjoin_algebraMap (c : κ) : IsAlgebraicOverAdjoin κ s (algebraMap κ L c) :=
  isAlgebraic_algebraMap (algebraMap κ (Algebra.adjoin κ (Set.range s)) c)

variable {s}

lemma isAlgebraicOverAdjoin_mul {a b : L} (ha : IsAlgebraicOverAdjoin κ s a) (hb : IsAlgebraicOverAdjoin κ s b) : IsAlgebraicOverAdjoin κ s (a * b) := ha.mul hb

lemma isAlgebraicOverAdjoin_inv {a : L} (ha : IsAlgebraicOverAdjoin κ s a) : IsAlgebraicOverAdjoin κ s a⁻¹ := ha.inv

lemma isAlgebraicOverAdjoin_div {a b : L} (ha : IsAlgebraicOverAdjoin κ s a) (hb : IsAlgebraicOverAdjoin κ s b) : IsAlgebraicOverAdjoin κ s (a / b) := by
  rw [div_eq_mul_inv]
  exact isAlgebraicOverAdjoin_mul ha (isAlgebraicOverAdjoin_inv hb)

lemma isAlgebraicOverAdjoin_one : IsAlgebraicOverAdjoin κ s (1 : L) := by simpa using isAlgebraicOverAdjoin_algebraMap s (1 : κ)

end

lemma isAlgebraic_of_injective_of_algebraMap_comp {L A B : Type*} [Field L] [CommRing A] [CommRing B] [Algebra A L] [Algebra B L]
    (φ : A →+* B) (hφ : Function.Injective φ) (hc : ∀ a, algebraMap B L (φ a) = algebraMap A L a) {y : L}
    (h : IsAlgebraic A y) : IsAlgebraic B y := by
  obtain ⟨p, hp0, hp⟩ := h
  refine ⟨p.map φ, fun h0 => hp0 (Polynomial.map_injective φ hφ (by rw [h0, Polynomial.map_zero])), ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have : (algebraMap B L).comp φ = algebraMap A L := RingHom.ext hc
  rw [this, ← Polynomial.aeval_def, hp]

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ResidueSeriesAlgebraicity

end AlgebraicOverAdjoin

section ResiduePBasisAlgebraicity

section ResidueSeriesFractionField

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ResidueSeriesAlgebraicity
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

set_option synthInstance.maxHeartbeats 400000

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {z ξ : Subalgebra k K} [IsLocalRing z] {σ : Type}

abbrev ResidueSeriesFractionField (z : Subalgebra k K) [IsLocalRing z] (σ : Type) :=
  FractionRing (MvPowerSeries σ (IsLocalRing.ResidueField z))

lemma algebraMap_residueSeriesRingHom_eq_zero_iff (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K) (hτ : Preserves τ (z : Set K)) (hG : IsGenericTranslate τ z ξ) (a : z) :
    algebraMap (MvPowerSeries σ (IsLocalRing.ResidueField z)) (ResidueSeriesFractionField z σ) (residueSeriesRingHom τ hτ a) = 0 ↔ ¬ IsUnitIn ξ (a : K) := by
  rw [map_eq_zero_iff _ (IsFractionRing.injective _ _), residueSeriesRingHom_apply, ← not_iff_not, not_not, ← Ne,
    residueSeries_ne_zero_iff (hτ _ a.2), hG.2 _ a.2]
  rfl

theorem exists_ringHom_extend_residueSeriesRingHom (hB : SubalgebraSpecProperties k) (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K) (hτ : Preserves τ (z : Set K)) (hG : IsGenericTranslate τ z ξ)
    (hle : z ≤ ξ) :
    ∃ Ψ : ξ →+* ResidueSeriesFractionField z σ, (∀ f : z, ∀ h : (f : K) ∈ ξ,
      Ψ ⟨f, h⟩ = algebraMap (MvPowerSeries σ (IsLocalRing.ResidueField z)) (ResidueSeriesFractionField z σ) (residueSeriesRingHom τ hτ f)) ∧
      ∀ x : ξ, Ψ x = 0 ↔ ¬ IsUnitIn ξ (x : K) := by
  obtain ⟨p, hp, hpU, -, hloc⟩ := hB.atPrime hle hG.1
  let _ : Algebra z ξ := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  let g : z →+* ResidueSeriesFractionField z σ := (algebraMap (MvPowerSeries σ (IsLocalRing.ResidueField z)) (ResidueSeriesFractionField z σ)).comp (residueSeriesRingHom τ hτ)
  have key : ∀ a : z, g a = 0 ↔ ¬ IsUnitIn ξ (a : K) := fun a => algebraMap_residueSeriesRingHom_eq_zero_iff τ hτ hG a
  have hg : ∀ y : p.primeCompl, IsUnit (g y) := by
    intro y
    refine Ne.isUnit ?_
    rw [Ne, key, not_not]
    have hy := y.2
    rw [Ideal.mem_primeCompl_iff, hpU, not_not] at hy
    exact hy
  refine ⟨IsLocalization.lift (M := p.primeCompl) (S := ξ) hg, ?_, ?_⟩
  · intro f h
    exact IsLocalization.lift_eq (M := p.primeCompl) (S := ξ) hg f
  · intro x
    obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl x
    set m := IsLocalization.mk' ξ a b
    have hm : m * algebraMap z ξ b = algebraMap z ξ a := IsLocalization.mk'_spec ξ a b
    have hΨ : IsLocalization.lift (M := p.primeCompl) (S := ξ) hg m * g b = g a := by
      have hc := congrArg (IsLocalization.lift (M := p.primeCompl) (S := ξ) hg) hm
      rwa [map_mul, IsLocalization.lift_eq, IsLocalization.lift_eq] at hc
    have hb0 : g b ≠ 0 := (hg b).ne_zero
    have hbu : IsUnit (algebraMap z ξ b) := IsLocalization.map_units ξ b
    have e1 : IsUnitIn ξ (m : K) ↔ IsUnitIn ξ ((a : z) : K) := by
      rw [isUnitIn_iff_isUnit ξ m]
      have ha : ((a : z) : K) = ((algebraMap z ξ a : ξ) : K) := rfl
      rw [ha, isUnitIn_iff_isUnit ξ, ← hm, IsUnit.mul_iff]
      exact ⟨fun h => ⟨h, hbu⟩, fun h => h.1⟩
    rw [e1, ← key, ← hΨ, mul_eq_zero]
    exact ⟨fun h => Or.inl h, fun h => h.resolve_right hb0⟩

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ResidueSeriesAlgebraicity

end ResidueSeriesFractionField

section ResidueTranscendenceBasisLift

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ResidueSeriesAlgebraicity
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

set_option synthInstance.maxHeartbeats 400000

def LiftsResidueTranscendenceBasis {k K : Type u} [Field k] [Field K] [Algebra k K] (ξ : Subalgebra k K) {d : ℕ} (W : Fin d → K) : Prop :=
  (∀ p : MvPolynomial (Fin d) k, p ≠ 0 → IsUnitIn ξ (MvPolynomial.aeval W p)) ∧
  ∀ f ∈ ξ, ∃ q : MvPolynomial (Option (Fin d)) k, q ≠ 0 ∧
    MvPolynomial.aeval (fun o => Option.elim o f W) q ∈ nonUnitsIn ξ

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {z ξ : Subalgebra k K} [IsLocalRing z] {σ : Type}

def FixesBaseModMaximal (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K) (hτ : Preserves τ (z : Set K)) : Prop :=
  ∀ c : k, residueSeriesRingHom τ hτ (algebraMap k z c) = C (IsLocalRing.residue z (algebraMap k z c))

theorem isAlgebraicOverAdjoin_residueSeriesRingHom (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K) (hτ : Preserves τ (z : Set K)) (hle : z ≤ ξ)
    (Ψ : ξ →+* ResidueSeriesFractionField z σ)
    (hΨ1 : ∀ f : z, ∀ h : (f : K) ∈ ξ,
      Ψ ⟨f, h⟩ = algebraMap (MvPowerSeries σ (IsLocalRing.ResidueField z)) (ResidueSeriesFractionField z σ) (residueSeriesRingHom τ hτ f))
    (hΨ2 : ∀ x : ξ, Ψ x = 0 ↔ ¬ IsUnitIn ξ (x : K))
    (hk : FixesBaseModMaximal τ hτ) {d : ℕ} {W : Fin d → K} (hW : LiftsResidueTranscendenceBasis ξ W) {n : ℕ} (s : Fin n → ResidueSeriesFractionField z σ)
    (hs : ∀ j : Fin d, ∀ h : W j ∈ ξ, ∃ i, s i = Ψ ⟨W j, h⟩) (f : z) :
    IsAlgebraicOverAdjoin (IsLocalRing.ResidueField z) s
      (algebraMap (MvPowerSeries σ (IsLocalRing.ResidueField z)) (ResidueSeriesFractionField z σ) (residueSeriesRingHom τ hτ f)) := by
  classical
  have hWm : ∀ j, W j ∈ ξ := fun j => by
    have := (hW.1 (MvPolynomial.X j) (MvPolynomial.X_ne_zero j)).1
    simpa using this
  let W' : Fin d → ξ := fun j => ⟨W j, hWm j⟩
  let ψ : k →+* ResidueSeriesFractionField z σ := Ψ.comp (algebraMap k ξ)
  let _ : Algebra k (ResidueSeriesFractionField z σ) := ψ.toAlgebra
  let Ψk : ξ →ₐ[k] ResidueSeriesFractionField z σ := { Ψ with commutes' := fun _ => rfl }
  let Wt : Fin d → ResidueSeriesFractionField z σ := fun j => Ψ (W' j)
  have hind : AlgebraicIndependent k Wt := by
    rw [algebraicIndependent_iff]
    intro p hp
    by_contra hp0
    have hu := hW.1 p hp0
    have e2 : MvPolynomial.aeval W p = ξ.val (MvPolynomial.aeval W' p) :=
      (MvPolynomial.comp_aeval_apply (f := W') ξ.val p).symm
    have e1 : MvPolynomial.aeval Wt p = Ψk (MvPolynomial.aeval W' p) :=
      (MvPolynomial.comp_aeval_apply (f := W') Ψk p).symm
    rw [e1] at hp
    exact (hΨ2 _).1 hp (by rw [e2] at hu; exact hu)
  obtain ⟨q, hq0, hq⟩ := hW.2 f (hle f.2)
  let f' : ξ := ⟨f, hle f.2⟩
  have hdep : ¬ AlgebraicIndependent k (fun o : Option (Fin d) => o.elim (Ψ f') Wt) := by
    intro hi
    rw [algebraicIndependent_iff] at hi
    apply hq0
    apply hi
    let g : Option (Fin d) → ξ := fun o => o.elim f' W'
    have e1 : MvPolynomial.aeval (fun o : Option (Fin d) => o.elim (Ψ f') Wt) q
        = Ψk (MvPolynomial.aeval g q) := by
      rw [MvPolynomial.comp_aeval_apply]
      have : (fun o : Option (Fin d) => o.elim (Ψ f') Wt) = fun i => Ψk (g i) := by
        funext o; cases o <;> rfl
      rw [this]
    have e2 : MvPolynomial.aeval (fun o => Option.elim o (f : K) W) q
        = ξ.val (MvPolynomial.aeval g q) := by
      rw [MvPolynomial.comp_aeval_apply]
      have : (fun o : Option (Fin d) => Option.elim o (f : K) W) = fun i => ξ.val (g i) := by
        funext o; cases o <;> rfl
      rw [this]
    rw [e1]
    refine (hΨ2 _).2 (fun hu => hq.2 ?_)
    rw [e2]; exact hu
  have halg : IsAlgebraic (Algebra.adjoin k (Set.range Wt)) (Ψ f') := by
    have := (hind.option_iff_transcendental (Ψ f')).not.mp hdep
    exact not_not.mp this
  have hsub : ∀ y ∈ Algebra.adjoin k (Set.range Wt),
      y ∈ Algebra.adjoin (IsLocalRing.ResidueField z) (Set.range s) := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      obtain ⟨i, hi⟩ := hs j (hWm j)
      rw [show Wt j = s i from hi.symm]
      exact Algebra.subset_adjoin ⟨i, rfl⟩
    | algebraMap c =>
      show Ψ (algebraMap k ξ c) ∈ _
      have h1 : algebraMap k ξ c = ⟨((algebraMap k z c : z) : K), hle (algebraMap k z c).2⟩ := rfl
      rw [h1, hΨ1, hk c, MvPowerSeries.c_eq_algebraMap, ← IsScalarTower.algebraMap_apply]
      exact Subalgebra.algebraMap_mem _ _
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  let φ : Algebra.adjoin k (Set.range Wt) →+* Algebra.adjoin (IsLocalRing.ResidueField z) (Set.range s) :=
    { toFun := fun a => ⟨a, hsub a a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have := isAlgebraic_of_injective_of_algebraMap_comp φ (fun a b h => Subtype.ext (congrArg Subtype.val h : _)) (fun _ => rfl) halg
  rw [← hΨ1 f (hle f.2)]
  exact this

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ResidueSeriesAlgebraicity

end ResidueTranscendenceBasisLift

section NormalizedResidueSeries

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ResidueSeriesAlgebraicity
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

set_option synthInstance.maxHeartbeats 400000

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {z : Subalgebra k K} [IsLocalRing z] {σ : Type}

noncomputable def normalizedResidueSeries (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K) (n : K) : ResidueSeriesFractionField z σ :=
  algebraMap (MvPowerSeries σ (IsLocalRing.ResidueField z)) (ResidueSeriesFractionField z σ) (residueSeries z (C n⁻¹ * τ n))

variable (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K)

lemma normalizedResidueSeries_mul {n m : K} (hcn : HasCoeffsIn (z : Set K) (C n⁻¹ * τ n))
    (hcm : HasCoeffsIn (z : Set K) (C m⁻¹ * τ m)) : normalizedResidueSeries (z := z) τ (n * m) = normalizedResidueSeries τ n * normalizedResidueSeries τ m := by
  unfold normalizedResidueSeries
  rw [← map_mul, ← residueSeries_mul hcn hcm, mul_inv, map_mul, map_mul]
  congr 2
  ring

lemma hasCoeffsIn_and_hasUnitCoeff_of_isUnitMultiple {n : K} (hS : IsUnitMultiple (z : Set K) τ n) (hn : n ≠ 0) :
    HasCoeffsIn (z : Set K) (C n⁻¹ * τ n) ∧ HasUnitCoeff z (C n⁻¹ * τ n) := by
  obtain ⟨u, hu, hu1, he⟩ := hS
  have : C n⁻¹ * τ n = u := by
    rw [he, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hn, map_one, one_mul]
  rw [this]
  refine ⟨hu, 0, ?_⟩
  rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, hu1]
  exact ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩

lemma normalizedResidueSeries_ne_zero {n : K} (hS : IsUnitMultiple (z : Set K) τ n) (hn : n ≠ 0) : normalizedResidueSeries (z := z) τ n ≠ 0 := by
  unfold normalizedResidueSeries
  rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective _ _)]
  exact (residueSeries_ne_zero_iff (hasCoeffsIn_and_hasUnitCoeff_of_isUnitMultiple τ hS hn).1).2 (hasCoeffsIn_and_hasUnitCoeff_of_isUnitMultiple τ hS hn).2

lemma normalizedResidueSeries_one : normalizedResidueSeries (z := z) τ 1 = 1 := by
  unfold normalizedResidueSeries
  rw [inv_one, map_one, one_mul, map_one, residueSeries_one, map_one]

lemma hasCoeffsIn_C {x : K} (hx : x ∈ z) : HasCoeffsIn (z : Set K) (C x : MvPowerSeries σ K) := by
  have : (C x : MvPowerSeries σ K) = map (valRingHom z) (C ⟨x, hx⟩) := by rw [map_C]; rfl
  rw [this]; exact hasCoeffsIn_map_valRingHom _

lemma normalizedResidueSeries_of_isUnitIn (hτ : Preserves τ (z : Set K)) {v : K} (hv : IsUnitIn z v) :
    normalizedResidueSeries (z := z) τ v = algebraMap (IsLocalRing.ResidueField z) (ResidueSeriesFractionField z σ) (IsLocalRing.residue z ⟨v⁻¹, hv.2.2⟩) *
      algebraMap (MvPowerSeries σ (IsLocalRing.ResidueField z)) (ResidueSeriesFractionField z σ) (residueSeriesRingHom τ hτ ⟨v, hv.1⟩) := by
  unfold normalizedResidueSeries
  rw [residueSeries_mul (hasCoeffsIn_C hv.2.2) (hτ _ hv.1), map_mul, residueSeriesRingHom_apply]
  congr 1
  rw [show (C v⁻¹ : MvPowerSeries σ K) = C ((⟨v⁻¹, hv.2.2⟩ : z) : K) from rfl, residueSeries_C,
    MvPowerSeries.c_eq_algebraMap, ← IsScalarTower.algebraMap_apply]

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

lemma laurentMonomial_add {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : LogCharts.laurentMonomial e (a + b) = LogCharts.laurentMonomial e a * LogCharts.laurentMonomial e b := by
  unfold LogCharts.laurentMonomial
  rw [← Units.val_mul, ← Finset.prod_mul_distrib]
  congr 2
  funext i
  rw [Pi.add_apply, zpow_add]

lemma laurentMonomial_zero {r : ℕ} (e : Fin r → Kˣ) : LogCharts.laurentMonomial e 0 = 1 := by
  unfold LogCharts.laurentMonomial; simp

lemma laurentMonomial_ne_zero {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : LogCharts.laurentMonomial e a ≠ 0 := by
  unfold LogCharts.laurentMonomial; exact Units.ne_zero _

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ResidueSeriesAlgebraicity

end NormalizedResidueSeries

section MonomialCharacter

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ResidueSeriesAlgebraicity
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

set_option synthInstance.maxHeartbeats 400000

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {z : Subalgebra k K} [IsLocalRing z] {σ : Type}
variable (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K) {r : ℕ} (e : Fin r → Kˣ) {Q : AddSubmonoid (Fin r → ℤ)}

noncomputable def monomialCharacter (a : Fin r → ℤ) : ResidueSeriesFractionField z σ := normalizedResidueSeries τ (LogCharts.laurentMonomial e a)

variable {τ e}
variable (hS : ∀ a ∈ Q, IsUnitMultiple (z : Set K) τ (LogCharts.laurentMonomial e a))
include hS

lemma monomialCharacter_add {a b : Fin r → ℤ} (ha : a ∈ Q) (hb : b ∈ Q) :
    monomialCharacter (z := z) τ e (a + b) = monomialCharacter τ e a * monomialCharacter τ e b := by
  unfold monomialCharacter
  rw [laurentMonomial_add, normalizedResidueSeries_mul τ (hasCoeffsIn_and_hasUnitCoeff_of_isUnitMultiple τ (hS a ha) (laurentMonomial_ne_zero e a)).1
    (hasCoeffsIn_and_hasUnitCoeff_of_isUnitMultiple τ (hS b hb) (laurentMonomial_ne_zero e b)).1]

lemma monomialCharacter_ne_zero {a : Fin r → ℤ} (ha : a ∈ Q) : monomialCharacter (z := z) τ e a ≠ 0 :=
  normalizedResidueSeries_ne_zero τ (hS a ha) (laurentMonomial_ne_zero e a)

lemma monomialCharacter_div_eq_of_sub_eq {b b' c c' : Fin r → ℤ} (hb : b ∈ Q) (hb' : b' ∈ Q) (hc : c ∈ Q) (hc' : c' ∈ Q)
    (h : b - b' = c - c') : monomialCharacter (z := z) τ e b / monomialCharacter τ e b' = monomialCharacter τ e c / monomialCharacter τ e c' := by
  rw [div_eq_div_iff (monomialCharacter_ne_zero hS hb') (monomialCharacter_ne_zero hS hc'), ← monomialCharacter_add hS hb hc',
    ← monomialCharacter_add hS hc hb']
  rw [sub_eq_sub_iff_add_eq_add] at h
  rw [h]

omit hS in
lemma monomialCharacter_zero : monomialCharacter (z := z) τ e 0 = 1 := by
  unfold monomialCharacter
  rw [laurentMonomial_zero, normalizedResidueSeries_one]

theorem isAlgebraicOverAdjoin_monomialCharacter {n : ℕ} (s : Fin n → ResidueSeriesFractionField z σ) (hgen : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤)
    (ht : ∀ j : Fin r, ∃ b ∈ Q, ∃ b' ∈ Q, b - b' = Pi.single j 1 ∧ ∃ i, s i = monomialCharacter τ e b / monomialCharacter τ e b')
    {a : Fin r → ℤ} (ha : a ∈ Q) : IsAlgebraicOverAdjoin (IsLocalRing.ResidueField z) s (monomialCharacter τ e a) := by
  have rep : ∀ a : Fin r → ℤ, ∃ b ∈ Q, ∃ b' ∈ Q, a = b - b' := by
    intro a
    have hmem : a ∈ AddSubgroup.closure (Q : Set (Fin r → ℤ)) := hgen ▸ AddSubgroup.mem_top a
    induction hmem using AddSubgroup.closure_induction with
    | mem x hx => exact ⟨x, hx, 0, Q.zero_mem, (sub_zero x).symm⟩
    | zero => exact ⟨0, Q.zero_mem, 0, Q.zero_mem, (sub_zero 0).symm⟩
    | add x y _ _ hx hy =>
      obtain ⟨b1, hb1, b1', hb1', rfl⟩ := hx
      obtain ⟨b2, hb2, b2', hb2', rfl⟩ := hy
      exact ⟨b1 + b2, Q.add_mem hb1 hb2, b1' + b2', Q.add_mem hb1' hb2', by abel⟩
    | neg x _ hx =>
      obtain ⟨b, hb, b', hb', rfl⟩ := hx
      exact ⟨b', hb', b, hb, by abel⟩
  let P : (Fin r → ℤ) → Prop := fun a =>
    ∀ b ∈ Q, ∀ b' ∈ Q, a = b - b' → IsAlgebraicOverAdjoin (IsLocalRing.ResidueField z) s (monomialCharacter τ e b / monomialCharacter τ e b')
  let H : AddSubgroup (Fin r → ℤ) :=
    { carrier := {a | P a}
      add_mem' := by
        intro a1 a2 (h1 : P a1) (h2 : P a2) b hb b' hb' heq
        obtain ⟨c1, hc1, c1', hc1', rfl⟩ := rep a1
        obtain ⟨c2, hc2, c2', hc2', rfl⟩ := rep a2
        have : monomialCharacter (z := z) τ e b / monomialCharacter τ e b' =
            (monomialCharacter τ e c1 / monomialCharacter τ e c1') * (monomialCharacter τ e c2 / monomialCharacter τ e c2') := by
          rw [monomialCharacter_div_eq_of_sub_eq hS hb hb' (Q.add_mem hc1 hc2) (Q.add_mem hc1' hc2') (by rw [← heq]; abel),
            monomialCharacter_add hS hc1 hc2, monomialCharacter_add hS hc1' hc2', mul_div_mul_comm]
        rw [this]
        exact isAlgebraicOverAdjoin_mul (h1 c1 hc1 c1' hc1' rfl) (h2 c2 hc2 c2' hc2' rfl)
      zero_mem' := by
        intro b hb b' hb' heq
        rw [sub_eq_zero.mp heq.symm, div_self (monomialCharacter_ne_zero hS hb')]
        exact isAlgebraicOverAdjoin_one
      neg_mem' := by
        intro a (h : P a) b hb b' hb' heq
        have h' : a = b' - b := by rw [← neg_sub, ← heq, neg_neg]
        have := isAlgebraicOverAdjoin_inv (h b' hb' b hb h')
        rwa [inv_div] at this }
  have hsingle : ∀ j : Fin r, (Pi.single j 1 : Fin r → ℤ) ∈ H := by
    intro j b hb b' hb' heq
    obtain ⟨bj, hbj, bj', hbj', hd, i, hi⟩ := ht j
    rw [monomialCharacter_div_eq_of_sub_eq hS hb hb' hbj hbj' (heq.symm.trans hd.symm), ← hi]
    exact isAlgebraicOverAdjoin_generator s i
  have hall : ∀ a : Fin r → ℤ, a ∈ H := by
    intro a
    rw [← Finset.univ_sum_single a]
    refine sum_mem (fun j _ => ?_)
    have : (Pi.single j (a j) : Fin r → ℤ) = a j • (Pi.single j 1 : Fin r → ℤ) := by
      ext i
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [this]
    exact zsmul_mem (hsingle j) (a j)
  have := hall a a ha 0 Q.zero_mem (sub_zero a).symm
  rwa [monomialCharacter_zero, div_one] at this

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ResidueSeriesAlgebraicity

end MonomialCharacter

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ResidueSeriesAlgebraicity
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

set_option synthInstance.maxHeartbeats 400000

lemma exists_sub_eq_of_closure_eq_top {r : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} (hgen : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤)
    (a : Fin r → ℤ) : ∃ b ∈ Q, ∃ b' ∈ Q, b - b' = a := by
  have hmem : a ∈ AddSubgroup.closure (Q : Set (Fin r → ℤ)) := hgen ▸ AddSubgroup.mem_top a
  induction hmem using AddSubgroup.closure_induction with
  | mem x hx => exact ⟨x, hx, 0, Q.zero_mem, sub_zero x⟩
  | zero => exact ⟨0, Q.zero_mem, 0, Q.zero_mem, sub_zero 0⟩
  | add x y _ _ hx hy =>
    obtain ⟨b1, hb1, b1', hb1', rfl⟩ := hx
    obtain ⟨b2, hb2, b2', hb2', rfl⟩ := hy
    exact ⟨b1 + b2, Q.add_mem hb1 hb2, b1' + b2', Q.add_mem hb1' hb2', by abel⟩
  | neg x _ hx =>
    obtain ⟨b, hb, b', hb', rfl⟩ := hx
    exact ⟨b', hb', b, hb, by abel⟩

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {z : Subalgebra k K} [IsLocalRing z] {σ : Type}
variable (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K) (hτ : Preserves τ (z : Set K))

theorem isAlgebraicOverAdjoin_normalizedResidueSeries {π : IdealSheaf k K} {r : ℕ} (e : Fin r → Kˣ) {Q : AddSubmonoid (Fin r → ℤ)}
    (hS : ∀ m ∈ monomials π z, IsUnitMultiple (z : Set K) τ m)
    (hLaurentMonomialMem : ∀ a ∈ Q, LogCharts.laurentMonomial e a ∈ monomials π z) (hMonomialsUnitMulLaurent : ∀ m ∈ monomials π z, ∃ a ∈ Q, IsUnitIn z (m / LogCharts.laurentMonomial e a))
    {n : ℕ} (s : Fin n → ResidueSeriesFractionField z σ)
    (hΦ : ∀ f : z, IsAlgebraicOverAdjoin (IsLocalRing.ResidueField z) s
      (algebraMap (MvPowerSeries σ (IsLocalRing.ResidueField z)) (ResidueSeriesFractionField z σ) (residueSeriesRingHom τ hτ f)))
    (hgen : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤)
    (ht : ∀ j : Fin r, ∃ b ∈ Q, ∃ b' ∈ Q, b - b' = Pi.single j 1 ∧ ∃ i, s i = monomialCharacter τ e b / monomialCharacter τ e b')
    {m : K} (hm : m ∈ monomials π z) : IsAlgebraicOverAdjoin (IsLocalRing.ResidueField z) s (normalizedResidueSeries τ m) := by
  obtain ⟨a, ha, hv⟩ := hMonomialsUnitMulLaurent m hm
  have hme : m = m / LogCharts.laurentMonomial e a * LogCharts.laurentMonomial e a := (div_mul_cancel₀ m (laurentMonomial_ne_zero e a)).symm
  rw [hme, normalizedResidueSeries_mul τ (hasCoeffsIn_mul (hasCoeffsIn_C hv.2.2) (hτ _ hv.1))
    (hasCoeffsIn_and_hasUnitCoeff_of_isUnitMultiple τ (hS _ (hLaurentMonomialMem a ha)) (laurentMonomial_ne_zero e a)).1, normalizedResidueSeries_of_isUnitIn τ hτ hv]
  refine isAlgebraicOverAdjoin_mul (isAlgebraicOverAdjoin_mul (isAlgebraicOverAdjoin_algebraMap s _) (hΦ _)) ?_
  exact isAlgebraicOverAdjoin_monomialCharacter (fun a ha => hS _ (hLaurentMonomialMem a ha)) s hgen ht ha

lemma residueSeries_mul_eq_normalizedResidueSeries_mul {π : IdealSheaf k K} (hS : ∀ m ∈ monomials π z, IsUnitMultiple (z : Set K) τ m) {n u : K} (hn : n ∈ monomials π z)
    (hu : u ∈ z) :
    algebraMap (MvPowerSeries σ (IsLocalRing.ResidueField z)) (ResidueSeriesFractionField z σ) (residueSeries z (C n⁻¹ * τ (n * u))) =
      normalizedResidueSeries τ n * algebraMap (MvPowerSeries σ (IsLocalRing.ResidueField z)) (ResidueSeriesFractionField z σ) (residueSeriesRingHom τ hτ ⟨u, hu⟩) := by
  unfold normalizedResidueSeries
  rw [← map_mul, residueSeriesRingHom_apply, ← residueSeries_mul (hasCoeffsIn_and_hasUnitCoeff_of_isUnitMultiple τ (hS n hn) hn.2.1).1 (hτ u hu), map_mul, mul_assoc]

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ResidueSeriesAlgebraicity

end ResiduePBasisAlgebraicity

section RatiosIndependence

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ResidueSeriesAlgebraicity
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

set_option synthInstance.maxHeartbeats 400000

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {z : Subalgebra k K} [IsLocalRing z] {σ : Type}

lemma pow_mul_pow_sub_eq {L : Type*} [Field L] (f g : L) (hg : g ≠ 0) (a D : ℕ) (h : a ≤ D) :
    f ^ a * g ^ (D - a) = g ^ D * (f / g) ^ a := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left, div_pow, pow_add]
  field_simp

set_option maxHeartbeats 1000000 in
theorem algebraicIndependent_of_ratiosAlgIndependent {ρ : ℕ} {F G : Fin ρ → MvPowerSeries σ K} (h : RatiosAlgIndependent z F G) :
    AlgebraicIndependent (IsLocalRing.ResidueField z)
      (fun i => algebraMap (MvPowerSeries σ (IsLocalRing.ResidueField z))
          (FractionRing (MvPowerSeries σ (IsLocalRing.ResidueField z))) (residueSeries z (F i)) /
        algebraMap (MvPowerSeries σ (IsLocalRing.ResidueField z))
          (FractionRing (MvPowerSeries σ (IsLocalRing.ResidueField z))) (residueSeries z (G i))) := by
  classical
  set κ := IsLocalRing.ResidueField z
  set P := MvPowerSeries σ κ
  set L := FractionRing P
  have hFc : ∀ i, HasCoeffsIn (z : Set K) (F i) := fun i => (h.1 i).1
  have hGc : ∀ i, HasCoeffsIn (z : Set K) (G i) := fun i => (h.1 i).2.1
  have hgne : ∀ i, algebraMap P L (residueSeries z (G i)) ≠ 0 := by
    intro i hi
    rw [map_eq_zero_iff _ (IsFractionRing.injective P L)] at hi
    exact (residueSeries_ne_zero_iff (hGc i)).2 (h.1 i).2.2 hi
  set x : Fin ρ → L := fun i => algebraMap P L (residueSeries z (F i)) / algebraMap P L (residueSeries z (G i)) with hx
  rw [algebraicIndependent_iff]
  intro p hp
  by_contra hp0
  let lf : κ → z := fun c => if c = 0 then 0 else (IsLocalRing.residue_surjective c).choose
  have hlf : ∀ c, IsLocalRing.residue z (lf c) = c := by
    intro c
    by_cases hc : c = 0
    · simp [lf, hc]
    · simp only [lf, if_neg hc]; exact (IsLocalRing.residue_surjective c).choose_spec
  have hlf0 : ∀ c, ((lf c : z) : K) = 0 ↔ c = 0 := by
    intro c
    constructor
    · intro h0
      have : lf c = 0 := Subtype.ext h0
      rw [← hlf c, this, map_zero]
    · intro hc; simp [lf, hc]
  let q : MvPolynomial (Fin ρ) K := ∑ β ∈ p.support, MvPolynomial.monomial β ((lf (p.coeff β) : z) : K)
  have hqc : ∀ α, q.coeff α = ((lf (p.coeff α) : z) : K) := by
    intro α
    simp only [q, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with hα
    · rfl
    · rw [MvPolynomial.notMem_support_iff.1 hα, (hlf0 0).2 rfl]
  have hqs : q.support = p.support := by
    ext α
    rw [MvPolynomial.mem_support_iff, MvPolynomial.mem_support_iff, hqc, Ne, hlf0]
  set D := ∑ i, p.degreeOf i
  have hdeg : ∀ i, q.degreeOf i ≤ D := by
    intro i
    rw [MvPolynomial.degreeOf_eq_sup, hqs, ← MvPolynomial.degreeOf_eq_sup]
    exact Finset.single_le_sum (f := fun i => p.degreeOf i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  obtain ⟨α0, hα0⟩ := Finset.nonempty_iff_ne_empty.2 (mt MvPolynomial.support_eq_empty.1 hp0)
  have hU := h.2 D q (fun α => by rw [hqc]; exact (lf _).2)
    ⟨α0, by
      rw [hqc, isUnitIn_iff_isUnit, ← IsLocalRing.residue_ne_zero_iff_isUnit, hlf]
      exact MvPolynomial.mem_support_iff.1 hα0⟩ hdeg
  have hFm : ∀ i, map (valRingHom z) (liftCoeffsOrZero z (F i)) = F i := fun i => map_liftCoeffsOrZero (hFc i)
  have hGm : ∀ i, map (valRingHom z) (liftCoeffsOrZero z (G i)) = G i := fun i => map_liftCoeffsOrZero (hGc i)
  have hvz : ∀ c, valRingHom z (lf c) = ((lf c : z) : K) := fun c => rfl
  have key : homogenizedSum q D F G = map (valRingHom z) (∑ α ∈ p.support, C (lf (p.coeff α)) *
      ∏ i, liftCoeffsOrZero z (F i) ^ α i * liftCoeffsOrZero z (G i) ^ (D - α i)) := by
    simp only [homogenizedSum, hqs, map_sum, map_mul, map_prod, map_pow, map_C, hqc, hFm, hGm, hvz]
  rw [key, ← residueSeries_ne_zero_iff (hasCoeffsIn_map_valRingHom _), residueSeries_map] at hU
  apply hU
  apply IsFractionRing.injective P L
  rw [map_zero]
  simp only [map_sum, map_mul, map_prod, map_pow, map_C, hlf]
  have hred : ∀ H : MvPowerSeries σ K, map (IsLocalRing.residue z) (liftCoeffsOrZero z H) = residueSeries z H := fun _ => rfl
  simp only [hred]
  have hC : ∀ c : κ, algebraMap P L (C c) = algebraMap κ L c := by
    intro c
    rw [IsScalarTower.algebraMap_apply κ P L, MvPowerSeries.c_eq_algebraMap]
  simp only [hC]
  have hterm : ∀ α ∈ p.support, algebraMap κ L (p.coeff α) *
      ∏ i, algebraMap P L (residueSeries z (F i)) ^ α i * algebraMap P L (residueSeries z (G i)) ^ (D - α i) =
      (∏ i, algebraMap P L (residueSeries z (G i)) ^ D) * (algebraMap κ L (p.coeff α) * ∏ i, x i ^ α i) := by
    intro α hα
    have hle : ∀ i, α i ≤ D := fun i =>
      (MvPolynomial.monomial_le_degreeOf i hα).trans
        (Finset.single_le_sum (f := fun i => p.degreeOf i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    rw [Finset.prod_congr rfl (fun i _ => pow_mul_pow_sub_eq _ _ (hgne i) (α i) D (hle i)), Finset.prod_mul_distrib]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hp' : ∑ α ∈ p.support, algebraMap κ L (p.coeff α) * ∏ i, x i ^ α i = 0 := by
    rw [← hp, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  rw [hp', mul_zero]

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ResidueSeriesAlgebraicity

end RatiosIndependence

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ResidueSeriesAlgebraicity
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

set_option synthInstance.maxHeartbeats 400000

variable {k : Type u} [Field k]

theorem le_card_add_numMonomials_of_ratiosAlgIndependent {K : Type u} [Field K] [Algebra k K] (hB : SubalgebraSpecProperties k) {σ : Type} (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K)
    {z ξ : Subalgebra k K} [IsLocalRing z] (π : IdealSheaf k K) (hτ : Preserves τ (z : Set K)) (hG : IsGenericTranslate τ z ξ) (hle : z ≤ ξ)
    (C' : LogCoordinates ξ (π ξ)) (c' : LogCoordinates z (π z)) (hr : c'.r = C'.r)
    (hS : ∀ m ∈ monomials π z, IsUnitMultiple (z : Set K) τ m) (hMQz : ∀ a ∈ c'.Q, LogCharts.laurentMonomial c'.e a ∈ monomials π z)
    (hMonomialUnitFactor : ∀ m ∈ monomials π z, ∃ a ∈ c'.Q, IsUnitIn z (m / LogCharts.laurentMonomial c'.e a))
    {ρ : ℕ} (n u n' u' : Fin ρ → K) (hdat : ∀ i, n i ∈ monomials π z ∧ n' i ∈ monomials π z ∧ u i ∈ z ∧ u' i ∈ z)
    (hR : RatiosAlgIndependent z (fun i => C (n i)⁻¹ * τ (n i * u i)) (fun i => C (n' i)⁻¹ * τ (n' i * u' i)))
    (hk : FixesBaseModMaximal τ hτ) {d' : ℕ} (W' : Fin d' → K) (hW' : LiftsResidueTranscendenceBasis ξ W') :
    ρ ≤ d' + C'.r := by
  classical
  obtain ⟨Ψ, hΨ1, hΨ2⟩ := exists_ringHom_extend_residueSeriesRingHom hB τ hτ hG hle
  have hWm : ∀ j, W' j ∈ ξ := fun j => by
    have := (hW'.1 (MvPolynomial.X j) (MvPolynomial.X_ne_zero j)).1
    simpa using this
  have hb := fun j : Fin c'.r => exists_sub_eq_of_closure_eq_top c'.gen (Pi.single j 1)
  let b : Fin c'.r → Fin c'.r → ℤ := fun j => (hb j).choose
  let b' : Fin c'.r → Fin c'.r → ℤ := fun j => (hb j).choose_spec.2.choose
  have hbQ : ∀ j, b j ∈ c'.Q := fun j => (hb j).choose_spec.1
  have hb'Q : ∀ j, b' j ∈ c'.Q := fun j => (hb j).choose_spec.2.choose_spec.1
  have hbd : ∀ j, b j - b' j = Pi.single j 1 := fun j => (hb j).choose_spec.2.choose_spec.2
  let s : Fin (d' + c'.r) → ResidueSeriesFractionField z σ :=
    Fin.append (fun j => Ψ ⟨W' j, hWm j⟩) (fun j => monomialCharacter τ c'.e (b j) / monomialCharacter τ c'.e (b' j))
  have hs : ∀ j : Fin d', ∀ h : W' j ∈ ξ, ∃ i, s i = Ψ ⟨W' j, h⟩ :=
    fun j _ => ⟨Fin.castAdd _ j, by simp [s, Fin.append_left]⟩
  have ht : ∀ j : Fin c'.r, ∃ a ∈ c'.Q, ∃ a' ∈ c'.Q, a - a' = Pi.single j 1 ∧
      ∃ i, s i = monomialCharacter τ c'.e a / monomialCharacter τ c'.e a' :=
    fun j => ⟨b j, hbQ j, b' j, hb'Q j, hbd j, Fin.natAdd _ j, by simp [s, Fin.append_right]⟩
  have hΦ := isAlgebraicOverAdjoin_residueSeriesRingHom τ hτ hle Ψ hΨ1 hΨ2 hk hW' s hs
  have hind := algebraicIndependent_of_ratiosAlgIndependent hR
  have halg : ∀ i, IsAlgebraicOverAdjoin (IsLocalRing.ResidueField z) s
      (algebraMap (MvPowerSeries σ (IsLocalRing.ResidueField z)) (ResidueSeriesFractionField z σ) (residueSeries z (C (n i)⁻¹ * τ (n i * u i))) /
        algebraMap (MvPowerSeries σ (IsLocalRing.ResidueField z)) (ResidueSeriesFractionField z σ)
          (residueSeries z (C (n' i)⁻¹ * τ (n' i * u' i)))) := by
    intro i
    obtain ⟨hn, hn', hu, hu'⟩ := hdat i
    rw [residueSeries_mul_eq_normalizedResidueSeries_mul τ hτ hS hn hu, residueSeries_mul_eq_normalizedResidueSeries_mul τ hτ hS hn' hu']
    exact isAlgebraicOverAdjoin_div (isAlgebraicOverAdjoin_mul (isAlgebraicOverAdjoin_normalizedResidueSeries τ hτ c'.e hS hMQz hMonomialUnitFactor s hΦ c'.gen ht hn) (hΦ _))
      (isAlgebraicOverAdjoin_mul (isAlgebraicOverAdjoin_normalizedResidueSeries τ hτ c'.e hS hMQz hMonomialUnitFactor s hΦ c'.gen ht hn') (hΦ _))
  have := le_of_algebraicIndependent_of_isAlgebraic_adjoin _ s hind halg
  omega

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ResidueSeriesAlgebraicity
