module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.ResidueSeries
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.AlgebraicOverAdjoin

@[expose] public section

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
