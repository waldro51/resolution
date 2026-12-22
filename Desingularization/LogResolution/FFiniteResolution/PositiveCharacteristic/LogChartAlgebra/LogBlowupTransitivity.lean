module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LocalToricProperties
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.TaylorMapAtPoint
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.TaylorMapMonomialDivisors
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.MonoidSaturation
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LaurentMonomialMembership

@[expose] public section

section IntegralUnitSeries

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels
namespace IntegralUnitSeries
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def HasIntegralUnitSeries {σ : Type} (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K) (x : K) : Prop :=
  ∃ U : MvPowerSeries σ ℤ, constantCoeff U = 1 ∧ τ x = C x * MvPowerSeries.map (Int.castRingHom K) U

theorem hasIntegralUnitSeries_one {σ : Type} (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K) : HasIntegralUnitSeries τ 1 :=
  ⟨1, map_one _, by rw [map_one, map_one, map_one, one_mul]⟩

theorem hasIntegralUnitSeries_mul {σ : Type} {τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K} {x y : K} (hx : HasIntegralUnitSeries τ x) (hy : HasIntegralUnitSeries τ y) :
    HasIntegralUnitSeries τ (x * y) := by
  obtain ⟨U, hU, hx⟩ := hx
  obtain ⟨V, hV, hy⟩ := hy
  refine ⟨U * V, by rw [map_mul, hU, hV, one_mul], ?_⟩
  rw [map_mul, hx, hy, map_mul, map_mul]; ring

theorem hasIntegralUnitSeries_inv {σ : Type} {τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K} {x : K} (hx0 : x ≠ 0) (hx : HasIntegralUnitSeries τ x) :
    HasIntegralUnitSeries τ x⁻¹ := by
  obtain ⟨U, hU, hx⟩ := hx
  refine ⟨invOfUnit U 1, by rw [constantCoeff_invOfUnit, inv_one, Units.val_one], ?_⟩
  have h1 : τ x⁻¹ * τ x = 1 := by rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
  have h2 : MvPowerSeries.map (Int.castRingHom K) U * MvPowerSeries.map (Int.castRingHom K) (invOfUnit U 1) = 1 := by
    rw [← map_mul, mul_invOfUnit U 1 (by rw [hU, Units.val_one]), map_one]
  have h3 : (C x : MvPowerSeries σ K) * C x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hx0, map_one]
  linear_combination (-(τ x⁻¹)) * h3 + (-(τ x⁻¹) * C x * C x⁻¹) * h2 +
    (C x⁻¹ * MvPowerSeries.map (Int.castRingHom K) (invOfUnit U 1)) * h1 +
    (-(C x⁻¹) * MvPowerSeries.map (Int.castRingHom K) (invOfUnit U 1) * τ x⁻¹) * hx

theorem hasIntegralUnitSeries_pow {σ : Type} {τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K} {x : K} (hx : HasIntegralUnitSeries τ x) (n : ℕ) :
    HasIntegralUnitSeries τ (x ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact hasIntegralUnitSeries_one τ
  | succ n ih => rw [pow_succ]; exact hasIntegralUnitSeries_mul ih hx

theorem hasIntegralUnitSeries_zpow {σ : Type} {τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K} {x : K} (hx0 : x ≠ 0) (hx : HasIntegralUnitSeries τ x) (n : ℤ) :
    HasIntegralUnitSeries τ (x ^ n) := by
  cases n with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact hasIntegralUnitSeries_pow hx n
  | negSucc n => rw [zpow_negSucc]; exact hasIntegralUnitSeries_inv (pow_ne_zero _ hx0) (hasIntegralUnitSeries_pow hx _)

theorem hasIntegralUnitSeries_prod {σ : Type} {τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K} {ι : Type} (s : Finset ι) (f : ι → K)
    (h : ∀ i ∈ s, HasIntegralUnitSeries τ (f i)) : HasIntegralUnitSeries τ (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact hasIntegralUnitSeries_one τ
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact hasIntegralUnitSeries_mul (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem hasIntegralUnitSeries_laurentMonomial {σ : Type} {τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K} {r : ℕ} (e : Fin r → Kˣ) (v : Fin r → σ)
    (he : ∀ i, τ (e i) = C (e i : K) * (1 + C 1 * X (v i))) (a : Fin r → ℤ) : HasIntegralUnitSeries τ (laurentMonomial e a) := by
  have hm : laurentMonomial e a = ∏ i, ((e i : K) ^ a i) := by
    unfold laurentMonomial; rw [Units.coe_prod]; simp only [Units.val_zpow_eq_zpow_val]
  rw [hm]
  refine hasIntegralUnitSeries_prod _ _ fun i _ => hasIntegralUnitSeries_zpow (e i).ne_zero ?_ (a i)
  refine ⟨1 + X (v i), by simp, ?_⟩
  rw [he i, map_add, map_one, map_one, one_mul]
  congr 2
  ext d; simp

theorem hasCoeffsIn_of_hasIntegralUnitSeries {σ : Type} {τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K} {x : K} (hx : HasIntegralUnitSeries τ x) (D : Subalgebra k K)
    (hxD : x ∈ D) : HasCoeffsIn (D : Set K) (τ x) := by
  obtain ⟨U, -, hx⟩ := hx
  intro d
  rw [hx, coeff_C_mul, coeff_map]
  exact D.mul_mem hxD (by simp)

theorem hasCoeffsIn_spanIn_of_hasIntegralUnitSeries {σ : Type} {τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K} {x : K} (hx : HasIntegralUnitSeries τ x)
    (R : Subalgebra k K) : HasCoeffsIn (spanIn R {x}) (τ x) := by
  obtain ⟨U, -, hx⟩ := hx
  intro d
  rw [hx, coeff_C_mul, coeff_map]
  show _ ∈ Submodule.span R {x}
  refine Submodule.mem_span_singleton.mpr ⟨⟨((MvPowerSeries.coeff d U : ℤ) : K), R.intCast_mem _⟩, ?_⟩
  rw [Subalgebra.smul_def, smul_eq_mul, mul_comm]; simp

def IsCoeffStable {σ : Type} (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K) (X : Set K) : Prop := ∀ g ∈ X, HasCoeffsIn X (τ g)

theorem hasCoeffsIn_of_isLocalizationOf {σ : Type} {τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K} {P S : Subalgebra k K} (hPS : IsLocalizationOf P S)
    (hP : ∀ p ∈ P, HasCoeffsIn (S : Set K) (τ p)) (h0 : ∀ f, constantCoeff (τ f) = f) :
    ∀ x ∈ S, HasCoeffsIn (S : Set K) (τ x) := by
  intro x hx
  obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hPS.2 x hx
  refine TaylorRescaling.hasCoeffsIn_of_mul_eq S (τ (a / b)) (τ b) (τ a) (hP b hb) (hP a ha) (by rw [h0]; exact hbu) ?_
  rw [← map_mul, div_mul_cancel₀ _ hbu.2.1]

theorem hasCoeffsIn_mul_spanIn {σ : Type} {R : Subalgebra k K} {X : Set K} {F G : MvPowerSeries σ K}
    (hF : HasCoeffsIn (R : Set K) F) (hG : HasCoeffsIn (spanIn R X) G) : HasCoeffsIn (spanIn R X) (F * G) := by
  classical
  intro d
  rw [coeff_mul]
  refine Submodule.sum_mem _ fun p _ => ?_
  have : coeff p.1 F * coeff p.2 G = (⟨coeff p.1 F, hF p.1⟩ : R) • coeff p.2 G := by
    rw [Subalgebra.smul_def, smul_eq_mul]
  rw [this]; exact Submodule.smul_mem _ _ (hG p.2)

theorem isCoeffStable_spanIn {σ : Type} {τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K} {R : Subalgebra k K} {X : Set K}
    (hR : ∀ x ∈ R, HasCoeffsIn (R : Set K) (τ x)) (hX : ∀ s ∈ X, HasCoeffsIn (spanIn R X) (τ s)) :
    IsCoeffStable τ (spanIn R X) := by
  intro g hg
  have hg' : g ∈ Submodule.span R X := hg
  clear hg
  induction hg' using Submodule.span_induction with
  | mem x hx => exact hX x hx
  | zero => intro d; rw [map_zero, map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => intro d; rw [map_add, map_add]; exact Submodule.add_mem _ (hx d) (hy d)
  | smul r x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul, map_mul]
    exact hasCoeffsIn_mul_spanIn (hR _ r.2) hx

theorem isCoeffStable_spanIn_mul {σ : Type} {τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K} {R : Subalgebra k K} {X Y : Set K}
    (hR : ∀ x ∈ R, HasCoeffsIn (R : Set K) (τ x)) (hX : IsCoeffStable τ X) (hY : IsCoeffStable τ Y) :
    IsCoeffStable τ (spanIn R {f | ∃ a ∈ X, ∃ b ∈ Y, f = a * b}) := by
  classical
  refine isCoeffStable_spanIn hR ?_
  rintro _ ⟨a, ha, b, hb, rfl⟩ d
  rw [map_mul, coeff_mul]
  refine Submodule.sum_mem _ fun p _ => Submodule.subset_span ⟨_, hX a ha p.1, _, hY b hb p.2, rfl⟩

theorem isCoeffStable_one {σ : Type} {τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K} {R : Subalgebra k K}
    (hR : ∀ x ∈ R, HasCoeffsIn (R : Set K) (τ x)) : IsCoeffStable τ ((1 : Submodule R K) : Set K) := by
  rintro g hg d
  obtain ⟨y, rfl⟩ := Submodule.mem_one.mp hg
  exact Submodule.mem_one.mpr ⟨⟨_, hR _ y.2 d⟩, rfl⟩

open scoped Pointwise in
theorem isCoeffStable_pow {σ : Type} {τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K} {R : Subalgebra k K}
    (hR : ∀ x ∈ R, HasCoeffsIn (R : Set K) (τ x)) (M : Submodule R K) (hM : IsCoeffStable τ (M : Set K)) (n : ℕ) :
    IsCoeffStable τ ((M ^ n : Submodule R K) : Set K) := by
  induction n with
  | zero => rw [pow_zero]; exact isCoeffStable_one hR
  | succ n ih =>
    rw [pow_succ, Submodule.mul_eq_span_mul_set]
    have : ((M ^ n : Submodule R K) : Set K) * (M : Set K) =
        {f | ∃ a ∈ ((M ^ n : Submodule R K) : Set K), ∃ b ∈ (M : Set K), f = a * b} := by
      ext f; simp only [Set.mem_mul, Set.mem_setOf_eq]
      constructor
      · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
      · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
    rw [this]
    exact isCoeffStable_spanIn_mul hR ih hM

theorem spanIn_spanIn_of_le {R S : Subalgebra k K} (h : R ≤ S) (X : Set K) : spanIn S (spanIn R X) = spanIn S X := by
  apply le_antisymm (α := Set K)
  · show (Submodule.span S (spanIn R X) : Set K) ⊆ Submodule.span S X
    refine Submodule.span_le.mpr fun x hx => ?_
    have hx' : x ∈ Submodule.span R X := hx
    clear hx
    induction hx' using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span hy
    | zero => exact Submodule.zero_mem _
    | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
    | smul r y _ hy =>
      have : (r • y : K) = (⟨(r : K), h r.2⟩ : S) • y := by rw [Subalgebra.smul_def, Subalgebra.smul_def]
      rw [this]; exact Submodule.smul_mem _ _ hy
  · exact Submodule.span_mono (Submodule.subset_span (R := R) (s := X))

theorem spanIn_mono {R : Subalgebra k K} {X Y : Set K} (h : X ⊆ Y) : spanIn R X ⊆ spanIn R Y :=
  Submodule.span_mono h

theorem subset_spanIn {R : Subalgebra k K} (X : Set K) : X ⊆ spanIn R X := Submodule.subset_span

theorem mem_of_pow_eq_sum_of_isValuationSubalgebra {O : Subalgebra k K} (hO : IsValuationSubalgebra O) {y : K} {n : ℕ} (hn : 0 < n) (d : ℕ → K)
    (hd : ∀ i < n, d i ∈ O) (hy : y ^ n = ∑ i ∈ Finset.range n, d i * y ^ i) : y ∈ O := by
  rcases hO y with h | h
  · exact h
  · by_cases hy0 : y = 0
    · rw [hy0]; exact O.zero_mem
    have key : y = ∑ i ∈ Finset.range n, d i * y⁻¹ ^ (n - 1 - i) := by
      have e1 : y = y ^ n * y⁻¹ ^ (n - 1) := by
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        rw [Nat.add_sub_cancel, pow_succ, mul_comm (y ^ m) y, mul_assoc, ← mul_pow, mul_inv_cancel₀ hy0,
          one_pow, mul_one]
      calc y = y ^ n * y⁻¹ ^ (n - 1) := e1
        _ = (∑ i ∈ Finset.range n, d i * y ^ i) * y⁻¹ ^ (n - 1) := by rw [hy]
        _ = _ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hi' : i < n := Finset.mem_range.mp hi
          obtain ⟨j, hj⟩ : ∃ j, n - 1 = i + j := ⟨n - 1 - i, by omega⟩
          rw [mul_assoc, hj, show i + j - i = j by omega, pow_add, ← mul_assoc (y ^ i), ← mul_pow,
            mul_inv_cancel₀ hy0, one_pow, one_mul]
    rw [key]
    exact O.sum_mem fun i hi => O.mul_mem (hd i (Finset.mem_range.mp hi)) (O.pow_mem h _)

theorem exists_mul_mem_of_isIntegral (hB : SubalgebraSpecProperties k) {A₀ D : Subalgebra k K} (hD : IsNormal D) (U : Set K) (hU1 : (1 : K) ∈ U)
    (hUm : ∀ a ∈ U, ∀ b ∈ U, a * b ∈ U) (hUD : U ⊆ D) (hA : ∀ c ∈ A₀, ∃ u ∈ U, u * c ∈ D)
    {x : K} (hx : IsIntegral A₀ x) : ∃ u ∈ U, u * x ∈ D := by
  classical
  obtain ⟨p, hpm, hpx⟩ := hx
  have hc : ∀ i, ∃ u ∈ U, u * (p.coeff i : K) ∈ D := fun i => hA _ (p.coeff i).2
  choose uf huU huD using hc
  have hprodU : ∀ s : Finset ℕ, ∏ i ∈ s, uf i ∈ U := by
    intro s
    induction s using Finset.induction_on with
    | empty => rw [Finset.prod_empty]; exact hU1
    | insert a s ha ih => rw [Finset.prod_insert ha]; exact hUm _ (huU a) _ ih
  obtain ⟨u, hu⟩ : ∃ u, u = ∏ i ∈ Finset.range p.natDegree, uf i := ⟨_, rfl⟩
  have huU' : u ∈ U := hu ▸ hprodU _
  refine ⟨u, huU', hD _ ?_⟩
  have hsum : x ^ p.natDegree + ∑ i ∈ Finset.range p.natDegree, (p.coeff i : K) * x ^ i = 0 := by
    have := hpx
    rw [hpm.as_sum] at this
    simpa [Polynomial.eval₂_finsetSum] using this
  refine hB.normal_val.mpr fun O hO hDO => ?_
  rcases Nat.eq_zero_or_pos p.natDegree with hn | hn
  · exfalso; rw [hn] at hsum; simp at hsum
  refine mem_of_pow_eq_sum_of_isValuationSubalgebra hO hn (fun i => -((p.coeff i : K) * u ^ (p.natDegree - i))) (fun i hi => ?_) ?_
  · apply hDO; apply D.neg_mem
    have hu2 : u = uf i * ∏ j ∈ (Finset.range p.natDegree).erase i, uf j := by
      rw [hu, Finset.mul_prod_erase (Finset.range p.natDegree) uf (Finset.mem_range.mpr hi)]
    obtain ⟨m, hm⟩ : ∃ m, p.natDegree - i = m + 1 := ⟨p.natDegree - i - 1, by omega⟩
    have e : (p.coeff i : K) * u ^ (m + 1) = (uf i * (p.coeff i : K)) *
        ((∏ j ∈ (Finset.range p.natDegree).erase i, uf j) * u ^ m) := by
      calc (p.coeff i : K) * u ^ (m + 1) = (p.coeff i : K) * u ^ m * u := by ring
        _ = (p.coeff i : K) * u ^ m * (uf i * ∏ j ∈ (Finset.range p.natDegree).erase i, uf j) := by
          rw [← hu2]
        _ = _ := by ring
    rw [hm, e]
    refine D.mul_mem (huD i) (D.mul_mem (D.prod_mem fun j _ => hUD (huU j)) (D.pow_mem (hUD huU') _))
  · have hx' := eq_neg_of_add_eq_zero_left hsum
    rw [mul_pow, hx', mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i < p.natDegree := Finset.mem_range.mp hi
    have : u ^ p.natDegree = u ^ (p.natDegree - i) * u ^ i := by rw [← pow_add]; congr 1; omega
    rw [this, mul_pow]; ring

theorem le_of_isLocalizationOf_of_dominates {A R₀ R' R₁ : Subalgebra k K} (hA : IsLocalizationOf A R₀) (h0 : R₀ ≤ R') (hA1 : A ≤ R₁)
    (hd : Dominates R' R₁) : R₀ ≤ R₁ := by
  intro x hx
  obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hA.2 x hx
  have hb1 : IsUnitIn R₁ b := by
    by_contra hn
    have h2 := hd.2 (show b ∈ nonUnitsIn R₁ from ⟨hA1 hb, hn⟩)
    exact h2.2 ⟨h0 hbu.1, hbu.2.1, h0 hbu.2.2⟩
  rw [div_eq_mul_inv]; exact R₁.mul_mem (hA1 ha) hb1.2.2

theorem dominates_trans {R₀ R₁ R₂ : Subalgebra k K} (h2 : Dominates R₂ R₁) (h1 : Dominates R₁ R₀) :
    Dominates R₂ R₀ := ⟨le_trans h1.1 h2.1, fun _ hx => h2.2 (h1.2 hx)⟩

end IntegralUnitSeries
end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels

end IntegralUnitSeries

section NormalizedBlowupChartCoeffs

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels
namespace IntegralUnitSeries
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isUnitIn_mul {R : Subalgebra k K} {a b : K} (ha : IsUnitIn R a) (hb : IsUnitIn R b) : IsUnitIn R (a * b) := by
  refine ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, ?_⟩
  rw [mul_inv]
  exact R.mul_mem ha.2.2 hb.2.2

theorem isUnitIn_mono {R S : Subalgebra k K} (h : R ≤ S) {a : K} (ha : IsUnitIn R a) : IsUnitIn S a :=
  ⟨h ha.1, ha.2.1, h ha.2.2⟩

theorem exists_mul_mem_of_mem_adjoin {U : Set K} {D : Subalgebra k K} (hU1 : (1 : K) ∈ U) (hUm : ∀ a ∈ U, ∀ b ∈ U, a * b ∈ U)
    (hUD : U ⊆ D) {G : Set K} (hG : ∀ g ∈ G, ∃ u ∈ U, u * g ∈ D) : ∀ x ∈ Algebra.adjoin k G, ∃ u ∈ U, u * x ∈ D := by
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hG x hx
  | algebraMap c =>
    refine ⟨1, hU1, ?_⟩
    rw [one_mul]
    exact D.algebraMap_mem c
  | add x y _ _ hx hy =>
    obtain ⟨u, hu, hux⟩ := hx
    obtain ⟨v, hv, hvy⟩ := hy
    refine ⟨u * v, hUm _ hu _ hv, ?_⟩
    have e : u * v * (x + y) = v * (u * x) + u * (v * y) := by ring
    rw [e]
    exact D.add_mem (D.mul_mem (hUD hv) hux) (D.mul_mem (hUD hu) hvy)
  | mul x y _ _ hx hy =>
    obtain ⟨u, hu, hux⟩ := hx
    obtain ⟨v, hv, hvy⟩ := hy
    refine ⟨u * v, hUm _ hu _ hv, ?_⟩
    have e : u * v * (x * y) = (u * x) * (v * y) := by ring
    rw [e]
    exact D.mul_mem hux hvy

theorem hasCoeffsIn_of_mem_spec_normalizedBlowupChart (hB : SubalgebraSpecProperties k) (hCS : LogChartSaturatedBaseChange k) {π : IdealSheaf k K} {A' R : Subalgebra k K} {r c d : ℕ}
    {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)} {y : Fin c → K} {W : Fin d → K} {a₀ : Fin r → ℤ}
    (hLC : IsLogChart π A' e Q y W a₀) (hR : R ∈ spec A')
    (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin r ⊕ Fin c ⊕ Fin d) K) (hτ : IsTaylorMap (k := k) e y W 1 τ)
    (hτA : ∀ f ∈ A', HasCoeffsIn (A' : Set K) (τ f))
    {T : Set K} (hTf : T.Finite) (ex : K → (Fin r → ℤ)) (hex : ∀ t ∈ T, ex t ∈ Q ∧ t = laurentMonomial e (ex t))
    {s : K} (hs : s ∈ T) {R' : Subalgebra k K} (hR' : R' ∈ spec (normalizedBlowupChart R T s)) :
    ∀ x ∈ R', HasCoeffsIn (R' : Set K) (τ x) := by
  classical
  have hRloc : IsLocalizationOf A' R := (hB.spec_iff.mp hR).2
  have hR'loc : IsLocalizationOf (normalizedBlowupChart R T s) R' := (hB.spec_iff.mp hR').2
  obtain ⟨Gq, hGq⟩ := AddSubmonoid.isAddFG_iff.mp hLC.2.1
  let Q₁ : AddSubmonoid (Fin r → ℤ) :=
    AddSubmonoid.closure ((Gq : Set (Fin r → ℤ)) ∪ (fun t => ex t - ex s) '' T)
  have hQQ₁ : Q ≤ Q₁ := by
    rw [← hGq]
    exact AddSubmonoid.closure_mono Set.subset_union_left
  have hfin : ((Gq : Set (Fin r → ℤ)) ∪ (fun t => ex t - ex s) '' T).Finite :=
    Gq.finite_toSet.union (hTf.image _)
  have hQ₁fg : Q₁.FG := (AddSubmonoid.fg_iff _).mpr ⟨_, rfl, hfin⟩
  let Q' := LogBlowupPoints.saturation Q₁
  have hQQ' : Q ≤ Q' := le_trans hQQ₁ (LogBlowupPoints.le_saturation Q₁)
  let D := Algebra.adjoin k ((A' : Set K) ∪ {f | ∃ a ∈ Q', f = laurentMonomial e a})
  have hDn : IsNormal D := (hCS K π (fun _ => ({laurentMonomial e a₀} : Set K)) A' r c d e Q Q' y W a₀ hLC hQQ'
    (LogBlowupPoints.saturation_fg Q₁ hQ₁fg) (LogBlowupPoints.mem_saturation_of_nsmul_mem_saturation Q₁) (fun _ _ => rfl)).1
  have hA'D : A' ≤ D := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hmD : ∀ a ∈ Q', laurentMonomial e a ∈ D := fun a ha => Algebra.subset_adjoin (Or.inr ⟨a, ha, rfl⟩)
  have hτD : ∀ f ∈ D, HasCoeffsIn (D : Set K) (τ f) := by
    intro f hf
    induction hf using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | ⟨a, ha, rfl⟩
      · exact fun n => hA'D (hτA x hx n)
      · exact hasCoeffsIn_of_hasIntegralUnitSeries (hasIntegralUnitSeries_laurentMonomial e (fun i => Sum.inl i) hτ.2.1 a) D (hmD a ha)
    | algebraMap c => exact fun n => hA'D (hτA _ (A'.algebraMap_mem c) n)
    | add x y _ _ hx hy =>
      intro n
      rw [map_add, map_add]
      exact D.add_mem (hx n) (hy n)
    | mul x y _ _ hx hy =>
      rw [map_mul]
      exact CoefficientLifts.hasCoeffsIn_mul D hx hy
  let A₀ := Algebra.adjoin k ((R : Set K) ∪ (fun f => f / s) '' T)
  have hts : ∀ t ∈ T, t / s = laurentMonomial e (ex t - ex s) := by
    intro t ht
    have h1 := MonomialNonUnits.laurentMonomial_add e (ex t - ex s) (ex s)
    rw [sub_add_cancel] at h1
    conv_lhs => rw [(hex t ht).2, (hex s hs).2]
    rw [h1, mul_div_cancel_right₀ _ (MonomialNonUnits.laurentMonomial_ne_zero e _)]
  let U : Set K := {u | u ∈ A' ∧ IsUnitIn R u}
  have hU1 : (1 : K) ∈ U := ⟨A'.one_mem, MonomialNonUnits.isUnitIn_one R⟩
  have hUm : ∀ a ∈ U, ∀ b ∈ U, a * b ∈ U := fun a ha b hb => ⟨A'.mul_mem ha.1 hb.1, isUnitIn_mul ha.2 hb.2⟩
  have hUD : U ⊆ D := fun u hu => hA'D hu.1
  have hA₀ : ∀ x ∈ A₀, ∃ u ∈ U, u * x ∈ D := by
    refine exists_mul_mem_of_mem_adjoin hU1 hUm hUD fun g hg => ?_
    rcases hg with hg | ⟨t, ht, rfl⟩
    · obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hRloc.2 g hg
      refine ⟨b, ⟨hb, hbu⟩, ?_⟩
      rw [mul_div_cancel₀ _ hbu.2.1]
      exact hA'D ha
    · refine ⟨1, hU1, ?_⟩
      rw [one_mul]
      show t / s ∈ D
      rw [hts t ht]
      exact hmD _ (LogBlowupPoints.le_saturation Q₁ (AddSubmonoid.subset_closure (Or.inr ⟨t, ht, rfl⟩)))
  have hBD : ∀ x ∈ normalizedBlowupChart R T s, ∃ u ∈ U, u * x ∈ D :=
    exists_mul_mem_of_mem_adjoin hU1 hUm hUD fun g hg => exists_mul_mem_of_isIntegral hB hDn U hU1 hUm hUD hA₀ hg
  have hRA₀ : (R : Set K) ⊆ A₀ := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hA₀B : ∀ x ∈ A₀, x ∈ normalizedBlowupChart R T s := fun x hx =>
    Algebra.subset_adjoin (isIntegral_algebraMap (R := A₀) (x := (⟨x, hx⟩ : A₀)))
  have hBR' : ∀ x ∈ normalizedBlowupChart R T s, x ∈ R' := fun x hx => hR'loc.1 hx
  have hRR' : R ≤ R' := fun x hx => hBR' x (hA₀B x (hRA₀ hx))
  have hA'R' : A' ≤ R' := le_trans hRloc.1 hRR'
  have hQ₁A₀ : ∀ a ∈ Q₁, laurentMonomial e a ∈ A₀ := by
    intro a ha
    induction ha using AddSubmonoid.closure_induction with
    | mem a ha =>
      rcases ha with ha | ⟨t, ht, rfl⟩
      · have haQ : a ∈ Q := by
          rw [← hGq]
          exact AddSubmonoid.subset_closure ha
        obtain ⟨-, hP, -⟩ := hLC.2.2.2.2.1
        exact hRA₀ (hRloc.1 (hP (Or.inl (Or.inl ⟨a, haQ, rfl⟩))))
      · rw [← hts t ht]
        exact Algebra.subset_adjoin (Or.inr ⟨t, ht, rfl⟩)
    | zero =>
      rw [MonomialNonUnits.laurentMonomial_zero]
      exact A₀.one_mem
    | add a b _ _ ha hb =>
      rw [MonomialNonUnits.laurentMonomial_add]
      exact A₀.mul_mem ha hb
  have hDR' : D ≤ R' := by
    refine Algebra.adjoin_le fun x hx => ?_
    rcases hx with hx | ⟨a, ha, rfl⟩
    · exact hA'R' hx
    · obtain ⟨n, hn, hna⟩ := ha
      refine hBR' _ (Algebra.subset_adjoin ?_)
      refine IsIntegral.of_pow hn ?_
      rw [← MonomialNonUnits.laurentMonomial_nsmul]
      exact isIntegral_algebraMap (R := A₀) (x := (⟨_, hQ₁A₀ _ hna⟩ : A₀))
  intro x hx
  refine hasCoeffsIn_of_isLocalizationOf hR'loc ?_ hτ.1 x hx
  intro b hb
  obtain ⟨u, ⟨huA, huR⟩, hub⟩ := hBD b hb
  exact TaylorRescaling.hasCoeffsIn_of_mul_eq R' (τ b) (τ u) (τ (u * b)) (fun n => hA'R' (hτA u huA n))
    (fun n => hDR' (hτD _ hub n)) (by rw [hτ.1]; exact isUnitIn_mono hRR' huR) (by rw [← map_mul, mul_comm])

end IntegralUnitSeries
end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels

end NormalizedBlowupChartCoeffs

section CoeffStableProductIdeals

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels
namespace IntegralUnitSeries
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isOpenIn_self (hV : VarietyProperties k) {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) : IsOpenIn W W :=
  ⟨subset_rfl, fun _ hR => hV.pt hW hR⟩

theorem le_of_le_of_dominates (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) {R S₀ R' : Subalgebra k K}
    (hR : R ∈ W) (hS₀ : S₀ ∈ W) (hRR' : R ≤ R') (hR'l : IsLocalSubalgebra R') (hd : Dominates R' S₀) : R ≤ S₀ := by
  obtain ⟨A, hA, hRA, hAW⟩ := hV.pt hW hR
  have hAR : IsLocalizationOf A R := (hB.spec_iff.mp hRA).2
  obtain ⟨R₁, ⟨hR₁A, hd₁⟩, -⟩ := hB.centre hR'l (le_trans hAR.1 hRR')
  have h1 : R₁ = S₀ := hV.dom_eq hW (hAW hR₁A) hS₀ hR'l hd₁ hd
  subst h1
  exact le_of_isLocalizationOf_of_dominates hAR hRR' (hB.spec_iff.mp hR₁A).2.1 hd₁

theorem spanIn_subset_of_subset {R : Subalgebra k K} {X : Set K} (h : X ⊆ R) : spanIn R X ⊆ R := by
  intro x hx
  have hx' : x ∈ Submodule.span R X := hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem y hy => exact h hy
  | zero => exact R.zero_mem
  | add y z _ _ hy hz => exact R.add_mem hy hz
  | smul r y _ hy => rw [Subalgebra.smul_def, smul_eq_mul]; exact R.mul_mem r.2 hy

theorem spanIn_subset_spanIn_of_le {R R' : Subalgebra k K} (h : R ≤ R') (X : Set K) : spanIn R X ⊆ spanIn R' X := by
  rw [← spanIn_spanIn_of_le h X]; exact subset_spanIn _

theorem pullback_subset (hV : VarietyProperties k) (hI : IdealSheafProperties k) {X : BirationalSpace k K} {π₀ : IdealSheaf k K} (hX : IsNormalSeparatedVariety X)
    (hπ₀ : IsCoherentIdeal X π₀) {R : Subalgebra k K} : pullback X π₀ R ⊆ R := by
  refine spanIn_subset_of_subset ?_
  rintro f ⟨R₀, hR₀, hd, hf⟩
  exact hd.1 ((hI.at_pt (isOpenIn_self hV hX) hπ₀ hR₀).1 hf)

theorem pullback_subset_of_dominates (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) {X V : BirationalSpace k K} {π₀ : IdealSheaf k K} (hX : IsNormalSeparatedVariety X)
    (hπ₀ : IsCoherentIdeal X π₀) (hVX : LiesOver V X) {R R₀ R' : Subalgebra k K} (hRR' : R ≤ R') (hR'l : IsLocalSubalgebra R')
    (hR₀ : R₀ ∈ V) (hd : Dominates R' R₀) : pullback X π₀ R ⊆ pullback X π₀ R' := by
  obtain ⟨R₀₀, hR₀₀, hd₀⟩ := hVX R₀ hR₀
  have hd' := dominates_trans hd hd₀
  have hG : {f | ∃ S ∈ X, Dominates R S ∧ f ∈ π₀ S} ⊆ pullback X π₀ R' := by
    rintro f ⟨S, hS, hdS, hf⟩
    have hle : S ≤ R₀₀ := le_of_le_of_dominates hB hV hX hS hR₀₀ (le_trans hdS.1 hRR') hR'l hd'
    have hf' : f ∈ π₀ R₀₀ := by
      rw [hI.gen hX hπ₀ hS hR₀₀ hle]; exact subset_spanIn _ hf
    exact subset_spanIn _ ⟨R₀₀, hR₀₀, hd', hf'⟩
  intro x hx
  have h1 := spanIn_subset_spanIn_of_le hRR' _ hx
  have h2 : spanIn R' {f | ∃ S ∈ X, Dominates R S ∧ f ∈ π₀ S} ⊆ spanIn R' (pullback X π₀ R') :=
    spanIn_mono hG
  have h3 : spanIn R' (pullback X π₀ R') = pullback X π₀ R' := spanIn_spanIn_of_le le_rfl _
  exact h3 ▸ h2 h1

theorem spanIn_pullback_subset_of_dominates (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) {Xs V : BirationalSpace k K} {π₀ : IdealSheaf k K}
    (hX : IsNormalSeparatedVariety Xs) (hπ₀ : IsCoherentIdeal Xs π₀) (hVX : LiesOver V Xs) {R R₀ R' : Subalgebra k K} (hRR' : R ≤ R')
    (hR'l : IsLocalSubalgebra R') (hR₀ : R₀ ∈ V) (hd : Dominates R' R₀) : spanIn R (pullback Xs π₀ R) ⊆ pullback Xs π₀ R' := by
  intro x hx
  have h1 := spanIn_subset_spanIn_of_le hRR' _ hx
  have h2 := spanIn_mono (R := R') (pullback_subset_of_dominates hB hV hI hX hπ₀ hVX hRR' hR'l hR₀ hd) h1
  have h3 : spanIn R' (pullback Xs π₀ R') = pullback Xs π₀ R' := spanIn_spanIn_of_le le_rfl _
  exact h3 ▸ h2

theorem isCoeffStable_mulIdeal_powIdeal (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hTaylorPreservesMonomial : TaylorMapPreservesMonomialDivisors k) (hMonomialsMemMono : MonomialsMemMono k)
    {Xs V : BirationalSpace k K} {π₀ J J' : IdealSheaf k K} (hX : IsNormalSeparatedVariety Xs) (hπ₀ : IsCoherentIdeal Xs π₀) (hVv : IsNormalSeparatedVariety V)
    (hVX : LiesOver V Xs) (hJ : IsCoherentIdeal V J) (hV1 : IsNormalSeparatedVariety (normalizedBlowup V J))
    (hJ'm : ∀ R ∈ normalizedBlowup V J, IsMonomialIdeal (pullback Xs π₀) J' R)
    {R : Subalgebra k K} (hR : R ∈ V) (hRpt : IsPoint R) (lc : LogCoordinates R (pullback Xs π₀ R))
    {σ : Type} [Finite σ] (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K) (h0 : ∀ f, constantCoeff (τ f) = f)
    (v : Fin lc.r → σ) (he : ∀ i, τ (lc.e i) = C (lc.e i : K) * (1 + C 1 * X (v i)))
    {T : Set K} (hT : ∀ t ∈ T, ∃ a, t = laurentMonomial lc.e a) (hJRT : J R = spanIn R T)
    (d₀ : ℕ) {R' : Subalgebra k K} (hR' : R' ∈ normalizedBlowup V J) (hRR' : R ≤ R')
    (hτR' : ∀ x ∈ R', HasCoeffsIn (R' : Set K) (τ x)) :
    IsCoeffStable τ (mulIdeal (powIdeal (pullback V J) d₀) J' R') := by
  obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd⟩ := id hR'
  have hR'pt : IsPoint R' := by obtain ⟨A, hA, h, -⟩ := hV.pt hV1 hR'; exact ⟨A, hA, h⟩
  have hR'l : IsLocalSubalgebra R' := (hB.pt hR'pt).1
  have hRR₀ : R ≤ R₀ := le_of_le_of_dominates hB hV hVv hR hR₀ hRR' hR'l hd
  have hpull : pullback V J R' = spanIn R' T := by
    rw [hI.pull_at hVv hR₀ hR'l hd, hI.gen hVv hJ hR hR₀ hRR₀, hJRT, spanIn_spanIn_of_le hRR₀,
      spanIn_spanIn_of_le hd.1]
  have hPs : IsCoeffStable τ (spanIn R' T) := by
    refine isCoeffStable_spanIn hτR' fun t ht => ?_
    obtain ⟨a, rfl⟩ := hT t ht
    exact fun n => spanIn_mono (Set.singleton_subset_iff.mpr ht)
      (hasCoeffsIn_spanIn_of_hasIntegralUnitSeries (hasIntegralUnitSeries_laurentMonomial lc.e v he a) R' n)
  have hpow : IsCoeffStable τ (powIdeal (pullback V J) d₀ R') := by
    show IsCoeffStable τ (((Submodule.span R' (pullback V J R')) ^ d₀ : Submodule R' K) : Set K)
    refine isCoeffStable_pow hτR' _ ?_ d₀
    show IsCoeffStable τ (spanIn R' (pullback V J R'))
    rw [hpull, spanIn_spanIn_of_le le_rfl]; exact hPs
  have hπR : pullback Xs π₀ R ⊆ R := pullback_subset hV hI hX hπ₀
  obtain ⟨b₀, hb₀Q, -, hrad⟩ := lc.bdry
  have hgR : laurentMonomial lc.e b₀ ∈ R := ((hMonomialsMemMono K (pullback Xs π₀) R hRpt hπR lc b₀ hb₀Q).1).1
  have hgrad : laurentMonomial lc.e b₀ ∈ radicalIn R (pullback Xs π₀ R) := by
    rw [hrad]
    exact ⟨hgR, 1, by rw [pow_one]; exact subset_spanIn _ rfl⟩
  obtain ⟨n, hn⟩ := hgrad.2
  have hn' : laurentMonomial lc.e b₀ ^ n ∈ pullback Xs π₀ R' := spanIn_pullback_subset_of_dominates hB hV hI hX hπ₀ hVX hRR' hR'l hR₀ hd hn
  have hJ' : IsCoeffStable τ (J' R') := by
    rw [hJ'm R' hR']
    refine isCoeffStable_spanIn hτR' fun m hm => ?_
    have hm' := hm.2
    obtain ⟨n', hn''⟩ := (hm'.2.2 hn').2
    have key := hTaylorPreservesMonomial K R' hR'pt τ (laurentMonomial lc.e b₀) m h0 hτR' (hRR' hgR) (MonomialNonUnits.laurentMonomial_ne_zero _ _)
      (hasCoeffsIn_spanIn_of_hasIntegralUnitSeries (hasIntegralUnitSeries_laurentMonomial lc.e v he b₀) R') hm'.1 hm'.2.1
      ⟨hRR' hgR, n * n', by rw [pow_mul]; exact hn''⟩
    exact fun d => spanIn_mono (Set.singleton_subset_iff.mpr hm) (key d)
  exact isCoeffStable_spanIn_mul hτR' hpow hJ'

end IntegralUnitSeries
end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels

end CoeffStableProductIdeals

section LogBlowupTransitivity

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels
namespace IntegralUnitSeries
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem spanIn_subset_spanIn_of_subset {R : Subalgebra k K} {X Y : Set K} (h : X ⊆ spanIn R Y) : spanIn R X ⊆ spanIn R Y := by
  intro x hx
  have h1 := spanIn_mono (R := R) h hx
  rwa [spanIn_spanIn_of_le (le_refl R) Y] at h1

theorem isMonomialIdeal_extendFromOpen (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) (hGC : LogChartOnBasicOpen k)
    (hLogChartTaylorExistsUnique : LogChartTaylorMapExistsUnique k) (hCS : LogChartSaturatedBaseChange k) (hML : TaylorStableIdealMonomial k) (hMonomialDivisorUnitMul : MonomialDivisorEqUnitMulMonomial k) (hTaylorPreservesMonomialDiv : TaylorMapPreservesMonomialDivisors k)
    (hMonomialsMemMono : MonomialsMemMono k) {Xs V : BirationalSpace k K} {π₀ J J' : IdealSheaf k K} (hX : IsNormalSeparatedVariety Xs) (hπ₀ : IsCoherentIdeal Xs π₀)
    (hVv : IsNormalSeparatedVariety V) (hVX : LiesOver V Xs) (hgood : ∀ R ∈ V, IsLogRegular (pullback Xs π₀) R)
    (hJ : IsCoherentIdeal V J) (hJm : ∀ R ∈ V, IsMonomialIdeal (pullback Xs π₀) J R) (hV1 : IsNormalSeparatedVariety (normalizedBlowup V J))
    (hJ'm : ∀ R ∈ normalizedBlowup V J, IsMonomialIdeal (pullback Xs π₀) J' R) (d₀ : ℕ) {R : Subalgebra k K} (hR : R ∈ V) :
    IsMonomialIdeal (pullback Xs π₀) (extendFromOpen (normalizedBlowup V J) (mulIdeal (powIdeal (pullback V J) d₀) J')) R := by
  classical
  obtain ⟨A₁, hA₁, hRA₁, hA₁V⟩ := hV.pt hVv hR
  have hRpt : IsPoint R := ⟨A₁, hA₁, hRA₁⟩
  obtain ⟨-, -, -, hRnoeth, -⟩ := hB.pt hRpt
  let lc : LogCoordinates R (pullback Xs π₀ R) := (hgood R hR).some
  have hπV : IsCoherentIdeal V (pullback Xs π₀) := (hI.pull_idl hX (isOpenIn_self hV hVv) hVX hπ₀).1
  have hπR : pullback Xs π₀ R ⊆ R := pullback_subset hV hI hX hπ₀
  obtain ⟨S, hSf, hSA, -, hSR⟩ := hπV A₁ hA₁ hA₁V
  obtain ⟨s₀, hs₀A, hs₀u, a₀, hLC⟩ := hGC K (pullback Xs π₀) A₁ R hA₁ hRA₁ ⟨S, hSf, hSA, hSR⟩ lc
  have hRA' : R ∈ spec (localizationAway A₁ s₀) := by
    rw [(hB.away_chart hA₁ hs₀A hs₀u.2.1).2]; exact ⟨hRA₁, hs₀u⟩
  have hRloc : IsLocalizationOf (localizationAway A₁ s₀) R := (hB.spec_iff.mp hRA').2
  obtain ⟨τ, hτ, hτA⟩ := (hLogChartTaylorExistsUnique K (pullback Xs π₀) (localizationAway A₁ s₀) lc.r lc.c lc.d lc.e lc.Q lc.y lc.W a₀ hLC).1 1
  have hτA' := hτA (localizationAway A₁ s₀).one_mem
  have hτR : ∀ f ∈ R, HasCoeffsIn (R : Set K) (τ f) :=
    hasCoeffsIn_of_isLocalizationOf hRloc (fun p hp n => hRloc.1 (hτA' p hp n)) hτ.1
  have hJR := hJm R hR
  obtain ⟨hJRR, hJRspan, -⟩ := hI.at_pt (isOpenIn_self hV hVv) hJ hR
  let Se : Set K := {x | x ∈ J R ∧ ∃ a ∈ lc.Q, x = laurentMonomial lc.e a}
  have hSe : J R = spanIn R Se := by
    apply le_antisymm (α := Set K)
    · intro x hx
      rw [hJR] at hx
      refine spanIn_subset_spanIn_of_subset (fun m hm => ?_) hx
      obtain ⟨a, haQ, hu⟩ := hMonomialDivisorUnitMul K (pullback Xs π₀) R hRpt lc m hm.2
      have hm0 : m ≠ 0 := hm.2.2.1
      have hea : laurentMonomial lc.e a ∈ J R := by
        have e1 : laurentMonomial lc.e a = (m / laurentMonomial lc.e a)⁻¹ * m := by
          rw [inv_div, div_mul_cancel₀ _ hm0]
        rw [e1, ← hJRspan]
        have : (m / laurentMonomial lc.e a)⁻¹ * m = (⟨_, hu.2.2⟩ : R) • m := by rw [Subalgebra.smul_def, smul_eq_mul]
        rw [this]; exact Submodule.smul_mem _ _ (Submodule.subset_span hm.1)
      have e2 : m = (⟨_, hu.1⟩ : R) • laurentMonomial lc.e a := by
        rw [Subalgebra.smul_def, smul_eq_mul, div_mul_cancel₀ _ (MonomialNonUnits.laurentMonomial_ne_zero _ _)]
      rw [e2]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨hea, a, haQ, rfl⟩)
    · rw [← hJRspan]; exact spanIn_mono fun x hx => hx.1
  obtain ⟨T, hTSe, hTf, hTspan⟩ := hB.fin_span (A := R) (S := Se) hRnoeth (fun x hx => hJRR hx.1)
  have hJRT : J R = spanIn R T := by rw [hSe]; exact hTspan.symm
  let ex : K → (Fin lc.r → ℤ) := fun t => if h : ∃ a ∈ lc.Q, t = laurentMonomial lc.e a then h.choose else 0
  have hex : ∀ t ∈ T, ex t ∈ lc.Q ∧ t = laurentMonomial lc.e (ex t) := by
    intro t ht
    have h : ∃ a ∈ lc.Q, t = laurentMonomial lc.e a := (hTSe ht).2
    simp only [ex, dif_pos h]; exact h.choose_spec
  have hτR' : ∀ R' ∈ normalizedBlowup V J, R ≤ R' → ∀ x ∈ R', HasCoeffsIn (R' : Set K) (τ x) := by
    intro R' hR' hRR'
    obtain ⟨s, hs, -, hsR'⟩ := (hN.at_pt hVv hJ hR hJRT).mp ⟨hR', hRR'⟩
    exact hasCoeffsIn_of_mem_spec_normalizedBlowupChart hB hCS hLC hRA' τ hτ hτA' hTf ex hex hs hsR'
  let I := extendFromOpen (normalizedBlowup V J) (mulIdeal (powIdeal (pullback V J) d₀) J') R
  have hstab : ∀ f ∈ I, HasCoeffsIn I (τ f) := by
    intro f hf n
    refine ⟨hτR f hf.1 n, fun R' hR' hRR' => ?_⟩
    exact isCoeffStable_mulIdeal_powIdeal hB hV hI hTaylorPreservesMonomialDiv hMonomialsMemMono hX hπ₀ hVv hVX hJ hV1 hJ'm hR hRpt lc τ hτ.1 (fun i => Sum.inl i) hτ.2.1
      (fun t ht => ⟨ex t, (hex t ht).2⟩) hJRT d₀ hR' hRR' (hτR' R' hR' hRR') f (hf.2 R' hR' hRR') n
  have hIdealSubsetRing : I ⊆ R := fun f hf => hf.1
  have hIspan : spanIn R I = I := by
    apply le_antisymm (α := Set K) _ (subset_spanIn I)
    intro x hx
    have hx' : x ∈ Submodule.span R I := hx
    clear hx
    induction hx' using Submodule.span_induction with
    | mem y hy => exact hy
    | zero => exact ⟨R.zero_mem, fun R' _ _ => Submodule.zero_mem _⟩
    | add y z _ _ hy hz =>
      exact ⟨R.add_mem hy.1 hz.1, fun R' h1 h2 => Submodule.add_mem _ (hy.2 R' h1 h2) (hz.2 R' h1 h2)⟩
    | smul r y _ hy =>
      refine ⟨?_, fun R' h1 h2 => ?_⟩
      · rw [Subalgebra.smul_def, smul_eq_mul]; exact R.mul_mem r.2 hy.1
      · have : (r • y : K) = (⟨(r : K), h2 r.2⟩ : R') • y := by
          rw [Subalgebra.smul_def, Subalgebra.smul_def]
        rw [this]; exact Submodule.smul_mem _ _ (hy.2 R' h1 h2)
  have hML' := hML K (pullback Xs π₀) R hRpt lc τ I hτ.1
    (show IsLogTaylorTranslation lc 1 τ from ⟨hτ.2.1, hτ.2.2.1, hτ.2.2.2⟩) hIdealSubsetRing hIspan hstab
  show I = spanIn R (I ∩ monomials (pullback Xs π₀) R)
  apply le_antisymm (α := Set K)
  · intro x hx
    rw [hML'] at hx
    refine spanIn_mono (Y := I ∩ monomials (pullback Xs π₀) R) ?_ hx
    intro m hm
    refine ⟨hm.1, ?_⟩
    obtain ⟨a, ha, rfl⟩ := hm.2
    exact (hMonomialsMemMono K (pullback Xs π₀) R hRpt hπR lc a ha).1
  · intro x hx
    rw [← hIspan]; exact spanIn_mono Set.inter_subset_left hx

end IntegralUnitSeries

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.IntegralUnitSeries in
theorem logBlowupTransitive (k : Type*) [Field k] (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k)
    (hCG : ClosureExtensionOfIdeal k) (hBC : NormalizedBlowupCompEqBlowupMul k) (hGC : LogChartOnBasicOpen k) (hLogChartTaylorExistsUnique : LogChartTaylorMapExistsUnique k) (hCS : LogChartSaturatedBaseChange k)
    (hML : TaylorStableIdealMonomial k) (hMonomialDivisorUnitMul : MonomialDivisorEqUnitMulMonomial k) (hTaylorPreservesMonomialDiv : TaylorMapPreservesMonomialDivisors k) (hMonomialsMemMono : MonomialsMemMono k) : LogBlowupTransitive k := by
  intro K _ _ Xs π₀ V V₁ V₂ hGS h1 h2
  obtain ⟨hX, hπ₀, hVv, hVX, hgood⟩ := hGS
  obtain ⟨J, hJ, hJm, rfl⟩ := h1
  obtain ⟨J', hJ', hJ'm, rfl⟩ := h2
  obtain ⟨hV1, hV1mod, -, -⟩ := hN.var hVv hJ
  obtain ⟨d₀, hd⟩ := hBC hVv hJ hJ'
  have hnbl := (hd d₀ le_rfl).2
  have hpJ : IsCoherentIdeal (normalizedBlowup V J) (pullback V J) := (hI.pull_idl hVv (isOpenIn_self hV hV1) hV1mod.1 hJ).1
  have hI₁ : IsCoherentIdeal (normalizedBlowup V J) (mulIdeal (powIdeal (pullback V J) d₀) J') :=
    (hI.ops ((hI.ops hpJ hpJ).2.2.1 d₀) hJ').1
  exact ⟨extendFromOpen (normalizedBlowup V J) (mulIdeal (powIdeal (pullback V J) d₀) J'), (hCG hVv hV1 hI₁).1,
    fun R hR => isMonomialIdeal_extendFromOpen hB hV hI hN hGC hLogChartTaylorExistsUnique hCS hML hMonomialDivisorUnitMul hTaylorPreservesMonomialDiv hMonomialsMemMono hX hπ₀ hVv hVX hgood hJ hJm hV1 hJ'm d₀ hR,
    hnbl.symm⟩
end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels

end LogBlowupTransitivity
