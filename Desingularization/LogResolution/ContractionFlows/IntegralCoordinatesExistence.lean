module

public import Desingularization.LogResolution.ContractionFlows.NormalizedHasseDerivPrimePow
public import Desingularization.LogResolution.ContractionFlows.IterateEqZeroExpansion
public import Desingularization.LogResolution.ContractionFlows.IntegralCoordinates
public import Desingularization.LogResolution.ContractionFlows.CoeffwiseLimit

@[expose] public section

section SubstZeroAtVar

namespace Desingularization.LogResolution.ArtinSchreierFlows.HasseDerivativeAlong

open MvPowerSeries

theorem exists_eq_add_mul_of_apply_eq_one {A : Type*} [CommRing A] {p : ℕ} [Fact p.Prime] [CharP A p] (S : Subring A) (d : A →+ A)
    (hd : ∀ x ∈ S, d x ∈ S) (hleib : ∀ x ∈ S, ∀ y ∈ S, d (x * y) = d x * y + x * d y)
    (hp : ∀ x ∈ S, d^[p] x = 0) (y : A) (hy : y ∈ S) (hdy : d y = 1) (x : A) (hx : x ∈ S) :
    ∃ c r : A, c ∈ S ∧ d c = 0 ∧ r ∈ S ∧ x = c + y * r := by
  obtain ⟨c, hc, hx'⟩ := exists_sum_range_mul_pow_of_iterate_eq_zero (p := p) S d hleib hy hdy hd p le_rfl x hx (hp x hx)
  obtain ⟨k, hk⟩ : ∃ k, p = k + 1 := ⟨p - 1, by have := (Fact.out : p.Prime).pos; omega⟩
  subst hk
  refine ⟨c 0, ∑ a ∈ Finset.range k, c (a + 1) * y ^ a, (hc 0).1, (hc 0).2,
    sum_mem fun a _ => mul_mem (hc _).1 (pow_mem hy _), ?_⟩
  rw [hx', Finset.sum_range_succ', Finset.mul_sum, add_comm]
  simp only [pow_zero, mul_one]
  congr 1
  exact Finset.sum_congr rfl fun a _ => by ring

theorem exists_mul_eq_pow_mul_of_apply_mul_eq_zero {A : Type*} [CommRing A] [IsDomain A] {p : ℕ} [Fact p.Prime] [CharP A p] (S : Subring A)
    (d : A →+ A) (hd : ∀ x ∈ S, d x ∈ S) (hleib : ∀ x ∈ S, ∀ y ∈ S, d (x * y) = d x * y + x * d y)
    (hp : ∀ x ∈ S, d^[p] x = 0) (y : A) (hy : y ∈ S) (hdy : d y = 1) (x : A) (hx : x ∈ S)
    (hyx : d (y * x) = 0) : ∃ x' : A, x' ∈ S ∧ d x' = 0 ∧ y * x = y ^ p * x' := by
  obtain ⟨c, hc, hx'⟩ := exists_sum_range_mul_pow_of_iterate_eq_zero (p := p) S d hleib hy hdy hd p le_rfl x hx (hp x hx)
  obtain ⟨k, hk⟩ : ∃ k, p = k + 1 := ⟨p - 1, by have := (Fact.out : p.Prime).pos; omega⟩
  subst hk
  have hyx_eq : y * x = ∑ a ∈ Finset.range k, c a * y ^ (a + 1) + c k * y ^ (k + 1) := by
    rw [hx', Finset.sum_range_succ, mul_add, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun a _ => by ring
    · ring
  have htop : d (c k * y ^ (k + 1)) = 0 := by
    rw [apply_mul_pow_succ_of_apply_eq_zero S d hleib hy hdy (hc k).1 (hc k).2 k, CharP.cast_eq_zero, zero_mul, zero_mul]
  have hsum : ∑ a ∈ Finset.range k, ((a + 1 : ℕ) : A) * c a * y ^ a = 0 := by
    rw [hyx_eq, map_add, htop, add_zero, map_sum] at hyx
    rw [← hyx]
    exact Finset.sum_congr rfl fun a _ =>
      (apply_mul_pow_succ_of_apply_eq_zero S d hleib hy hdy (hc a).1 (hc a).2 a).symm
  have hz := eq_zero_of_sum_range_mul_pow_eq_zero (p := k + 1) S d hleib hy hdy k (by omega)
    (fun a => ((a + 1 : ℕ) : A) * c a)
    (fun a => ⟨mul_mem (natCast_mem S _) (hc _).1, apply_natCast_mul_of_apply_eq_zero d _ (hc _).2 _⟩)
    (by simpa only [mul_assoc] using hsum)
  have hc0 : ∀ a < k, c a = 0 := fun a ha => by
    calc c a = ((natInvMod (k + 1) (a + 1) : ℕ) : A) * ((a + 1 : ℕ) : A) * c a := by
          rw [natInvMod_mul (p := k + 1) (a + 1) (by omega) (by omega), one_mul]
      _ = 0 := by rw [mul_assoc, hz a ha, mul_zero]
  refine ⟨c k, (hc k).1, (hc k).2, ?_⟩
  rw [hyx_eq, Finset.sum_eq_zero fun a ha => by rw [hc0 a (Finset.mem_range.1 ha), zero_mul],
    zero_add, mul_comm]

theorem finsuppProd_pow_zero_at_var {σ : Type} [DecidableEq σ] {R : Type*} [CommRing R] (m₀ : σ) (e : σ →₀ ℕ) :
    (e.prod fun s n => (if s = m₀ then (0 : MvPowerSeries σ R) else X s) ^ n) =
      if e m₀ = 0 then monomial e 1 else 0 := by
  split_ifs with h
  · rw [monomial_one_eq]
    refine Finsupp.prod_congr fun s hs => ?_
    have : s ≠ m₀ := fun hs' => (Finsupp.mem_support_iff.1 hs) (hs' ▸ h)
    rw [if_neg this]
  · refine Finset.prod_eq_zero (i := m₀) (Finsupp.mem_support_iff.2 h) ?_
    dsimp only
    rw [if_pos rfl, zero_pow h]

theorem coeff_subst_zero_at_var {σ : Type} [Finite σ] [DecidableEq σ] {R : Type*} [CommRing R] (m₀ : σ)
    (G : MvPowerSeries σ R) (I : σ →₀ ℕ) :
    coeff I (subst (fun m => if m = m₀ then (0 : MvPowerSeries σ R) else X m) G) =
      if I m₀ = 0 then coeff I G else 0 := by
  have ha : HasSubst (fun m => if m = m₀ then (0 : MvPowerSeries σ R) else X m) :=
    hasSubst_of_constantCoeff_zero fun s => by split_ifs <;> simp
  rw [coeff_subst ha]
  simp_rw [finsuppProd_pow_zero_at_var]
  rw [finsum_eq_single _ I]
  · by_cases h : I m₀ = 0 <;> simp [h]
  · intro e he
    by_cases h : e m₀ = 0
    · simp [h, coeff_monomial_ne (Ne.symm he)]
    · simp [h]

theorem eq_subst_zero_at_var_add_X_mul {σ : Type} [Finite σ] [DecidableEq σ] {R : Type*} [CommRing R] (m₀ : σ)
    (G : MvPowerSeries σ R) : G = subst (fun m => if m = m₀ then (0 : MvPowerSeries σ R) else X m) G +
      X m₀ * (show MvPowerSeries σ R from fun I => coeff (I + Finsupp.single m₀ 1) G) := by
  ext I
  rw [map_add, coeff_subst_zero_at_var, X_def, coeff_monomial_mul]
  by_cases h : I m₀ = 0
  · have hle : ¬ Finsupp.single m₀ 1 ≤ I := fun hle => by
      have := hle m₀; simp [h] at this
    rw [if_pos h, if_neg hle, add_zero]
  · have hle : Finsupp.single m₀ 1 ≤ I := by
      intro s; by_cases hs : s = m₀
      · subst hs; simp; omega
      · simp [Ne.symm hs]
    rw [if_neg h, if_pos hle, zero_add, one_mul]
    change coeff I G = coeff (I - Finsupp.single m₀ 1 + Finsupp.single m₀ 1) G
    rw [tsub_add_cancel_of_le hle]

end Desingularization.LogResolution.ArtinSchreierFlows.HasseDerivativeAlong

end SubstZeroAtVar

section IntegralOfLevelCorrection

section StableDerivBound

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.HasseDerivativeAlong

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] {p : ℕ} [Fact p.Prime] [CharP P p]
  [Infinite P] {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)}

def HasStableDerivBound (T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (i : Fin j) (p N₀ : ℕ) (κ : P) : Prop :=
  ∀ l, ∀ f, IsIntegralOfLevel T i p (N₀ + l) f → ∀ I, ‖coeff I (hasseDerivAlong T i (p ^ (N₀ + l)) f)‖ ≤ ‖κ‖ ^ (p ^ l)

lemma coeff_pow_mul_eq_zero_of_degree_lt {H : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hH : constantCoeff H = 0) (n : ℕ) (r : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    (I : Fin j →₀ ℕ) (hI : I.degree < n) : coeff I (H ^ n * r) = 0 := by
  apply coeff_of_lt_order
  have h1 : (n : ℕ∞) ≤ (H ^ n).order := le_order_pow_of_constantCoeff_eq_zero n hH
  have h2 := le_order_mul (f := H ^ n) (g := r)
  calc (I.degree : ℕ∞) < n := by exact_mod_cast hI
    _ ≤ (H ^ n).order := h1
    _ ≤ (H ^ n).order + r.order := le_self_add
    _ ≤ (H ^ n * r).order := h2

variable (H : TaylorMapHypotheses β T p) (i : Fin j) (N₀ : ℕ) (L : LevelData T i p N₀) (hst : HasStableDerivBound T i p N₀ L.κ)
include H hst

lemma coord_pow_charPow_mem_integralOfLevelSubring (l : ℕ) : L.e L.m₀ ^ p ^ l ∈ integralOfLevelSubring T i p (N₀ + l) := by
  induction l with
  | zero => rw [pow_zero, pow_one, add_zero]; exact isIntegralOfLevel_of_isIntegralCoordinates L.crd L.m₀
  | succ l ih =>
    rw [pow_succ, pow_mul]
    refine ⟨CoefficientNormSubstitution.coeffNormLeOne_pow ih.1 _, ?_⟩
    show IsKilledByHasseDerivatives T i (p ^ (N₀ + (l + 1))) _
    rw [← add_assoc]
    exact isKilledByHasseDerivatives_pow_char i _ _ ih.2

lemma hasseDerivAlong_coord_pow_charPow (l : ℕ) : hasseDerivAlong T i (p ^ (N₀ + l)) (L.e L.m₀ ^ p ^ l) = C (L.κ ^ p ^ l) := by
  rw [pow_add, mul_comm, hasseDerivAlong_pow_char_pow_mul, L.hH, map_pow]

lemma normalizingConst_pow_ne_zero (l : ℕ) : L.κ ^ p ^ l ≠ 0 := pow_ne_zero _ L.hκ

lemma norm_coeff_hasseDerivAlong_le_normalizingConst_pow (l : ℕ) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hf : IsIntegralOfLevel T i p (N₀ + l) f) (I : Fin j →₀ ℕ) :
    ‖coeff I (hasseDerivAlong T i (p ^ (N₀ + l)) f)‖ ≤ ‖L.κ ^ p ^ l‖ := by
  rw [norm_pow]; exact hst l f hf I

lemma normalizedHasseDerivPrimePow_coord_pow_charPow (l : ℕ) : normalizedHasseDerivPrimePow T i p (N₀ + l) (L.κ ^ p ^ l) (L.e L.m₀ ^ p ^ l) = 1 := by
  rw [normalizedHasseDerivPrimePow_apply, hasseDerivAlong_coord_pow_charPow H i N₀ L hst, smul_eq_C_mul, ← map_mul, inv_mul_cancel₀ (normalizingConst_pow_ne_zero H i N₀ L hst l),
    map_one]

lemma mem_succ_of_normalizedHasseDerivPrimePow_eq_zero (l : ℕ) (x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hx : x ∈ integralOfLevelSubring T i p (N₀ + l))
    (hd : normalizedHasseDerivPrimePow T i p (N₀ + l) (L.κ ^ p ^ l) x = 0) : x ∈ integralOfLevelSubring T i p (N₀ + (l + 1)) := by
  refine ⟨hx.1, ?_⟩
  rw [← add_assoc]
  refine isKilledByHasseDerivatives_succ_of_hasseDeriv_eq_zero H.isTaylorMap H.uniq i _ x hx.2 ?_
  rw [normalizedHasseDerivPrimePow_apply] at hd
  exact (smul_eq_zero.1 hd).resolve_left (inv_ne_zero (normalizingConst_pow_ne_zero H i N₀ L hst l))

lemma normalizedHasseDerivPrimePow_eq_zero_of_mem_succ (l : ℕ) (x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hx : x ∈ integralOfLevelSubring T i p (N₀ + (l + 1))) :
    normalizedHasseDerivPrimePow T i p (N₀ + l) (L.κ ^ p ^ l) x = 0 := by
  rw [normalizedHasseDerivPrimePow_apply, ← add_assoc] at *
  rw [(isKilledByHasseDerivatives_and_hasseDerivAlong_eq_zero H.isTaylorMap H.uniq i _ x hx.2).2, smul_zero]

lemma mem_integralOfLevelSubring_of_le_level (l : ℕ) (x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hx : x ∈ integralOfLevelSubring T i p (N₀ + l)) : x ∈ integralOfLevelSubring T i p N₀ := by
  refine ⟨hx.1, isKilledByHasseDerivatives_of_le i ?_ hx.2⟩
  exact Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega)

theorem eq_zero_of_isIntegralOfLevel_forall_of_eq_coord_mul (F s : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hF : ∀ l, IsIntegralOfLevel T i p (N₀ + l) F) (hs : IsIntegralOfLevel T i p N₀ s)
    (hFs : F = L.e L.m₀ * s) : F = 0 := by
  haveI : IsDomain (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := NoZeroDivisors.to_isDomain _
  haveI : CharP (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) p := charP_mvPowerSeries p
  have key : ∀ l, ∃ s', s' ∈ integralOfLevelSubring T i p (N₀ + l) ∧ F = L.e L.m₀ ^ p ^ l * s' := by
    intro l
    induction l with
    | zero => exact ⟨s, hs, by simpa using hFs⟩
    | succ l ih =>
      obtain ⟨s', hs', hF'⟩ := ih
      have hd : normalizedHasseDerivPrimePow T i p (N₀ + l) (L.κ ^ p ^ l) (L.e L.m₀ ^ p ^ l * s') = 0 := by
        rw [← hF']; exact normalizedHasseDerivPrimePow_eq_zero_of_mem_succ H i N₀ L hst l F (hF (l + 1))
      obtain ⟨x', hx', hdx', heq⟩ := exists_mul_eq_pow_mul_of_apply_mul_eq_zero (integralOfLevelSubring T i p (N₀ + l)) (normalizedHasseDerivPrimePow T i p (N₀ + l) (L.κ ^ p ^ l))
        (normalizedHasseDerivPrimePow_mem _ _ H.isTaylorMap H.uniq (norm_coeff_hasseDerivAlong_le_normalizingConst_pow H i N₀ L hst l)) (fun x hx y hy => normalizedHasseDerivPrimePow_mul _ _ H.isTaylorMap x y hx hy)
        (fun x _ => iterate_char_normalizedHasseDerivPrimePow_eq_zero _ _ H.isTaylorMap H.uniq x) _ (coord_pow_charPow_mem_integralOfLevelSubring H i N₀ L hst l) (normalizedHasseDerivPrimePow_coord_pow_charPow H i N₀ L hst l) s' hs' hd
      refine ⟨x', mem_succ_of_normalizedHasseDerivPrimePow_eq_zero H i N₀ L hst l x' hx' hdx', ?_⟩
      rw [hF', heq, ← pow_mul, ← pow_succ]
  ext I
  obtain ⟨s', -, hF'⟩ := key (I.degree + 1)
  rw [hF', map_zero]
  apply coeff_pow_mul_eq_zero_of_degree_lt (L.crd.1.1 L.m₀).2
  calc I.degree < I.degree + 1 := Nat.lt_succ_self _
    _ < p ^ (I.degree + 1) := Nat.lt_pow_self (Fact.out : p.Prime).one_lt
end

end Desingularization.LogResolution.ArtinSchreierFlows.HasseDerivativeAlong

end StableDerivBound

section IntegralOfLevelCorrection

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.HasseDerivativeAlong

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] {p : ℕ} [Fact p.Prime] [CharP P p]
  [Infinite P] {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)}

lemma add_two_le_pow_succ (l : ℕ) : l + 2 ≤ p ^ (l + 1) := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  induction l with
  | zero => simpa using hp2
  | succ l ih =>
    calc l + 1 + 2 ≤ 2 * (l + 2) := by omega
      _ ≤ p * p ^ (l + 1) := Nat.mul_le_mul hp2 ih
      _ = p ^ (l + 1 + 1) := by ring

variable (H : TaylorMapHypotheses β T p) (i : Fin j) (N₀ : ℕ) (L : LevelData T i p N₀) (hst : HasStableDerivBound T i p N₀ L.κ)
include H hst

lemma exists_eq_add_coord_pow_mul (l : ℕ) (x : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hx : x ∈ integralOfLevelSubring T i p (N₀ + l)) :
    ∃ c r : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, c ∈ integralOfLevelSubring T i p (N₀ + (l + 1)) ∧ r ∈ integralOfLevelSubring T i p (N₀ + l) ∧
      x = c + L.e L.m₀ ^ p ^ l * r := by
  haveI : CharP (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) p := charP_mvPowerSeries p
  obtain ⟨c, r, hc, hdc, hr, hx'⟩ := exists_eq_add_mul_of_apply_eq_one (integralOfLevelSubring T i p (N₀ + l))
    (normalizedHasseDerivPrimePow T i p (N₀ + l) (L.κ ^ p ^ l)) (normalizedHasseDerivPrimePow_mem _ _ H.isTaylorMap H.uniq (norm_coeff_hasseDerivAlong_le_normalizingConst_pow H i N₀ L hst l))
    (fun x hx y hy => normalizedHasseDerivPrimePow_mul _ _ H.isTaylorMap x y hx hy) (fun x _ => iterate_char_normalizedHasseDerivPrimePow_eq_zero _ _ H.isTaylorMap H.uniq x) _
    (coord_pow_charPow_mem_integralOfLevelSubring H i N₀ L hst l) (normalizedHasseDerivPrimePow_coord_pow_charPow H i N₀ L hst l) x hx
  exact ⟨c, r, mem_succ_of_normalizedHasseDerivPrimePow_eq_zero H i N₀ L hst l c hc hdc, hr, hx'⟩

theorem exists_add_coord_mul_mem_integralOfLevelSubring (W : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hW : W ∈ integralOfLevelSubring T i p (N₀ + 1)) :
    ∃ t : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, t ∈ integralOfLevelSubring T i p N₀ ∧ ∀ l, W + L.e L.m₀ * t ∈ integralOfLevelSubring T i p (N₀ + l) := by
  classical
  have hp := (Fact.out : p.Prime)
  set Hh := L.e L.m₀ with hHh
  have hH0 : constantCoeff Hh = 0 := (L.crd.1.1 L.m₀).2
  have hHmem : Hh ∈ integralOfLevelSubring T i p N₀ := isIntegralOfLevel_of_isIntegralCoordinates L.crd L.m₀
  choose! cF rF hcF hrF hxF using exists_eq_add_coord_pow_mul H i N₀ L hst
  let w : ℕ → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun l => Nat.rec W (fun l x => cF (l + 1) x) l
  have hws : ∀ l, w (l + 1) = cF (l + 1) (w l) := fun l => rfl
  have hwmem : ∀ l, w l ∈ integralOfLevelSubring T i p (N₀ + (l + 1)) := by
    intro l
    induction l with
    | zero => exact hW
    | succ l ih => rw [hws]; exact hcF (l + 1) (w l) ih
  have hwrel : ∀ l, w l = w (l + 1) + Hh ^ p ^ (l + 1) * rF (l + 1) (w l) := fun l => by
    rw [hws]; exact hxF (l + 1) (w l) (hwmem l)
  let tt : ℕ → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun l => -(Hh ^ (p ^ (l + 1) - 1) * rF (l + 1) (w l))
  have hpow : ∀ l, Hh ^ p ^ (l + 1) = Hh * Hh ^ (p ^ (l + 1) - 1) := fun l => by
    rw [← pow_succ']; congr 1; have := add_two_le_pow_succ (p := p) l; omega
  have hstep : ∀ l, w (l + 1) = w l + Hh * tt l := fun l => by
    have h := hwrel l
    rw [hpow] at h
    simp only [tt]
    linear_combination (-1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) * h
  let TT : ℕ → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun l => ∑ k ∈ Finset.range l, tt k
  have hwT : ∀ l, w l = W + Hh * TT l := by
    intro l
    induction l with
    | zero => simp [TT, w]
    | succ l ih => rw [hstep, ih]; simp only [TT, Finset.sum_range_succ]; ring
  have httmem : ∀ l, tt l ∈ integralOfLevelSubring T i p N₀ := fun l =>
    (integralOfLevelSubring T i p N₀).neg_mem ((integralOfLevelSubring T i p N₀).mul_mem ((integralOfLevelSubring T i p N₀).pow_mem hHmem _)
      (mem_integralOfLevelSubring_of_le_level H i N₀ L hst (l + 1) _ (hrF (l + 1) (w l) (hwmem l))))
  have hTTmem : ∀ l, TT l ∈ integralOfLevelSubring T i p N₀ := fun l =>
    (integralOfLevelSubring T i p N₀).sum_mem (fun k _ => httmem k)
  have httord : ∀ l, ∀ I : Fin j →₀ ℕ, I.degree < l → coeff I (tt l) = 0 := by
    intro l I hI
    simp only [tt, map_neg, neg_eq_zero]
    apply coeff_pow_mul_eq_zero_of_degree_lt hH0
    have := add_two_le_pow_succ (p := p) l
    omega
  obtain ⟨t, ht⟩ := exists_limit_of_coeff_sub_succ_eq_zero TT (fun l I hI => by
    simp only [TT, Finset.sum_range_succ, add_sub_cancel_left]; exact httord l I hI)
  have htmem : t ∈ integralOfLevelSubring T i p N₀ :=
    ⟨hasIntegralCoeffs_of_limit t TT (fun l => (hTTmem l).1) ht,
      isKilledByHasseDerivatives_of_limit T H.isTaylorMap.1 i _ t TT (fun l => (hTTmem l).2) ht⟩
  refine ⟨t, htmem, fun l => ⟨coeffNormLeOne_add_polydiscSeries hW.1 (CoefficientNormSubstitution.coeffNormLeOne_mul hHmem.1 htmem.1), ?_⟩⟩
  apply isKilledByHasseDerivatives_of_limit T H.isTaylorMap.1 i _ _ (fun k => w (l + k))
  · intro k
    exact isKilledByHasseDerivatives_of_le i (Nat.pow_le_pow_right hp.pos (by omega)) (hwmem (l + k)).2
  · intro k I hI
    show coeff I (W + Hh * t - w (l + k)) = 0
    rw [hwT, show W + Hh * t - (W + Hh * TT (l + k)) = Hh * t - Hh * TT (l + k) by ring]
    exact coeff_mul_sub_mul_eq_zero_of_limit Hh t TT ht (l + k) I (by omega)
end

end Desingularization.LogResolution.ArtinSchreierFlows.HasseDerivativeAlong

end IntegralOfLevelCorrection

end IntegralOfLevelCorrection

section ShearSubst

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.HasseDerivativeAlong

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma coeffNormLeOne_add {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : CoeffNormLeOne f) (hg : CoeffNormLeOne g) : CoeffNormLeOne (f + g) := by
  intro I
  rw [map_add]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf I) (hg I))

lemma coeffNormLeOne_sub {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : CoeffNormLeOne f) (hg : CoeffNormLeOne g) : CoeffNormLeOne (f - g) := by
  intro I
  rw [map_sub, sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf I) (by rw [norm_neg]; exact hg I))

lemma coeffNormLeOne_X (m : Fin j) : CoeffNormLeOne (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := ((isCoeffwiseInjectiveSubst_X (j := j) (P := P)).1 m).1

lemma subst_zero {a : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (ha : HasSubst a) : subst a (0 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0 := by
  rw [← substAlgHom_apply ha, map_zero]

lemma coeff_add_single_X_mul (m₀ : Fin j) (K : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (I : Fin j →₀ ℕ) :
    coeff (I + Finsupp.single m₀ 1) ((X m₀ : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) * K) = coeff I K := by
  rw [X_def, coeff_monomial_mul]
  simp

lemma coeffNormLeOne_of_X_mul {m₀ : Fin j} {K : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : CoeffNormLeOne ((X m₀ : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) * K)) : CoeffNormLeOne K := by
  intro I
  rw [← coeff_add_single_X_mul m₀ K I]
  exact h _

lemma eq_zero_of_X_mul_eq_zero {m₀ : Fin j} {K : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : (X m₀ : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) * K = 0) : K = 0 := by
  ext I
  rw [← coeff_add_single_X_mul m₀ K I, h, map_zero, map_zero]

noncomputable def shear (m₀ : Fin j) (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P :=
  fun m => if m = m₀ then (X m₀ : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) else X m + X m₀ * τ m

noncomputable def setVarZero (m₀ : Fin j) : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun m => if m = m₀ then 0 else X m

variable (m₀ : Fin j) (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)

lemma shear_self : shear m₀ τ m₀ = X m₀ := by simp [shear]

lemma constantCoeff_shear (m : Fin j) : constantCoeff (shear m₀ τ m) = 0 := by
  unfold shear; split_ifs <;> simp

lemma constantCoeff_setVarZero (m : Fin j) : constantCoeff (setVarZero (P := P) m₀ m) = 0 := by
  unfold setVarZero; split_ifs <;> simp

lemma hasSubst_shear : HasSubst (shear m₀ τ) := hasSubst_of_constantCoeff_zero (constantCoeff_shear m₀ τ)

lemma hasSubst_setVarZero : HasSubst (setVarZero (P := P) m₀) := hasSubst_of_constantCoeff_zero (constantCoeff_setVarZero m₀)

lemma coeffNormLeOne_shear (hτ : ∀ m, CoeffNormLeOne (τ m)) (m : Fin j) : CoeffNormLeOne (shear m₀ τ m) := by
  unfold shear; split_ifs
  · exact coeffNormLeOne_X _
  · exact coeffNormLeOne_add (coeffNormLeOne_X _) (CoefficientNormSubstitution.coeffNormLeOne_mul (coeffNormLeOne_X _) (hτ m))

lemma subst_setVarZero_subst_shear (G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    subst (setVarZero (P := P) m₀) (subst (shear m₀ τ) G) = subst (setVarZero m₀) G := by
  rw [subst_comp_subst_apply (hasSubst_shear m₀ τ) (hasSubst_setVarZero m₀)]
  congr 1
  funext m
  by_cases h : m = m₀
  · subst h
    rw [shear_self, subst_X (hasSubst_setVarZero _)]
  · simp only [shear, if_neg h]
    rw [subst_add (hasSubst_setVarZero m₀), subst_mul (hasSubst_setVarZero m₀), subst_X (hasSubst_setVarZero m₀), subst_X (hasSubst_setVarZero m₀)]
    simp [setVarZero, h]

lemma coeff_subst_setVarZero_of_eq_zero (H : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (I : Fin j →₀ ℕ) (hI : I m₀ = 0) :
    coeff I (subst (setVarZero (P := P) m₀) H) = coeff I H := by
  classical
  rw [coeff_subst (hasSubst_setVarZero m₀)]
  have key : ∀ d : Fin j →₀ ℕ,
      coeff I (d.prod fun s e => (setVarZero (P := P) m₀ s) ^ e) = if d = I then 1 else 0 := by
    intro d
    by_cases hd : d m₀ = 0
    · have h1 : (d.prod fun s e => (setVarZero (P := P) m₀ s) ^ e) = d.prod fun s e => (X s : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ^ e := by
        apply Finsupp.prod_congr
        intro s hs
        have : s ≠ m₀ := by rintro rfl; exact (Finsupp.mem_support_iff.1 hs) hd
        simp [setVarZero, this]
      rw [h1, ← MvPowerSeries.monomial_one_eq, coeff_monomial]
      by_cases h : d = I
      · subst h; simp
      · rw [if_neg (Ne.symm h), if_neg h]
    · have hz : (d.prod fun s e => (setVarZero (P := P) m₀ s) ^ e) = 0 := by
        unfold Finsupp.prod
        apply Finset.prod_eq_zero (Finsupp.mem_support_iff.2 hd)
        simp [setVarZero, zero_pow hd]
      have hne : d ≠ I := by rintro rfl; exact hd hI
      rw [hz, map_zero, if_neg hne]
  simp_rw [key, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [finsum_eq_single _ I (fun d hd => if_neg hd), if_pos rfl]

lemma X_dvd_sub_subst_setVarZero (H : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : (X m₀ : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ∣ H - subst (setVarZero m₀) H := by
  rw [X_dvd_iff]
  intro I hI
  rw [map_sub, coeff_subst_setVarZero_of_eq_zero m₀ H I hI, sub_self]

lemma X_pow_dvd_of_subst_shear_eq_zero (k : ℕ) : ∀ G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, subst (shear m₀ τ) G = 0 → (X m₀ : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ^ k ∣ G := by
  induction k with
  | zero => intro G _; simp
  | succ k ih =>
    intro G hG
    obtain ⟨G₁, hG₁⟩ := X_dvd_sub_subst_setVarZero m₀ G
    have h0 : subst (setVarZero (P := P) m₀) G = 0 := by
      rw [← subst_setVarZero_subst_shear m₀ τ G, hG, subst_zero (hasSubst_setVarZero m₀)]
    rw [h0, sub_zero] at hG₁
    have h1 : subst (shear m₀ τ) G₁ = 0 := by
      apply eq_zero_of_X_mul_eq_zero (m₀ := m₀)
      have h2 := hG
      rw [hG₁, subst_mul (hasSubst_shear m₀ τ), subst_X (hasSubst_shear m₀ τ), shear_self] at h2
      exact h2
    obtain ⟨K, hK⟩ := ih G₁ h1
    exact ⟨K, by rw [hG₁, hK, pow_succ]; ring⟩

lemma eq_zero_of_subst_shear_eq_zero (G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hG : subst (shear m₀ τ) G = 0) : G = 0 := by
  ext I
  rw [map_zero]
  exact X_pow_dvd_iff.1 (X_pow_dvd_of_subst_shear_eq_zero m₀ τ (I m₀ + 1) G hG) I (Nat.lt_succ_self _)

lemma exists_eq_subst_shear_add_X_mul (hτ : ∀ m, CoeffNormLeOne (τ m)) (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hF : CoeffNormLeOne F) :
    ∃ F₁ : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, CoeffNormLeOne F₁ ∧ F = subst (shear m₀ τ) F + X m₀ * F₁ := by
  have hdvd : (X m₀ : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ∣ F - subst (shear m₀ τ) F := by
    have h1 := X_dvd_sub_subst_setVarZero m₀ F
    have h2 := X_dvd_sub_subst_setVarZero m₀ (subst (shear m₀ τ) F)
    rw [subst_setVarZero_subst_shear] at h2
    have h3 := dvd_sub h1 h2
    rwa [sub_sub_sub_cancel_right] at h3
  obtain ⟨F₁, h⟩ := hdvd
  refine ⟨F₁, coeffNormLeOne_of_X_mul (m₀ := m₀) ?_, by rw [← h]; ring⟩
  rw [← h]
  exact coeffNormLeOne_sub hF (coeffNormLeOne_subst _ (fun m => ⟨coeffNormLeOne_shear m₀ τ hτ m, constantCoeff_shear m₀ τ m⟩) F hF)

lemma exists_subst_shear_eq (hτ : ∀ m, CoeffNormLeOne (τ m)) (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hF : CoeffNormLeOne F) :
    ∃ G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, CoeffNormLeOne G ∧ subst (shear m₀ τ) G = F := by
  classical
  have hq := hasSubst_shear m₀ τ
  obtain ⟨r, hr0, hr⟩ : ∃ r : ℕ → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, r 0 = F ∧
      ∀ n, CoeffNormLeOne (r n) ∧ r n = subst (shear m₀ τ) (r n) + X m₀ * r (n + 1) := by
    let φ : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun H =>
      if h : CoeffNormLeOne H then Classical.choose (exists_eq_subst_shear_add_X_mul m₀ τ hτ H h) else 0
    have hφ : ∀ H, CoeffNormLeOne H → CoeffNormLeOne (φ H) ∧ H = subst (shear m₀ τ) H + X m₀ * φ H := by
      intro H hH
      simp only [φ, dif_pos hH]
      exact Classical.choose_spec (exists_eq_subst_shear_add_X_mul m₀ τ hτ H hH)
    have hint : ∀ n, CoeffNormLeOne (φ^[n] F) := by
      intro n
      induction n with
      | zero => exact hF
      | succ n ih => rw [Function.iterate_succ_apply']; exact (hφ _ ih).1
    refine ⟨fun n => φ^[n] F, rfl, fun n => ⟨hint n, ?_⟩⟩
    simp only
    rw [Function.iterate_succ_apply']
    exact (hφ _ (hint n)).2
  obtain ⟨s, hs0, hs⟩ : ∃ s : ℕ → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, s 0 = 0 ∧
      ∀ l, s (l + 1) = s l + X m₀ ^ l * r l :=
    ⟨fun l => ∑ n ∈ Finset.range l, (X m₀ : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ^ n * r n, by simp,
      fun l => Finset.sum_range_succ _ _⟩
  have hsint : ∀ l, CoeffNormLeOne (s l) := by
    intro l
    induction l with
    | zero => rw [hs0]; intro I; simp
    | succ l ih =>
      rw [hs]
      exact coeffNormLeOne_add ih (CoefficientNormSubstitution.coeffNormLeOne_mul (CoefficientNormSubstitution.coeffNormLeOne_pow (coeffNormLeOne_X m₀) l) (hr l).1)
  have htel : ∀ l, F = subst (shear m₀ τ) (s l) + X m₀ ^ l * r l := by
    intro l
    induction l with
    | zero => rw [hs0, subst_zero hq, hr0]; ring
    | succ l ih =>
      rw [hs, subst_add hq, subst_mul hq, subst_pow hq, subst_X hq, shear_self]
      conv_lhs => rw [ih, (hr l).2]
      ring
  have hvan : ∀ (l : ℕ) (H : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (I : Fin j →₀ ℕ), I m₀ < l → coeff I ((X m₀ : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ^ l * H) = 0 :=
    fun l H I hI => X_pow_dvd_iff.1 ⟨H, rfl⟩ I hI
  have hstab : ∀ (I : Fin j →₀ ℕ) (n : ℕ), coeff I (s (I m₀ + 1 + n)) = coeff I (s (I m₀ + 1)) := by
    intro I n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [← add_assoc, hs, map_add, hvan _ _ _ (by omega), add_zero, ih]
  let G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun I => coeff I (s (I m₀ + 1))
  have hG : ∀ I, coeff I G = coeff I (s (I m₀ + 1)) := fun _ => rfl
  refine ⟨G, fun I => by rw [hG]; exact hsint _ I, ?_⟩
  ext I
  have hdiv : (X m₀ : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ^ (I m₀ + 1) ∣ G - s (I m₀ + 1) := by
    rw [X_pow_dvd_iff]
    intro J hJ
    obtain ⟨n, hn⟩ : ∃ n, I m₀ + 1 = J m₀ + 1 + n := ⟨I m₀ - J m₀, by omega⟩
    rw [map_sub, hG, hn, hstab, sub_self]
  obtain ⟨R, hR⟩ := hdiv
  rw [sub_eq_iff_eq_add] at hR
  rw [hR, subst_add hq, subst_mul hq, subst_pow hq, subst_X hq, shear_self, map_add,
    hvan _ _ _ (Nat.lt_succ_self _), zero_add]
  conv_rhs => rw [htel (I m₀ + 1)]
  rw [map_add, hvan _ _ _ (Nat.lt_succ_self _), add_zero]

end

theorem isIntegralCoordinates_subst_shear {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
    {T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)} {i : Fin j} {p N : ℕ}
    (e : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (he : IsIntegralCoordinates T i p N e) (m₀ : Fin j) (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hτ : ∀ m, CoeffNormLeOne (τ m)) :
    IsIntegralCoordinates T i p N (fun m => subst e (if m = m₀ then (X m₀ : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) else X m + X m₀ * τ m)) := by
  have hq := hasSubst_shear m₀ τ
  have hqi : ∀ m, CoeffNormLeOne (shear m₀ τ m) ∧ constantCoeff (shear m₀ τ m) = 0 :=
    fun m => ⟨coeffNormLeOne_shear m₀ τ hτ m, constantCoeff_shear m₀ τ m⟩
  have he' : HasSubst e := hasSubst_of_coeffNormLeOne e he.1.1
  change IsIntegralCoordinates T i p N (fun m => subst e (shear m₀ τ m))
  have hcomp : ∀ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, subst (fun m => subst e (shear m₀ τ m)) g = subst e (subst (shear m₀ τ) g) :=
    fun g => (subst_comp_subst_apply hq he' g).symm
  choose Λ hΛ using fun m => exists_subst_shear_eq m₀ τ hτ (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (coeffNormLeOne_X (P := P) m)
  have hΛcc : ∀ m, constantCoeff (Λ m) = 0 := by
    intro m
    have h1 := constantCoeff_subst_of_constantCoeff_eq_zero (constantCoeff_shear m₀ τ) (Λ m)
    rw [(hΛ m).2] at h1
    simpa using h1.symm
  have hΛs : HasSubst Λ := hasSubst_of_constantCoeff_zero hΛcc
  have hinv : ∀ m, subst Λ (shear m₀ τ m) = X m := by
    intro m
    have h1 : subst (shear m₀ τ) (subst Λ (shear m₀ τ m) - X m) = 0 := by
      rw [subst_sub hq, subst_comp_subst_apply hΛs hq,
        show (fun s => subst (shear m₀ τ) (Λ s)) = (X : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) from funext fun s => (hΛ s).2,
        subst_self, subst_X hq]
      simp
    exact sub_eq_zero.1 (eq_zero_of_subst_shear_eq_zero m₀ τ _ h1)
  have hcq : Desingularization.LogResolution.ArtinSchreierFlows.IsCoeffwiseInjectiveSubst (shear m₀ τ) :=
    isCoeffwiseInjectiveSubst_of_leftInverse _ Λ hqi (fun m => ⟨(hΛ m).1, hΛcc m⟩) hinv
  refine ⟨isCoeffwiseInjectiveSubst_comp he.1 hcq, fun g hg => ?_, fun f hf => ?_⟩
  · rw [hcomp]
    exact he.2.1 _ (coeffNormLeOne_subst _ hqi g hg)
  · obtain ⟨F, hF, rfl⟩ := he.2.2 f hf
    obtain ⟨G, hG, hSubstShearEq⟩ := exists_subst_shear_eq m₀ τ hτ F hF
    exact ⟨G, hG, by rw [hcomp, hSubstShearEq]⟩

end Desingularization.LogResolution.ArtinSchreierFlows.HasseDerivativeAlong

end ShearSubst

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.HasseDerivativeAlong

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] {p : ℕ} [Fact p.Prime] [CharP P p]
  [Infinite P] {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)}

theorem exists_isIntegralCoordinates_of_hasStableDerivBound (H : TaylorMapHypotheses β T p) (i : Fin j) (N₀ : ℕ) (L : LevelData T i p N₀) (hst : HasStableDerivBound T i p N₀ L.κ) :
    ∃ e : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, IsIntegralCoordinates T i p N₀ e ∧
      ∀ m, m ≠ i → ∃ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g ∧ Desingularization.NonarchimedeanAnalysis.VarsSubset {l | l ≠ L.m₀} g ∧ β m = subst e g := by
  classical
  set Hh := L.e L.m₀ with hHh
  have hex : ∀ m, ∃ t : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, t ∈ integralOfLevelSubring T i p N₀ ∧
      (m ≠ L.m₀ → ∀ l, L.e m + Hh * t ∈ integralOfLevelSubring T i p (N₀ + l)) := by
    intro m
    by_cases hm : m = L.m₀
    · exact ⟨0, (integralOfLevelSubring T i p N₀).zero_mem, fun h => absurd hm h⟩
    · obtain ⟨t, ht, htl⟩ := exists_add_coord_mul_mem_integralOfLevelSubring H i N₀ L hst (L.e m) ⟨(isIntegralOfLevel_of_isIntegralCoordinates L.crd m).1, L.hW m hm⟩
      exact ⟨t, ht, fun _ => htl⟩
  choose t ht htl using hex
  have hτ : ∀ m, ∃ τ : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, CoeffNormLeOne τ ∧ t m = subst L.e τ := fun m => L.crd.2.2 _ (ht m)
  choose τ hτi hτe using hτ
  set e' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun m =>
    subst L.e (if m = L.m₀ then (X L.m₀ : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) else X m + X L.m₀ * τ m) with he'
  have hcrd : IsIntegralCoordinates T i p N₀ e' := isIntegralCoordinates_subst_shear L.e L.crd L.m₀ τ hτi
  have he : HasSubst L.e := hasSubst_of_coeffNormLeOne L.e L.crd.1.1
  have he'm : ∀ m, m ≠ L.m₀ → e' m = L.e m + Hh * t m := by
    intro m hm
    simp only [he', if_neg hm]
    rw [subst_add he, subst_mul he, subst_X he, subst_X he, hτe]
  have he'H : HasSubst e' := hasSubst_of_coeffNormLeOne e' hcrd.1.1
  refine ⟨e', hcrd, fun m hmi => ?_⟩
  obtain ⟨B, hB⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (H.bdd m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C (σ := Fin j)
    (constantCoeff (β m)))
  obtain ⟨a, ha⟩ := H.onto (1 / (|B| + 1)) (by positivity)
  have ha0 : a ≠ 0 := by
    intro h
    rw [h, norm_zero] at ha
    have : (0 : ℝ) < 1 / (|B| + 1) := by positivity
    linarith
  set b : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := a • (β m - C (constantCoeff (β m))) with hb
  have hbI : CoeffNormLeOne b := fun I => by
    rw [hb, coeff_smul, norm_mul, ha, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
    linarith [hB I, le_abs_self B]
  have hbK : ∀ M, IsKilledByHasseDerivatives T i M b := by
    intro M n hn _
    show hasseDerivAlong T i n b = 0
    rw [hb, hasseDerivAlong_smul, hasseDerivAlong_sub, hasseDerivAlong_coord H.isTaylorMap, hasseDerivAlong_C]
    simp [Nat.pos_iff_ne_zero.1 hn, hmi]
  obtain ⟨G, hG, hbG⟩ := hcrd.2.2 b ⟨hbI, hbK _⟩
  set ρ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun m' => if m' = L.m₀ then 0 else X m' with hρ
  have hρ0 : ∀ m', constantCoeff (ρ m') = 0 := fun m' => by
    simp only [hρ]; split_ifs <;> simp
  have hρH : HasSubst ρ := hasSubst_of_constantCoeff_zero hρ0
  set G₁ : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := (show Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P from fun I => coeff (I + Finsupp.single L.m₀ 1) G) with hG₁
  have hdec : G = subst ρ G + X L.m₀ * G₁ := eq_subst_zero_at_var_add_X_mul L.m₀ G
  have hG₁i : CoeffNormLeOne G₁ := fun I => hG _
  have hρGi : CoeffNormLeOne (subst ρ G) := fun I => by
    rw [coeff_subst_zero_at_var]; split_ifs
    · exact hG I
    · simp
  have hρe : subst e' (subst ρ G) = subst (fun m' => if m' = L.m₀ then 0 else e' m') G := by
    rw [subst_comp_subst_apply hρH he'H]
    congr 1
    funext m'
    simp only [hρ]
    split_ifs
    · rw [← coe_substAlgHom he'H]; exact map_zero _
    · exact subst_X he'H m'
  have hF0 : ∀ l, IsIntegralOfLevel T i p (N₀ + l) (subst e' (subst ρ G)) := by
    intro l
    refine ⟨coeffNormLeOne_subst e' hcrd.1.1 _ hρGi, ?_⟩
    rw [hρe]
    apply isKilledByHasseDerivatives_subst T H.isTaylorMap.1 i _ _
    · intro m'; split_ifs
      · simp
      · exact (hcrd.1.1 m').2
    · intro m'
      split_ifs with hm'
      · simpa using isKilledByHasseDerivatives_C (T := T) i (p ^ (N₀ + l)) 0
      · rw [he'm m' hm']; exact (htl m' hm' l).2
  have hsG : subst e' G = subst e' (subst ρ G) + Hh * subst e' G₁ := by
    conv_lhs => rw [hdec]
    rw [subst_add he'H, subst_mul he'H, subst_X he'H]
    congr 2
    simp [he', Hh, subst_X he]
  have hF : b - subst e' (subst ρ G) = Hh * subst e' G₁ := by
    rw [hbG, hsG, add_sub_cancel_left]
  have hFz := eq_zero_of_isIntegralOfLevel_forall_of_eq_coord_mul H i N₀ L hst (b - subst e' (subst ρ G)) (subst e' G₁)
    (fun l => ⟨coeffNormLeOne_sub_polydiscSeries hbI (hF0 l).1, isKilledByHasseDerivatives_sub i _ (hbK _) (hF0 l).2⟩) (hcrd.2.1 G₁ hG₁i) hF
  have hbeq : b = subst e' (subst ρ G) := sub_eq_zero.1 hFz
  refine ⟨C (constantCoeff (β m)) + a⁻¹ • subst ρ G, ?_, ?_, ?_⟩
  · exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_add (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _)
      (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ (hasBoundedCoeffs_of_coeffNormLeOne hρGi))
  · intro I hI m' hm'
    simp only [Set.mem_setOf_eq]
    rintro rfl
    apply hI
    rw [map_add, coeff_smul, coeff_subst_zero_at_var, coeff_C]
    have hI0 : I ≠ 0 := by rintro rfl; simp at hm'
    have hIm : I L.m₀ ≠ 0 := by simpa using hm'
    rw [if_neg hI0, if_neg hIm, mul_zero, zero_add]
  · rw [subst_add he'H, subst_smul he'H, ← hbeq, hb, smul_smul, inv_mul_cancel₀ ha0, one_smul]
    have hCs : subst e' (C (constantCoeff (β m)) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = C (constantCoeff (β m)) := by
      have := (substAlgHom he'H).commutes (constantCoeff (β m))
      rw [coe_substAlgHom] at this
      simpa [MvPowerSeries.algebraMap_apply] using this
    rw [hCs]; ring
end

end Desingularization.LogResolution.ArtinSchreierFlows.HasseDerivativeAlong
