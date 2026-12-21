module

public import Desingularization.LogResolution.ContractionFlows.NormalizedHasseDerivPrimePow
public import Desingularization.LogResolution.ContractionFlows.SubstZeroAtVar

@[expose] public section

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
