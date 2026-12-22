module

public import Desingularization.LogResolution.FFiniteResolution.PBasis.AffineModelCompletion.MonomialSubmonoid
public import Desingularization.LogResolution.FFiniteResolution.PBasis.AffineModelCompletion.MonomialChartOfAffineModel
public import Desingularization.LogResolution.FFiniteResolution.PBasis.AffineModelCompletion.CenterLocalization
public import Desingularization.LogResolution.FFiniteResolution.PBasis.AffineModelCompletion.PBasisOfClosure
public import Desingularization.LogResolution.AbhyankarInequality.AbhyankarInequality
public import Desingularization.LogResolution.FFiniteResolution.PBasis.AffineModelCompletion.RationalRankResidueTrdeg
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

section ValuationClosureExpansion

open scoped NNReal IntermediateField
open IsLocalRing

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion

open Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.GroundFieldChange

universe u

section
variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0) {κ : Subfield Ω}
  (L : IntermediateField κ Ω)

theorem exists_sum_pMonomial_of_mem_valuationClosure (hcw : IsCompleteValuation w) (hth : IsThick p (Desingularization.restrict w L)) {ι : Type} [Fintype ι] [DecidableEq ι]
    (t : ι → L) (hb : IsPBasis p t) (X Y : Set Ω)
    (hX : ∀ x ∈ X, ∃ c : (ι → Fin p) → Ω, (∀ I, c I ∈ Y ∧ c I ∈ L) ∧ x = ∑ I, pMonomial p (fun i => (t i : Ω)) I * c I ^ p)
    (f : Ω) (hf : f ∈ valuationClosure w X) :
    ∃ a : (ι → Fin p) → Ω, (∀ I, a I ∈ valuationClosure w Y) ∧ f = ∑ I, pMonomial p (fun i => (t i : Ω)) I * a I ^ p := by
  classical
  obtain ⟨c, hc, hcb⟩ := exists_pos_mul_valuation_pow_le_of_isThick w L hth t hb
  set ε : ℕ → ℝ≥0 := fun n => ((n : ℝ≥0) + 1)⁻¹ with hεdef
  have hε : ∀ n, 0 < ε n := fun n => by positivity
  have hεmono : ∀ {n N : ℕ}, N ≤ n → ε n ≤ ε N := by
    intro n N h
    apply inv_anti₀ (by positivity)
    have : (N : ℝ≥0) ≤ n := by exact_mod_cast h
    gcongr
  choose F hF hfF using fun n => hf (ε n) (hε n)
  choose cX hcX using fun n => hX (F n) (hF n)
  let comp : ℕ → (ι → Fin p) → L := fun n I => ⟨cX n I, ((hcX n).1 I).2⟩
  have hcompY : ∀ n I, ((comp n I : L) : Ω) ∈ Y := fun n I => ((hcX n).1 I).1
  set T : (ι → Fin p) → Ω := fun I => pMonomial p (fun i => (t i : Ω)) I with hTdef
  have hFc : ∀ n, F n = ∑ I, T I * ((comp n I : L) : Ω) ^ p := fun n => (hcX n).2
  have hcau : ∀ I, ∀ η : ℝ≥0, 0 < η → ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      w (((comp m I : L) : Ω) - ((comp n I : L) : Ω)) < η := by
    intro I η hη
    obtain ⟨N, hN⟩ := exists_inv_add_one_lt (show 0 < c * η ^ p by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    have h1 := hcb (fun J => comp m J - comp n J) I
    have h2 : ∑ J, T J * (((comp m J - comp n J : L)) : Ω) ^ p = F m - F n := by
      rw [hFc m, hFc n, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro J _
      push_cast
      rw [sub_pow_char, mul_sub]
    rw [h2] at h1
    have h3 : w (F m - F n) < ε N := by
      have : F m - F n = (F m - f) + (f - F n) := by ring
      rw [this]
      refine w.map_add_lt ?_ ?_
      · rw [Valuation.map_sub_swap]; exact lt_of_lt_of_le (hfF m) (hεmono hm)
      · exact lt_of_lt_of_le (hfF n) (hεmono hn)
    have h4 : c * w (((comp m I - comp n I : L)) : Ω) ^ p < c * η ^ p :=
      lt_of_le_of_lt h1 (lt_trans h3 (hN N le_rfl))
    have h5 := lt_of_mul_lt_mul_left h4 zero_le
    push_cast at h5
    exact lt_of_pow_lt_pow_left₀ p zero_le h5
  choose a ha using fun I => hcw (fun n => ((comp n I : L) : Ω)) (hcau I)
  refine ⟨a, fun I ε' hε' => ?_, ?_⟩
  · obtain ⟨N, hN⟩ := ha I ε' hε'
    exact ⟨(comp N I : Ω), hcompY N I, by rw [Valuation.map_sub_swap]; exact hN N le_rfl⟩
  · rw [← sub_eq_zero]
    by_contra hne
    set η := w (f - ∑ I, T I * a I ^ p) with hηdef
    have hη : 0 < η := pos_iff_ne_zero.mpr ((map_ne_zero w).mpr hne)
    set B : ℝ≥0 := ∑ I, w (T I) + 1 with hBdef
    have hB : 0 < B := add_pos_of_nonneg_of_pos zero_le zero_lt_one
    set δ : ℝ≥0 := min (η / (2 * B)) 1 with hδdef
    have hδ : 0 < δ := lt_min (by positivity) zero_lt_one
    have hev : ∀ᶠ n in Filter.atTop, ∀ I, w (((comp n I : L) : Ω) - a I) < δ := by
      rw [Filter.eventually_all]
      intro I
      obtain ⟨N, hN⟩ := ha I δ hδ
      exact Filter.eventually_atTop.mpr ⟨N, hN⟩
    obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.mp hev
    obtain ⟨N2, hN2⟩ := exists_inv_add_one_lt hη
    set n := max N1 N2
    have e1 : f - ∑ I, T I * a I ^ p = (f - F n) + ∑ I, T I * (((comp n I : L) : Ω) - a I) ^ p := by
      rw [hFc n]
      have e : ∀ I, (((comp n I : L) : Ω) - a I) ^ p = ((comp n I : L) : Ω) ^ p - a I ^ p :=
        fun I => sub_pow_char _ _
      simp_rw [e, mul_sub, Finset.sum_sub_distrib]
      ring
    have h1 : w (f - F n) < η := lt_trans (hfF n) (hN2 n (le_max_right _ _))
    have h2 := valuation_sum_mul_pow_le w T (fun I => ((comp n I : L) : Ω) - a I) δ (min_le_right _ _)
      (fun I => (hN1 n (le_max_left _ _) I).le)
    have h3 : (∑ I, w (T I)) * δ < η := by
      calc (∑ I, w (T I)) * δ ≤ B * δ := mul_le_mul_of_nonneg_right (by rw [hBdef]; exact le_self_add) zero_le
        _ ≤ B * (η / (2 * B)) := mul_le_mul_of_nonneg_left (min_le_left _ _) zero_le
        _ = η / 2 := by field_simp
        _ < η := NNReal.half_lt_self hη.ne'
    have h4 : w (f - ∑ I, T I * a I ^ p) < η := by
      rw [e1]; exact w.map_add_lt h1 (lt_of_le_of_lt h2 h3)
    exact absurd h4 (lt_irrefl _)

end

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion

end ValuationClosureExpansion

section SquareApproximation

open scoped NNReal IntermediateField
open IsLocalRing

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion

open Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.GroundFieldChange

universe u

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) {k : Type u} [Field k] [Algebra k Ω] (S : Subalgebra k Ω)

theorem div_approx_sq_of_approx_pow (hS1 : ∀ s ∈ S, w s ≤ 1) (hinv : ∀ s ∈ S, w s = 1 → s⁻¹ ∈ S) {ζ β u u₀ β₀ : Ω} {n : ℕ}
    (hζ : ζ ∈ S) (hζ1 : w ζ < 1) (hβ : β ≠ 0) (hβn : ζ ^ n / β ∈ S) (hu : u / β ∈ S)
    (hu0 : ∃ d ∈ S, u = u₀ + ζ ^ (2 * n + 2) * d) (hβ0 : ∃ d ∈ S, β = β₀ + ζ ^ (2 * n + 2) * d) :
    β₀ ≠ 0 ∧ β₀ / β ∈ S ∧ β / β₀ ∈ S ∧ w (β₀ / β) = 1 ∧ ∃ d ∈ S, u / β = u₀ / β₀ + ζ ^ 2 * d := by
  obtain ⟨d, hd, rfl⟩ := hu0
  obtain ⟨d', hd', rfl⟩ := hβ0
  have htS : ζ ^ n / (β₀ + ζ ^ (2 * n + 2) * d') ∈ S := hβn
  have hx : ζ ^ (n + 2) * (ζ ^ n / (β₀ + ζ ^ (2 * n + 2) * d')) * d' ∈ S :=
    S.mul_mem (S.mul_mem (S.pow_mem hζ _) htS) hd'
  have hq : β₀ / (β₀ + ζ ^ (2 * n + 2) * d') =
      1 - ζ ^ (n + 2) * (ζ ^ n / (β₀ + ζ ^ (2 * n + 2) * d')) * d' := by
    field_simp
    ring
  have hw1 : w (ζ ^ (n + 2) * (ζ ^ n / (β₀ + ζ ^ (2 * n + 2) * d')) * d') < 1 := by
    rw [map_mul, map_mul, map_pow]
    have h1 : w ζ ^ (n + 2) < 1 := pow_lt_one₀ zero_le hζ1 (by omega)
    calc w ζ ^ (n + 2) * w (ζ ^ n / (β₀ + ζ ^ (2 * n + 2) * d')) * w d' ≤ w ζ ^ (n + 2) * 1 * 1 := by
          gcongr
          · exact hS1 _ htS
          · exact hS1 _ hd'
      _ < 1 := by simpa using h1
  have hqw : w (β₀ / (β₀ + ζ ^ (2 * n + 2) * d')) = 1 := by
    rw [hq]; exact Valuation.map_one_sub_of_lt w hw1
  have hqS : β₀ / (β₀ + ζ ^ (2 * n + 2) * d') ∈ S := by rw [hq]; exact S.sub_mem S.one_mem hx
  have hβ00 : β₀ ≠ 0 := by
    intro h; rw [h, zero_div, map_zero] at hqw; exact zero_ne_one hqw
  have hinvS : (β₀ + ζ ^ (2 * n + 2) * d') / β₀ ∈ S := by
    have := hinv _ hqS hqw; rwa [inv_div] at this
  refine ⟨hβ00, hqS, hinvS, hqw, ζ ^ n * (ζ ^ n / (β₀ + ζ ^ (2 * n + 2) * d')) *
    ((β₀ + ζ ^ (2 * n + 2) * d') / β₀) * (d - (u₀ + ζ ^ (2 * n + 2) * d) / (β₀ + ζ ^ (2 * n + 2) * d') * d'),
    S.mul_mem (S.mul_mem (S.mul_mem (S.pow_mem hζ _) htS) hinvS) (S.sub_mem hd (S.mul_mem hu hd')), ?_⟩
  field_simp
  ring

theorem exists_approx_sq_of_mem_centerLocalization_adjoin (hS1 : ∀ s ∈ S, w s ≤ 1) (hinv : ∀ s ∈ S, w s = 1 → s⁻¹ ∈ S) (C : Subalgebra k Ω)
    (hCS : Desingularization.LogResolution.LocalMonomialization.centerLocalization w C ⊆ S) {ζ : Ω} (hζ : ζ ∈ S) (hζ1 : w ζ < 1) (κ₂ : Subfield Ω) (G : Set Ω)
    (hκS : ∀ a : κ₂, (a : Ω) ∈ S) (hGS : G ⊆ S)
    (hκ : ∀ a : κ₂, ∃ c ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w C, ∃ d ∈ S, (a : Ω) = c + ζ ^ 2 * d)
    (hG : ∀ g ∈ G, ∃ c ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w C, ∃ d ∈ S, g = c + ζ ^ 2 * d) :
    ∀ f ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w (Algebra.adjoin κ₂ G), ∃ c ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w C, ∃ d ∈ S, f = c + ζ ^ 2 * d := by
  let T : Subalgebra κ₂ Ω :=
    { carrier := {f | ∃ c ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w C, ∃ d ∈ S, f = c + ζ ^ 2 * d}
      mul_mem' := by
        rintro a b ⟨c1, hc1, d1, hd1, rfl⟩ ⟨c2, hc2, d2, hd2, rfl⟩
        exact ⟨c1 * c2, mul_mem_centerLocalization_of_mem w C hc1 hc2, d1 * c2 + c1 * d2 + ζ ^ 2 * d1 * d2,
          S.add_mem (S.add_mem (S.mul_mem hd1 (hCS hc2)) (S.mul_mem (hCS hc1) hd2))
            (S.mul_mem (S.mul_mem (S.pow_mem hζ 2) hd1) hd2), by ring⟩
      add_mem' := by
        rintro a b ⟨c1, hc1, d1, hd1, rfl⟩ ⟨c2, hc2, d2, hd2, rfl⟩
        exact ⟨c1 + c2, add_mem_centerLocalization_of_mem w C hc1 hc2, d1 + d2, S.add_mem hd1 hd2, by ring⟩
      algebraMap_mem' := fun a => hκ a }
  have hle : Algebra.adjoin κ₂ G ≤ T := Algebra.adjoin_le (fun g hg => hG g hg)
  rintro f ⟨g, hg, h, hh, hw, rfl⟩
  obtain ⟨c, hc, d, hd, rfl⟩ := hle hg
  obtain ⟨c', hc', d', hd', hce⟩ := hle hh
  subst hce
  have hc'S : c' ∈ S := hCS hc'
  have hcS : c ∈ S := hCS hc
  have e1 : w (ζ ^ 2 * d') < w (c' + ζ ^ 2 * d') := by
    rw [hw, map_mul, map_pow]
    have h1 : w ζ ^ 2 < 1 := pow_lt_one₀ zero_le hζ1 (by norm_num)
    calc w ζ ^ 2 * w d' ≤ w ζ ^ 2 * 1 := by gcongr; exact hS1 _ hd'
      _ < 1 := by simpa using h1
  have hc'w : w c' = 1 := by
    have e1' : w (-(ζ ^ 2 * d')) < w (c' + ζ ^ 2 * d') := by rwa [Valuation.map_neg]
    have := Valuation.map_add_eq_of_lt_left w e1'
    have e2 : c' + ζ ^ 2 * d' + -(ζ ^ 2 * d') = c' := by ring
    rw [e2, hw] at this
    exact this
  have hhS : c' + ζ ^ 2 * d' ∈ S := S.add_mem hc'S (S.mul_mem (S.pow_mem hζ 2) hd')
  have hh0 : c' + ζ ^ 2 * d' ≠ 0 := fun e => by rw [e, map_zero] at hw; exact zero_ne_one hw
  have hc'0 : c' ≠ 0 := fun e => by rw [e, map_zero] at hc'w; exact zero_ne_one hc'w
  have hinvhc : ((c' + ζ ^ 2 * d') * c')⁻¹ ∈ S :=
    hinv _ (S.mul_mem hhS hc'S) (by rw [map_mul, hw, hc'w, one_mul])
  refine ⟨c / c', div_mem_centerLocalization_of_valuation_eq_one w C hc hc' hc'w, (d * c' - c * d') * ((c' + ζ ^ 2 * d') * c')⁻¹,
    S.mul_mem (S.sub_mem (S.mul_mem hd hc'S) (S.mul_mem hcS hd')) hinvhc, ?_⟩
  field_simp
  ring

end

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion

end SquareApproximation

section MultiplicativelyIndependentValues

open scoped NNReal IntermediateField
open IsLocalRing

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion

open Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.GroundFieldChange

universe u

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

theorem exists_multiplicativelyIndependentValues_lt_one (κ : Subfield Ω) (L : IntermediateField κ Ω) (hV : Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w L)) :
    1 ≤ Desingularization.rationalRank (Desingularization.restrict w L) ∧ ∃ z : Fin (Desingularization.rationalRank (Desingularization.restrict w L)) → Ω, (∀ j, z j ∈ L) ∧ (∀ j, w (z j) < 1) ∧
      Desingularization.MultiplicativelyIndependentValues w z := by
  classical
  have : Algebra.EssFiniteType κ L := hV.1
  have hw : Desingularization.LogResolution.Henselization.IsTrivialOn κ Ω w := by
    intro c hc
    have := hV.2.1 c hc
    rw [IsScalarTower.algebraMap_apply κ L Ω]
    exact this
  obtain ⟨x0, hx00, hx01⟩ := hV.2.2
  have hone : 1 ≤ Desingularization.rationalRank (Desingularization.restrict w L) := by
    apply le_csSup (Desingularization.LogResolution.Henselization.AbhyankarIndependence.bddAbove_card_independent_values_residues hw L).1
    refine ⟨fun _ => x0, fun _ => ?_, fun a ha => ?_⟩
    · intro h; apply hx00; simp only at h; rw [h, map_zero]
    · funext i
      fin_cases i
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton] at ha
      simp only [Fin.zero_eta, Fin.isValue, Pi.zero_apply]
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h2 : (Desingularization.restrict w L x0) ^ ((-a 0).toNat) = 1 := by
          have : (Desingularization.restrict w L x0) ^ (a 0) = ((Desingularization.restrict w L x0) ^ ((-a 0).toNat))⁻¹ := by
            rw [← zpow_natCast, ← zpow_neg, Int.toNat_of_nonneg (by omega), neg_neg]
          rw [this, inv_eq_one] at ha; exact ha
        exact hx01 ((pow_eq_one_iff_of_nonneg zero_le (by omega)).1 h2)
      · have h2 : (Desingularization.restrict w L x0) ^ ((a 0).toNat) = 1 := by
          rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]; exact ha
        exact hx01 ((pow_eq_one_iff_of_nonneg zero_le (by omega)).1 h2)
  refine ⟨hone, ?_⟩
  obtain ⟨x, hxL, hx⟩ := Desingularization.LogResolution.Henselization.AbhyankarIndependence.exists_multiplicativelyIndependentValues_rationalRank_mem hw L
  have hx1 : ∀ j, w (x j) ≠ 1 := by
    intro j h1
    have := hx.2 (Pi.single j 1) (by
      rw [Finset.prod_eq_single j (fun b _ hb => by simp [hb]) (by simp)]
      simp [h1])
    have h2 := congrFun this j
    simp at h2
  have hx0 : ∀ j, w (x j) ≠ 0 := fun j => (map_ne_zero w).2 (hx.1 j)
  let s : Fin (Desingularization.rationalRank (Desingularization.restrict w L)) → ℤ := fun j => if w (x j) < 1 then 1 else -1
  let z : Fin (Desingularization.rationalRank (Desingularization.restrict w L)) → Ω := fun j => if w (x j) < 1 then x j else (x j)⁻¹
  have hzs : ∀ j, w (z j) = w (x j) ^ (s j) := by
    intro j; simp only [z, s]; split_ifs <;> simp
  refine ⟨z, fun j => ?_, fun j => ?_, fun j => ?_, fun a ha => ?_⟩
  · simp only [z]; split_ifs
    · exact hxL j
    · exact L.inv_mem (hxL j)
  · simp only [z]; split_ifs with h
    · exact h
    · rw [map_inv₀]
      have : 1 < w (x j) := lt_of_le_of_ne (not_lt.1 h) (Ne.symm (hx1 j))
      exact inv_lt_one_of_one_lt₀ this
  · simp only [z]; split_ifs
    · exact hx.1 j
    · exact inv_ne_zero (hx.1 j)
  · have h2 : ∏ i, w (x i) ^ (s i * a i) = 1 := by
      rw [← ha]; refine Finset.prod_congr rfl (fun i _ => ?_); rw [hzs, ← zpow_mul]
    have h3 := hx.2 _ h2
    funext i
    have h4 := congrFun h3 i
    simp only [Pi.zero_apply, s] at h4 ⊢
    split_ifs at h4 <;> omega

end

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion

end MultiplicativelyIndependentValues

open scoped NNReal IntermediateField
open IsLocalRing

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion

open Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.GroundFieldChange

universe u

section
variable (p : ℕ) [Fact p.Prime]

open Desingularization.LogResolution.Henselization.AbhyankarIndependence in
set_option maxHeartbeats 4000000 in
theorem comparisonOfApproxAndCompletion : ComparisonOfApproxAndCompletion.{u} p := by
  intro hApp hHat hCond hFin Ω _ _ _ w hcw κ₁ L₁ κ₂ L₂ hC hE A hAfg hAfrac hA1 Ψ hΨ0
  classical
  have hC' := hC
  obtain ⟨⟨⟨hF1, hF2, hV1, hV2, hcl12, hcl21, N, τ₁, τ₂, hτ, hτ1, hτ2⟩, hD12, hD21⟩, hT1, hT2⟩ := hC
  have hD12' := hD12
  have hD21' := hD21
  obtain ⟨D₂, Ac₂, nn₂, φ₂, ρ₂, hD₂fg, hD₂L, hAc₂, hρ₂, hnn₂, hφ₂⟩ := hD12
  obtain ⟨D₁, Ac₁, nn₁, φ₁, ρ₁, hD₁fg, hD₁L, hAc₁, hρ₁, hnn₁, hφ₁⟩ := hD21
  have hCswap : IsThickGroundChangeSetting p w κ₂ L₂ κ₁ L₁ :=
    ⟨⟨⟨hF2, hF1, hV2, hV1, hcl21, hcl12, N, τ₂, τ₁, fun i => ⟨(hτ i).1.symm, (hτ i).1 ▸ (hτ i).2⟩, hτ2, hτ1⟩,
      hD21', hD12'⟩, hT2, hT1⟩
  have hw1 : ∀ c : κ₁, c ≠ 0 → w (algebraMap κ₁ Ω c) = 1 := fun c hc => hV1.2.1 c hc
  have hw2 : ∀ c : κ₂, c ≠ 0 → w (algebraMap κ₂ Ω c) = 1 := fun c hc => hV2.2.1 c hc
  have hrank := ratRankEqAndResTrdeg (p := p) Ω w hcw κ₁ L₁ κ₂ L₂ hV1 hV2 hcl12 hcl21
  have hrr : Desingularization.rationalRank (Desingularization.restrict w L₁) = Desingularization.rationalRank (Desingularization.restrict w L₂) := hrank.1
  obtain ⟨hr1, hzex⟩ := exists_multiplicativelyIndependentValues_lt_one w κ₁ L₁ hV1
  rw [hrr] at hr1 hzex
  obtain ⟨z, hzL, hz1, hzv⟩ := hzex
  set ζ₁ : Ω := ∏ j, z j with hζ₁def
  have hζ₁0 : ζ₁ ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => hzv.1 j
  have hζ₁1 : w ζ₁ < 1 := by
    rw [hζ₁def, map_prod]
    have j0 : Fin (Desingularization.rationalRank (Desingularization.restrict w L₂)) := ⟨0, hr1⟩
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j0)]
    exact mul_lt_one_of_nonneg_of_lt_one_left zero_le (hz1 j0)
      (Finset.prod_le_one₀ (fun _ _ => zero_le) (fun j _ => (hz1 j).le))
  obtain ⟨hr2, z₂, hz₂L, hz₂1, hz₂v⟩ := exists_multiplicativelyIndependentValues_lt_one w κ₂ L₂ hV2
  set ζ₂ : Ω := z₂ ⟨0, hr2⟩
  have hζ₂0 : ζ₂ ≠ 0 := hz₂v.1 _
  have hζ₂1 : w ζ₂ < 1 := hz₂1 _
  have hAfg0 := hAfg
  obtain ⟨sA, hsA⟩ := hAfg
  obtain ⟨sD₁, hsD₁⟩ := hD₁fg
  obtain ⟨sD₂, hsD₂⟩ := hD₂fg
  have hAL : ∀ f : A, Desingularization.restrict w L₁ (f : L₁) ≤ 1 := fun f => hA1 f f.2
  let s' : Finset Ω := sA.image (fun a : L₁ => (a : Ω)) ∪ Finset.univ.image (fun i => ((τ₁ i : L₁) : Ω)) ∪ sD₁ ∪
    Finset.univ.image z ∪ (Ψ.filter (fun ψ => Desingularization.restrict w L₁ ψ ≤ 1)).image (fun a : L₁ => (a : Ω))
  have hs' : ∀ a ∈ s', a ∈ L₁ ∧ w a ≤ 1 := by
    intro a ha
    simp only [s', Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter] at ha
    rcases ha with (((⟨b, hb, rfl⟩ | ⟨i, rfl⟩) | ha) | ⟨j, rfl⟩) | ⟨b, ⟨_, hb⟩, rfl⟩
    · have hbA : b ∈ A := by rw [← hsA]; exact Algebra.subset_adjoin hb
      exact ⟨b.2, hA1 b hbA⟩
    · exact ⟨(τ₁ i).2, (hτ i).2⟩
    · have : a ∈ D₁ := by rw [← hsD₁]; exact Algebra.subset_adjoin ha
      exact hD₁L a this
    · exact ⟨hzL j, (hz1 j).le⟩
    · exact ⟨b.2, hb⟩
  obtain ⟨A', hA'aff, hA's⟩ := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.exists_isAffineModel (w := w) hw1 L₁ hV1.1 s' hs'
  have hs'mem : ∀ a, (a ∈ sA.image (fun a : L₁ => (a : Ω)) ∨ a ∈ Finset.univ.image (fun i => ((τ₁ i : L₁) : Ω)) ∨
      a ∈ sD₁ ∨ a ∈ Finset.univ.image z ∨ a ∈ (Ψ.filter (fun ψ => Desingularization.restrict w L₁ ψ ≤ 1)).image (fun a : L₁ => (a : Ω))) →
      a ∈ A' := by
    intro a ha; apply hA's
    simp only [s', Finset.mem_union]; tauto
  have hAA' : A.map L₁.val ≤ A' := by
    rw [← hsA, AlgHom.map_adjoin, Algebra.adjoin_le_iff]
    rintro _ ⟨b, hb, rfl⟩
    exact hs'mem _ (Or.inl (Finset.mem_image.2 ⟨b, hb, rfl⟩))
  have hτA' : ∀ i, ((τ₁ i : L₁) : Ω) ∈ A' := fun i => hs'mem _ (Or.inr (Or.inl (Finset.mem_image.2 ⟨i, by simp, rfl⟩)))
  have hD₁A' : D₁ ≤ A' := by
    rw [← hsD₁, Algebra.adjoin_le_iff]
    intro a ha; exact hs'mem _ (Or.inr (Or.inr (Or.inl ha)))
  have hzA' : ∀ j, z j ∈ A' := fun j => hs'mem _ (Or.inr (Or.inr (Or.inr (Or.inl (Finset.mem_image.2 ⟨j, by simp, rfl⟩)))))
  have hΨA' : ∀ ψ ∈ Ψ, Desingularization.restrict w L₁ ψ ≤ 1 → (ψ : Ω) ∈ A' := fun ψ hψ h1 =>
    hs'mem _ (Or.inr (Or.inr (Or.inr (Or.inr (Finset.mem_image.2 ⟨ψ, Finset.mem_filter.2 ⟨hψ, h1⟩, rfl⟩)))))
  have hζ₁A' : ζ₁ ∈ A' := A'.prod_mem fun j _ => hzA' j
  let s₂ : Finset Ω := Finset.univ.image (fun i => ((τ₂ i : L₂) : Ω)) ∪ sD₂ ∪ {ζ₂}
  have hs₂ : ∀ a ∈ s₂, a ∈ L₂ ∧ w a ≤ 1 := by
    intro a ha
    simp only [s₂, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton] at ha
    rcases ha with (⟨i, rfl⟩ | ha) | rfl
    · exact ⟨(τ₂ i).2, (hτ i).1 ▸ (hτ i).2⟩
    · have : a ∈ D₂ := by rw [← hsD₂]; exact Algebra.subset_adjoin ha
      exact hD₂L a this
    · exact ⟨hz₂L _, hζ₂1.le⟩
  obtain ⟨A₂₀, hA₂₀aff, hA₂₀s⟩ := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.exists_isAffineModel (w := w) hw2 L₂ hV2.1 s₂ hs₂
  have hτA₂₀ : ∀ i, ((τ₂ i : L₂) : Ω) ∈ A₂₀ := fun i => hA₂₀s _ (by simp [s₂])
  have hD₂A₂₀ : D₂ ≤ A₂₀ := by
    rw [← hsD₂, Algebra.adjoin_le_iff]
    intro a ha; exact hA₂₀s _ (Finset.mem_union_left _ (Finset.mem_union_right _ ha))
  have hζ₂A₂₀ : ζ₂ ∈ A₂₀ := hA₂₀s _ (by simp [s₂])
  obtain ⟨A₁, hA₁aff, hA'A₁, happ2, -⟩ := hApp Ω w hcw κ₂ L₂ κ₁ L₁ hCswap τ₂ τ₁
    (fun i => ⟨(hτ i).1.symm, (hτ i).1 ▸ (hτ i).2⟩) hτ2 hτ1 D₁ Ac₁ nn₁ φ₁ ρ₁ (hsD₁ ▸ Subalgebra.fg_adjoin_finset sD₁)
    hD₁L hAc₁ hρ₁ hnn₁ hφ₁ A₂₀ A' hA₂₀aff hA'aff hτA₂₀ hτA' hD₁A' ζ₁ hζ₁A'
    (pos_iff_ne_zero.2 ((map_ne_zero w).2 hζ₁0)) hζ₁1 ∅ (by simp)
  have hA₁L : ∀ f ∈ A₁, f ∈ L₁ := fun f hf => mem_of_isAffineModel w hA₁aff hf
  have hτA₁ : ∀ i, ((τ₁ i : L₁) : Ω) ∈ A₁ := fun i => hA'A₁ (hτA' i)
  obtain ⟨j₁, hj₁A, hj₁0, hj₁⟩ := exists_conductor_of_isAffineModel w hCond κ₁ L₁ hF1 A₁ hA₁aff τ₁ hτ1 hτA₁
  obtain ⟨b'', hb''A, hb''0, hb''⟩ :=
    exists_common_denominator_of_fg (A.map L₁.val) A₁ (L₁ : Set Ω) (exists_eq_div_of_isFractionRing_map L₁ A hAfrac) hA₁aff.1 hA₁L
  have hAA₁ : A.map L₁.val ≤ A₁ := le_trans hAA' hA'A₁
  have hnd : ∀ ψ ∈ Ψ, ∃ g ∈ A.map L₁.val, ∃ h ∈ A.map L₁.val, (ψ : Ω) = g / h :=
    fun ψ _ => exists_eq_div_of_isFractionRing_map L₁ A hAfrac ψ ψ.2
  choose! num hnum den hden hψnd using hnd
  have hψ0 : ∀ ψ ∈ Ψ, (ψ : Ω) ≠ 0 := fun ψ hψ h => hΨ0 (by
    have : ψ = 0 := Subtype.ext h
    exact this ▸ hψ)
  have hnum0 : ∀ ψ ∈ Ψ, num ψ ≠ 0 := fun ψ hψ h => hψ0 ψ hψ (by rw [hψnd ψ hψ, h, zero_div])
  have hden0 : ∀ ψ ∈ Ψ, den ψ ≠ 0 := fun ψ hψ h => hψ0 ψ hψ (by rw [hψnd ψ hψ, h, div_zero])
  let Ψ₁ : Finset Ω := {b'', j₁} ∪ Finset.univ.image z ∪ Ψ.image num ∪ Ψ.image den
  have hΨ₁ : ∀ a ∈ Ψ₁, a ∈ A₁ ∧ a ≠ 0 := by
    intro a ha
    simp only [Ψ₁, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ,
      true_and] at ha
    rcases ha with (((rfl | rfl) | ⟨j, rfl⟩) | ⟨ψ, hψ, rfl⟩) | ⟨ψ, hψ, rfl⟩
    · exact ⟨hAA₁ hb''A, hb''0⟩
    · exact ⟨hj₁A, hj₁0⟩
    · exact ⟨hA'A₁ (hzA' j), hzv.1 j⟩
    · exact ⟨hAA₁ (hnum ψ hψ), hnum0 ψ hψ⟩
    · exact ⟨hAA₁ (hden ψ hψ), hden0 ψ hψ⟩
  have hb''Ψ₁ : b'' ∈ Ψ₁ := by simp [Ψ₁]
  have hj₁Ψ₁ : j₁ ∈ Ψ₁ := by simp [Ψ₁]
  have hzΨ₁ : ∀ j, z j ∈ Ψ₁ := fun j => by simp [Ψ₁]
  have hnumΨ₁ : ∀ ψ ∈ Ψ, num ψ ∈ Ψ₁ := fun ψ hψ => Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hψ))
  have hdenΨ₁ : ∀ ψ ∈ Ψ, den ψ ∈ Ψ₁ := fun ψ hψ => Finset.mem_union_right _ (Finset.mem_image_of_mem _ hψ)
  obtain ⟨A₂p, hA₂paff, hA₂₀A₂p, happ4, hpsi4⟩ := hApp Ω w hcw κ₁ L₁ κ₂ L₂ hC' τ₁ τ₂ hτ hτ1 hτ2 D₂ Ac₂ nn₂ φ₂ ρ₂
    (hsD₂ ▸ Subalgebra.fg_adjoin_finset sD₂) hD₂L hAc₂ hρ₂ hnn₂ hφ₂ A₁ A₂₀ hA₁aff hA₂₀aff hτA₁ hτA₂₀ hD₂A₂₀ ζ₂ hζ₂A₂₀
    (pos_iff_ne_zero.2 ((map_ne_zero w).2 hζ₂0)) hζ₂1 Ψ₁ hΨ₁
  choose! a' ha'A g' hg'Cl hwg' hag' using hpsi4
  have ha'0 : ∀ a ∈ Ψ₁, a' a ≠ 0 := fun a ha h => (hΨ₁ a ha).2 (by rw [hag' a ha, h, zero_mul])
  have hA₂pL : ∀ f ∈ A₂p, f ∈ L₂ := fun f hf => mem_of_isAffineModel w hA₂paff hf
  have hτA₂p : ∀ i, ((τ₂ i : L₂) : Ω) ∈ A₂p := fun i => hA₂₀A₂p (hτA₂₀ i)
  obtain ⟨j₂, hj₂A, hj₂0, hj₂⟩ := exists_conductor_of_isAffineModel w hCond κ₂ L₂ hF2 A₂p hA₂paff τ₂ hτ2 hτA₂p
  obtain ⟨b₂, hb₂A, hb₂0, hb₂⟩ :=
    exists_common_denominator_of_fg A₂₀ A₂p (L₂ : Set Ω) (fun f hf => (hA₂₀aff.2.2 f).1 hf) hA₂paff.1 hA₂pL
  let Ψ₂ : Finset Ω := Ψ₁.image a' ∪ {j₂, b₂}
  have hΨ₂ : ∀ a ∈ Ψ₂, a ∈ L₂ ∧ a ≠ 0 := by
    intro a ha
    simp only [Ψ₂, Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with ⟨a₀, ha₀, rfl⟩ | rfl | rfl
    · exact ⟨hA₂pL _ (ha'A a₀ ha₀), ha'0 a₀ ha₀⟩
    · exact ⟨hA₂pL _ hj₂A, hj₂0⟩
    · exact ⟨mem_of_isAffineModel w hA₂₀aff hb₂A, hb₂0⟩
  obtain ⟨R', x', hchart, hA₂pR, ⟨sB, b, hsB, hbA, hb0, hbm, hB1, hRc⟩, hΨ₂m⟩ :=
    monomialChartUniformization_of_isAffineModel w κ₂ L₂ hE A₂p hA₂paff Ψ₂ hΨ₂
  obtain ⟨⟨c, y', hreg⟩, hxv', W₂, hW₂⟩ := hchart
  have hreg' := hreg
  obtain ⟨hR'reg, hR'ess, hR'frac, hR'dom, hR'max, hR'span, hR'dim⟩ := hreg'
  set R'Ω : Subalgebra κ₂ Ω := R'.map L₂.val with hR'Ωdef
  have hinvR : ∀ a ∈ R'Ω, w a = 1 → a⁻¹ ∈ R'Ω := inv_mem_map_of_valuation_eq_one w L₂ R' hR'max
  have hcentreR : Desingularization.LogResolution.LocalMonomialization.centerLocalization w A₂p ⊆ R'Ω := centerLocalization_subset w A₂p R'Ω.toSubring hA₂pR hinvR
  have hA₂p1 : ∀ f ∈ A₂p, w f ≤ 1 := hA₂paff.2.1
  have hA₁Cl : ∀ a ∈ A₁, a ∈ valuationClosure w (R'Ω : Set Ω) := fun a ha =>
    valuationClosure_mono w hcentreR (mem_valuationClosure_of_forall_eq_add_pow_mul w (valuation_le_one_of_mem_centerLocalization_of_le_one w A₂p hA₂p1) hζ₂1 (happ4 a ha))
  have hk₀ : ∀ a : κ₁, (a : Ω) ∈ valuationClosure w (R'Ω : Set Ω) := fun a => hA₁Cl _ (A₁.algebraMap_mem a)
  obtain ⟨S, Z, e, W, hSeq, hZ, hSreg, hSdim, hSspan, hScompl, hS1, hSmax, hSres, hWpb, hZWpb, hZprime⟩ :=
    hHat Ω w hcw κ₂ L₂ hF2 hV2 hT2 R' (Fin.append x' y') hreg κ₁ hk₀
  have hS1' : ∀ s ∈ S, w s ≤ 1 := fun s hs => hS1 ⟨s, hs⟩
  have hinvS : ∀ s ∈ S, w s = 1 → s⁻¹ ∈ S := inv_mem_of_valuation_eq_one w S hSmax hS1
  have hSclosed : valuationClosure w (S : Set Ω) ⊆ S := by rw [hSeq]; exact valuationClosure_valuationClosure_subset w
  have hRS : ∀ f ∈ R'Ω, f ∈ S := fun f hf => by rw [← SetLike.mem_coe, hSeq]; exact mem_valuationClosure_of_mem w hf
  have hA₁S : ∀ f ∈ A₁, f ∈ S := fun f hf => by rw [← SetLike.mem_coe, hSeq]; exact hA₁Cl f hf
  have hκ₂S : ∀ a : κ₂, (a : Ω) ∈ S := fun a => hRS _ (R'Ω.algebraMap_mem a)
  have hcentreA₁S : Desingularization.LogResolution.LocalMonomialization.centerLocalization w A₁ ⊆ S := centerLocalization_subset w A₁ S.toSubring hA₁S hinvS
  have hClcentreA₁S : valuationClosure w (Desingularization.LogResolution.LocalMonomialization.centerLocalization w A₁) ⊆ S := fun a ha => hSclosed (valuationClosure_mono w hcentreA₁S ha)
  have hClcentreA₂pS : valuationClosure w (Desingularization.LogResolution.LocalMonomialization.centerLocalization w A₂p) ⊆ S := fun a ha => hSclosed (valuationClosure_mono w (fun f hf => hRS f (hcentreR hf)) ha)
  let xS : Fin (Desingularization.rationalRank (Desingularization.restrict w L₂)) → S := fun i => Z (Fin.castAdd c i)
  let yS : Fin c → S := fun i => Z (Fin.natAdd (Desingularization.rationalRank (Desingularization.restrict w L₂)) i)
  have hZapp : Fin.append xS yS = Z := by
    funext i; refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [xS, yS]
  set X : Fin (Desingularization.rationalRank (Desingularization.restrict w L₂)) → Ω := fun i => ((xS i : S) : Ω) with hXdef
  have hXx' : ∀ i, X i = (((x' i : R') : L₂) : Ω) := fun i => by
    show ((Z (Fin.castAdd c i) : S) : Ω) = _
    rw [hZ, Fin.append_left]
  have hXeq : X = fun i => (((x' i : R') : L₂) : Ω) := funext hXx'
  have hXv : Desingularization.MultiplicativelyIndependentValues w X := by rw [hXeq]; exact (Desingularization.LogResolution.Henselization.AbhyankarIndependence.multiplicativelyIndependentValues_restrict_iff (w := w) (fun i => (x' i : L₂))).1 hxv'
  have hX0 : ∀ i, X i ≠ 0 := hXv.1
  have hxprime : ∀ i, Prime (xS i) := fun i => hZprime _
  have hR'L : ∀ f ∈ R'Ω, f ∈ L₂ := by rintro _ ⟨r, -, rfl⟩; exact r.2
  have hmonoR : ∀ {ψ : Ω}, IsUnitMulLaurentMonomialOfSubalgebra R' x' ψ → IsUnitMulLaurentMonomial (S : Set Ω) X ψ := fun h => by
    rw [hXeq]; exact isUnitMulLaurentMonomial_of_ofSubalgebra R' x' S (fun r => hRS _ ⟨(r : L₂), r.2, rfl⟩) h
  have hg'S : ∀ a ∈ Ψ₁, g' a ∈ S := fun a ha => hClcentreA₂pS (hg'Cl a ha)
  have hg'0 : ∀ a ∈ Ψ₁, g' a ≠ 0 := fun a ha h => by
    have := hwg' a ha; rw [h, map_zero] at this; exact zero_ne_one this
  have hg'inv : ∀ a ∈ Ψ₁, (g' a)⁻¹ ∈ S := fun a ha => hinvS _ (hg'S a ha) (hwg' a ha)
  have hmonoΨ₁ : ∀ a ∈ Ψ₁, IsUnitMulLaurentMonomial (S : Set Ω) X a := fun a ha => by
    rw [hag' a ha]
    exact isUnitMulLaurentMonomial_mul S X hX0 (hmonoR (hΨ₂m _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ ha))))
      (isUnitMulLaurentMonomial_of_inv_mem S xS (hg'S a ha) (hg'0 a ha) (hg'inv a ha))
  have hzS : ∀ j, z j ∈ S := fun j => hA₁S _ (hA'A₁ (hzA' j))
  have hζ₁S : ζ₁ ∈ S := hA₁S _ (hA'A₁ hζ₁A')
  have hζdiv : ∀ i, ζ₁ / X i ∈ S :=
    prod_div_mem_of_multiplicativelyIndependentValues w S xS hxprime hXv hS1 z hzv hzS (fun j => hmonoΨ₁ _ (hzΨ₁ j))
  have hζ2 : ∀ d ∈ S, w (ζ₁ ^ 2 * d) < 1 := fun d hd => by
    rw [map_mul, map_pow]
    exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (hS1' d hd))
      (pow_lt_one₀ zero_le hζ₁1 two_ne_zero)
  obtain ⟨sP, hsP⟩ := hA₂paff.1
  let G : Finset Ω := sP ∪ sB.image (fun a => a / b)
  have hSupAdjoinEq : A₂p ⊔ Algebra.adjoin κ₂ ((fun a => a / b) '' (sB : Set Ω)) = Algebra.adjoin κ₂ (G : Set Ω) := by
    rw [Finset.coe_union, Finset.coe_image, Algebra.adjoin_union, hsP]
  have hRcG : ∀ f, f ∈ R'Ω ↔ f ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w (Algebra.adjoin κ₂ (G : Set Ω)) := by
    intro f; rw [← hSupAdjoinEq]; exact hRc f
  have hGR : ∀ g ∈ G, g ∈ R'Ω := fun g hg =>
    (hRcG g).2 (mem_centerLocalization_of_mem w _ (Algebra.subset_adjoin (Finset.mem_coe.2 hg)))
  have hGS : ∀ g ∈ G, g ∈ S := fun g hg => hRS g (hGR g hg)
  have hb₂m : IsUnitMulLaurentMonomial (S : Set Ω) X b₂ := hmonoR (hΨ₂m b₂ (by simp [Ψ₂]))
  have hbm' : IsUnitMulLaurentMonomial (S : Set Ω) X b := hmonoR hbm
  have hA₂₀S : ∀ f ∈ A₂₀, f ∈ S := fun f hf => hRS f (hA₂pR f (hA₂₀A₂p hf))
  have hGu : ∀ g ∈ G, ∃ u ∈ A₂₀, ∃ β ∈ A₂₀, β ≠ 0 ∧ IsUnitMulLaurentMonomial (S : Set Ω) X β ∧ g = u / β := by
    intro g hg
    rcases Finset.mem_union.1 hg with hg | hg
    · have hgA : g ∈ A₂p := by rw [← hsP]; exact Algebra.subset_adjoin hg
      obtain ⟨n, hn⟩ := hb₂ g hgA
      exact ⟨_, hn, b₂ ^ n, A₂₀.pow_mem hb₂A n, pow_ne_zero _ hb₂0, isUnitMulLaurentMonomial_pow S X hX0 hb₂m n,
        by field_simp⟩
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hg
      obtain ⟨n, hn⟩ := hb₂ a (hsB a ha)
      obtain ⟨m, hm⟩ := hb₂ b hbA
      refine ⟨b₂ ^ n * a * b₂ ^ m, A₂₀.mul_mem hn (A₂₀.pow_mem hb₂A m), b₂ ^ n * (b₂ ^ m * b),
        A₂₀.mul_mem (A₂₀.pow_mem hb₂A n) hm, by simp [hb₂0, hb0], ?_, by field_simp⟩
      exact isUnitMulLaurentMonomial_mul S X hX0 (isUnitMulLaurentMonomial_pow S X hX0 hb₂m n) (isUnitMulLaurentMonomial_mul S X hX0 (isUnitMulLaurentMonomial_pow S X hX0 hb₂m m) hbm')
  have hunit : ∀ s ∈ S, w s = 1 → IsUnitMulLaurentMonomial (S : Set Ω) X s := fun s hs h1 =>
    isUnitMulLaurentMonomial_of_inv_mem S xS hs (fun e => by rw [e, map_zero] at h1; exact zero_ne_one h1) (hinvS s hs h1)
  have hQ : ∀ g ∈ G, ∃ q ef : Ω, ef ∈ A₁ ∧ ef * q ∈ A₁ ∧ ef ≠ 0 ∧ IsUnitMulLaurentMonomial (S : Set Ω) X ef ∧ q ∈ S ∧ q ∈ L₁ ∧
      ∃ d ∈ S, g = q + ζ₁ ^ 2 * d := by
    intro g hg
    obtain ⟨u, hu, β, hβ, hβ0, hβm, hgu⟩ := hGu g hg
    obtain ⟨n, hn⟩ := exists_pow_div_mem_of_isUnitMulLaurentMonomial w S xS hxprime hXv hS1 hζ₁S hζdiv (hA₂₀S β hβ) hβm
    obtain ⟨u₀, hu₀, du, hdu, hueq⟩ := happ2 u hu (2 * n + 2)
    obtain ⟨β₀, hβ₀, dβ, hdβ, hβeq⟩ := happ2 β hβ (2 * n + 2)
    obtain ⟨hβ₀0, hβ₀β, -, hwβ₀β, d, hd, hgq⟩ := div_approx_sq_of_approx_pow w S hS1' hinvS hζ₁S hζ₁1 hβ0 hn
      (hgu ▸ hGS g hg) ⟨du, hClcentreA₁S hdu, hueq⟩ ⟨dβ, hClcentreA₁S hdβ, hβeq⟩
    obtain ⟨gu, hgu', hu', hhu', hwhu', rfl⟩ := hu₀
    obtain ⟨gβ, hgβ', hβ', hhβ', hwhβ', rfl⟩ := hβ₀
    have hu'0 : hu' ≠ 0 := fun e => by rw [e, map_zero] at hwhu'; exact zero_ne_one hwhu'
    have hβ'0 : hβ' ≠ 0 := fun e => by rw [e, map_zero] at hwhβ'; exact zero_ne_one hwhβ'
    have hgβ0 : gβ ≠ 0 := fun e => hβ₀0 (by rw [e, zero_div])
    refine ⟨gu / hu' / (gβ / hβ'), hu' * gβ, A₁.mul_mem hhu' hgβ', ?_, mul_ne_zero hu'0 hgβ0, ?_, ?_, ?_,
      ⟨d, hd, hgu.trans hgq⟩⟩
    · have : hu' * gβ * (gu / hu' / (gβ / hβ')) = gu * hβ' := by field_simp
      rw [this]; exact A₁.mul_mem hgu' hhβ'
    · have e1 : hu' * gβ = hu' * (β * (gβ / hβ' / β) * hβ') := by field_simp
      rw [e1]
      have hS_β₀β : gβ / hβ' / β ∈ S := hβ₀β
      exact isUnitMulLaurentMonomial_mul S X hX0 (hunit _ (hA₁S _ hhu') hwhu')
        (isUnitMulLaurentMonomial_mul S X hX0 (isUnitMulLaurentMonomial_mul S X hX0 hβm (hunit _ hS_β₀β hwβ₀β)) (hunit _ (hA₁S _ hhβ') hwhβ'))
    · have : gu / hu' / (gβ / hβ') = g - ζ₁ ^ 2 * d := by rw [hgu, hgq]; ring
      rw [this]; exact S.sub_mem (hGS g hg) (S.mul_mem (S.pow_mem hζ₁S 2) hd)
    · exact L₁.div_mem (L₁.div_mem (hA₁L gu hgu') (hA₁L hu' hhu')) (L₁.div_mem (hA₁L gβ hgβ') (hA₁L hβ' hhβ'))
  choose! qf ef hefA hefqA hef0 hefm hqS hqL dq hdq hgq using hQ
  let Q1 : Finset Ω := G.image qf
  have hQ1e : ∀ q ∈ Q1, ∃ e, e ∈ A₁ ∧ e * q ∈ A₁ ∧ e ≠ 0 ∧ IsUnitMulLaurentMonomial (S : Set Ω) X e := by
    intro q hq; obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hq
    exact ⟨ef g, hefA g hg, hefqA g hg, hef0 g hg, hefm g hg⟩
  choose! eQ1 heQ1A heQ1qA heQ1ne heQ1m using hQ1e
  have hQ1S : ∀ q ∈ Q1, q ∈ S := by
    intro q hq; obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hq; exact hqS g hg
  have hQ1L : ∀ q ∈ Q1, q ∈ L₁ := by
    intro q hq; obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hq; exact hqL g hg
  set A₀' : Subalgebra κ₁ Ω := A₁ ⊔ Algebra.adjoin κ₁ (Q1 : Set Ω) with hA₀'def
  have hA₁S' : A₁ ≤ S.restrictScalars κ₁ := fun f hf => hA₁S f hf
  have hA₀'S : ∀ f ∈ A₀', f ∈ S := fun f hf =>
    (sup_le (fun f hf => hA₁S f hf) (Algebra.adjoin_le fun q hq => hQ1S q hq) : A₀' ≤ S) hf
  have hA₀'L : ∀ f ∈ A₀', f ∈ L₁ := fun f hf =>
    (sup_le (fun f hf => hA₁L f hf) (Algebra.adjoin_le fun q hq => hQ1L q hq) : A₀' ≤ L₁.toSubalgebra) hf
  have hcentreA₀'S : Desingularization.LogResolution.LocalMonomialization.centerLocalization w A₀' ⊆ S := centerLocalization_subset w A₀' S.toSubring hA₀'S hinvS
  have happrox := exists_approx_sq_of_mem_centerLocalization_adjoin w S hS1' hinvS A₀' hcentreA₀'S hζ₁S hζ₁1 κ₂ (G : Set Ω) hκ₂S
    (fun g hg => hGS g hg)
    (fun a => by
      obtain ⟨c', hc', d, hd, he⟩ := happ2 _ (A₂₀.algebraMap_mem a) 2
      exact ⟨c', centerLocalization_subset_of_le w (le_sup_left : A₁ ≤ A₀') hc', d, hClcentreA₁S hd, he⟩)
    (fun g hg => ⟨qf g, mem_centerLocalization_of_mem w A₀' ((le_sup_right : Algebra.adjoin κ₁ (Q1 : Set Ω) ≤ A₀')
        (Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_image_of_mem qf hg)))), dq g, hdq g hg, hgq g hg⟩)
  have hRapprox : ∀ f ∈ R'Ω, ∃ c' ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w A₀', ∃ d ∈ S, f = c' + ζ₁ ^ 2 * d :=
    fun f hf => happrox f ((hRcG f).1 hf)
  have hxc : ∀ i, ∃ c' ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w A₀', ∃ d ∈ S, X i = c' + ζ₁ ^ 2 * d := fun i =>
    hRapprox _ (by rw [hXx' i]; exact ⟨_, (x' i).2, rfl⟩)
  choose xc hxc dx hdx hxeq using hxc
  have hyc : ∀ i, ∃ c' ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w A₀', ∃ d ∈ S, ((yS i : S) : Ω) = c' + ζ₁ ^ 2 * d := fun i =>
    hRapprox _ (by
      show ((Z (Fin.natAdd _ i) : S) : Ω) ∈ R'Ω
      rw [hZ, Fin.append_right]; exact ⟨_, (y' i).2, rfl⟩)
  choose yc hyc dy hdy hyeq using hyc
  have hWc : ∀ l, ∃ c' ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w A₀', w (((W l : S) : Ω) - c') < 1 := by
    intro l
    obtain ⟨r, hr⟩ := hSres (W l)
    obtain ⟨c', hc', d, hd, he⟩ := hRapprox _ (⟨(r : L₂), r.2, rfl⟩ : ((r : L₂) : Ω) ∈ R'Ω)
    refine ⟨c', hc', ?_⟩
    have : ((W l : S) : Ω) - c' = (((W l : S) : Ω) - ((r : L₂) : Ω)) + ζ₁ ^ 2 * d := by rw [he]; ring
    rw [this]; exact w.map_add_lt hr (hζ2 d hd)
  choose Wc hWc hWclose using hWc
  let T2 : Finset Ω := Finset.univ.image xc ∪ Finset.univ.image yc ∪ Finset.univ.image Wc
  have hT2c : ∀ q ∈ T2, q ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w A₀' := by
    intro q hq
    simp only [T2, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hq
    rcases hq with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · exact hxc i
    · exact hyc i
    · exact hWc i
  have hT2e : ∀ q ∈ T2, ∃ e, e ∈ A₀' ∧ e * q ∈ A₀' ∧ e ≠ 0 ∧ IsUnitMulLaurentMonomial (S : Set Ω) X e := by
    intro q hq
    obtain ⟨n, hn, d, hd, hwd, rfl⟩ := hT2c q hq
    have hd0 : d ≠ 0 := fun e => by rw [e, map_zero] at hwd; exact zero_ne_one hwd
    refine ⟨d, hd, by rw [mul_div_cancel₀ _ hd0]; exact hn, hd0, hunit d (hA₀'S d hd) hwd⟩
  choose! eT2 heT2A heT2qA heT2ne heT2m using hT2e
  set A₀ : Subalgebra κ₁ Ω := A₀' ⊔ Algebra.adjoin κ₁ (T2 : Set Ω) with hA₀def
  have hT2A₀ : ∀ q ∈ T2, q ∈ A₀ := fun q hq =>
    (le_sup_right : Algebra.adjoin κ₁ (T2 : Set Ω) ≤ A₀) (Algebra.subset_adjoin (Finset.mem_coe.2 hq))
  have hA₀'A₀ : A₀' ≤ A₀ := le_sup_left
  have hA₁A₀' : A₁ ≤ A₀' := le_sup_left
  have hA₀S : ∀ f ∈ A₀, f ∈ S := fun f hf =>
    (sup_le (fun f hf => hA₀'S f hf) (Algebra.adjoin_le fun q hq => hcentreA₀'S (hT2c q hq)) : A₀ ≤ S) hf
  have hcentreA₀'L : Desingularization.LogResolution.LocalMonomialization.centerLocalization w A₀' ⊆ (L₁ : Set Ω) := by
    rintro _ ⟨n, hn, d, hd, -, rfl⟩; exact L₁.div_mem (hA₀'L n hn) (hA₀'L d hd)
  have hA₀L : ∀ f ∈ A₀, f ∈ L₁ := fun f hf =>
    (sup_le (fun f hf => hA₀'L f hf) (Algebra.adjoin_le fun q hq => hcentreA₀'L (hT2c q hq)) :
      A₀ ≤ L₁.toSubalgebra) hf
  have hA₀aff : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.IsAffineModel w L₁ A₀ := by
    refine ⟨(hA₁aff.1.sup (Subalgebra.fg_adjoin_finset Q1)).sup (Subalgebra.fg_adjoin_finset T2),
      fun f hf => hS1' f (hA₀S f hf), fun f => ⟨fun hf => ?_, ?_⟩⟩
    · obtain ⟨g, hg, h, hh, he⟩ := (hA₁aff.2.2 f).1 hf
      exact ⟨g, hA₀'A₀ (hA₁A₀' hg), h, hA₀'A₀ (hA₁A₀' hh), he⟩
    · rintro ⟨g, hg, h, hh, rfl⟩; exact L₁.div_mem (hA₀L g hg) (hA₀L h hh)
  have hden1 : HasMonomialDenominators S X (A.map L₁.val) (A₁ : Set Ω) := by
    intro f hf
    obtain ⟨n, hn⟩ := hb'' f hf
    exact ⟨b'' ^ n, Subalgebra.pow_mem _ hb''A n, pow_ne_zero _ hb''0,
      isUnitMulLaurentMonomial_pow S X hX0 (hmonoΨ₁ b'' hb''Ψ₁) n, by rw [mul_comm]; exact hn⟩
  have hden2 := hasMonomialDenominators_sup_adjoin S X hX0 (A.map L₁.val) A₁ hden1 Q1 eQ1
    (fun q hq => ⟨heQ1A q hq, heQ1qA q hq, heQ1ne q hq, heQ1m q hq⟩)
  have hden3 := hasMonomialDenominators_sup_adjoin S X hX0 (A.map L₁.val) A₀' hden2 T2 eT2
    (fun q hq => ⟨heT2A q hq, heT2qA q hq, heT2ne q hq, heT2m q hq⟩)
  obtain ⟨J1, hJ1cl, hJ1⟩ := exists_pMonomial_conductor_sup_adjoin A₁ (fun i => ((τ₁ i : L₁) : Ω)) hτA₁ j₁ hj₁ Q1 eQ1
    (fun q hq => ⟨heQ1A q hq, heQ1qA q hq⟩)
  have hJ1m := isUnitMulLaurentMonomial_of_mem_submonoidClosure S X hX0 (T := insert j₁ (eQ1 '' (Q1 : Set Ω))) (by
    rintro t (ht | ⟨q, hq, rfl⟩)
    · rw [ht]; exact ⟨hj₁0, hmonoΨ₁ j₁ hj₁Ψ₁⟩
    · exact ⟨heQ1ne q hq, heQ1m q hq⟩) hJ1cl
  have hJ1A : J1 ∈ A₀' := mem_of_mem_submonoidClosure A₀' (by
    rintro t (ht | ⟨q, hq, rfl⟩)
    · rw [ht]; exact hA₁A₀' hj₁A
    · exact hA₁A₀' (heQ1A q hq)) hJ1cl
  obtain ⟨J, hJcl, hJ⟩ := exists_pMonomial_conductor_sup_adjoin A₀' (fun i => ((τ₁ i : L₁) : Ω)) (fun i => hA₁A₀' (hτA₁ i)) J1 hJ1 T2 eT2
    (fun q hq => ⟨heT2A q hq, heT2qA q hq⟩)
  have hJm := isUnitMulLaurentMonomial_of_mem_submonoidClosure S X hX0 (T := insert J1 (eT2 '' (T2 : Set Ω))) (by
    rintro t (ht | ⟨q, hq, rfl⟩)
    · rw [ht]; exact hJ1m
    · exact ⟨heT2ne q hq, heT2m q hq⟩) hJcl
  have hJA : J ∈ A₀ := mem_of_mem_submonoidClosure A₀ (by
    rintro t (ht | ⟨q, hq, rfl⟩)
    · rw [ht]; exact hA₀'A₀ hJ1A
    · exact hA₀'A₀ (heT2A q hq)) hJcl
  have hbe : ∀ q ∈ sB.image (fun a => a / b), b ∈ A₂p ∧ b * q ∈ A₂p := by
    intro q hq; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hq
    exact ⟨hbA, by rw [mul_div_cancel₀ _ hb0]; exact hsB a ha⟩
  obtain ⟨H, hHcl, hH⟩ := exists_pMonomial_conductor_sup_adjoin A₂p (fun i => ((τ₂ i : L₂) : Ω)) hτA₂p j₂ hj₂ (sB.image (fun a => a / b))
    (fun _ => b) hbe
  rw [Finset.coe_image] at hH
  have hHm := isUnitMulLaurentMonomial_of_mem_submonoidClosure S X hX0 (T := insert j₂ ((fun _ => b) '' ((sB.image (fun a => a / b) : Finset Ω) : Set Ω)))
    (by
      rintro t (ht | ⟨q, hq, rfl⟩)
      · rw [ht]; exact ⟨hj₂0, hmonoR (hΨ₂m j₂ (by simp [Ψ₂]))⟩
      · exact ⟨hb0, hbm'⟩) hHcl
  have hHA : H ∈ A₂p := mem_of_mem_submonoidClosure A₂p (by
    rintro t (ht | ⟨q, hq, rfl⟩)
    · rw [ht]; exact hj₂A
    · exact hbA) hHcl
  have hHS : H ∈ S := hRS _ (hA₂pR H hHA)
  obtain ⟨gH, hgHS, hwgH, -, aH, hHeq⟩ := exists_eq_mul_prod_pow_of_isUnitMulLaurentMonomial w S xS hxprime hXv hS1 hHS hHm.2
  have hτeq : (fun i => ((τ₂ i : L₂) : Ω)) = (fun i => ((τ₁ i : L₁) : Ω)) := funext fun i => (hτ i).1.symm
  have hHspan : ∀ s ∈ S, ∃ c' : (Fin N → Fin p) → Ω, (∀ I, c' I ∈ S) ∧
      H ^ p * s = ∑ I, pMonomial p (fun i => ((τ₁ i : L₁) : Ω)) I * c' I ^ p := by
    intro s hs
    have hX' : ∀ y ∈ {y | ∃ r ∈ R'Ω, y = H ^ p * r}, ∃ c' : (Fin N → Fin p) → Ω,
        (∀ I, c' I ∈ (R'Ω : Set Ω) ∧ c' I ∈ L₂) ∧ y = ∑ I, pMonomial p (fun i => ((τ₂ i : L₂) : Ω)) I * c' I ^ p := by
      rintro y ⟨r, hr, rfl⟩
      obtain ⟨g, hg, h0, hh0, hw0, rfl⟩ := (hRc r).1 hr
      have h00 : h0 ≠ 0 := fun e => by rw [e, map_zero] at hw0; exact zero_ne_one hw0
      obtain ⟨c', hc', he⟩ := hH (g * h0 ^ (p - 1)) (Subalgebra.mul_mem _ hg (Subalgebra.pow_mem _ hh0 _))
      refine ⟨fun I => c' I / h0, fun I => ?_, ?_⟩
      · have hm : c' I / h0 ∈ R'Ω := (hRc _).2 ⟨c' I, hc' I, h0, hh0, hw0, rfl⟩
        exact ⟨hm, hR'L _ hm⟩
      · have hp1 : h0 ^ p = h0 * h0 ^ (p - 1) := by
          rw [← pow_succ']; congr 1; have := (Fact.out : p.Prime).one_lt; omega
        have : H ^ p * (g / h0) = H ^ p * (g * h0 ^ (p - 1)) / h0 ^ p := by
          rw [hp1]; field_simp
        rw [this, he, Finset.sum_div]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [div_pow, mul_div_assoc]
    have hf : H ^ p * s ∈ valuationClosure w {y | ∃ r ∈ R'Ω, y = H ^ p * r} := by
      intro ε hε
      have hs' : s ∈ valuationClosure w (R'Ω : Set Ω) := by rw [← hSeq]; exact hs
      obtain ⟨r, hr, hsr⟩ := hs' ε hε
      refine ⟨H ^ p * r, ⟨r, hr, rfl⟩, ?_⟩
      rw [← mul_sub, map_mul, map_pow]
      exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le (hS1' H hHS))) hsr
    obtain ⟨a, haCl, hae⟩ := exists_sum_pMonomial_of_mem_valuationClosure w L₂ hcw hT2 τ₂ hτ2 _ (R'Ω : Set Ω) hX' _ hf
    refine ⟨a, fun I => ?_, by rw [hae, hτeq]⟩
    have := haCl I; rw [← hSeq] at this; exact this
  have hψ : ∀ ψ ∈ Ψ, IsUnitMulLaurentMonomial (S : Set Ω) X (ψ : Ω) ∧ (Desingularization.restrict w L₁ ψ ≤ 1 → (ψ : Ω) ∈ A₀) := by
    intro ψ hψ
    refine ⟨?_, fun h1 => hA₀'A₀ (hA₁A₀' (hA'A₁ (hΨA' ψ hψ h1)))⟩
    rw [hψnd ψ hψ, div_eq_mul_inv]
    exact isUnitMulLaurentMonomial_mul S X hX0 (hmonoΨ₁ _ (hnumΨ₁ ψ hψ)) (isUnitMulLaurentMonomial_inv S X (hmonoΨ₁ _ (hdenΨ₁ ψ hψ)))
  have hdense : ∀ s : S, ∃ a ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w A₀, w ((s : Ω) - a) < 1 := by
    intro s
    obtain ⟨r, hr⟩ := hSres s
    obtain ⟨c', hc', d, hd, he⟩ := hRapprox _ (⟨(r : L₂), r.2, rfl⟩ : ((r : L₂) : Ω) ∈ R'Ω)
    refine ⟨c', centerLocalization_subset_of_le w hA₀'A₀ hc', ?_⟩
    have : (s : Ω) - c' = ((s : Ω) - ((r : L₂) : Ω)) + ζ₁ ^ 2 * d := by rw [he]; ring
    rw [this]; exact w.map_add_lt hr (hζ2 d hd)
  have hRes : ∀ R : Subalgebra κ₁ L₁, (∀ f : R, Desingularization.restrict w L₁ f ≤ 1) →
      (∀ s : S, ∃ f : R, w ((s : Ω) - ((f : L₁) : Ω)) < 1) →
      ∃ W₁ : Fin (Desingularization.residueTrdeg κ₁ (Desingularization.restrict w L₁)) → R, Desingularization.AlgebraicIndependentResidues κ₁ (Desingularization.restrict w L₁) (fun i => (W₁ i : L₁)) := by
    intro R hRdom hRapp
    refine hrank.2 R (fun i => (W₂ i : L₂)) hW₂ hRdom (fun i => ?_) (fun a => ?_)
    · obtain ⟨f, hf⟩ := hRapp ⟨_, hRS _ ⟨((W₂ i : R') : L₂), (W₂ i).2, rfl⟩⟩
      exact ⟨f, by rw [Valuation.map_sub_swap]; exact hf⟩
    · obtain ⟨f, hf⟩ := hRapp ⟨_, hκ₂S a⟩
      exact ⟨f, by rw [Valuation.map_sub_swap]; exact hf⟩
  have hSL₁ : (S : Set Ω) ⊆ valuationClosure w (L₁ : Set Ω) := by
    rw [hSeq]; exact (valuationClosure_mono w hR'L).trans (valuationClosure_subset_of_inValuationClosure w hcl21)
  exact hFin Ω w hcw κ₁ L₁ hF1 hV1 hT1 S xS yS W hrr.symm hXv hxprime hSreg (by rw [hSdim])
    (by rw [hZapp]; exact hSspan) hS1 hSmax hWpb (by rw [hZapp]; exact hZWpb) hSL₁ hRes A hAfg0 hAfrac hA1 Ψ hΨ0
    A₀ hA₀aff (le_trans hAA₁ (le_trans hA₁A₀' hA₀'A₀)) (fun f hf => hA₀S f hf) hden3 hdense ζ₁ hζ₁S hζ₁1 hζdiv
    xc yc Wc (fun i => hT2A₀ _ (by simp [T2])) (fun i => hT2A₀ _ (by simp [T2])) (fun l => hT2A₀ _ (by simp [T2]))
    (fun i => ⟨-dx i, S.neg_mem (hdx i), by rw [show ((xS i : S) : Ω) = X i from rfl, hxeq i]; ring⟩)
    (fun i => ⟨-dy i, S.neg_mem (hdy i), by rw [hyeq i]; ring⟩)
    (fun l => by rw [Valuation.map_sub_swap]; exact hWclose l)
    τ₁ hτ1 (fun i => hA₀'A₀ (hA₁A₀' (hτA₁ i))) J hJA hJm.1 hJm.2 hJ H hHS ⟨gH, hgHS, hwgH, aH, hHeq⟩ hHspan hψ

end

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion
