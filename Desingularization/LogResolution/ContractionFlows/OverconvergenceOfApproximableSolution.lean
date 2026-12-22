module

public import Desingularization.LogResolution.ContractionFlows.RootFactorization
public import Desingularization.LogResolution.ContractionFlows.PolynomialTruncation
public import Desingularization.LogResolution.ContractionFlows.PolynomialClosure

@[expose] public section

section ResidueClassDecomposition

open Polynomial

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.GaussPointDecomposition

section
variable {P Q : Type u} [NormedField P] [IsUltrametricDist P] [NormedField Q] [IsUltrametricDist Q]
  {ι : P →+* Q}

structure ResidueClassDecomposition {j : ℕ} (c : P) (G : Fin j → P[X]) (H Q₁ H₂ : P[X]) (G₁ G₂ : Fin j → P[X]) : Prop where
  eqH : H = Q₁ * H₂
  monic : Q₁.Monic
  rootsIn : ∀ z ∈ Q₁.roots, ‖z - c‖ < 1
  rootsOut : ∀ z ∈ H₂.roots, 1 ≤ ‖z - c‖
  eqG : ∀ m, G m = G₁ m * H₂ + G₂ m * Q₁
  deg : ∀ m, (G₁ m).degree < Q₁.degree

theorem residueClassDecomposition_exists [IsAlgClosed P] {j : ℕ} (c : P) (G : Fin j → P[X]) (H : P[X]) (hH : H ≠ 0) :
    ∃ Q₁ H₂ G₁ G₂, ResidueClassDecomposition c G H Q₁ H₂ G₁ G₂ := by
  classical
  set s := H.roots.filter (fun z => ‖z - c‖ < 1) with hs
  set t := H.roots.filter (fun z => ¬ ‖z - c‖ < 1) with ht
  set Q₁ : P[X] := (s.map fun a => X - C a).prod with hQ₁
  set H₂ : P[X] := C H.leadingCoeff * (t.map fun a => X - C a).prod with hH₂
  have hQm : Q₁.Monic := monic_multisetProd_X_sub_C s
  have hlc : H.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hH
  have e1 : (H.roots.map fun a => X - C a).prod =
      (s.map fun a => X - C a).prod * (t.map fun a => X - C a).prod := by
    rw [← Multiset.prod_add, ← Multiset.map_add, hs, ht, Multiset.filter_add_not]
  have eqH : H = Q₁ * H₂ := by
    have h0 := C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p := H))
    rw [e1] at h0
    exact h0.symm.trans (by rw [hQ₁, hH₂]; ring)
  have hH₂0 : H₂ ≠ 0 := right_ne_zero_of_mul (eqH ▸ hH)
  have rQ : Q₁.roots = s := roots_multiset_prod_X_sub_C s
  have rH : H₂.roots = t := by rw [hH₂, roots_C_mul _ hlc, roots_multiset_prod_X_sub_C]
  have hin : ∀ z ∈ Q₁.roots, ‖z - c‖ < 1 := by
    intro z hz; rw [rQ, hs, Multiset.mem_filter] at hz; exact hz.2
  have hout : ∀ z ∈ H₂.roots, 1 ≤ ‖z - c‖ := by
    intro z hz; rw [rH, ht, Multiset.mem_filter] at hz; exact not_lt.1 hz.2
  have hcop : IsCoprime Q₁ H₂ := by
    refine (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed P P Q₁ H₂).2 ?_
    intro a
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2⟩ := hcon
    rw [coe_aeval_eq_eval] at h1 h2
    have m1 : a ∈ Q₁.roots := (mem_roots hQm.ne_zero).2 h1
    have m2 : a ∈ H₂.roots := (mem_roots hH₂0).2 h2
    exact absurd (hin a m1) (not_lt.2 (hout a m2))
  obtain ⟨u, w, huw⟩ := hcop
  refine ⟨Q₁, H₂, fun m => (G m * w) %ₘ Q₁, fun m => (G m * w) /ₘ Q₁ * H₂ + G m * u,
    ⟨eqH, hQm, hin, hout, fun m => ?_, fun m => degree_modByMonic_lt _ hQm⟩⟩
  have hd := modByMonic_add_div (G m * w) Q₁
  linear_combination (-(G m)) * huw - H₂ * hd

namespace ResidueClassDecomposition

lemma norm_sub_le_max_in_base (a b : P) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  simpa [sub_eq_add_neg, norm_neg] using IsUltrametricDist.norm_add_le_max a (-b)

lemma norm_sub_le_max_in_extension (a b : Q) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  simpa [sub_eq_add_neg, norm_neg] using IsUltrametricDist.norm_add_le_max a (-b)

variable {j : ℕ}

lemma class_denominator_ne_zero {c : P} {G : Fin j → P[X]} {H Q₁ H₂ : P[X]} {G₁ G₂ : Fin j → P[X]}
    (d : ResidueClassDecomposition c G H Q₁ H₂ G₁ G₂) : Q₁ ≠ 0 := d.monic.ne_zero

lemma rest_denominator_ne_zero {c : P} {G : Fin j → P[X]} {H Q₁ H₂ : P[X]} {G₁ G₂ : Fin j → P[X]}
    (d : ResidueClassDecomposition c G H Q₁ H₂ G₁ G₂) (hH : H ≠ 0) : H₂ ≠ 0 := right_ne_zero_of_mul (d.eqH ▸ hH)

lemma residueClassDecomposition_of_one_le_norm_sub {c c' : P} {G : Fin j → P[X]} {H Q₁ H₂ : P[X]} {G₁ G₂ : Fin j → P[X]}
    (d : ResidueClassDecomposition c G H Q₁ H₂ G₁ G₂) (hH : H ≠ 0) {Q₁' H₂' : P[X]} {G₁' G₂' : Fin j → P[X]}
    (d' : ResidueClassDecomposition c' G₂ H₂ Q₁' H₂' G₁' G₂') (hcc : 1 ≤ ‖c' - c‖) :
    ResidueClassDecomposition c' G H Q₁' (Q₁ * H₂') G₁' (fun m => G₁ m * H₂' + G₂' m * Q₁) := by
  have hH₂' : H₂' ≠ 0 := rest_denominator_ne_zero d' (rest_denominator_ne_zero d hH)
  refine ⟨by rw [d.eqH, d'.eqH]; ring, d'.monic, d'.rootsIn, fun z hz => ?_, fun m => ?_, d'.deg⟩
  · rw [roots_mul (mul_ne_zero (class_denominator_ne_zero d) hH₂'), Multiset.mem_add] at hz
    rcases hz with hz | hz
    · have h1 := d.rootsIn z hz
      by_contra hlt
      push Not at hlt
      have key : ‖c' - c‖ ≤ max ‖z - c‖ ‖z - c'‖ := by
        have e : c' - c = (z - c) - (z - c') := by ring
        rw [e]; exact norm_sub_le_max_in_base _ _
      exact absurd (key.trans_lt (max_lt h1 hlt)) (not_lt.2 hcc)
    · exact d'.rootsOut z hz
  · rw [d.eqG m, d'.eqG m, d'.eqH]; ring

lemma residueClassDecomposition_of_norm_sub_lt_one {c c' : P} {G : Fin j → P[X]} {H Q₁ H₂ : P[X]} {G₁ G₂ : Fin j → P[X]}
    (d : ResidueClassDecomposition c G H Q₁ H₂ G₁ G₂) {Q₁' H₂' : P[X]} {G₁' G₂' : Fin j → P[X]}
    (d' : ResidueClassDecomposition c' G₂ H₂ Q₁' H₂' G₁' G₂') (hcc : ‖c' - c‖ < 1) :
    ResidueClassDecomposition c' G H (Q₁ * Q₁') H₂' (fun m => G₁ m * Q₁' + G₁' m * Q₁) G₂' := by
  refine ⟨by rw [d.eqH, d'.eqH]; ring, d.monic.mul d'.monic, fun z hz => ?_, d'.rootsOut,
    fun m => ?_, fun m => ?_⟩
  · rw [roots_mul (mul_ne_zero (class_denominator_ne_zero d) (class_denominator_ne_zero d')), Multiset.mem_add] at hz
    rcases hz with hz | hz
    · have e : z - c' = (z - c) - (c' - c) := by ring
      rw [e]; exact (norm_sub_le_max_in_base _ _).trans_lt (max_lt (d.rootsIn z hz) hcc)
    · exact d'.rootsIn z hz
  · rw [d.eqG m, d'.eqG m, d'.eqH]; ring
  · have hb1 : Q₁.degree ≠ ⊥ := by rw [Ne, degree_eq_bot]; exact class_denominator_ne_zero d
    have hb2 : Q₁'.degree ≠ ⊥ := by rw [Ne, degree_eq_bot]; exact class_denominator_ne_zero d'
    refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · rw [degree_mul, degree_mul]; exact WithBot.add_lt_add_right hb2 (d.deg m)
    · rw [degree_mul, degree_mul, add_comm Q₁.degree]
      exact WithBot.add_lt_add_right hb1 (d'.deg m)

def ResidueClassPartsBounded (ι : P →+* Q) (T : Q) (δ : ℝ) (G : Fin j → P[X]) (H : P[X]) : Prop :=
  ∀ c : P, ‖c‖ ≤ 1 → ∀ Q₁ H₂ G₁ G₂, ResidueClassDecomposition c G H Q₁ H₂ G₁ G₂ → ∀ m,
    ‖(G₁ m).eval₂ ι T / Q₁.eval₂ ι T‖ ≤ δ

section
variable [IsAlgClosed P] (hι : ∀ x, ‖ι x‖ = ‖x‖) {T : Q} (hT : IsGaussPoint ι T)
include hι hT

lemma eval₂_div_eq_add {c : P} {G : Fin j → P[X]} {H Q₁ H₂ : P[X]} {G₁ G₂ : Fin j → P[X]}
    (d : ResidueClassDecomposition c G H Q₁ H₂ G₁ G₂) (hH : H ≠ 0) (m : Fin j) :
    (G m).eval₂ ι T / H.eval₂ ι T =
      (G₁ m).eval₂ ι T / Q₁.eval₂ ι T + (G₂ m).eval₂ ι T / H₂.eval₂ ι T := by
  have h1 := hT.eval₂_ne_zero hι (class_denominator_ne_zero d)
  have h2 := hT.eval₂_ne_zero hι (rest_denominator_ne_zero d hH)
  rw [d.eqG m, d.eqH, eval₂_add, eval₂_mul, eval₂_mul, eval₂_mul]
  field_simp

lemma residueClassPartsBounded_rest {δ : ℝ} {c : P} {G : Fin j → P[X]} {H Q₁ H₂ : P[X]} {G₁ G₂ : Fin j → P[X]}
    (d : ResidueClassDecomposition c G H Q₁ H₂ G₁ G₂) (hH : H ≠ 0) (hc : ‖c‖ ≤ 1) (hpc : ResidueClassPartsBounded ι T δ G H) :
    ResidueClassPartsBounded ι T δ G₂ H₂ := by
  intro c' hc' Q₁' H₂' G₁' G₂' d' m
  rcases lt_or_ge ‖c' - c‖ 1 with h | h
  · have hs : ‖(G₁ m * Q₁' + G₁' m * Q₁).eval₂ ι T / (Q₁ * Q₁').eval₂ ι T‖ ≤ δ :=
      hpc c' hc' _ _ _ _ (residueClassDecomposition_of_norm_sub_lt_one d d' h) m
    have h0 := hpc c hc _ _ _ _ d m
    have a1 := hT.eval₂_ne_zero hι (class_denominator_ne_zero d)
    have a2 := hT.eval₂_ne_zero hι (class_denominator_ne_zero d')
    have e : (G₁ m * Q₁' + G₁' m * Q₁).eval₂ ι T / (Q₁ * Q₁').eval₂ ι T =
        (G₁ m).eval₂ ι T / Q₁.eval₂ ι T + (G₁' m).eval₂ ι T / Q₁'.eval₂ ι T := by
      rw [eval₂_add, eval₂_mul, eval₂_mul, eval₂_mul]; field_simp
    rw [e] at hs
    have e2 : (G₁' m).eval₂ ι T / Q₁'.eval₂ ι T =
        ((G₁ m).eval₂ ι T / Q₁.eval₂ ι T + (G₁' m).eval₂ ι T / Q₁'.eval₂ ι T) -
          (G₁ m).eval₂ ι T / Q₁.eval₂ ι T := by ring
    rw [e2]; exact (norm_sub_le_max_in_extension _ _).trans (max_le hs h0)
  · exact hpc c' hc' _ _ _ _ (residueClassDecomposition_of_one_le_norm_sub d hH d' h) m

omit hι hT in
lemma card_roots_filter_norm_le_one_lt {c : P} {G : Fin j → P[X]} {H Q₁ H₂ : P[X]} {G₁ G₂ : Fin j → P[X]}
    (d : ResidueClassDecomposition c G H Q₁ H₂ G₁ G₂) (hH : H ≠ 0) (hcH : c ∈ H.roots) (hc : ‖c‖ ≤ 1) :
    Multiset.card (H₂.roots.filter fun z => ‖z‖ ≤ 1) <
      Multiset.card (H.roots.filter fun z => ‖z‖ ≤ 1) := by
  have hr : H.roots = Q₁.roots + H₂.roots := by
    rw [d.eqH]; exact roots_mul (mul_ne_zero (class_denominator_ne_zero d) (rest_denominator_ne_zero d hH))
  have hcQ : c ∈ Q₁.roots := by
    rw [hr, Multiset.mem_add] at hcH
    rcases hcH with h | h
    · exact h
    · exact absurd (d.rootsOut c h) (by simp)
  have hpos : 0 < Multiset.card (Q₁.roots.filter fun z => ‖z‖ ≤ 1) :=
    Multiset.card_pos_iff_exists_mem.2 ⟨c, Multiset.mem_filter.2 ⟨hcQ, hc⟩⟩
  rw [hr, Multiset.filter_add, Multiset.card_add]
  omega

lemma exists_approx_roots_norm_gt_one_of_card_eq {δ : ℝ} (hδ : 0 ≤ δ) (n : ℕ) : ∀ (G : Fin j → P[X]) (H : P[X]), H ≠ 0 →
    Multiset.card (H.roots.filter fun z => ‖z‖ ≤ 1) = n → ResidueClassPartsBounded ι T δ G H →
    ∃ (G' : Fin j → P[X]) (H' : P[X]), H' ≠ 0 ∧ (∀ z ∈ H'.roots, 1 < ‖z‖) ∧
      ∀ m, ‖(G m).eval₂ ι T / H.eval₂ ι T - (G' m).eval₂ ι T / H'.eval₂ ι T‖ ≤ δ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G H hH hn hpc
  by_cases hex : ∃ z ∈ H.roots, ‖z‖ ≤ 1
  · obtain ⟨z₀, hz₀, hz₀1⟩ := hex
    obtain ⟨Q₁, H₂, G₁, G₂, d⟩ := residueClassDecomposition_exists z₀ G H hH
    obtain ⟨G', H', hH', hroots, hb⟩ := ih _ (hn ▸ card_roots_filter_norm_le_one_lt d hH hz₀ hz₀1) G₂ H₂ (rest_denominator_ne_zero d hH) rfl
      (residueClassPartsBounded_rest hι hT d hH hz₀1 hpc)
    refine ⟨G', H', hH', hroots, fun m => ?_⟩
    rw [eval₂_div_eq_add hι hT d hH m, add_sub_assoc]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hpc z₀ hz₀1 _ _ _ _ d m) (hb m))
  · push Not at hex
    exact ⟨G, H, hH, hex, fun m => by rw [sub_self, norm_zero]; exact hδ⟩

end
end ResidueClassDecomposition

theorem exists_approx_roots_norm_gt_one [IsAlgClosed P] [CompleteSpace Q] (hι : ∀ x, ‖ι x‖ = ‖x‖) {T : Q} (hT : IsGaussPoint ι T) {j : ℕ}
    (G : Fin j → P[X]) (H : P[X]) (hH : H ≠ 0) {δ : ℝ} (hδ : 0 ≤ δ)
    (hpc : ∀ c : P, ‖c‖ ≤ 1 → ∀ Q₁ H₂ G₁ G₂, ResidueClassDecomposition c G H Q₁ H₂ G₁ G₂ → ∀ m,
      ‖(G₁ m).eval₂ ι T / Q₁.eval₂ ι T‖ ≤ δ) :
    ∃ (G' : Fin j → P[X]) (H' : P[X]), H' ≠ 0 ∧ (∀ z ∈ H'.roots, 1 < ‖z‖) ∧
      ∀ m, ‖(G m).eval₂ ι T / H.eval₂ ι T - (G' m).eval₂ ι T / H'.eval₂ ι T‖ ≤ δ :=
  ResidueClassDecomposition.exists_approx_roots_norm_gt_one_of_card_eq hι hT hδ _ G H hH rfl hpc

end
end Desingularization.LogResolution.ArtinSchreierFlows.GaussPointDecomposition

end ResidueClassDecomposition

section TargetPolynomial

open Filter Polynomial Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis
open scoped Topology

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.GaussPointDecomposition

section
variable {P Q : Type u} [NormedField P] [IsUltrametricDist P] [NormedField Q] [IsUltrametricDist Q]
  {ι : P →+* Q}

lemma exists_bound_lt_one_norm_sub_roots (Q₁ : P[X]) (c : P) (hin : ∀ z ∈ Q₁.roots, ‖z - c‖ < 1) :
    ∃ s0 : ℝ, 0 ≤ s0 ∧ s0 < 1 ∧ ∀ z ∈ Q₁.roots, ‖z - c‖ ≤ s0 := by
  by_cases h : Q₁.roots = 0
  · exact ⟨0, le_rfl, one_pos, fun z hz => by rw [h] at hz; simp at hz⟩
  · obtain ⟨y, hy, hmax⟩ := Multiset.exists_max_image (fun z => ‖z - c‖) h
    exact ⟨‖y - c‖, norm_nonneg _, hin y hy, hmax⟩

lemma exists_near_one_with_pow_bounds {s0 θ : ℝ} (hs0 : s0 < 1) (hθ : θ < 1) (k₁ k₂ : ℕ) :
    ∃ s' : ℝ, s0 < s' ∧ s' < 1 ∧ 0 < s' ∧ 1 / 2 ≤ s' ^ k₁ ∧ θ ≤ s' ^ k₂ := by
  set δ := min ((1 - s0) / 2) (min (1 / 2 / ((k₁ : ℝ) + 1)) ((1 - θ) / ((k₂ : ℝ) + 1))) with hδ
  have h1 : 0 < (1 - s0) / 2 := by linarith
  have h2 : 0 < 1 / 2 / ((k₁ : ℝ) + 1) := by positivity
  have h3 : 0 < (1 - θ) / ((k₂ : ℝ) + 1) := div_pos (by linarith) (by positivity)
  have hδ0 : 0 < δ := lt_min h1 (lt_min h2 h3)
  have hδa : δ ≤ (1 - s0) / 2 := min_le_left _ _
  have hδb : δ ≤ 1 / 2 / ((k₁ : ℝ) + 1) := (min_le_right _ _).trans (min_le_left _ _)
  have hδc : δ ≤ (1 - θ) / ((k₂ : ℝ) + 1) := (min_le_right _ _).trans (min_le_right _ _)
  have hδ2 : δ ≤ 1 / 2 :=
    hδb.trans (div_le_self (by norm_num) (by linarith [(k₁.cast_nonneg : (0:ℝ) ≤ k₁)]))
  have bern : ∀ n : ℕ, 1 - n * δ ≤ (1 - δ) ^ n := fun n => by
    have := one_add_mul_le_pow (show (-2 : ℝ) ≤ -δ by linarith) n
    simpa [sub_eq_add_neg, mul_neg] using this
  refine ⟨1 - δ, by linarith, by linarith, by linarith, ?_, ?_⟩
  · refine le_trans ?_ (bern k₁)
    have : (k₁ : ℝ) * δ ≤ 1 / 2 := by
      calc (k₁ : ℝ) * δ ≤ (k₁ + 1) * δ := by nlinarith
        _ ≤ (k₁ + 1) * (1 / 2 / ((k₁ : ℝ) + 1)) := mul_le_mul_of_nonneg_left hδb (by positivity)
        _ = 1 / 2 := by field_simp
    linarith
  · refine le_trans ?_ (bern k₂)
    have : (k₂ : ℝ) * δ ≤ 1 - θ := by
      calc (k₂ : ℝ) * δ ≤ (k₂ + 1) * δ := by nlinarith
        _ ≤ (k₂ + 1) * ((1 - θ) / ((k₂ : ℝ) + 1)) := mul_le_mul_of_nonneg_left hδc (by positivity)
        _ = 1 - θ := by field_simp
    linarith

lemma norm_mul_max_le_norm_sub_of_mem_roots_mul (hι : ∀ x, ‖ι x‖ = ‖x‖) {c π : P} (hc : ‖c‖ ≤ 1) {s0 : ℝ} (hs0 : s0 < ‖π‖)
    (hπ1 : ‖π‖ < 1) (Q₁ H₂ : P[X]) (hin : ∀ z ∈ Q₁.roots, ‖z - c‖ ≤ s0)
    (hout : ∀ z ∈ H₂.roots, 1 ≤ ‖z - c‖) (hne : Q₁ * H₂ ≠ 0) :
    ∀ z ∈ (Q₁ * H₂).roots, ‖π‖ * max 1 ‖z‖ ≤ ‖ι (c + π) - ι z‖ := by
  intro z hz
  rw [roots_mul hne, Multiset.mem_add] at hz
  rw [← map_sub, hι]
  rcases hz with hz | hz
  · have hzc := hin z hz
    have e : c + π - z = π - (z - c) := by ring
    have hn : ‖c + π - z‖ = ‖π‖ := by
      rw [e, sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
        (by rw [norm_neg]; exact (hzc.trans_lt hs0).ne'), norm_neg, max_eq_left (hzc.trans hs0.le)]
    have hz1 : ‖z‖ ≤ 1 := by
      have : z = (z - c) + c := by ring
      rw [this]; exact (IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le (hzc.trans (hs0.le.trans hπ1.le)) hc)
    rw [hn, max_eq_left hz1, mul_one]
  · have hzc := hout z hz
    have e : c + π - z = (c - z) + π := by ring
    have hcz : ‖c - z‖ = ‖z - c‖ := norm_sub_rev _ _
    have hn : ‖c + π - z‖ = ‖c - z‖ := by
      rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hcz]; linarith),
        max_eq_left (by rw [hcz]; linarith)]
    rw [hn]
    have hm : max 1 ‖z‖ ≤ ‖c - z‖ := by
      rcases le_or_gt ‖z‖ 1 with h | h
      · rw [max_eq_left h, hcz]; exact hzc
      · rw [max_eq_right h.le, sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
          (by rw [norm_neg]; exact (hc.trans_lt h).ne), norm_neg, max_eq_right (hc.trans h.le)]
    exact (mul_le_of_le_one_left (by positivity) (by linarith [norm_nonneg π])).trans hm

noncomputable def targetPolynomial {j : ℕ} (β : Fin j → MvPowerSeries (Fin j) P) (i : Fin j) (lam : P) (q : ℕ)
    (m : Fin j) : P[X] :=
  C (MvPowerSeries.constantCoeff (β m)) + if m = i then C lam * X ^ q else 0

lemma targetPolynomial_eval₂ {j : ℕ} (β : Fin j → MvPowerSeries (Fin j) P) (i : Fin j) (lam : P) (q : ℕ)
    (m : Fin j) (t : Q) : (targetPolynomial β i lam q m).eval₂ ι t =
      ι (MvPowerSeries.constantCoeff (β m)) + if m = i then ι lam * t ^ q else 0 := by
  unfold targetPolynomial; split_ifs <;> simp

lemma norm_targetPolynomial_eval₂_le (hι : ∀ x, ‖ι x‖ = ‖x‖) {j : ℕ} (β : Fin j → MvPowerSeries (Fin j) P)
    (i : Fin j) (lam : P) (q : ℕ) {B : ℝ} (hB1 : 1 ≤ B)
    (hB : ∀ m I, ‖MvPowerSeries.coeff I (β m)‖ ≤ B) (hlam : ‖lam‖ ≤ B) {t : Q} (ht : ‖t‖ ≤ 1)
    (m : Fin j) : ‖(targetPolynomial β i lam q m).eval₂ ι t‖ ≤ B := by
  rw [targetPolynomial_eval₂]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [hι, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]; exact hB m 0
  · split_ifs
    · rw [norm_mul, hι, norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ht)).trans hlam
    · rw [norm_zero]; linarith

variable [CompleteSpace Q]

theorem exists_solution_mem_subring_of_approx (hι : ∀ x, ‖ι x‖ = ‖x‖) {j : ℕ} (β : Fin j → MvPowerSeries (Fin j) P) {B : ℝ}
    (hB1 : 1 ≤ B) (hB : ∀ m I, ‖MvPowerSeries.coeff I (β m)‖ ≤ B) (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β))
    (S : Subring Q) (hS : IsClosed (S : Set Q)) (hPS : ∀ c, ι c ∈ S) {π₂ : P} (hπ₂0 : π₂ ≠ 0)
    (hπ₂1 : ‖π₂‖ < 1) {x y : Fin j → Q} (hxS : ∀ m, x m ∈ S) (hyS : ∀ m, y m ∈ S)
    (hx : ∀ m, ‖x m‖ ≤ ‖π₂‖) (hy : ∀ m, ‖y m‖ ≤ B) {η : ℝ} (hη0 : 0 ≤ η)
    (hval : ∀ m, ‖Desingularization.NonarchimedeanAnalysis.evalTsum x (MvPowerSeries.map ι (β m)) - y m‖ ≤ η)
    (hL1 : B ^ j / (‖π₂‖ ^ j * ‖MvPowerSeries.constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)‖) * η ≤ 1)
    (hL2 : B * (B ^ j / (‖π₂‖ ^ j * ‖MvPowerSeries.constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)‖)) ^ 2 * η ≤ 1 / 2) :
    ∃ z : Fin j → Q, (∀ m, z m ∈ S) ∧ (∀ m, ‖z m‖ ≤ ‖π₂‖) ∧
      (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum z (MvPowerSeries.map ι (β m)) = y m) ∧
      ∀ m, ‖z m - x m‖ ≤ ‖π₂‖ * (B ^ j / (‖π₂‖ ^ j * ‖MvPowerSeries.constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)‖) * η) := by
  have hcc : MvPowerSeries.constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian fun m => MvPowerSeries.map ι (β m)) =
      ι (MvPowerSeries.constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)) := by
    rw [jacobian_map, ← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_map,
      MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  have hJn : ‖MvPowerSeries.constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian fun m => MvPowerSeries.map ι (β m))‖ =
      ‖MvPowerSeries.constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)‖ := by rw [hcc, hι]
  have := exists_evalTsum_eq_of_jacobian_hasConstantNorm (fun m => MvPowerSeries.map ι (β m)) hB1
    (fun m I => by rw [norm_coeff_map hι]; exact hB m I) (hasConstantNorm_jacobian_map hι hJ) S hS
    (fun m I => by rw [MvPowerSeries.coeff_map]; exact hPS _) (by rw [hcc, ← map_inv₀]; exact hPS _)
    (hPS π₂) (by rw [← map_inv₀]; exact hPS _) ((map_ne_zero ι).2 hπ₂0) (by rwa [hι]) hxS hyS
    (fun m => by rw [hι]; exact hx m) hy hη0 hval (by rwa [hι, hJn]) (by rwa [hι, hJn])
  simpa only [hι, hJn] using this

end
end Desingularization.LogResolution.ArtinSchreierFlows.GaussPointDecomposition

end TargetPolynomial

section RescaledApproximation

open Filter Polynomial Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis
open scoped Topology

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.GaussPointDecomposition

section
variable {P Q : Type u} [NormedField P] [IsUltrametricDist P] [IsAlgClosed P] [CompleteSpace P]
  [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q] {ι : P →+* Q}

theorem exists_mem_polynomialClosure_near_eval₂_rescaled (hι : ∀ x, ‖ι x‖ = ‖x‖) {T : Q} (hT : IsGaussPoint ι T) {p : ℕ} [Fact p.Prime] [CharP Q p]
    {e j : ℕ} (β : Fin j → MvPowerSeries (Fin j) P) (i : Fin j) (lam : P)
    (φ : Fin j → MvPowerSeries (Option (Fin j)) P) {B : ℝ} (hB1 : 1 ≤ B)
    (hB : ∀ m I, ‖MvPowerSeries.coeff I (β m)‖ ≤ B) (hlam : ‖lam‖ ≤ B) (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β))
    (hinjQ : ∀ x x' : Fin j → Q, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x' →
      (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum x (MvPowerSeries.map ι (β m)) = Desingularization.NonarchimedeanAnalysis.evalTsum x' (MvPowerSeries.map ι (β m))) → x = x')
    (hflowQ : ∀ w : Option (Fin j) → Q, (∀ o, ‖w o‖ < 1) →
      (∀ l, ‖Desingularization.NonarchimedeanAnalysis.evalTsum w (MvPowerSeries.map ι (φ l))‖ < 1) ∧
      ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => Desingularization.NonarchimedeanAnalysis.evalTsum w (MvPowerSeries.map ι (φ l))) (MvPowerSeries.map ι (β m)) =
        Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => w (some l)) (MvPowerSeries.map ι (β m)) + if m = i then ι lam * w none else 0)
    (hφ : ∀ l I, ‖MvPowerSeries.coeff I (φ l)‖ ≤ 1)
    {π₂ : P} (hπ₂0 : π₂ ≠ 0) (hπ₂1 : ‖π₂‖ < 1) {ρ₀ : ℝ} (hρ₀ : ρ₀ < ‖π₂‖)
    (a : Fin j → Q) (ha : ∀ m, ‖a m‖ ≤ ρ₀)
    (hsol : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (MvPowerSeries.map ι (β m)) = (targetPolynomial β i lam (p ^ e) m).eval₂ ι T)
    (G : Fin j → P[X]) (H : P[X]) (hH : H ≠ 0) {ε : ℝ} (hε0 : 0 < ε)
    (happ : ∀ m, ‖a m - (G m).eval₂ ι T / H.eval₂ ι T‖ ≤ ε) (hερ : ε ≤ ρ₀)
    (hL1 : B ^ j / (‖π₂‖ ^ j * ‖MvPowerSeries.constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)‖) * (2 * B * ε / ‖π₂‖) ≤ 1)
    (hL2 : B * (B ^ j / (‖π₂‖ ^ j * ‖MvPowerSeries.constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)‖)) ^ 2 *
      (2 * B * ε / ‖π₂‖) ≤ 1 / 2)
    {c : P} (hc : ‖c‖ ≤ 1) {Q₁ H₂ : P[X]} (hHe : H = Q₁ * H₂) {s0 : ℝ} (hs00 : 0 ≤ s0)
    (hin : ∀ z ∈ Q₁.roots, ‖z - c‖ ≤ s0) (hout : ∀ z ∈ H₂.roots, 1 ≤ ‖z - c‖)
    {π : P} (hs0 : s0 < ‖π‖) (hπ1 : ‖π‖ < 1) {N : ℕ}
    (hsN : 1 / 2 ≤ ‖π‖ ^ (H.natDegree * N)) (hsρ : ρ₀ ≤ ‖π‖ ^ H.natDegree * ‖π₂‖)
    (hN : ‖π₂‖ ^ (N + 1) ≤ ε) :
    H.eval₂ ι (ι c + ι π * T) ≠ 0 ∧ ∃ V : Fin j → Q, (∀ m, V m ∈ polynomialClosure ι T) ∧
      ∀ m, ‖(G m).eval₂ ι (ι c + ι π * T) / H.eval₂ ι (ι c + ι π * T) - V m‖ ≤
        ‖π₂‖ * (B ^ j / (‖π₂‖ ^ j * ‖MvPowerSeries.constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)‖) *
          (2 * B * ε / ‖π₂‖)) := by
  classical
  set ρ₂ := ‖π₂‖ with hρ₂
  set q := p ^ e with hq
  set η := 2 * B * ε / ρ₂ with hη
  have hρ₂0 : 0 < ρ₂ := norm_pos_iff.2 hπ₂0
  have hρ₀0 : 0 < ρ₀ := hε0.trans_le hερ
  have hρ₀1 : ρ₀ < 1 := hρ₀.trans hπ₂1
  have hη0 : 0 ≤ η := by positivity
  have hπp : 0 < ‖π‖ := lt_of_le_of_lt hs00 hs0
  set fβ : Fin j → MvPowerSeries (Fin j) Q := fun m => MvPowerSeries.map ι (β m) with hfβ
  have hfB : ∀ m I, ‖MvPowerSeries.coeff I (fβ m)‖ ≤ B := fun m I => by
    rw [hfβ, norm_coeff_map hι]; exact hB m I
  obtain ⟨W, hW⟩ := exists_polynomial_truncation_norm_sub_le β (zero_le_one.trans hB1) hB G H N
  have htr := hW Q ι hι
  have hEvalDenomNeZero : H.eval₂ ι T ≠ 0 := hT.eval₂_ne_zero hι hH
  have hAT : ∀ m, ‖(G m).eval₂ ι T / H.eval₂ ι T‖ ≤ ρ₀ := fun m => by
    have e1 : (G m).eval₂ ι T / H.eval₂ ι T = a m - (a m - (G m).eval₂ ι T / H.eval₂ ι T) := by ring
    rw [e1]; exact (Desingularization.LogResolution.ArtinSchreierFlows.GaussPointDecomposition.norm_sub_le_max _ _).trans (max_le (ha m) ((happ m).trans hερ))
  have hET : ∀ m, ‖(W m - targetPolynomial β i lam q m * H ^ N).eval₂ ι T / H.eval₂ ι T ^ N‖ ≤
      B * ε / ρ₂ := by
    intro m
    have e1 : (W m - targetPolynomial β i lam q m * H ^ N).eval₂ ι T / H.eval₂ ι T ^ N =
        ((W m).eval₂ ι T / H.eval₂ ι T ^ N -
          Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => (G l).eval₂ ι T / H.eval₂ ι T) (fβ m)) +
          (Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => (G l).eval₂ ι T / H.eval₂ ι T) (fβ m) - Desingularization.NonarchimedeanAnalysis.evalTsum a (fβ m)) := by
      rw [hfβ, hsol m, eval₂_sub, eval₂_mul, eval₂_pow]; field_simp; ring
    rw [e1]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_sub_rev]
      refine (htr T hEvalDenomNeZero ρ₀ hρ₀0.le hρ₀1 hAT m).trans ?_
      calc B * ρ₀ ^ (N + 1) ≤ B * ρ₂ ^ (N + 1) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ₀0.le hρ₀.le _) (by linarith)
        _ ≤ B * ε := mul_le_mul_of_nonneg_left hN (by linarith)
        _ ≤ B * ε / ρ₂ := by
            rw [le_div_iff₀ hρ₂0]
            exact mul_le_of_le_one_right (by positivity) hπ₂1.le
    · have := norm_evalTsum_sub_le_of_mem_polydisc (zero_le_one.trans hB1) (hfB m) ((map_ne_zero ι).2 hπ₂0) (by rwa [hι])
        (x := fun l => (G l).eval₂ ι T / H.eval₂ ι T) (x' := a)
        (fun l => by rw [hι]; exact (hAT l).trans hρ₀.le)
        (fun l => by rw [hι]; exact (ha l).trans hρ₀.le) hε0.le
        (fun l => by rw [norm_sub_rev]; exact happ l)
      rw [hι] at this; rw [mul_div_assoc]; exact this
  have good : ∀ t : Q, ‖t‖ ≤ 1 → (∀ z ∈ H.roots, ‖π‖ * max 1 ‖z‖ ≤ ‖t - ι z‖) →
      H.eval₂ ι t ≠ 0 ∧ (∀ m, ‖(G m).eval₂ ι t / H.eval₂ ι t‖ ≤ ρ₂) ∧
        ∀ m, ‖Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => (G l).eval₂ ι t / H.eval₂ ι t) (fβ m) -
          (targetPolynomial β i lam q m).eval₂ ι t‖ ≤ η := by
    intro t ht1 hav
    obtain ⟨h1, h2, h3⟩ := eval₂_ne_zero_and_estimates_of_avoid_roots hι hT G W (targetPolynomial β i lam q) H hH N
      (fun m x => Desingularization.NonarchimedeanAnalysis.evalTsum x (fβ m)) ht1 hπp hav hAT hsρ hET hsN
      (fun hH0 hAl m => htr t hH0 ρ₂ hρ₂0.le hπ₂1 hAl m)
    refine ⟨h1, h2, fun m => (h3 m).trans (max_le ?_ ?_)⟩
    · calc B * ρ₂ ^ (N + 1) ≤ B * ε := mul_le_mul_of_nonneg_left hN (by linarith)
        _ ≤ η := by
            rw [hη, le_div_iff₀ hρ₂0]
            nlinarith [hπ₂1.le, hε0.le, mul_pos hε0 (show (0:ℝ) < B by linarith)]
    · rw [hη]; apply le_of_eq; ring
  have hc'1 : ‖c + π‖ ≤ 1 := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hc hπ1.le)
  have havc : ∀ z ∈ H.roots, ‖π‖ * max 1 ‖z‖ ≤ ‖ι (c + π) - ι z‖ := by
    have hne : Q₁ * H₂ ≠ 0 := hHe ▸ hH
    intro z hz
    rw [hHe] at hz
    exact norm_mul_max_le_norm_sub_of_mem_roots_mul hι hc hs0 hπ1 Q₁ H₂ hin hout hne z hz
  obtain ⟨-, hAc, herrc⟩ := good (ι (c + π)) (by rw [hι]; exact hc'1) havc
  have hrng : ∀ x : P, ι x ∈ ι.range := fun x => RingHom.mem_range_self ι x
  obtain ⟨a', ha'S, ha'n, ha'sol, -⟩ := exists_solution_mem_subring_of_approx hι β hB1 hB hJ ι.range (isClosed_range_of_norm_map_eq hι) hrng
    hπ₂0 hπ₂1 (x := fun l => (G l).eval₂ ι (ι (c + π)) / H.eval₂ ι (ι (c + π)))
    (y := fun m => (targetPolynomial β i lam q m).eval₂ ι (ι (c + π)))
    (fun m => by
      simp only [eval₂_at_apply]; rw [← map_div₀]; exact hrng _)
    (fun m => by simp only [eval₂_at_apply]; exact hrng _) hAc
    (fun m => norm_targetPolynomial_eval₂_le hι β i lam q hB1 hB hlam (by rw [hι]; exact hc'1) m) hη0 herrc hL1 hL2
  set T₁ := ι c + ι π * T with hT₁
  have hT₁1 : ‖T₁‖ ≤ 1 := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by rw [hι]; exact hc)
    (by rw [norm_mul, hι]; exact mul_le_one₀ hπ1.le (norm_nonneg _) (hT.norm_le_one hι)))
  have havT : ∀ z ∈ H.roots, ‖π‖ * max 1 ‖z‖ ≤ ‖T₁ - ι z‖ := fun z _ =>
    (hT.le_norm_add_mul_sub hι hc (norm_pos_iff.1 hπp) hπ1.le z).1
  obtain ⟨hH1, hA1, herr1⟩ := good T₁ hT₁1 havT
  obtain ⟨z₁, -, hz₁n, hz₁sol, hz₁d⟩ := exists_solution_mem_subring_of_approx hι β hB1 hB hJ ⊤
    (by rw [Subring.coe_top]; exact isClosed_univ) (fun _ => Subring.mem_top _) hπ₂0 hπ₂1
    (x := fun l => (G l).eval₂ ι T₁ / H.eval₂ ι T₁)
    (y := fun m => (targetPolynomial β i lam q m).eval₂ ι T₁) (fun _ => Subring.mem_top _)
    (fun _ => Subring.mem_top _) hA1 (fun m => norm_targetPolynomial_eval₂_le hι β i lam q hB1 hB hlam hT₁1 m) hη0
    herr1 hL1 hL2
  have hd : ‖T₁ - ι (c + π)‖ = ‖π‖ := by
    have e1 : T₁ - ι (c + π) = ι π * (T - ι 1) := by rw [hT₁, map_add, map_one]; ring
    rw [e1, norm_mul, hι, hT 1 (by simp), mul_one]
  have hq0 : q ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  set w : Option (Fin j) → Q := fun o => Option.elim o ((T₁ - ι (c + π)) ^ q) a' with hw
  have hw1 : ∀ o, ‖w o‖ < 1 := by
    intro o
    cases o with
    | none =>
      simp only [hw, Option.elim]; rw [norm_pow, hd]; exact pow_lt_one₀ (norm_nonneg _) hπ1 hq0
    | some l => simp only [hw, Option.elim]; exact (ha'n l).trans_lt hπ₂1
  obtain ⟨hV1, hVsol⟩ := hflowQ w hw1
  set V : Fin j → Q := fun l => Desingularization.NonarchimedeanAnalysis.evalTsum w (MvPowerSeries.map ι (φ l)) with hV
  have hfrob : (ι (c + π)) ^ q + (T₁ - ι (c + π)) ^ q = T₁ ^ q := by
    have h := add_pow_char_pow (ι (c + π)) (T₁ - ι (c + π)) p e
    rw [add_sub_cancel] at h; exact h.symm
  have hVeq : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum V (fβ m) = (targetPolynomial β i lam q m).eval₂ ι T₁ := by
    intro m
    have hs : (fun l => w (some l)) = a' := rfl
    rw [hfβ, hVsol m, hs, ha'sol m, targetPolynomial_eval₂, targetPolynomial_eval₂]
    split_ifs
    · simp only [hw, Option.elim]; rw [add_assoc, ← mul_add, hfrob]
    · simp
  have hzV : z₁ = V := hinjQ z₁ V (fun m => (hz₁n m).trans_lt hπ₂1) hV1
    (fun m => by rw [hz₁sol m]; exact (hVeq m).symm)
  let _ : LinearOrder (Option (Fin j)) := inferInstanceAs (LinearOrder (WithBot (Fin j)))
  have hTA : T ∈ polynomialClosure ι T := by simpa using eval₂_mem_polynomialClosure ι T X
  have hT₁A : T₁ ∈ polynomialClosure ι T :=
    (polynomialClosure ι T).add_mem (map_mem_polynomialClosure ι T c) ((polynomialClosure ι T).mul_mem (map_mem_polynomialClosure ι T π) hTA)
  have hwA : ∀ o, w o ∈ polynomialClosure ι T := by
    intro o
    cases o with
    | none => exact (polynomialClosure ι T).pow_mem ((polynomialClosure ι T).sub_mem hT₁A (map_mem_polynomialClosure ι T _)) _
    | some l =>
      obtain ⟨x, hx⟩ := ha'S l
      simp only [hw, Option.elim]; rw [← hx]; exact map_mem_polynomialClosure ι T x
  have hVA : ∀ m, V m ∈ polynomialClosure ι T := fun l =>
    evalTsum_mem_of_isClosed_subring (polynomialClosure ι T) (isClosed_polynomialClosure ι T) ⟨1, fun I => by rw [norm_coeff_map hι]; exact hφ l I⟩
      (fun I => by rw [MvPowerSeries.coeff_map]; exact map_mem_polynomialClosure ι T _) hw1 hwA
  refine ⟨hH1, V, hVA, fun m => ?_⟩
  rw [← hzV, norm_sub_rev]
  exact hz₁d m

end
end Desingularization.LogResolution.ArtinSchreierFlows.GaussPointDecomposition

end RescaledApproximation

section ResidueClassPartBound

open Filter Polynomial Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis
open scoped Topology

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.GaussPointDecomposition

section
variable {P Q : Type u} [NormedField P] [IsUltrametricDist P] [IsAlgClosed P] [CompleteSpace P]
  [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q] {ι : P →+* Q}

lemma eval₂_mem_polynomialClosure_of_mem {T t : Q} (ht : t ∈ polynomialClosure ι T) (W : P[X]) : W.eval₂ ι t ∈ polynomialClosure ι T := by
  rw [eval₂_eq_sum_range]
  exact (polynomialClosure ι T).sum_mem fun n _ => (polynomialClosure ι T).mul_mem (map_mem_polynomialClosure ι T _) ((polynomialClosure ι T).pow_mem ht n)

theorem norm_residueClassPart_le (hι : ∀ x, ‖ι x‖ = ‖x‖) (hP : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) {T : Q}
    (hT : IsGaussPoint ι T) {p : ℕ} [Fact p.Prime] [CharP Q p]
    {e j : ℕ} (β : Fin j → MvPowerSeries (Fin j) P) (i : Fin j) (lam : P)
    (φ : Fin j → MvPowerSeries (Option (Fin j)) P) {B : ℝ} (hB1 : 1 ≤ B)
    (hB : ∀ m I, ‖MvPowerSeries.coeff I (β m)‖ ≤ B) (hlam : ‖lam‖ ≤ B) (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β))
    (hinjQ : ∀ x x' : Fin j → Q, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x' →
      (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum x (MvPowerSeries.map ι (β m)) = Desingularization.NonarchimedeanAnalysis.evalTsum x' (MvPowerSeries.map ι (β m))) → x = x')
    (hflowQ : ∀ w : Option (Fin j) → Q, (∀ o, ‖w o‖ < 1) →
      (∀ l, ‖Desingularization.NonarchimedeanAnalysis.evalTsum w (MvPowerSeries.map ι (φ l))‖ < 1) ∧
      ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => Desingularization.NonarchimedeanAnalysis.evalTsum w (MvPowerSeries.map ι (φ l))) (MvPowerSeries.map ι (β m)) =
        Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => w (some l)) (MvPowerSeries.map ι (β m)) + if m = i then ι lam * w none else 0)
    (hφ : ∀ l I, ‖MvPowerSeries.coeff I (φ l)‖ ≤ 1)
    {π₂ : P} (hπ₂0 : π₂ ≠ 0) (hπ₂1 : ‖π₂‖ < 1) {ρ₀ : ℝ} (hρ₀ : ρ₀ < ‖π₂‖)
    (a : Fin j → Q) (ha : ∀ m, ‖a m‖ ≤ ρ₀)
    (hsol : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (MvPowerSeries.map ι (β m)) = (targetPolynomial β i lam (p ^ e) m).eval₂ ι T)
    (G : Fin j → P[X]) (H : P[X]) (hH : H ≠ 0) {ε : ℝ} (hε0 : 0 < ε)
    (happ : ∀ m, ‖a m - (G m).eval₂ ι T / H.eval₂ ι T‖ ≤ ε) (hερ : ε ≤ ρ₀)
    (hL1 : B ^ j / (‖π₂‖ ^ j * ‖MvPowerSeries.constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)‖) * (2 * B * ε / ‖π₂‖) ≤ 1)
    (hL2 : B * (B ^ j / (‖π₂‖ ^ j * ‖MvPowerSeries.constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)‖)) ^ 2 *
      (2 * B * ε / ‖π₂‖) ≤ 1 / 2)
    {c : P} (hc : ‖c‖ ≤ 1) {Q₁ H₂ : P[X]} {G₁ G₂ : Fin j → P[X]} (hdec : ResidueClassDecomposition c G H Q₁ H₂ G₁ G₂) :
    ∀ m, ‖(G₁ m).eval₂ ι T / Q₁.eval₂ ι T‖ ≤
      ‖π₂‖ * (B ^ j / (‖π₂‖ ^ j * ‖MvPowerSeries.constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)‖) * (2 * B * ε / ‖π₂‖)) := by
  classical
  set bd := ‖π₂‖ * (B ^ j / (‖π₂‖ ^ j * ‖MvPowerSeries.constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)‖) *
    (2 * B * ε / ‖π₂‖)) with hbd
  have hρ₂0 : 0 < ‖π₂‖ := norm_pos_iff.2 hπ₂0
  have hρ₀0 : 0 < ρ₀ := hε0.trans_le hερ
  obtain ⟨s0, hs00, hs01, hs0⟩ := exists_bound_lt_one_norm_sub_roots Q₁ c hdec.rootsIn
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε0 hπ₂1
  obtain ⟨s', hs's0, hs'1, hs'0, hs'N, hs'ρ⟩ := exists_near_one_with_pow_bounds hs01
    (show ρ₀ / ‖π₂‖ < 1 by rw [div_lt_one hρ₂0]; exact hρ₀) (H.natDegree * (N + 1)) H.natDegree
  obtain ⟨π, hπ⟩ := hP s' hs'0.le
  have hπ1 : ‖π‖ < 1 := hπ ▸ hs'1
  have hπp : 0 < ‖π‖ := hπ ▸ hs'0
  have hπ0 : π ≠ 0 := norm_pos_iff.1 hπp
  have hNle : ‖π₂‖ ^ (N + 1) ≤ ε :=
    (pow_le_pow_of_le_one hρ₂0.le hπ₂1.le (Nat.le_succ N)).trans hN.le
  obtain ⟨hH1, V, hVA, hVd⟩ := exists_mem_polynomialClosure_near_eval₂_rescaled hι hT (e := e) β i lam φ hB1 hB hlam hJ hinjQ hflowQ hφ
    hπ₂0 hπ₂1 hρ₀ a ha hsol G H hH hε0 happ hερ hL1 hL2 hc hdec.eqH hs00 hs0 hdec.rootsOut
    (π := π) (hπ ▸ hs's0) hπ1 (N := N + 1) (by rw [hπ]; exact hs'N)
    (by rw [hπ]; rwa [div_le_iff₀ hρ₂0] at hs'ρ) (by
      calc ‖π₂‖ ^ (N + 1 + 1) ≤ ‖π₂‖ ^ (N + 1) :=
            pow_le_pow_of_le_one hρ₂0.le hπ₂1.le (Nat.le_succ _)
        _ ≤ ε := hNle)
  intro m
  set T₁ := ι c + ι π * T with hT₁
  have hHe := hdec.eqH
  have hQ1 : Q₁.eval₂ ι T₁ ≠ 0 := by
    intro h0; apply hH1; rw [hHe, eval₂_mul, h0, zero_mul]
  have hH2 : H₂.eval₂ ι T₁ ≠ 0 := by
    intro h0; apply hH1; rw [hHe, eval₂_mul, h0, mul_zero]
  by_cases hG0 : G₁ m = 0
  · rw [hG0, eval₂_zero, zero_div, norm_zero]; positivity
  have hsplit : (G m).eval₂ ι T₁ / H.eval₂ ι T₁ =
      (G₁ m).eval₂ ι T₁ / Q₁.eval₂ ι T₁ + (G₂ m).eval₂ ι T₁ / H₂.eval₂ ι T₁ := by
    rw [hdec.eqG m, hHe, eval₂_add, eval₂_mul, eval₂_mul, eval₂_mul]; field_simp
  have hTA : T ∈ polynomialClosure ι T := by simpa using eval₂_mem_polynomialClosure ι T X
  have hT₁A : T₁ ∈ polynomialClosure ι T :=
    (polynomialClosure ι T).add_mem (map_mem_polynomialClosure ι T c) ((polynomialClosure ι T).mul_mem (map_mem_polynomialClosure ι T π) hTA)
  have hH2inv : (H₂.eval₂ ι T₁)⁻¹ ∈ polynomialClosure ι T := by
    have e1 : H₂.eval₂ ι T₁ = ι H₂.leadingCoeff *
        (H₂.roots.map fun z => ι (c - z) + ι π * T).prod := by
      conv_lhs => rw [eq_C_leadingCoeff_mul_prod_roots H₂]
      rw [eval₂_mul, eval₂_C, eval₂_prod_X_sub_C]
      congr 1
      apply congrArg Multiset.prod
      apply Multiset.map_congr rfl
      intro z _; rw [hT₁, map_sub]; ring
    rw [e1, mul_inv, ← map_inv₀]
    refine (polynomialClosure ι T).mul_mem (map_mem_polynomialClosure ι T _) ?_
    refine inv_prod_mem_polynomialClosure ι hι (fun z => c - z) (fun _ => π) H₂.roots fun z hz => ?_
    have h1 := hdec.rootsOut z hz
    refine ⟨fun h0 => ?_, ?_⟩
    · rw [norm_sub_rev, h0, norm_zero] at h1; linarith
    · show ‖π‖ * ‖T‖ < ‖c - z‖
      rw [norm_sub_rev]
      calc ‖π‖ * ‖T‖ ≤ ‖π‖ := mul_le_of_le_one_right hπp.le (hT.norm_le_one hι)
        _ < 1 := hπ1
        _ ≤ ‖z - c‖ := h1
  set Y := (G₂ m).eval₂ ι T₁ / H₂.eval₂ ι T₁ - V m with hY
  have hYA : Y ∈ polynomialClosure ι T := (polynomialClosure ι T).sub_mem
    (by rw [div_eq_mul_inv]; exact (polynomialClosure ι T).mul_mem (eval₂_mem_polynomialClosure_of_mem hT₁A _) hH2inv) (hVA m)
  set ws := Q₁.roots.map fun z => (z - c) / π with hws
  set Qt : P[X] := (ws.map fun w => X - C w).prod with hQt
  have hQ1prod : Q₁ = (Q₁.roots.map fun z => X - C z).prod := by
    conv_lhs => rw [eq_C_leadingCoeff_mul_prod_roots Q₁]
    rw [hdec.monic.leadingCoeff, C_1, one_mul]
  have hQ1e : Q₁.eval₂ ι T₁ = ι π ^ Multiset.card Q₁.roots * Qt.eval₂ ι T := by
    conv_lhs => rw [hQ1prod]
    rw [eval₂_prod_X_sub_C, hQt, eval₂_prod_X_sub_C, hws, Multiset.map_map,
      ← Multiset.prod_replicate, ← Multiset.map_const', ← Multiset.prod_map_mul]
    apply congrArg Multiset.prod
    apply Multiset.map_congr rfl
    intro z _
    simp only [Function.comp, hT₁]
    rw [map_div₀, mul_sub, mul_div_cancel₀ _ ((map_ne_zero ι).2 hπ0), map_sub]; ring
  have hws1 : ∀ w ∈ ws, ‖w‖ ≤ s0 / ‖π‖ := by
    intro w hw; rw [hws, Multiset.mem_map] at hw; obtain ⟨z, hz, rfl⟩ := hw
    rw [norm_div]; exact div_le_div_of_nonneg_right (hs0 z hz) hπp.le
  have hθ1 : s0 / ‖π‖ < 1 := by rw [div_lt_one hπp, hπ]; exact hs's0
  obtain ⟨hQtc, -⟩ := norm_coeff_prod_X_sub_C_le ws (div_nonneg hs00 hπp.le) hθ1.le hws1
  have hQtm : Qt.Monic := monic_multiset_prod_of_monic _ _ fun w _ => monic_X_sub_C w
  have hQtd : Qt.natDegree = Multiset.card ws := natDegree_multiset_prod_X_sub_C_eq_card ws
  have hcardQ : Multiset.card ws = Q₁.natDegree := by
    rw [hws, Multiset.card_map, IsAlgClosed.card_roots_eq_natDegree]
  set Gt := (G₁ m).comp (C c + C π * X) with hGt
  have hGtT : Gt.eval₂ ι T = (G₁ m).eval₂ ι T₁ := by rw [hGt, eval₂_comp]; simp [hT₁]
  have hdegG : (G₁ m).natDegree < Q₁.natDegree := natDegree_lt_natDegree hG0 (hdec.deg m)
  have hGtd : Gt.natDegree < Qt.natDegree := by
    rw [hQtd, hcardQ]
    calc Gt.natDegree ≤ (G₁ m).natDegree * (C c + C π * X).natDegree := natDegree_comp_le
      _ ≤ (G₁ m).natDegree * 1 := Nat.mul_le_mul_left _ (by compute_degree)
      _ < _ := by rw [mul_one]; exact hdegG
  have hort := gaussNorm_le_norm_div_add_of_mem_polynomialClosure hι hT hQtm (div_nonneg hs00 hπp.le) hθ1
    (fun n hn => hQtc n (by rw [← hQtd]; exact hn)) hGtd
    (y := ι π ^ Multiset.card Q₁.roots * Y)
    ((polynomialClosure ι T).mul_mem ((polynomialClosure ι T).pow_mem (map_mem_polynomialClosure ι T π) _) hYA)
  have hQt0 : Qt.eval₂ ι T ≠ 0 := by intro h0; apply hQ1; rw [hQ1e, h0, mul_zero]
  have hkey : Gt.eval₂ ι T / Qt.eval₂ ι T + ι π ^ Multiset.card Q₁.roots * Y =
      ι π ^ Multiset.card Q₁.roots * ((G m).eval₂ ι T₁ / H.eval₂ ι T₁ - V m) := by
    rw [hsplit, hY, hGtT, hQ1e]
    have hπ' : ι π ≠ 0 := (map_ne_zero ι).2 hπ0
    field_simp
    ring
  have hbd0 : 0 ≤ bd := by rw [hbd]; positivity
  have hGtle : gaussNorm Gt ≤ ‖π‖ ^ Multiset.card Q₁.roots * bd := by
    refine hort.trans ?_
    rw [hkey, norm_mul, norm_pow, hι]
    exact mul_le_mul_of_nonneg_left (hVd m) (by positivity)
  have hlow : gaussNorm (G₁ m) * ‖π‖ ^ (G₁ m).natDegree ≤ gaussNorm Gt := by
    rw [← hT.norm_eval₂_eq_gaussNorm hι Gt, hGtT]
    exact gaussNorm_mul_pow_natDegree_le_norm_eval₂ hι hπp (G₁ m) fun z _ => (hT.le_norm_add_mul_sub hι hc hπ0 hπ1.le z).1
  have hgn : gaussNorm (G₁ m) ≤ bd := by
    set a' := (G₁ m).natDegree
    set k := Q₁.natDegree - (G₁ m).natDegree
    have hcard : Multiset.card Q₁.roots = a' + k := by
      rw [IsAlgClosed.card_roots_eq_natDegree]; omega
    have h3 : gaussNorm (G₁ m) * ‖π‖ ^ a' ≤ (‖π‖ ^ k * bd) * ‖π‖ ^ a' := by
      refine (hlow.trans hGtle).trans (le_of_eq ?_)
      rw [hcard, pow_add]; ring
    have h4 := le_of_mul_le_mul_right h3 (pow_pos hπp a')
    exact h4.trans (mul_le_of_le_one_left hbd0 (pow_le_one₀ hπp.le hπ1.le))
  have hQ1T : ‖Q₁.eval₂ ι T‖ = 1 := by
    rw [hQ1prod, norm_eval₂_multiset_prod_X_sub_C]
    apply Multiset.prod_eq_one
    intro x hx
    rw [Multiset.mem_map] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    apply hT z
    have h1 := hdec.rootsIn z hz
    have : z = (z - c) + c := by ring
    rw [this]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1.le hc)
  rw [norm_div, hQ1T, div_one, hT.norm_eval₂_eq_gaussNorm hι]
  exact hgn

end
end Desingularization.LogResolution.ArtinSchreierFlows.GaussPointDecomposition

end ResidueClassPartBound

section OverconvergenceOfApproximableSolution

open Filter Polynomial Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis
open scoped Topology

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.GaussPointDecomposition

section
variable {P Q : Type u} [NormedField P] [IsUltrametricDist P] [IsAlgClosed P] [CompleteSpace P]
  [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q] {ι : P →+* Q}

theorem isGaussPoint_of_pow_prime_pow_eq (hι : ∀ x, ‖ι x‖ = ‖x‖) {p : ℕ} [Fact p.Prime] [CharP Q p] {b₀ T : Q} {e : ℕ}
    (hTb : T ^ p ^ e = b₀) (hb₀ : ∀ c : P, ‖c‖ ≤ 1 → ‖b₀ - ι c‖ = 1) : IsGaussPoint ι T := by
  intro c hc
  have hq0 : p ^ e ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have h1 : ‖T - ι c‖ ^ p ^ e = 1 := by
    rw [← norm_pow, sub_pow_char_pow, hTb, ← map_pow]
    exact hb₀ _ (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hc)
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hq0).1 h1

theorem isOverconvergent_of_approximable_solution (hι : ∀ x, ‖ι x‖ = ‖x‖) (hP : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r)
    {p : ℕ} [Fact p.Prime] [CharP Q p]
    {j : ℕ} (β : Fin j → MvPowerSeries (Fin j) P) (i : Fin j) (lam : P)
    (φ : Fin j → MvPowerSeries (Option (Fin j)) P) {B : ℝ} (hB1 : 1 ≤ B)
    (hB : ∀ m I, ‖MvPowerSeries.coeff I (β m)‖ ≤ B) (hlam : ‖lam‖ ≤ B) (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β))
    (hinjQ : ∀ x x' : Fin j → Q, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x' →
      (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum x (MvPowerSeries.map ι (β m)) = Desingularization.NonarchimedeanAnalysis.evalTsum x' (MvPowerSeries.map ι (β m))) → x = x')
    (hflowQ : ∀ w : Option (Fin j) → Q, (∀ o, ‖w o‖ < 1) →
      (∀ l, ‖Desingularization.NonarchimedeanAnalysis.evalTsum w (MvPowerSeries.map ι (φ l))‖ < 1) ∧
      ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => Desingularization.NonarchimedeanAnalysis.evalTsum w (MvPowerSeries.map ι (φ l))) (MvPowerSeries.map ι (β m)) =
        Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => w (some l)) (MvPowerSeries.map ι (β m)) + if m = i then ι lam * w none else 0)
    (hφ : ∀ l I, ‖MvPowerSeries.coeff I (φ l)‖ ≤ 1) (b₀ : Q)
    (hb₀ : ∀ c : P, ‖c‖ ≤ 1 → ‖b₀ - ι c‖ = 1) (a : Fin j → Q) (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a)
    (hsol : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (MvPowerSeries.map ι (β m)) =
      ι (MvPowerSeries.constantCoeff (β m)) + if m = i then ι lam * b₀ else 0)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ (e : ℕ) (T : Q) (G : Fin j → P[X]) (H : P[X]),
      T ^ p ^ e = b₀ ∧ H.eval₂ ι T ≠ 0 ∧ ∀ m, ‖a m - (G m).eval₂ ι T / H.eval₂ ι T‖ ≤ ε)
    (hfin : ∀ ρ₀ : ℝ, 0 ≤ ρ₀ → ρ₀ < 1 → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (T : Q), IsGaussPoint ι T → ∀ (q : ℕ), 1 ≤ q →
      ∀ (a : Fin j → Q), (∀ m, ‖a m‖ ≤ ρ₀) → (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (MvPowerSeries.map ι (β m)) =
        ι (MvPowerSeries.constantCoeff (β m)) + if m = i then ι lam * T ^ q else 0) →
      ∀ (G : Fin j → P[X]) (H : P[X]), H ≠ 0 → (∀ z ∈ H.roots, 1 < ‖z‖) →
        (∀ m, ‖a m - (G m).eval₂ ι T / H.eval₂ ι T‖ ≤ ε₀) → Desingularization.LogResolution.ArtinSchreierFlows.IsOverconvergent φ) :
    Desingularization.LogResolution.ArtinSchreierFlows.IsOverconvergent φ := by
  classical
  obtain ⟨ρa, hρa0, hρa1, hρa⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le ha
  set ρ₀ := (1 + ρa) / 2 with hρ₀
  have hρ₀0 : 0 < ρ₀ := by rw [hρ₀]; linarith
  have hρ₀1 : ρ₀ < 1 := by rw [hρ₀]; linarith
  have haρ : ∀ m, ‖a m‖ ≤ ρ₀ := fun m => (hρa m).trans (by rw [hρ₀]; linarith)
  obtain ⟨π₂, hπ₂⟩ := hP ((1 + ρ₀) / 2) (by linarith)
  have hπ₂1 : ‖π₂‖ < 1 := by rw [hπ₂]; linarith
  have hρπ : ρ₀ < ‖π₂‖ := by rw [hπ₂]; linarith
  have hρ₂0 : 0 < ‖π₂‖ := by linarith
  have hπ₂0 : π₂ ≠ 0 := norm_pos_iff.1 hρ₂0
  obtain ⟨ε₀, hε₀, hfin'⟩ := hfin ρ₀ hρ₀0.le hρ₀1
  set J := ‖MvPowerSeries.constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)‖ with hJdef
  have hJ0 : 0 < J := norm_pos_iff.2 hJ.1
  set L := B ^ j / (‖π₂‖ ^ j * J) with hL
  have hL0 : 0 < L := by positivity
  have hB0 : 0 < B := by linarith
  set ε := min (min ρ₀ ε₀) (min (ε₀ / (2 * B * L)) (min (‖π₂‖ / (2 * B * L)) (‖π₂‖ / (4 * B ^ 2 * L ^ 2))))
    with hεdef
  have hε0 : 0 < ε := by
    simp only [hεdef, lt_min_iff]; refine ⟨⟨hρ₀0, hε₀⟩, by positivity, by positivity, by positivity⟩
  have hε1 : ε ≤ ρ₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hε2 : ε ≤ ε₀ := (min_le_left _ _).trans (min_le_right _ _)
  have hε3 : ε ≤ ε₀ / (2 * B * L) := (min_le_right _ _).trans (min_le_left _ _)
  have hε4 : ε ≤ ‖π₂‖ / (2 * B * L) := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε5 : ε ≤ ‖π₂‖ / (4 * B ^ 2 * L ^ 2) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hL1 : L * (2 * B * ε / ‖π₂‖) ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hε4
    rw [mul_div_assoc', div_le_one hρ₂0]; nlinarith
  have hL2 : B * L ^ 2 * (2 * B * ε / ‖π₂‖) ≤ 1 / 2 := by
    rw [le_div_iff₀ (by positivity)] at hε5
    rw [mul_div_assoc', div_le_iff₀ hρ₂0]; nlinarith
  have hbd : ‖π₂‖ * (L * (2 * B * ε / ‖π₂‖)) ≤ ε₀ := by
    have : ‖π₂‖ * (L * (2 * B * ε / ‖π₂‖)) = 2 * B * L * ε := by field_simp
    rw [this]
    rw [le_div_iff₀ (by positivity)] at hε3; linarith
  obtain ⟨e, T, G, H, hTb, hEvalDenomNeZero, happ⟩ := happrox ε hε0
  have hT : IsGaussPoint ι T := isGaussPoint_of_pow_prime_pow_eq hι hTb hb₀
  have hH : H ≠ 0 := by rintro rfl; exact hEvalDenomNeZero (by simp)
  have hsolY : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (MvPowerSeries.map ι (β m)) = (targetPolynomial β i lam (p ^ e) m).eval₂ ι T := by
    intro m; rw [hsol m, targetPolynomial_eval₂, hTb]
  obtain ⟨G', H', hH', hroots, hclose⟩ := exists_approx_roots_norm_gt_one hι hT G H hH (δ := ‖π₂‖ * (L * (2 * B * ε / ‖π₂‖)))
    (by positivity) (fun c hc Q₁ H₂ G₁ G₂ hdec => norm_residueClassPart_le hι hP hT (e := e) β i lam φ hB1 hB hlam hJ
      hinjQ hflowQ hφ hπ₂0 hπ₂1 hρπ a haρ hsolY G H hH hε0 happ hε1 hL1 hL2 hc hdec)
  refine hfin' T hT (p ^ e) (Nat.one_le_pow _ _ (Fact.out : p.Prime).pos) a haρ
    (fun m => by rw [hsol m, hTb]) G' H' hH' hroots fun m => ?_
  have e1 : a m - (G' m).eval₂ ι T / H'.eval₂ ι T = (a m - (G m).eval₂ ι T / H.eval₂ ι T) +
      ((G m).eval₂ ι T / H.eval₂ ι T - (G' m).eval₂ ι T / H'.eval₂ ι T) := by ring
  rw [e1]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((happ m).trans hε2) ((hclose m).trans hbd))

end
end Desingularization.LogResolution.ArtinSchreierFlows.GaussPointDecomposition

end OverconvergenceOfApproximableSolution
