import Desingularization.LogResolution.ContractionFlows.ArtinSchreierSplitting

section ArtinSchreierSplittingInterval

open PowerSeries Filter
open scoped Topology

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierSolution
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

theorem exists_lt_le_of_lt (a : ℕ → ℝ) (ε : ℝ) (S : ℕ → Prop) (h : ∀ n, S n → a n < ε) :
    ∀ N, ∃ δ < ε, ∀ n < N, S n → a n ≤ δ
  | 0 => ⟨ε - 1, by linarith, fun n hn => absurd hn (Nat.not_lt_zero _)⟩
  | N + 1 => by
    classical
    obtain ⟨δ, hδ, hδN⟩ := exists_lt_le_of_lt a ε S h N
    refine ⟨max δ (if S N then a N else ε - 1), max_lt hδ (by split_ifs with h0; exacts [h N h0, by linarith]),
      fun n hn hn0 => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hn with hn | rfl
    · exact (hδN n hn hn0).trans (le_max_left _ _)
    · exact le_max_of_le_right (by rw [if_pos hn0])

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

theorem norm_tsum_eq_of_dominant {t : ℕ → P} {B ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1)
    (hB : ∀ l, ‖t l‖ ≤ B * ρ ^ l) {i₀ : ℕ} (hdom : ∀ l, l ≠ i₀ → ‖t l‖ < ‖t i₀‖) :
    ‖∑' l, t l‖ = ‖t i₀‖ := by
  classical
  have hsum : Summable t := summable_of_norm_le_geometric hρ0 hρ hB
  set ε := ‖t i₀‖
  have hε : 0 < ε := lt_of_le_of_lt (norm_nonneg _) (hdom (i₀ + 1) (by omega))
  have htend : Tendsto (fun l => B * ρ ^ l) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ).const_mul B
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 htend) (ε / 2) (half_pos hε)
  obtain ⟨δ, hδ, hδN⟩ := exists_lt_le_of_lt (fun l => ‖t l‖) ε (fun l => l ≠ i₀) (fun l hl => hdom l hl) N
  set δ' := max δ (ε / 2)
  have hδ' : δ' < ε := max_lt hδ (half_lt_self hε)
  have hall : ∀ l, l ≠ i₀ → ‖t l‖ ≤ δ' := by
    intro l hl
    by_cases h : l < N
    · exact (hδN l h hl).trans (le_max_left _ _)
    · have := hN l (not_lt.1 h)
      rw [Real.dist_eq, sub_zero] at this
      exact (hB l).trans ((le_abs_self _).trans this.le) |>.trans (le_max_right _ _)
  have hsum' : Summable fun l => if l = i₀ then 0 else t l := by
    apply summable_of_norm_le_geometric hρ0 hρ (B := B)
    intro l; split_ifs
    · rw [norm_zero]; exact (norm_nonneg _).trans (hB l)
    · exact hB l
  have hsplit : ∑' l, t l = t i₀ + ∑' l, (if l = i₀ then 0 else t l) := by
    have h1 := (hasSum_ite_eq i₀ (t i₀)).add hsum'.hasSum
    refine (HasSum.tsum_eq ?_)
    convert h1 using 1
    funext l; split_ifs with h <;> simp [h]
  rw [hsplit]
  have hrest : ‖∑' l, (if l = i₀ then 0 else t l)‖ ≤ δ' :=
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le ((norm_nonneg _).trans (hall (i₀ + 1) (by omega))) fun l => by
      split_ifs with h
      · rw [norm_zero]; exact (norm_nonneg _).trans (hall (i₀ + 1) (by omega))
      · exact hall l h
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (hrest.trans_lt hδ').ne',
    max_eq_left (hrest.trans hδ'.le)]

end
section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] (p : ℕ)
  [hp : Fact p.Prime] [CharP P p]

theorem artinSchreierSplitsOn_radii_eq_Ioo [IsAlgClosed P] {π : P} (hπ : π ≠ 0) {H g G : PowerSeries P} {F0 : P}
    (hH : H = C (π ^ p) * (C F0 + (g ^ p - g) + G)) (bg : CoeffBounded g) {A : ℝ}
    (hA : ∀ n, ‖coeff n G‖ ≤ A) (hnat : ∀ n : ℕ, ¬ p ∣ n → ‖(n : P)‖ = 1)
    (hGp : ∀ n, p ∣ n → coeff n G = 0) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) {m : ℕ}
    (hdom : ∀ n, n ≠ m → ‖coeff n G‖ * s ^ n < ‖coeff m G‖ * s ^ m)
    (hM : 1 < ‖coeff m G‖ * s ^ m) {c : P} (hc : ‖c‖ = s) :
    {r | 0 < r ∧ r < 1 ∧ ArtinSchreierSplitsOn p π H c r} = Set.Ioo 0 (s / (‖coeff m G‖ * s ^ m)) := by
  set M := ‖coeff m G‖ * s ^ m with hMdef
  have bG : CoeffBounded G := ⟨A, hA⟩
  have hc1 : ‖c‖ < 1 := hc ▸ hs1
  have hM0 : 0 < M := lt_trans one_pos hM
  have hle : ∀ n, ‖coeff n G‖ * s ^ n ≤ M := fun n => by
    by_cases h : n = m
    · rw [h]
    · exact (hdom n h).le
  have hGm : coeff m G ≠ 0 := by
    intro h; rw [hMdef, h, norm_zero, zero_mul] at hM; linarith
  have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; exact hGm (hGp 0 (dvd_zero p)))
  have hpm : ¬ p ∣ m := fun h => hGm (hGp m h)
  have hb : ∀ n, ‖coeff n (taylorShift c G)‖ ≤ M / s ^ n := by
    intro n
    refine norm_coeff_taylorShift_le hc.le (by positivity) fun l => ?_
    rw [le_div_iff₀ (pow_pos hs0 n), mul_assoc, ← pow_add]
    exact hle (l + n)
  have h1 : ‖coeff 1 (taylorShift c G)‖ = M / s := by
    rw [taylorShift, coeff_mk]
    have hterm : ∀ l, ‖(((l + 1).choose 1 : ℕ) : P) * coeff (l + 1) G * c ^ l‖ =
        ‖((l + 1 : ℕ) : P)‖ * ‖coeff (l + 1) G‖ * s ^ l := by
      intro l; rw [Nat.choose_one_right, norm_mul, norm_mul, norm_pow, hc]
    have hmm : m - 1 + 1 = m := Nat.sub_add_cancel hm
    rw [norm_tsum_eq_of_dominant (norm_nonneg c) hc1 (B := A) (i₀ := m - 1)
      (fun l => (norm_choose_mul_coeff_mul_pow_le c G 1 l).trans (mul_le_mul_of_nonneg_right (hA _) (by positivity)))]
    · rw [hterm, hmm, hnat m hpm, one_mul, hMdef, eq_div_iff hs0.ne', mul_assoc, ← pow_succ, hmm]
    · intro l hl
      rw [hterm, hterm, hmm, hnat m hpm, one_mul]
      have hl1 : l + 1 ≠ m := fun h => hl (by omega)
      have e1 : M = ‖coeff m G‖ * s ^ (m - 1) * s := by rw [hMdef, mul_assoc, ← pow_succ, hmm]
      have h3 : ‖coeff (l + 1) G‖ * s ^ l * s < ‖coeff m G‖ * s ^ (m - 1) * s := by
        rw [← e1, mul_assoc, ← pow_succ]; exact hdom (l + 1) hl1
      have h2 := lt_of_mul_lt_mul_right h3 hs0.le
      calc ‖((l + 1 : ℕ) : P)‖ * ‖coeff (l + 1) G‖ * s ^ l ≤ 1 * ‖coeff (l + 1) G‖ * s ^ l := by
            gcongr; exact IsUltrametricDist.norm_natCast_le_one P _
        _ < ‖coeff m G‖ * s ^ (m - 1) := by rw [one_mul]; exact h2
  have hsM : s / M < s := div_lt_self hs0 hM
  ext r
  simp only [Set.mem_setOf_eq, Set.mem_Ioo]
  constructor
  · rintro ⟨hr0, hr1, hsp⟩
    refine ⟨hr0, ?_⟩
    by_contra hcon
    push Not at hcon
    exact not_artinSchreierSplitsOn_of_linear_dominant p hπ hH bg bG hc1 hr0.le hr1 hs0 hM h1
      (fun i _ => hb (p ^ i)) hcon hsp
  · rintro ⟨hr0, hrlt⟩
    have hr1 : r < 1 := hrlt.trans (hsM.trans hs1)
    refine ⟨hr0, hr1, ?_⟩
    have hq : M * (r / s) < 1 := by
      rw [lt_div_iff₀ hM0] at hrlt
      rw [mul_div_assoc', div_lt_one hs0]; linarith
    have hrs : r / s < 1 := by
      have : r < s := hrlt.trans hsM
      rwa [div_lt_one hs0]
    have hbd : ∀ n, ‖coeff n (taylorShift c G)‖ * r ^ n ≤ M * (r / s) ^ n := fun n => by
      rw [div_pow, mul_div_assoc', le_div_iff₀ (pow_pos hs0 n), mul_assoc, mul_comm (r ^ n),
        ← mul_assoc]
      exact mul_le_mul_of_nonneg_right ((le_div_iff₀ (pow_pos hs0 n)).1 (hb n)) (by positivity)
    refine artinSchreierSplitsOn_of_small p hπ hH bg bG hc1 hr0.le hr1 ?_ ?_
    · have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hrs).const_mul M
      rw [mul_zero] at ht
      exact squeeze_zero (fun n => by positivity) hbd ht
    · intro n hn
      refine (hbd n).trans_lt (lt_of_le_of_lt ?_ hq)
      exact mul_le_mul_of_nonneg_left (by
        calc (r / s) ^ n ≤ (r / s) ^ 1 := pow_le_pow_of_le_one (by positivity) hrs.le hn
          _ = r / s := pow_one _) hM0.le

end

end Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierSolution

end ArtinSchreierSplittingInterval

section DominantExponent

open PowerSeries Filter
open scoped Topology

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierSolution
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

theorem eq_of_Ioo_zero_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : Set.Ioo 0 a = Set.Ioo 0 b) : a = b := by
  rcases lt_trichotomy a b with hab | hab | hab
  · have hmem : a ∈ Set.Ioo 0 b := ⟨ha, hab⟩
    rw [← h] at hmem
    exact absurd hmem.2 (lt_irrefl a)
  · exact hab
  · have hmem : b ∈ Set.Ioo 0 a := ⟨hb, hab⟩
    rw [h] at hmem
    exact absurd hmem.2 (lt_irrefl b)

theorem eq_of_div_mul_pow_eq_div_mul_pow {b : ℝ} (hb : 0 < b) {m : ℕ} (hm : 2 ≤ m) {s s' : ℝ} (hs : 0 < s) (hs' : 0 < s')
    (h : s / (b * s ^ m) = s' / (b * s' ^ m)) : s = s' := by
  have e : ∀ t : ℝ, 0 < t → t / (b * t ^ m) = (b * t ^ (m - 1))⁻¹ := by
    intro t ht
    have ht' : t ^ m = t ^ (m - 1) * t := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [ht']
    field_simp
  rw [e s hs, e s' hs', inv_inj] at h
  have h2 := mul_left_cancel₀ hb.ne' h
  exact (pow_left_inj₀ hs.le hs'.le (by omega)).1 h2

theorem exists_dominant_exponent_interval (b : ℕ → ℝ) (hb0 : ∀ n, 0 ≤ b n) {A : ℝ} (hA : ∀ n, b n ≤ A) (hbz : b 0 = 0)
    {m₀ : ℕ} (hm₀ : max (b 1) 1 < b m₀) :
    ∃ m, 2 ≤ m ∧ ∃ s₂ u : ℝ, 0 < s₂ ∧ s₂ < u ∧ u ≤ 1 ∧ ∀ s ∈ Set.Ioo s₂ u,
      (∀ n, n ≠ m → b n * s ^ n < b m * s ^ m) ∧ 1 < b m * s ^ m := by
  classical
  have hA0 : 0 ≤ A := (hb0 0).trans (hA 0)
  have hcont : Continuous fun s : ℝ => b m₀ * s ^ m₀ := continuous_const.mul (continuous_pow _)
  have h1 : ∀ᶠ s in 𝓝 (1 : ℝ), max (b 1) 1 < b m₀ * s ^ m₀ :=
    (hcont.tendsto 1).eventually_const_lt (by simpa using hm₀)
  have h2 : ∀ᶠ s in 𝓝 (1 : ℝ), 0 < s := lt_mem_nhds one_pos
  obtain ⟨s₂, ⟨hs₂a, hs₂0⟩, hs₂1⟩ :=
    (((h1.and h2).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Iio (1 : ℝ))
      (a := 1))).exists
  have hs₂1' : s₂ < 1 := hs₂1
  set V : ℕ → ℝ := fun n => b n * s₂ ^ n with hV
  have hVm₀ : max (b 1) 1 < V m₀ := hs₂a
  have hVpos : 0 < V m₀ := lt_of_le_of_lt (le_max_right _ _ |>.trans' zero_le_one) hVm₀
  have htail : ∀ {ρ : ℝ}, 0 ≤ ρ → ρ < 1 → ∀ {ε : ℝ}, 0 < ε → ∃ N, ∀ n ≥ N, A * ρ ^ n < ε := by
    intro ρ hρ0 hρ1 ε hε
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul A
    rw [mul_zero] at ht
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 ht) ε hε
    refine ⟨N, fun n hn => ?_⟩
    have hd := hN n hn
    rw [Real.dist_eq, sub_zero] at hd
    exact (le_abs_self _).trans_lt hd
  obtain ⟨N, hN⟩ := htail hs₂0.le hs₂1' hVpos
  set N' := max N (m₀ + 1)
  have hne : (Finset.range N').Nonempty := ⟨m₀, Finset.mem_range.2 (by omega)⟩
  obtain ⟨n₁, hn₁, hn₁max⟩ := Finset.exists_max_image (Finset.range N') V hne
  set M₂ := V n₁
  have hVtail : ∀ n, N' ≤ n → V n < V m₀ := fun n hn =>
    (mul_le_mul_of_nonneg_right (hA n) (by positivity)).trans_lt (hN n (by omega))
  have hglob : ∀ n, V n ≤ M₂ := by
    intro n
    by_cases h : n < N'
    · exact hn₁max n (Finset.mem_range.2 h)
    · exact (hVtail n (not_lt.1 h)).le.trans (hn₁max m₀ (Finset.mem_range.2 (by omega)))
  set T := (Finset.range N').filter (fun n => V n = M₂)
  have hT : T.Nonempty := ⟨n₁, Finset.mem_filter.2 ⟨hn₁, rfl⟩⟩
  set m := T.max' hT
  have hmT := Finset.mem_filter.1 (T.max'_mem hT)
  have hVm : V m = M₂ := hmT.2
  have hgt : ∀ n, m < n → V n < M₂ := by
    intro n hn
    by_cases h : n < N'
    · refine lt_of_le_of_ne (hglob n) fun he => ?_
      have hnT : n ∈ T := Finset.mem_filter.2 ⟨Finset.mem_range.2 h, he⟩
      exact absurd (T.le_max' n hnT) (not_le.2 hn)
    · exact (hVtail n (not_lt.1 h)).trans_le (hglob m₀)
  have hM₂ : max (b 1) 1 < M₂ := hVm₀.trans_le (hglob m₀)
  have hM₂pos : 0 < M₂ := lt_of_le_of_lt (zero_le_one.trans (le_max_right _ _)) hM₂
  have hm2 : 2 ≤ m := by
    by_contra hlt
    interval_cases h : m
    · rw [hV] at hVm
      simp [hbz] at hVm
      linarith
    · have hle : V 1 ≤ b 1 := by
        simp only [V, pow_one]
        exact mul_le_of_le_one_right (hb0 1) hs₂1'.le
      rw [hVm] at hle
      exact absurd (hle.trans (le_max_left _ _)) (not_le.2 hM₂)
  refine ⟨m, hm2, ?_⟩
  set bm := b m
  have hbm0 := hb0 m
  have hVm' : bm * s₂ ^ m = M₂ := hVm
  set s₃ := (s₂ + 1) / 2 with hs₃
  have hs₂₃ : s₂ < s₃ := by rw [hs₃]; linarith
  have hs₃1 : s₃ < 1 := by rw [hs₃]; linarith
  obtain ⟨N'', hN''⟩ := htail (by linarith : (0:ℝ) ≤ s₃) hs₃1 hM₂pos
  have E3 : ∀ᶠ s in 𝓝 s₂, ∀ n ∈ Finset.Ioo m N'', b n * s ^ n < bm * s ^ m := by
    rw [Filter.eventually_all_finset]
    intro n hn
    have hcn : Continuous fun s : ℝ => b n * s ^ n := continuous_const.mul (continuous_pow _)
    have hcm : Continuous fun s : ℝ => bm * s ^ m := continuous_const.mul (continuous_pow _)
    refine (hcn.tendsto s₂).eventually_lt (hcm.tendsto s₂) ?_
    have hg := hgt n (Finset.mem_Ioo.1 hn).1
    simp only [V] at hg
    rw [hVm']
    exact hg
  have E2 : ∀ᶠ s in 𝓝 s₂, s < s₃ := gt_mem_nhds hs₂₃
  have E1 : ∀ᶠ s in 𝓝[>] s₂, s₂ < s := self_mem_nhdsWithin
  have hS : {s | s₂ < s ∧ s < s₃ ∧ ∀ n ∈ Finset.Ioo m N'', b n * s ^ n < bm * s ^ m} ∈ 𝓝[>] s₂ :=
    E1.and ((E2.and E3).filter_mono nhdsWithin_le_nhds)
  obtain ⟨u, hu, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 hS
  refine ⟨s₂, min u 1, hs₂0, lt_min hu hs₂1', min_le_right _ _, fun s hs => ?_⟩
  have hs' := hsub ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩
  obtain ⟨h21, h23, h3⟩ := hs'
  have hs0 : 0 < s := hs₂0.trans h21
  have hmono : bm * s₂ ^ m ≤ bm * s ^ m :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs₂0.le h21.le m) hbm0
  refine ⟨fun n hn => ?_, by linarith [hM₂.trans_le' (le_max_right (b 1) 1)]⟩
  rcases lt_or_gt_of_ne hn with hlt | hgt'
  · set q := s / s₂
    have hq : 1 < q := by rw [lt_div_iff₀ hs₂0]; linarith
    have hsq : s = s₂ * q := by rw [mul_div_cancel₀ _ hs₂0.ne']
    rw [hsq, mul_pow, mul_pow, ← mul_assoc, ← mul_assoc]
    calc b n * s₂ ^ n * q ^ n ≤ M₂ * q ^ n :=
          mul_le_mul_of_nonneg_right (hglob n) (by positivity)
      _ < M₂ * q ^ m := mul_lt_mul_of_pos_left (pow_lt_pow_right₀ hq hlt) hM₂pos
      _ = bm * s₂ ^ m * q ^ m := by rw [hVm']
  · by_cases hN : n < N''
    · exact h3 n (Finset.mem_Ioo.2 ⟨hgt', hN⟩)
    · calc b n * s ^ n ≤ A * s₃ ^ n :=
            mul_le_mul (hA n) (pow_le_pow_left₀ hs0.le h23.le n) (by positivity) hA0
        _ < M₂ := hN'' n (not_lt.1 hN)
        _ = bm * s₂ ^ m := hVm'.symm
        _ ≤ bm * s ^ m := hmono

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] (p : ℕ)
  [hp : Fact p.Prime] [CharP P p]

theorem one_lt_norm_coeff_one_and_norm_coeff_le_norm_coeff_one [IsAlgClosed P] {π : P} (hπ : π ≠ 0) {H g G : PowerSeries P} {F0 : P}
    (hH : H = C (π ^ p) * (C F0 + (g ^ p - g) + G)) (bg : CoeffBounded g) {A : ℝ}
    (hA : ∀ n, ‖coeff n G‖ ≤ A) (hnat : ∀ n : ℕ, ¬ p ∣ n → ‖(n : P)‖ = 1)
    (hGp : ∀ n, p ∣ n → coeff n G = 0) (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r)
    (hns : ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ¬ ArtinSchreierSplitsOn p π H 0 r)
    (hfin : {R : Set ℝ | ∃ e₀ : P, ‖e₀‖ < 1 ∧
      R = {r | 0 < r ∧ r < 1 ∧ ArtinSchreierSplitsOn p π H e₀ r}}.Finite) :
    1 < ‖coeff 1 G‖ ∧ ∀ n, ‖coeff n G‖ ≤ ‖coeff 1 G‖ := by
  set b : ℕ → ℝ := fun n => ‖coeff n G‖ with hbdef
  have bG : CoeffBounded G := ⟨A, hA⟩
  have hb0 : ∀ n, 0 ≤ b n := fun n => norm_nonneg _
  have hbz : b 0 = 0 := by simp [b, hGp 0 (dvd_zero p)]
  obtain ⟨r₀, hr0, hr1, hnsp⟩ := hns
  have hbig : ∃ m, 0 < m ∧ 1 ≤ b m * r₀ ^ m := by
    by_contra hcon
    push Not at hcon
    apply hnsp
    refine artinSchreierSplitsOn_of_small p hπ hH bg bG (by simp) hr0.le hr1 ?_ ?_
    · rw [taylorShift_zero]
      have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).const_mul (max A 0)
      rw [mul_zero] at ht
      exact squeeze_zero (fun n => by positivity)
        (fun n => mul_le_mul_of_nonneg_right ((hA n).trans (le_max_left _ _)) (by positivity)) ht
    · intro n hn
      rw [taylorShift_zero]
      exact hcon n hn
  obtain ⟨m, hm, hm1⟩ := hbig
  have hbm : 1 < b m := by
    have hpow : r₀ ^ m < 1 := pow_lt_one₀ hr0.le hr1 hm.ne'
    by_contra h
    push Not at h
    have hlt := mul_lt_mul_of_nonneg_of_pos' h hpow (by positivity) one_pos
    linarith
  have hall : ∀ n, b n ≤ max (b 1) 1 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨m₀, hm₀⟩ := hcon
    obtain ⟨k, hk2, s₂, u, hs₂0, hs₂u, hu1, hI⟩ := exists_dominant_exponent_interval b hb0 hA hbz hm₀
    have hbk : 0 < b k := by
      obtain ⟨_, h⟩ := hI ((s₂ + u) / 2) ⟨by linarith, by linarith⟩
      by_contra h0
      push Not at h0
      have hz : b k = 0 := le_antisymm h0 (hb0 k)
      rw [hz, zero_mul] at h
      linarith
    let Φ : ℝ → Set ℝ := fun s => Set.Ioo 0 (s / (b k * s ^ k))
    have hsub : Φ '' Set.Ioo s₂ u ⊆ {R : Set ℝ | ∃ e₀ : P, ‖e₀‖ < 1 ∧
        R = {r | 0 < r ∧ r < 1 ∧ ArtinSchreierSplitsOn p π H e₀ r}} := by
      rintro _ ⟨s, hs, rfl⟩
      have hs0 : 0 < s := hs₂0.trans hs.1
      have hs1 : s < 1 := hs.2.trans_le hu1
      obtain ⟨c, hc⟩ := honto s hs0.le
      obtain ⟨hdom, hM⟩ := hI s hs
      exact ⟨c, hc ▸ hs1, (artinSchreierSplitsOn_radii_eq_Ioo p hπ hH bg hA hnat hGp hs0 hs1 hdom hM hc).symm⟩
    have hinj : Set.InjOn Φ (Set.Ioo s₂ u) := by
      intro s hs s' hs' h
      have hs0 : 0 < s := hs₂0.trans hs.1
      have hs0' : 0 < s' := hs₂0.trans hs'.1
      exact eq_of_div_mul_pow_eq_div_mul_pow hbk hk2 hs0 hs0' (eq_of_Ioo_zero_eq (by positivity) (by positivity) h)
    exact ((Set.Ioo_infinite hs₂u).image hinj) (hfin.subset hsub)
  have hb1 : 1 < b 1 := by
    have hlt := hbm.trans_le (hall m)
    rcases le_total (b 1) 1 with h | h
    · rw [max_eq_right h] at hlt
      linarith
    · rw [max_eq_left h] at hlt
      exact hlt
  exact ⟨hb1, fun n => (hall n).trans_eq (max_eq_left hb1.le)⟩

end

end Desingularization.LogResolution.ArtinSchreierFlows.ArtinSchreierSolution

end DominantExponent
