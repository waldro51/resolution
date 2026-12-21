module

public import Desingularization.LogResolution.AdditivePolynomials.ClosePair
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.RingTheory.MvPowerSeries.Expand

@[expose] public section

section FrobeniusDecomposition

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.FrobeniusDecomposition
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {j : ℕ} {P : Type u} [Field P] {p : ℕ} [hp : Fact p.Prime] [CharP P p]

noncomputable def toExponent (I : Fin j → Fin p) : Fin j →₀ ℕ := Finsupp.equivFunOnFinite.symm fun m => (I m : ℕ)

lemma toExponent_apply (I : Fin j → Fin p) (m : Fin j) : toExponent I m = (I m : ℕ) := by simp [toExponent]

lemma prod_X_pow_eq_monomial (e : Fin j → ℕ) :
    (∏ m, (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ^ e m) = monomial (Finsupp.equivFunOnFinite.symm e) 1 := by
  classical
  have h : ∀ s : Finset (Fin j), ∏ m ∈ s, (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ^ e m =
      monomial (∑ m ∈ s, Finsupp.single m (e m)) 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, X_pow_eq, monomial_mul_monomial, mul_one]
  have hs : (∑ m, Finsupp.single m (e m)) = Finsupp.equivFunOnFinite.symm e := by
    ext i
    rw [Finsupp.finset_sum_apply, Finset.sum_eq_single i]
    · simp
    · intro b _ hb; simp [Finsupp.single_apply, hb]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [h, hs]

lemma pow_char_eq_map_frobenius_expand (h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    h ^ p = map (frobenius P p) (expand p hp.out.ne_zero h) := by
  haveI : ExpChar P p := ExpChar.prime hp.out
  exact (map_frobenius_expand p hp.out.ne_zero).symm

lemma coeff_nsmul_pow_char (h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (K : Fin j →₀ ℕ) : coeff (p • K) (h ^ p) = coeff K h ^ p := by
  rw [pow_char_eq_map_frobenius_expand, coeff_map, coeff_expand_smul]; rfl

lemma coeff_pow_char_of_not_dvd (h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) {K : Fin j →₀ ℕ} {i : Fin j} (hi : ¬ p ∣ K i) :
    coeff K (h ^ p) = 0 := by
  rw [pow_char_eq_map_frobenius_expand, coeff_map, coeff_expand_of_not_dvd _ _ _ hi, map_zero]

lemma coeff_pow_char (h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (K : Fin j →₀ ℕ) :
    coeff K (h ^ p) = 0 ∨ ∃ K', K = p • K' ∧ coeff K (h ^ p) = coeff K' h ^ p := by
  by_cases hK : ∀ i, p ∣ K i
  · right
    refine ⟨Finsupp.equivFunOnFinite.symm fun i => K i / p, ?_, ?_⟩
    · ext i; simp [Nat.mul_div_cancel' (hK i)]
    · have e : K = p • Finsupp.equivFunOnFinite.symm fun i => K i / p := by
        ext i; simp [Nat.mul_div_cancel' (hK i)]
      conv_lhs => rw [e]
      rw [coeff_nsmul_pow_char]
  · push Not at hK
    obtain ⟨i, hi⟩ := hK
    exact Or.inl (coeff_pow_char_of_not_dvd h hi)

variable (root : ∀ a : P, ∃ b : P, b ^ p = a)
include root

theorem exists_frobenius_decomposition (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : ∃ h : (Fin j → Fin p) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P,
    g = ∑ I, (∏ m, (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ^ (I m : ℕ)) * h I ^ p ∧
    ∀ I K, coeff K (h I ^ p) = 0 ∨ ∃ K', coeff K (h I ^ p) = coeff K' g := by
  classical
  choose r hr using root
  let h : (Fin j → Fin p) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun I J => r (coeff (p • J + toExponent I) g)
  have hh : ∀ I J, coeff J (h I) ^ p = coeff (p • J + toExponent I) g := fun I J => hr _
  refine ⟨h, ?_, fun I K => ?_⟩
  · ext K
    rw [map_sum]
    simp_rw [prod_X_pow_eq_monomial, coeff_monomial_mul, one_mul]
    have hp0 := hp.out.pos
    let I₀ : Fin j → Fin p := fun m => ⟨K m % p, Nat.mod_lt _ hp0⟩
    let K' : Fin j →₀ ℕ := Finsupp.equivFunOnFinite.symm fun m => K m / p
    have hle : toExponent I₀ ≤ K := fun m => by rw [toExponent_apply]; exact Nat.mod_le _ _
    have hsub : K - toExponent I₀ = p • K' := by
      have hK' : ∀ m, K' m = K m / p := fun m => by simp [K']
      ext m; simp only [Finsupp.coe_tsub, Pi.sub_apply, toExponent_apply, Finsupp.coe_smul, Pi.smul_apply,
        smul_eq_mul, hK', I₀]
      have := Nat.mod_add_div (K m) p; omega
    rw [Finset.sum_eq_single I₀]
    · show coeff K g = (if toExponent I₀ ≤ K then coeff (K - toExponent I₀) (h I₀ ^ p) else 0)
      rw [if_pos hle, hsub, coeff_nsmul_pow_char, hh]
      congr 1
      rw [← hsub, tsub_add_cancel_of_le hle]
    · intro I _ hI
      show (if toExponent I ≤ K then coeff (K - toExponent I) (h I ^ p) else 0) = 0
      split_ifs with hIK
      · obtain ⟨m, hm⟩ : ∃ m, I m ≠ I₀ m := by
          by_contra hc; push Not at hc; exact hI (funext hc)
        apply coeff_pow_char_of_not_dvd (i := m)
        intro hd
        apply hm
        have h1 : (toExponent I) m ≤ K m := hIK m
        rw [toExponent_apply] at h1
        have h2 : p ∣ K m - (I m : ℕ) := by
          simpa [toExponent_apply] using hd
        ext
        simp only [I₀]
        have h3 := (I m).2
        obtain ⟨c, hc⟩ := h2
        have : K m = (I m : ℕ) + p * c := by omega
        rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h3]
      · rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  · rcases coeff_pow_char (h I) K with h0 | ⟨K', _, hK'⟩
    · exact Or.inl h0
    · exact Or.inr ⟨_, hK'.trans (hh I K')⟩

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] {p : ℕ} [hp : Fact p.Prime] [CharP P p]

lemma hasBoundedCoeffs_and_supNorm_pow_le_of_pow {h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {S : ℝ} (hS : 0 ≤ S) (hb : ∀ K, ‖coeff K (h ^ p)‖ ≤ S) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs h ∧ Desingularization.NonarchimedeanAnalysis.supNorm h ^ p ≤ S := by
  have hb1 : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs h := by
    refine ⟨max 1 S, fun J => ?_⟩
    have e := hb (p • J)
    rw [coeff_nsmul_pow_char, norm_pow] at e
    by_cases h1 : ‖coeff J h‖ ≤ 1
    · exact h1.trans (le_max_left _ _)
    · push Not at h1
      have : ‖coeff J h‖ ≤ ‖coeff J h‖ ^ p := by
        calc ‖coeff J h‖ = ‖coeff J h‖ ^ 1 := (pow_one _).symm
          _ ≤ ‖coeff J h‖ ^ p := pow_le_pow_right₀ h1.le hp.out.one_lt.le
      exact (this.trans e).trans (le_max_right _ _)
  refine ⟨hb1, ?_⟩
  rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_pow hb1]
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le hS hb

end
end Desingularization.LogResolution.AnalyticFrames.FrobeniusDecomposition

end FrobeniusDecomposition

section OrthogonalFamily

open Filter Topology

namespace Desingularization.LogResolution.AnalyticFrames.FrobeniusDecomposition

section
variable {E : Type*} [NormedField E] [IsUltrametricDist E] (F : Subfield E)

def IsOrthogonal (θ : ℝ) {m : ℕ} (π : Fin m → E) : Prop :=
  ∀ l : Fin m → E, (∀ k, l k ∈ F) → ∀ k, θ * (‖π k‖ * ‖l k‖) ≤ ‖∑ k, π k * l k‖

lemma IsOrthogonal.mono {θ θ' : ℝ} {m : ℕ} {π : Fin m → E} (h : IsOrthogonal F θ' π) (hθ : θ ≤ θ') :
    IsOrthogonal F θ π :=
  fun l hl k => (mul_le_mul_of_nonneg_right hθ (by positivity)).trans (h l hl k)

lemma exists_eq_sum_mul_of_approx (hF : IsComplete (F : Set E)) {θ : ℝ} (hθ : 0 < θ) {m : ℕ}
    {π : Fin m → E} (ho : IsOrthogonal F θ π) (v : E)
    (hv : ∀ ε > 0, ∃ l : Fin m → E, (∀ k, l k ∈ F) ∧ ‖v - ∑ k, π k * l k‖ < ε) :
    ∃ μ : Fin m → E, (∀ k, μ k ∈ F) ∧ v = ∑ k, π k * μ k := by
  classical
  choose l hlF hl using fun n : ℕ => hv (1 / ((n : ℝ) + 1)) (by positivity)
  set l' : ℕ → Fin m → E := fun n k => if π k = 0 then 0 else l n k with hl'
  have hl'F : ∀ n k, l' n k ∈ F := fun n k => by
    simp only [hl']; split_ifs
    · exact F.zero_mem
    · exact hlF n k
  have hsum : ∀ n, ∑ k, π k * l' n k = ∑ k, π k * l n k := fun n =>
    Finset.sum_congr rfl fun k _ => by
      simp only [hl']; split_ifs with h
      · simp [h]
      · rfl
  have hdiff : ∀ n n' k, θ * (‖π k‖ * ‖l' n k - l' n' k‖) ≤
      max (1 / ((n : ℝ) + 1)) (1 / ((n' : ℝ) + 1)) := by
    intro n n' k
    refine (ho (fun k => l' n k - l' n' k)
      (fun k => F.sub_mem (hl'F n k) (hl'F n' k)) k).trans ?_
    have e : ∑ k, π k * (l' n k - l' n' k) =
        (v - ∑ k, π k * l n' k) - (v - ∑ k, π k * l n k) := by
      simp only [mul_sub, Finset.sum_sub_distrib, hsum]; ring
    rw [e, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
    rw [norm_neg, max_comm]; exact max_le_max (hl n).le (hl n').le
  have hcauchy : ∀ k, CauchySeq fun n => l' n k := by
    intro k
    by_cases hk : π k = 0
    · have : (fun n => l' n k) = fun _ => 0 := funext fun n => by simp [hl', hk]
      rw [this]; exact cauchySeq_const 0
    · have hpk : 0 < θ * ‖π k‖ := mul_pos hθ (norm_pos_iff.2 hk)
      refine cauchySeq_of_le_tendsto_0 (fun N : ℕ => 1 / ((N : ℝ) + 1) / (θ * ‖π k‖))
        (fun n n' N hn hn' => ?_) ?_
      · rw [dist_eq_norm, le_div_iff₀ hpk]
        have h1 := hdiff n n' k
        have h2 : max (1 / ((n : ℝ) + 1)) (1 / ((n' : ℝ) + 1)) ≤ 1 / ((N : ℝ) + 1) :=
          max_le
            (one_div_le_one_div_of_le (by positivity)
              (by exact_mod_cast Nat.add_le_add_right hn 1))
            (one_div_le_one_div_of_le (by positivity)
              (by exact_mod_cast Nat.add_le_add_right hn' 1))
        nlinarith
      · simpa using tendsto_one_div_add_atTop_nhds_zero_nat.div_const (θ * ‖π k‖)
  choose μ hμF hμ using fun k =>
    cauchySeq_tendsto_of_isComplete hF (fun n => hl'F n k) (hcauchy k)
  refine ⟨μ, hμF, ?_⟩
  have h1 : Tendsto (fun n => ∑ k, π k * l' n k) atTop (𝓝 (∑ k, π k * μ k)) :=
    tendsto_finset_sum _ fun k _ => (hμ k).const_mul (π k)
  have h2 : Tendsto (fun n => ∑ k, π k * l' n k) atTop (𝓝 v) := by
    simp only [hsum]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    rw [norm_sub_rev]; exact (hl n).le
  exact tendsto_nhds_unique h2 h1

end
end Desingularization.LogResolution.AnalyticFrames.FrobeniusDecomposition

end OrthogonalFamily

section OrthogonalDecomposition

open Filter Topology
namespace Desingularization.LogResolution.AnalyticFrames.FrobeniusDecomposition

section
variable {E : Type*} [NormedField E] [IsUltrametricDist E] (F : Subfield E)

theorem exists_isOrthogonal_decomposition (hF : IsComplete (F : Set E)) : ∀ (r : ℕ) (c : Fin r → E) (θ : ℝ), 0 < θ → θ < 1 →
    ∃ (m : ℕ) (π : Fin m → E) (x : Fin m → Fin r → E), (∀ k s, x k s ∈ F) ∧
      (∀ s, c s = ∑ k, π k * x k s) ∧ IsOrthogonal F θ π := by
  intro r
  induction r with
  | zero =>
    intro c θ _ _
    exact ⟨0, Fin.elim0, fun k => Fin.elim0 k, fun k => Fin.elim0 k, fun s => Fin.elim0 s,
      fun _ _ k => Fin.elim0 k⟩
  | succ r ih =>
    intro c θ hθ0 hθ1
    set θ₁ := Real.sqrt θ with hθ₁
    have hθ₁0 : 0 < θ₁ := Real.sqrt_pos.2 hθ0
    have hθθ : θ₁ * θ₁ = θ := Real.mul_self_sqrt hθ0.le
    have hθ₁1 : θ₁ < 1 := by nlinarith
    obtain ⟨m, π, x, hxF, hc, ho⟩ := ih (fun s => c (Fin.castSucc s)) θ₁ hθ₁0 hθ₁1
    set v := c (Fin.last r) with hv
    let S := {l : Fin m → E // ∀ k, l k ∈ F}
    set D := ⨅ l : S, ‖v - ∑ k, π k * l.1 k‖ with hDdef
    have hbdd : BddBelow (Set.range fun l : S => ‖v - ∑ k, π k * l.1 k‖) :=
      ⟨0, by rintro _ ⟨l, rfl⟩; exact norm_nonneg _⟩
    haveI hne : Nonempty S := ⟨⟨0, fun k => F.zero_mem⟩⟩
    have hD0 : 0 ≤ D := le_ciInf fun l => norm_nonneg _
    have hDle : ∀ l : Fin m → E, (∀ k, l k ∈ F) → D ≤ ‖v - ∑ k, π k * l k‖ := fun l hl =>
      ciInf_le hbdd (⟨l, hl⟩ : S)
    rcases hD0.eq_or_lt with hD | hD
    · obtain ⟨μ, hμF, hμ⟩ := exists_eq_sum_mul_of_approx F hF hθ₁0 ho v (fun ε hε => by
        obtain ⟨l, hl⟩ := exists_lt_of_ciInf_lt (show D < ε by rw [← hD]; exact hε)
        exact ⟨l.1, l.2, hl⟩)
      refine ⟨m, π, fun k => Fin.lastCases (μ k) (fun s => x k s), fun k s => ?_, fun s => ?_,
        ho.mono F (by nlinarith)⟩
      · induction s using Fin.lastCases with
        | last => simpa using hμF k
        | cast s => simpa using hxF k s
      · induction s using Fin.lastCases with
        | last => simpa using hμ
        | cast s => simpa using hc s
    · obtain ⟨l, hl⟩ := exists_lt_of_ciInf_lt (show D < D / θ₁ by
        rw [lt_div_iff₀ hθ₁0]; nlinarith)
      set w := v - ∑ k, π k * l.1 k with hw
      refine ⟨m + 1, fun k => Fin.lastCases w π k,
        fun k s => Fin.lastCases (Fin.lastCases 1 (fun _ => 0) s)
          (fun k₀ => Fin.lastCases (l.1 k₀) (fun s₀ => x k₀ s₀) s) k, fun k s => ?_, fun s => ?_, ?_⟩
      · induction k using Fin.lastCases with
        | last =>
          induction s using Fin.lastCases with
          | last => simpa using F.one_mem
          | cast s => simpa using F.zero_mem
        | cast k =>
          induction s using Fin.lastCases with
          | last => simpa using l.2 k
          | cast s => simpa using hxF k s
      · rw [Fin.sum_univ_castSucc]
        induction s using Fin.lastCases with
        | last => simp [hw, hv]
        | cast s => simpa using hc s
      · intro μ hμ k
        rw [Fin.sum_univ_castSucc]
        simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
        set μL := μ (Fin.last m)
        set T := ∑ i : Fin m, π i * μ (Fin.castSucc i) + w * μL with hT
        have hA : ‖μL‖ * D ≤ ‖T‖ := by
          by_cases hz : μL = 0
          · rw [hz, norm_zero, zero_mul]; exact norm_nonneg _
          · set l₂ : Fin m → E := fun k => l.1 k - μ (Fin.castSucc k) / μL
            have hl₂ : ∀ k, l₂ k ∈ F := fun k =>
              F.sub_mem (l.2 k) (F.div_mem (hμ _) (hμ _))
            have e : T = μL * (v - ∑ k, π k * l₂ k) := by
              have e1 : ∑ k, π k * l₂ k = ∑ k, π k * l.1 k - (∑ k, π k * μ (Fin.castSucc k)) / μL := by
                rw [Finset.sum_div, ← Finset.sum_sub_distrib]
                exact Finset.sum_congr rfl fun k _ => by simp only [l₂]; ring
              rw [e1, hT, hw]
              field_simp
              ring
            rw [e, norm_mul]
            exact mul_le_mul_of_nonneg_left (hDle l₂ hl₂) (norm_nonneg _)
        have hwl : ‖w‖ ≤ D / θ₁ := hl.le
        have he : ‖w * μL‖ ≤ ‖T‖ / θ₁ := by
          rw [norm_mul, le_div_iff₀ hθ₁0]
          have := mul_le_mul_of_nonneg_right hwl (norm_nonneg μL)
          rw [div_mul_eq_mul_div, le_div_iff₀ hθ₁0] at this
          nlinarith [norm_nonneg μL, norm_nonneg w]
        have hT0 : 0 ≤ ‖T‖ := norm_nonneg _
        have hTd : ‖T‖ ≤ ‖T‖ / θ₁ := by rw [le_div_iff₀ hθ₁0]; nlinarith
        induction k using Fin.lastCases with
        | last =>
          simp only [Fin.lastCases_last]
          have := mul_le_mul_of_nonneg_left he hθ₁0.le
          rw [mul_div_cancel₀ _ hθ₁0.ne'] at this
          rw [norm_mul] at this
          calc θ * (‖w‖ * ‖μL‖) = θ₁ * (θ₁ * (‖w‖ * ‖μL‖)) := by rw [← hθθ]; ring
            _ ≤ 1 * (θ₁ * (‖w‖ * ‖μL‖)) := by
                apply mul_le_mul_of_nonneg_right hθ₁1.le; positivity
            _ ≤ ‖T‖ := by rw [one_mul]; nlinarith [norm_nonneg w, norm_nonneg μL]
        | cast k =>
          simp only [Fin.lastCases_castSucc]
          have h1 := ho (fun i => μ (Fin.castSucc i)) (fun i => hμ _) k
          have hwT : ‖∑ i : Fin m, π i * μ (Fin.castSucc i)‖ ≤ ‖T‖ / θ₁ := by
            have e : ∑ i : Fin m, π i * μ (Fin.castSucc i) = T + -(w * μL) := by rw [hT]; ring
            rw [e]
            refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hTd ?_)
            rw [norm_neg]; exact he
          have h2 := h1.trans hwT
          rw [le_div_iff₀ hθ₁0] at h2
          calc θ * (‖π k‖ * ‖μ (Fin.castSucc k)‖) = θ₁ * (‖π k‖ * ‖μ (Fin.castSucc k)‖) * θ₁ := by
                rw [← hθθ]; ring
            _ ≤ ‖T‖ := h2

end
end Desingularization.LogResolution.AnalyticFrames.FrobeniusDecomposition

end OrthogonalDecomposition

section CombinationSupNorm

open Filter Topology
universe u
namespace Desingularization.LogResolution.AnalyticFrames.FrobeniusDecomposition

section
variable {E : Type*} [NormedField E] [IsUltrametricDist E] {ι : Type*} {r : ℕ}

noncomputable def combinationSupNorm (A : Fin r → ι → E) (c : Fin r → E) : ℝ := ⨆ I, ‖∑ s, c s * A s I‖

variable {A : Fin r → ι → E} {B : ℝ} (hB : ∀ s I, ‖A s I‖ ≤ B)
include hB

lemma bddAbove_range_norm_sum_mul (c : Fin r → E) : BddAbove (Set.range fun I => ‖∑ s, c s * A s I‖) := by
  refine ⟨∑ s, ‖c s‖ * B, ?_⟩
  rintro _ ⟨I, rfl⟩
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hB s I) (norm_nonneg _)

lemma norm_sum_mul_le_combinationSupNorm (c : Fin r → E) (I : ι) : ‖∑ s, c s * A s I‖ ≤ combinationSupNorm A c := le_ciSup (bddAbove_range_norm_sum_mul hB c) I

omit hB in
lemma combinationSupNorm_nonneg [Nonempty ι] (c : Fin r → E) : 0 ≤ combinationSupNorm A c := by
  by_cases hb : BddAbove (Set.range fun I => ‖∑ s, c s * A s I‖)
  · exact (norm_nonneg _).trans (le_ciSup hb (Classical.arbitrary ι))
  · rw [combinationSupNorm, Real.iSup_of_not_bddAbove hb]

lemma combinationSupNorm_le [Nonempty ι] {c : Fin r → E} {C : ℝ} (h : ∀ I, ‖∑ s, c s * A s I‖ ≤ C) : combinationSupNorm A c ≤ C :=
  ciSup_le h

lemma combinationSupNorm_mul_left [Nonempty ι] (b : E) (c : Fin r → E) : combinationSupNorm A (fun s => b * c s) = ‖b‖ * combinationSupNorm A c := by
  unfold combinationSupNorm
  rw [Real.mul_iSup_of_nonneg (norm_nonneg b)]
  congr 1
  ext I
  rw [← norm_mul, Finset.mul_sum]
  simp_rw [mul_assoc]

lemma combinationSupNorm_le_max [Nonempty ι] (hB0 : 0 ≤ B) {c c' : Fin r → E} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ s, ‖c s - c' s‖ ≤ ε) : combinationSupNorm A c ≤ max (combinationSupNorm A c') (ε * B) := by
  refine combinationSupNorm_le hB fun I => ?_
  have e : ∑ s, c s * A s I = ∑ s, c' s * A s I + ∑ s, (c s - c' s) * A s I := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (norm_sum_mul_le_combinationSupNorm hB c' I) ?_)
  refine norm_sum_le_of_ultrametric _ _ (mul_nonneg hε hB0) fun s _ => ?_
  rw [norm_mul]
  exact mul_le_mul (h s) (hB s I) (norm_nonneg _) hε

end
end Desingularization.LogResolution.AnalyticFrames.FrobeniusDecomposition

end CombinationSupNorm

section CombinationSupNormMap

open Filter Topology
universe u
namespace Desingularization.LogResolution.AnalyticFrames.FrobeniusDecomposition

section
variable {E : Type*} [NormedField E] [IsUltrametricDist E] {ι : Type*} [Nonempty ι] {r : ℕ}
  {A : Fin r → ι → E} {B : ℝ} (hB : ∀ s I, ‖A s I‖ ≤ B)
include hB

theorem combinationSupNorm_map_le (F : Subfield E) (hF : IsComplete (F : Set E)) (e : E ≃+* E)
    (hiso : ∀ x, ‖e x‖ = ‖x‖) (heF : ∀ x ∈ F, e x ∈ F) (hAF : ∀ s I, A s I ∈ F)
    (hinv : ∀ x : Fin r → E, (∀ s, x s ∈ F) → combinationSupNorm A (fun s => e (x s)) = combinationSupNorm A x) (c : Fin r → E) :
    combinationSupNorm A (fun s => e (c s)) ≤ combinationSupNorm A c := by
  have key : ∀ θ : ℝ, 0 < θ → θ < 1 → θ * combinationSupNorm A (fun s => e (c s)) ≤ combinationSupNorm A c := by
    intro θ h0 h1
    obtain ⟨m, π, x, hxF, hc, ho⟩ := exists_isOrthogonal_decomposition F hF r c θ h0 h1
    set y : Fin m → ι → E := fun k I => ∑ s, x k s * A s I with hy
    have hyF : ∀ k I, y k I ∈ F := fun k I =>
      F.sum_mem fun s _ => F.mul_mem (hxF k s) (hAF s I)
    have hsplit : ∀ I, ∑ s, c s * A s I = ∑ k, π k * y k I := by
      intro I
      simp only [hc, hy, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun s _ => by ring
    have hsplit' : ∀ I, ∑ s, e (c s) * A s I = ∑ k, e (π k) * ∑ s, e (x k s) * A s I := by
      intro I
      simp only [hc, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun s _ => by ring
    have hN0 := combinationSupNorm_nonneg (A := A) c
    have h1k : ∀ k, ‖π k‖ * combinationSupNorm A (x k) ≤ combinationSupNorm A c / θ := by
      intro k
      rw [le_div_iff₀ h0]
      by_cases hk : π k = 0
      · rw [hk, norm_zero, zero_mul, zero_mul]; exact hN0
      · have hpk : 0 < θ * ‖π k‖ := mul_pos h0 (norm_pos_iff.2 hk)
        have : combinationSupNorm A (x k) ≤ combinationSupNorm A c / (θ * ‖π k‖) := by
          refine combinationSupNorm_le hB fun I => ?_
          rw [le_div_iff₀ hpk]
          have := ho (fun k => y k I) (fun k => hyF k I) k
          rw [← hsplit] at this
          calc ‖∑ s, x k s * A s I‖ * (θ * ‖π k‖) = θ * (‖π k‖ * ‖y k I‖) := by rw [hy]; ring
            _ ≤ _ := this.trans (norm_sum_mul_le_combinationSupNorm hB c I)
        rw [le_div_iff₀ hpk] at this
        nlinarith
    have h2 : combinationSupNorm A (fun s => e (c s)) ≤ combinationSupNorm A c / θ := by
      refine combinationSupNorm_le hB fun I => ?_
      rw [hsplit']
      refine norm_sum_le_of_ultrametric _ _ (div_nonneg hN0 h0.le) fun k _ => ?_
      rw [norm_mul, hiso]
      refine le_trans ?_ (h1k k)
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      rw [← hinv (x k) (hxF k)]
      exact norm_sum_mul_le_combinationSupNorm hB (fun s => e (x k s)) I
    rw [le_div_iff₀ h0] at h2
    linarith
  by_contra hlt
  push Not at hlt
  have hN0 := combinationSupNorm_nonneg (A := A) c
  set a := combinationSupNorm A c
  set b := combinationSupNorm A (fun s => e (c s))
  have hb : 0 < b := lt_of_le_of_lt hN0 hlt
  have := key ((a / b + 1) / 2) (by positivity) (by
    have : a / b < 1 := (div_lt_one hb).2 hlt
    linarith)
  have e1 : (a / b + 1) / 2 * b = (a + b) / 2 := by field_simp
  linarith

theorem combinationSupNorm_map_of_mem_closure (hB0 : 0 ≤ B) (e : E ≃+* E) (hiso : ∀ x, ‖e x‖ = ‖x‖) (R : Subring E)
    (hinv : ∀ x : Fin r → E, (∀ s, x s ∈ R) → combinationSupNorm A (fun s => e (x s)) = combinationSupNorm A x) (x : Fin r → E)
    (hx : ∀ s, x s ∈ (Subfield.closure (R : Set E)).topologicalClosure) :
    combinationSupNorm A (fun s => e (x s)) = combinationSupNorm A x := by
  classical
  have hfrac : ∀ x : Fin r → E, (∀ s, x s ∈ Subfield.closure (R : Set E)) →
      combinationSupNorm A (fun s => e (x s)) = combinationSupNorm A x := by
    intro x hx
    have hab : ∀ s, ∃ a ∈ R, ∃ b ∈ R, b ≠ 0 ∧ x s = a / b := by
      intro s
      obtain ⟨a, ha, b, hb, hab⟩ := Subfield.mem_closure_iff.1 (hx s)
      rw [Subring.closure_eq] at ha hb
      by_cases hb0 : b = 0
      · exact ⟨0, R.zero_mem, 1, R.one_mem, one_ne_zero, by rw [← hab, hb0]; simp⟩
      · exact ⟨a, ha, b, hb, hb0, hab.symm⟩
    choose a ha b hb hb0 hxab using hab
    set P := ∏ s, b s with hP
    have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun s _ => hb0 s
    have hPR : ∀ s, P * x s ∈ R := by
      intro s
      have e1 : P * x s = a s * ∏ t ∈ Finset.univ.erase s, b t := by
        rw [hxab s, hP, ← Finset.mul_prod_erase _ _ (Finset.mem_univ s)]
        field_simp [hb0 s]
      rw [e1]
      exact R.mul_mem (ha s) (R.prod_mem fun t _ => hb t)
    have h1 := hinv (fun s => P * x s) hPR
    simp only [map_mul] at h1
    rw [combinationSupNorm_mul_left hB (e P) (fun s => e (x s)), combinationSupNorm_mul_left hB P x, hiso] at h1
    exact mul_left_cancel₀ (norm_ne_zero_iff.2 hP0) h1
  have hle : ∀ x : Fin r → E, (∀ s, x s ∈ (Subfield.closure (R : Set E)).topologicalClosure) →
      ∀ ε : ℝ, 0 < ε → combinationSupNorm A (fun s => e (x s)) ≤ max (combinationSupNorm A x) (ε * B) ∧
        combinationSupNorm A x ≤ max (combinationSupNorm A (fun s => e (x s))) (ε * B) := by
    intro x hx ε hε
    have hy : ∀ s, ∃ y ∈ Subfield.closure (R : Set E), ‖x s - y‖ ≤ ε := by
      intro s
      obtain ⟨y, hy, hd⟩ := Metric.mem_closure_iff.1 (hx s) ε hε
      exact ⟨y, hy, by rw [← dist_eq_norm]; exact hd.le⟩
    choose y hyF hyd using hy
    have hey : ∀ s, ‖e (x s) - e (y s)‖ ≤ ε := fun s => by rw [← map_sub, hiso]; exact hyd s
    have h1 := combinationSupNorm_le_max hB hB0 hε.le hyd
    have h2 := combinationSupNorm_le_max hB hB0 hε.le hey
    have hyd' : ∀ s, ‖y s - x s‖ ≤ ε := fun s => by rw [norm_sub_rev]; exact hyd s
    have hey' : ∀ s, ‖e (y s) - e (x s)‖ ≤ ε := fun s => by rw [norm_sub_rev]; exact hey s
    have h3 := combinationSupNorm_le_max hB hB0 hε.le hyd'
    have h4 := combinationSupNorm_le_max hB hB0 hε.le hey'
    rw [hfrac y hyF] at h2 h4
    constructor
    · exact h2.trans (max_le (h3.trans (le_refl _)) (le_max_right _ _))
    · exact h1.trans (max_le h4 (le_max_right _ _))
  have hle' : ∀ a b : ℝ, 0 ≤ a → (∀ ε : ℝ, 0 < ε → b ≤ max a (ε * B)) → b ≤ a := by
    intro a b ha h
    by_contra hlt
    push Not at hlt
    have hpos : 0 < b - a := by linarith
    have := h ((b - a) / (2 * (B + 1))) (by positivity)
    have h5 : (b - a) / (2 * (B + 1)) * B < b := by
      have : (b - a) / (2 * (B + 1)) * B ≤ (b - a) / 2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      linarith
    rcases le_max_iff.1 this with h6 | h6 <;> linarith
  exact le_antisymm (hle' _ _ (combinationSupNorm_nonneg x) fun ε hε => (hle x hx ε hε).1)
    (hle' _ _ (combinationSupNorm_nonneg _) fun ε hε => (hle x hx ε hε).2)

end
end Desingularization.LogResolution.AnalyticFrames.FrobeniusDecomposition

end CombinationSupNormMap
