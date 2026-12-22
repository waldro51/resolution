module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.GaussNormMultiplicative
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.GroupLawOfTranslates
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CoeffsInSubring
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.FamilyHypotheses
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.MonomialIdealViaTaylorMap
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PGeneratingSets

@[expose] public section

section WeightedGaussNorm

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.WeightedGaussNorm
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GaussNorms
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

section
variable {σ : Type} {R : Subalgebra k K} {ν : K → ℝ} {r : ℝ}

noncomputable def weightedGaussNorm (ν : K → ℝ) (r : ℝ) (F : MvPowerSeries σ K) : ℝ := ⨆ d, ν (coeff d F) * r ^ d.degree

lemma coeff_mul_pow_degree_nonneg (h : IsNonarchimedeanMulSeminorm R ν) (hr0 : 0 ≤ r) (F : MvPowerSeries σ K) (d : σ →₀ ℕ) :
    0 ≤ ν (coeff d F) * r ^ d.degree := mul_nonneg (h.nonneg _) (pow_nonneg hr0 _)

lemma coeff_mul_pow_degree_le_one {F : MvPowerSeries σ K} (h : IsNonarchimedeanMulSeminorm R ν) (hF : HasCoeffsIn R F) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (d : σ →₀ ℕ) :
    ν (coeff d F) * r ^ d.degree ≤ 1 :=
  mul_le_one₀ (h.le_one _ (hF d)) (pow_nonneg hr0 _) (pow_le_one₀ hr0 hr1)

lemma coeff_mul_pow_degree_le_pow_degree {F : MvPowerSeries σ K} (h : IsNonarchimedeanMulSeminorm R ν) (hF : HasCoeffsIn R F) (hr0 : 0 ≤ r) (d : σ →₀ ℕ) :
    ν (coeff d F) * r ^ d.degree ≤ r ^ d.degree := by
  calc ν (coeff d F) * r ^ d.degree ≤ 1 * r ^ d.degree :=
        mul_le_mul_of_nonneg_right (h.le_one _ (hF d)) (pow_nonneg hr0 _)
    _ = r ^ d.degree := one_mul _

lemma coeff_mul_pow_degree_le_weightedGaussNorm_of_bdd {F : MvPowerSeries σ K} {t : ℝ} (hb : ∀ d, ν (coeff d F) * r ^ d.degree ≤ t) (d : σ →₀ ℕ) :
    ν (coeff d F) * r ^ d.degree ≤ weightedGaussNorm ν r F :=
  le_ciSup (f := fun d => ν (coeff d F) * r ^ d.degree) ⟨t, by rintro _ ⟨d, rfl⟩; exact hb d⟩ d

lemma weightedGaussNorm_le_of_forall_le {F : MvPowerSeries σ K} {t : ℝ} (hb : ∀ d, ν (coeff d F) * r ^ d.degree ≤ t) :
    weightedGaussNorm ν r F ≤ t := ciSup_le hb

lemma coeff_mul_pow_degree_le_weightedGaussNorm {F : MvPowerSeries σ K} (h : IsNonarchimedeanMulSeminorm R ν) (hF : HasCoeffsIn R F) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (d : σ →₀ ℕ) :
    ν (coeff d F) * r ^ d.degree ≤ weightedGaussNorm ν r F := coeff_mul_pow_degree_le_weightedGaussNorm_of_bdd (coeff_mul_pow_degree_le_one h hF hr0 hr1) d

lemma weightedGaussNorm_nonneg {F : MvPowerSeries σ K} (h : IsNonarchimedeanMulSeminorm R ν) (hF : HasCoeffsIn R F) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    0 ≤ weightedGaussNorm ν r F := (coeff_mul_pow_degree_nonneg h hr0 F 0).trans (coeff_mul_pow_degree_le_weightedGaussNorm h hF hr0 hr1 0)

lemma weightedGaussNorm_le_one {F : MvPowerSeries σ K} (h : IsNonarchimedeanMulSeminorm R ν) (hF : HasCoeffsIn R F) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    weightedGaussNorm ν r F ≤ 1 := weightedGaussNorm_le_of_forall_le (coeff_mul_pow_degree_le_one h hF hr0 hr1)

lemma exists_weightedGaussNorm_eq_coeff_mul_pow [Finite σ] {F : MvPowerSeries σ K} (h : IsNonarchimedeanMulSeminorm R ν) (hF : HasCoeffsIn R F) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ d₀, weightedGaussNorm ν r F = ν (coeff d₀ F) * r ^ d₀.degree := by
  classical
  set a : (σ →₀ ℕ) → ℝ := fun d => ν (coeff d F) * r ^ d.degree with ha
  suffices hs : ∃ d₀, ∀ d, a d ≤ a d₀ by
    obtain ⟨d₀, hd₀⟩ := hs
    exact ⟨d₀, le_antisymm (weightedGaussNorm_le_of_forall_le hd₀) (coeff_mul_pow_degree_le_weightedGaussNorm h hF hr0 hr1.le d₀)⟩
  by_cases hz : ∀ d, a d ≤ 0
  · exact ⟨0, fun d => (hz d).trans (coeff_mul_pow_degree_nonneg h hr0 F 0)⟩
  push Not at hz
  obtain ⟨d₁, hd₁⟩ := hz
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hd₁ hr1
  have hsmall : ∀ d, N ≤ d.degree → a d < a d₁ := fun d hd =>
    lt_of_le_of_lt ((coeff_mul_pow_degree_le_pow_degree h hF hr0 d).trans (pow_le_pow_of_le_one hr0 hr1.le hd)) hN
  have : Fintype σ := Fintype.ofFinite σ
  let M : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ => N)
  have hin : ∀ d, d.degree < N → d ∈ Finset.Icc 0 M := by
    intro d hd
    rw [Finset.mem_Icc]
    refine ⟨zero_le, fun i => ?_⟩
    show d i ≤ N
    exact ((Finsupp.le_degree i d).trans hd.le)
  have hd₁N : d₁.degree < N := by
    by_contra hc; exact lt_irrefl _ (hsmall d₁ (not_lt.1 hc))
  obtain ⟨d₀, -, hd₀⟩ := Finset.exists_max_image (Finset.Icc 0 M) a ⟨d₁, hin d₁ hd₁N⟩
  refine ⟨d₀, fun d => ?_⟩
  by_cases hdN : d.degree < N
  · exact hd₀ d (hin d hdN)
  · exact (hsmall d (not_lt.1 hdN)).le.trans (hd₀ d₁ (hin d₁ hd₁N))

lemma exists_monomialOrder_min_eq_weightedGaussNorm [Finite σ] (m : MonomialOrder σ) {F : MvPowerSeries σ K} (h : IsNonarchimedeanMulSeminorm R ν) (hF : HasCoeffsIn R F)
    (hr0 : 0 ≤ r) (hr1 : r < 1) : ∃ d₀, ν (coeff d₀ F) * r ^ d₀.degree = weightedGaussNorm ν r F ∧
      ∀ d, m.toSyn d < m.toSyn d₀ → ν (coeff d F) * r ^ d.degree < weightedGaussNorm ν r F := by
  obtain ⟨d, hd⟩ := exists_weightedGaussNorm_eq_coeff_mul_pow h hF hr0 hr1
  have hwf : WellFounded (InvImage (· < ·) m.toSyn) := InvImage.wf _ wellFounded_lt
  obtain ⟨d₀, hd₀, hmin⟩ := hwf.has_min {d | ν (coeff d F) * r ^ d.degree = weightedGaussNorm ν r F} ⟨d, hd.symm⟩
  refine ⟨d₀, hd₀, fun d' hd' => lt_of_le_of_ne (coeff_mul_pow_degree_le_weightedGaussNorm h hF hr0 hr1.le d') ?_⟩
  intro heq
  exact hmin d' heq hd'

end

section
variable {σ : Type} {R : Subalgebra k K} {ν : K → ℝ} {r : ℝ}

lemma weightedGaussNorm_one_eq_gaussNorm (F : MvPowerSeries σ K) : weightedGaussNorm ν 1 F = Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.gaussNorm ν F := by
  simp [weightedGaussNorm, Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.gaussNorm]

lemma coeff_mul_le_weightedGaussNorm_mul {F G : MvPowerSeries σ K} (h : IsNonarchimedeanMulSeminorm R ν) (hF : HasCoeffsIn R F) (hG : HasCoeffsIn R G) (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) (d : σ →₀ ℕ) :
    ν (coeff d (F * G)) * r ^ d.degree ≤ weightedGaussNorm ν r F * weightedGaussNorm ν r G := by
  classical
  have hA := weightedGaussNorm_nonneg h hF hr0 hr1
  have hB := weightedGaussNorm_nonneg h hG hr0 hr1
  rcases (pow_nonneg hr0 d.degree).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]; exact mul_nonneg hA hB
  rw [← le_div_iff₀ hpos, coeff_mul]
  refine (sum_mem_and_apply_sum_le h _ _ (div_nonneg (mul_nonneg hA hB) hpos.le) (fun p _ => R.mul_mem (hF p.1) (hG p.2)) ?_).2
  intro p hp
  have hsum := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
  rw [le_div_iff₀ hpos, h.mul _ (hF p.1) _ (hG p.2), ← hsum, map_add, pow_add]
  calc ν (coeff p.1 F) * ν (coeff p.2 G) * (r ^ p.1.degree * r ^ p.2.degree)
      = (ν (coeff p.1 F) * r ^ p.1.degree) * (ν (coeff p.2 G) * r ^ p.2.degree) := by ring
    _ ≤ weightedGaussNorm ν r F * weightedGaussNorm ν r G :=
      mul_le_mul (coeff_mul_pow_degree_le_weightedGaussNorm h hF hr0 hr1 _) (coeff_mul_pow_degree_le_weightedGaussNorm h hG hr0 hr1 _) (coeff_mul_pow_degree_nonneg h hr0 G _) hA

lemma weightedGaussNorm_mul_of_monomialOrder [Finite σ] (m : MonomialOrder σ) {F G : MvPowerSeries σ K} (h : IsNonarchimedeanMulSeminorm R ν)
    (hF : HasCoeffsIn R F) (hG : HasCoeffsIn R G) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    weightedGaussNorm ν r (F * G) = weightedGaussNorm ν r F * weightedGaussNorm ν r G := by
  classical
  have hFG : HasCoeffsIn R (F * G) := hasCoeffsIn_mul h hF hG
  have hup := coeff_mul_le_weightedGaussNorm_mul h hF hG hr0 hr1.le
  apply le_antisymm (weightedGaussNorm_le_of_forall_le hup)
  have hA := weightedGaussNorm_nonneg h hF hr0 hr1.le
  have hB := weightedGaussNorm_nonneg h hG hr0 hr1.le
  rcases hA.eq_or_lt with h0 | hFpos
  · rw [← h0, zero_mul]; exact weightedGaussNorm_nonneg h hFG hr0 hr1.le
  rcases hB.eq_or_lt with h0 | hGpos
  · rw [← h0, mul_zero]; exact weightedGaussNorm_nonneg h hFG hr0 hr1.le
  obtain ⟨d₀, hd₀, hd₀min⟩ := exists_monomialOrder_min_eq_weightedGaussNorm m h hF hr0 hr1
  obtain ⟨e₀, he₀, he₀min⟩ := exists_monomialOrder_min_eq_weightedGaussNorm m h hG hr0 hr1
  set A := weightedGaussNorm ν r F with hAdef
  set B := weightedGaussNorm ν r G with hBdef
  have hpos : 0 < A * B := mul_pos hFpos hGpos
  have hw1 : 0 < r ^ d₀.degree := by
    rcases (pow_nonneg hr0 d₀.degree).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero] at hd₀; linarith
    · exact h0
  have hw2 : 0 < r ^ e₀.degree := by
    rcases (pow_nonneg hr0 e₀.degree).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero] at he₀; linarith
    · exact h0
  have hw : 0 < r ^ (d₀ + e₀).degree := by rw [map_add, pow_add]; exact mul_pos hw1 hw2
  let f : (σ →₀ ℕ) × (σ →₀ ℕ) → K := fun p => coeff p.1 F * coeff p.2 G
  set t := A * B / r ^ (d₀ + e₀).degree with ht
  have htpos : 0 < t := div_pos hpos hw
  have hmem : (d₀, e₀) ∈ Finset.HasAntidiagonal.antidiagonal (d₀ + e₀) :=
    Finset.HasAntidiagonal.mem_antidiagonal.2 rfl
  have hrest : ∀ p ∈ (Finset.HasAntidiagonal.antidiagonal (d₀ + e₀)).erase (d₀, e₀),
      f p ∈ R ∧ ν (f p) < t := by
    intro p hp
    obtain ⟨hne, hp⟩ := Finset.mem_erase.1 hp
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    refine ⟨R.mul_mem (hF p.1) (hG p.2), ?_⟩
    simp only [f]
    rw [ht, lt_div_iff₀ hw, h.mul _ (hF p.1) _ (hG p.2), ← hsum, map_add, pow_add]
    have e1 : ν (coeff p.1 F) * ν (coeff p.2 G) * (r ^ p.1.degree * r ^ p.2.degree) =
        (ν (coeff p.1 F) * r ^ p.1.degree) * (ν (coeff p.2 G) * r ^ p.2.degree) := by ring
    rw [e1]
    have hsyn : m.toSyn p.1 + m.toSyn p.2 = m.toSyn d₀ + m.toSyn e₀ := by
      rw [← map_add, ← map_add, hsum]
    rcases lt_trichotomy (m.toSyn p.1) (m.toSyn d₀) with hlt | heq | hgt
    · have h1 := hd₀min _ hlt
      calc (ν (coeff p.1 F) * r ^ p.1.degree) * (ν (coeff p.2 G) * r ^ p.2.degree)
          ≤ (ν (coeff p.1 F) * r ^ p.1.degree) * B :=
            mul_le_mul_of_nonneg_left (coeff_mul_pow_degree_le_weightedGaussNorm h hG hr0 hr1.le _) (coeff_mul_pow_degree_nonneg h hr0 F _)
        _ < A * B := mul_lt_mul_of_pos_right h1 hGpos
    · exfalso
      have h1 : p.1 = d₀ := m.toSyn.injective heq
      have h2 : m.toSyn p.2 = m.toSyn e₀ := by rw [heq] at hsyn; exact add_left_cancel hsyn
      exact hne (Prod.ext h1 (m.toSyn.injective h2))
    · have hlt2 : m.toSyn p.2 < m.toSyn e₀ := by
        by_contra hc
        rw [not_lt] at hc
        have := add_lt_add_of_lt_of_le hgt hc
        rw [hsyn] at this
        exact lt_irrefl _ this
      have h1 := he₀min _ hlt2
      calc (ν (coeff p.1 F) * r ^ p.1.degree) * (ν (coeff p.2 G) * r ^ p.2.degree)
          ≤ A * (ν (coeff p.2 G) * r ^ p.2.degree) :=
            mul_le_mul_of_nonneg_right (coeff_mul_pow_degree_le_weightedGaussNorm h hF hr0 hr1.le _) (coeff_mul_pow_degree_nonneg h hr0 G _)
        _ < A * B := mul_lt_mul_of_pos_left h1 hFpos
  have hValEq : ν (f (d₀, e₀)) = t := by
    simp only [f]
    rw [h.mul _ (hF d₀) _ (hG e₀), ht, eq_div_iff hw.ne', map_add, pow_add, ← hd₀, ← he₀]
    ring
  have hsR := (sum_mem_and_apply_sum_le h _ f htpos.le (fun p hp => (hrest p hp).1) (fun p hp => (hrest p hp).2.le)).1
  have hslt := apply_sum_lt h _ f htpos (fun p hp => (hrest p hp).1) (fun p hp => (hrest p hp).2)
  have hc : coeff (d₀ + e₀) (F * G) = f (d₀, e₀) +
      ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal (d₀ + e₀)).erase (d₀, e₀), f p := by
    rw [coeff_mul, Finset.add_sum_erase _ _ hmem]
  have hv : ν (coeff (d₀ + e₀) (F * G)) = t := by
    rw [hc, apply_add_eq_of_lt h (R.mul_mem (hF d₀) (hG e₀)) hsR (hValEq ▸ hslt), hValEq]
  have := coeff_mul_pow_degree_le_weightedGaussNorm h hFG hr0 hr1.le (d₀ + e₀)
  rw [hv, ht, div_mul_cancel₀ _ hw.ne'] at this
  exact this

theorem weightedGaussNorm_mul [Finite σ] {F G : MvPowerSeries σ K} (h : IsNonarchimedeanMulSeminorm R ν) (hF : HasCoeffsIn R F) (hG : HasCoeffsIn R G)
    (hr0 : 0 ≤ r) (hr1 : r < 1) : weightedGaussNorm ν r (F * G) = weightedGaussNorm ν r F * weightedGaussNorm ν r G := by
  let _ : LinearOrder σ := LinearOrder.lift' (Finite.equivFin σ) (Finite.equivFin σ).injective
  have : WellFoundedGT σ := Finite.to_wellFoundedGT
  exact weightedGaussNorm_mul_of_monomialOrder MonomialOrder.lex h hF hG hr0 hr1

theorem weightedGaussNorm_add_le {F G : MvPowerSeries σ K} (h : IsNonarchimedeanMulSeminorm R ν) (hF : HasCoeffsIn R F) (hG : HasCoeffsIn R G)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : weightedGaussNorm ν r (F + G) ≤ max (weightedGaussNorm ν r F) (weightedGaussNorm ν r G) := by
  apply weightedGaussNorm_le_of_forall_le
  intro d
  rw [map_add]
  calc ν (coeff d F + coeff d G) * r ^ d.degree ≤ max (ν (coeff d F)) (ν (coeff d G)) * r ^ d.degree :=
        mul_le_mul_of_nonneg_right (h.add _ (hF d) _ (hG d)) (pow_nonneg hr0 _)
    _ = max (ν (coeff d F) * r ^ d.degree) (ν (coeff d G) * r ^ d.degree) :=
        max_mul_of_nonneg _ _ (pow_nonneg hr0 _)
    _ ≤ max (weightedGaussNorm ν r F) (weightedGaussNorm ν r G) := max_le_max (coeff_mul_pow_degree_le_weightedGaussNorm h hF hr0 hr1 d) (coeff_mul_pow_degree_le_weightedGaussNorm h hG hr0 hr1 d)

theorem isNonarchimedeanMulSeminorm_weightedGaussNorm_comp [Finite σ] (τ : PowerSeriesHom k K σ) (h : IsNonarchimedeanMulSeminorm R ν) (hk : Preserves τ R) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    IsNonarchimedeanMulSeminorm R fun f => weightedGaussNorm ν r (τ f) where
  nonneg := fun x => Real.iSup_nonneg fun d => coeff_mul_pow_degree_nonneg h hr0 _ d
  zero := by simp [weightedGaussNorm, h.zero]
  one := by
    classical
    simp only [map_one]
    have hb : ∀ d, ν (coeff d (1 : MvPowerSeries σ K)) * r ^ d.degree ≤ 1 := by
      intro d; rw [coeff_one]; split_ifs with hd
      · subst hd; simp [h.one]
      · simp [h.zero]
    refine le_antisymm (weightedGaussNorm_le_of_forall_le hb) ?_
    have := coeff_mul_pow_degree_le_weightedGaussNorm_of_bdd hb 0
    simpa [h.one] using this
  mul := fun x hx y hy => by simp only [map_mul]; exact weightedGaussNorm_mul h (hk x hx) (hk y hy) hr0 hr1
  add := fun x hx y hy => by simp only [map_add]; exact weightedGaussNorm_add_le h (hk x hx) (hk y hy) hr0 hr1.le
  le_one := fun x hx => weightedGaussNorm_le_one h (hk x hx) hr0 hr1.le

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.WeightedGaussNorm

end WeightedGaussNorm

section IteratedWeightedGaussNorm

section MixedFormalGroupLaw

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.WeightedGaussNorm
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerSeriesHomExtension Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.InverseSubstitution
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

noncomputable def mixedFormalGroupLaw {σ : Type} (ε : σ → Bool) (T : K) : σ → MvPowerSeries (σ ⊕ σ) K := fun i =>
  X (Sum.inl i) + X (Sum.inr i) + (if ε i then C T * X (Sum.inl i) * X (Sum.inr i) else 0)

theorem constantCoeff_mixedFormalGroupLaw {σ : Type} (ε : σ → Bool) (T : K) (i : σ) : constantCoeff (mixedFormalGroupLaw ε T i) = 0 := by
  simp only [mixedFormalGroupLaw]; split_ifs <;> simp

theorem compExpansion_eq_subst_mixedFormalGroupLaw (hA : PowerSeriesMapProperties k) {σ ι : Type} [Finite σ] (τ : PowerSeriesHom k K σ) (h0 : IsConstantCoeffSection τ) (x : σ → K) (ε : σ → Bool)
    (T : K) (v : ι → K) (hT : τ T = C T) (hsep : GeneratesOverPthPowers k (Sum.elim x v)) (htr : Translates τ x ε X T)
    (hv : ∀ b, τ (v b) = C (v b)) : ∀ f, compExpansion τ τ f = subst (mixedFormalGroupLaw ε T) (τ f) := by
  classical
  set L : σ → MvPowerSeries (σ ⊕ σ) K := mixedFormalGroupLaw ε T with hLdef
  have hL : ∀ i, constantCoeff (L i) = 0 := constantCoeff_mixedFormalGroupLaw ε T
  have hLs : HasSubst L := hasSubst_of_constantCoeff_zero hL
  obtain ⟨τd, hτd⟩ := hA.exists_powerSeriesHom_compose τ τ
  have key : τd = substAlgHomComp L hL τ := by
    refine ext_of_generatesOverPthPowers (Sum.elim x v) _ _ hsep (fun f => ?_) (fun j => ?_)
    · rw [substAlgHomComp_apply, constantCoeff_subst_of_constantCoeff_eq_zero L hL, h0, hτd]; exact hA.dbl_move h0 h0 f
    rw [hτd, substAlgHomComp_apply]
    rcases j with i | b
    · simp only [Sum.elim_inl]
      set s : σ →₀ ℕ := Finsupp.single i 1
      have hs : s ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
      have h1 : subst L (1 : MvPowerSeries σ K) = 1 := by
        rw [← substAlgHom_apply hLs, map_one]
      cases he : ε i
      · have hx : τ (x i) = monomial 0 (x i) + monomial s T := by
          rw [htr i, he, monomial_zero_eq_C_apply, C_mul_X_eq_monomial]; rfl
        have hR : subst L (τ (x i)) = monomial ((sumFinsuppEquiv _).symm (0, 0)) (x i) +
            monomial ((sumFinsuppEquiv _).symm (s, 0)) T + monomial ((sumFinsuppEquiv _).symm (0, s)) T := by
          rw [monomial_sumFinsuppEquiv_symm_zero_zero, monomial_sumFinsuppEquiv_symm_single_zero, monomial_sumFinsuppEquiv_symm_zero_single, htr i, he]
          simp [subst_mul hLs, subst_add hLs, subst_X hLs, subst_C, L, mixedFormalGroupLaw, he]; ring
        refine ext_sumFinsuppEquiv_symm fun a b => ?_
        rw [coeff_sumFinsuppEquiv_symm_compExpansion, hR, hx, coeff_monomial_zero_add_monomial b s hs, map_add, map_add, coeff_sumFinsuppEquiv_symm_monomial, coeff_sumFinsuppEquiv_symm_monomial,
          coeff_sumFinsuppEquiv_symm_monomial]
        by_cases hb0 : b = 0
        · subst hb0; rw [if_pos rfl, hx, coeff_monomial_zero_add_monomial a s hs]
          by_cases ha0 : a = 0
          · subst ha0; simp [Ne.symm hs]
          · by_cases has : a = s <;> simp [ha0, has, hs, Ne.symm hs]
        · by_cases hbs : b = s
          · subst hbs; rw [if_neg hb0, if_pos rfl, hT, coeff_C]
            by_cases ha0 : a = 0 <;> simp [ha0, hb0]
          · rw [if_neg hb0, if_neg hbs, map_zero, map_zero]; simp [hb0, hbs]
      · have hx : τ (x i) = monomial 0 (x i) + monomial s (x i * T) := by
          rw [htr i, he, monomial_zero_eq_C_apply, C_mul_X_eq_monomial, ← C_mul_X_eq_monomial, ← C_mul_X_eq_monomial]
          simp only [if_true, map_mul]; ring
        have hR : subst L (τ (x i)) = monomial ((sumFinsuppEquiv _).symm (0, 0)) (x i) +
            monomial ((sumFinsuppEquiv _).symm (s, 0)) (x i * T) + monomial ((sumFinsuppEquiv _).symm (0, s)) (x i * T) +
            monomial ((sumFinsuppEquiv _).symm (s, s)) (x i * T * T) := by
          rw [monomial_sumFinsuppEquiv_symm_zero_zero, monomial_sumFinsuppEquiv_symm_single_zero, monomial_sumFinsuppEquiv_symm_zero_single, monomial_sumFinsuppEquiv_symm_single_single, htr i, he]
          simp [subst_mul hLs, subst_add hLs, subst_X hLs, subst_C, L, mixedFormalGroupLaw, he, h1]; ring
        refine ext_sumFinsuppEquiv_symm fun a b => ?_
        rw [coeff_sumFinsuppEquiv_symm_compExpansion, hR, hx, coeff_monomial_zero_add_monomial b s hs, map_add, map_add, map_add, coeff_sumFinsuppEquiv_symm_monomial, coeff_sumFinsuppEquiv_symm_monomial,
          coeff_sumFinsuppEquiv_symm_monomial, coeff_sumFinsuppEquiv_symm_monomial]
        by_cases hb0 : b = 0
        · subst hb0; rw [if_pos rfl, hx, coeff_monomial_zero_add_monomial a s hs]
          by_cases ha0 : a = 0
          · subst ha0; simp [Ne.symm hs]
          · by_cases has : a = s <;> simp [ha0, has, hs, Ne.symm hs]
        · by_cases hbs : b = s
          · subst hbs; rw [if_neg hb0, if_pos rfl, map_mul, hT, coeff_mul_C, hx, coeff_monomial_zero_add_monomial a _ hs]
            by_cases ha0 : a = 0
            · subst ha0; simp [hb0, Ne.symm hs]
            · by_cases has : a = s <;> simp [ha0, has, hb0, hs, Ne.symm hs]
          · rw [if_neg hb0, if_neg hbs, map_zero, map_zero]; simp [hb0, hbs]
    · simp only [Sum.elim_inr, hv b, subst_C]
      refine ext_sumFinsuppEquiv_symm fun a b' => ?_
      rw [coeff_sumFinsuppEquiv_symm_compExpansion, ← monomial_sumFinsuppEquiv_symm_zero_zero, coeff_sumFinsuppEquiv_symm_monomial, hv b, coeff_C]
      by_cases hb : b' = 0
      · subst hb; rw [if_pos rfl, hv b, coeff_C]; simp
      · rw [if_neg hb, map_zero, map_zero]; simp [hb]
  intro f
  rw [← hτd, key, substAlgHomComp_apply]

section
variable {σ : Type}

theorem toFun_le_one_of_mem_bot (w : SeminormPoint k K) {c : K} (hc : c ∈ (⊥ : Subring K)) : w.v c ≤ 1 := by
  obtain ⟨n, rfl⟩ := Subring.mem_bot.1 hc
  have : ((n : ℤ) : K) = algebraMap k K (n : k) := by simp
  rw [this]; exact w.triv _

theorem mem_of_mem_bot (R : Subalgebra k K) {c : K} (hc : c ∈ (⊥ : Subring K)) : c ∈ R := by
  obtain ⟨n, rfl⟩ := Subring.mem_bot.1 hc
  have : ((n : ℤ) : K) = algebraMap k K (n : k) := by simp
  rw [this]; exact R.algebraMap_mem _

theorem mixedFormalGroupLaw_one_mem_coeffsInSubring (ε : σ → Bool) (i : σ) : mixedFormalGroupLaw ε (1 : K) i ∈ coeffsInSubring (⊥ : Subring K) (σ ⊕ σ) := by
  simp only [mixedFormalGroupLaw]
  refine Subring.add_mem _ (Subring.add_mem _ (X_mem_coeffsInSubring _ _) (X_mem_coeffsInSubring _ _)) ?_
  split_ifs
  · rw [map_one, one_mul]; exact Subring.mul_mem _ (X_mem_coeffsInSubring _ _) (X_mem_coeffsInSubring _ _)
  · exact Subring.zero_mem _

theorem degree_sumFinsuppEquiv_symm [Finite σ] (a b : σ →₀ ℕ) : ((sumFinsuppEquiv σ).symm (a, b)).degree = a.degree + b.degree := by
  classical
  have := Fintype.ofFinite σ
  rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fintype.sum_sum_type]
  simp

theorem coeff_subst_mixedFormalGroupLaw_le_weightedGaussNorm_max (w : SeminormPoint k K) {R : Subalgebra k K} (hw : w.HasCenterOn R) [Finite σ] (ε : σ → Bool)
    {F : MvPowerSeries σ K} (hF : HasCoeffsIn R F) {r r' : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hr0' : 0 ≤ r')
    (hr1' : r' ≤ 1) (a b : σ →₀ ℕ) :
    w.v (coeff ((sumFinsuppEquiv σ).symm (a, b)) (subst (mixedFormalGroupLaw ε (1 : K)) F)) * (r ^ a.degree * r' ^ b.degree) ≤
      weightedGaussNorm w.v (max r r') F := by
  classical
  have h := GaussNorms.isNonarchimedeanMulSeminorm_toFun hw
  set m := max r r' with hmdef
  have hm0 : 0 ≤ m := le_max_of_le_left hr0
  have hm1 : m ≤ 1 := max_le hr1 hr1'
  set d := (sumFinsuppEquiv σ).symm (a, b) with hd
  have hwt : r ^ a.degree * r' ^ b.degree ≤ m ^ d.degree := by
    rw [hd, degree_sumFinsuppEquiv_symm, pow_add]
    exact mul_le_mul (pow_le_pow_left₀ hr0 (le_max_left _ _) _) (pow_le_pow_left₀ hr0' (le_max_right _ _) _)
      (pow_nonneg hr0' _) (pow_nonneg hm0 _)
  have hA := weightedGaussNorm_nonneg h hF hm0 hm1
  have hs := hasSubst_of_constantCoeff_zero (constantCoeff_mixedFormalGroupLaw ε (1 : K))
  rcases (mul_nonneg (pow_nonneg hr0 a.degree) (pow_nonneg hr0' b.degree)).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]; exact hA
  rw [← le_div_iff₀ hpos, coeff_subst hs, finsum_eq_sum _ (coeff_subst_finite hs F d)]
  have hcb : ∀ e : σ →₀ ℕ, coeff d (e.prod fun s n => mixedFormalGroupLaw ε (1 : K) s ^ n) ∈ (⊥ : Subring K) :=
    fun e => prod_pow_mem_coeffsInSubring _ _ (mixedFormalGroupLaw_one_mem_coeffsInSubring ε) e d
  refine (GaussNorms.sum_mem_and_apply_sum_le h _ _ (div_nonneg hA hpos.le) (fun e _ => ?_) (fun e _ => ?_)).2
  · rw [smul_eq_mul]; exact R.mul_mem (hF e) (mem_of_mem_bot R (hcb e))
  · rw [smul_eq_mul, le_div_iff₀ hpos]
    by_cases hdeg : d.degree < e.degree
    · have : coeff d (e.prod fun s n => mixedFormalGroupLaw ε (1 : K) s ^ n) = 0 := coeffsVanishBelow_degree_prod_pow _ (constantCoeff_mixedFormalGroupLaw ε 1) e d hdeg
      rw [this, mul_zero, h.zero, zero_mul]; exact hA
    · rw [not_lt] at hdeg
      rw [h.mul _ (hF e) _ (mem_of_mem_bot R (hcb e))]
      calc w.v (coeff e F) * w.v (coeff d (e.prod fun s n => mixedFormalGroupLaw ε (1 : K) s ^ n)) *
            (r ^ a.degree * r' ^ b.degree) ≤ w.v (coeff e F) * 1 * m ^ e.degree :=
          mul_le_mul (mul_le_mul_of_nonneg_left (toFun_le_one_of_mem_bot w (hcb e)) (h.nonneg _))
            (hwt.trans (pow_le_pow_of_le_one hm0 hm1 hdeg)) hpos.le (by rw [mul_one]; exact h.nonneg _)
        _ ≤ weightedGaussNorm w.v m F := by rw [mul_one]; exact coeff_mul_pow_degree_le_weightedGaussNorm h hF hm0 hm1 e

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.WeightedGaussNorm

end MixedFormalGroupLaw

section IteratedWeightedGaussNorm

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.WeightedGaussNorm
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerSeriesHomExtension
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isUnitIn_of_le {R S : Subalgebra k K} (h : R ≤ S) {x : K} (hx : IsUnitIn R x) : IsUnitIn S x :=
  ⟨h hx.1, hx.2.1, h hx.2.2⟩

theorem hasCenter_of_dominates {η : SeminormPoint k K} {ξ R₀ : Subalgebra k K} (hc : η.HasCenterOn ξ) (hd : Dominates ξ R₀) :
    η.HasCenterOn R₀ := by
  refine ⟨hd.1.trans hc.1, fun f hf => ⟨(hc.2 f (hd.1 hf)).1, ?_⟩⟩
  rw [(hc.2 f (hd.1 hf)).2]
  constructor
  · intro hn hu
    exact hn (isUnitIn_of_le hd.1 hu)
  · intro hn hu
    have hmem : f ∈ nonUnitsIn R₀ := ⟨hf, hn⟩
    exact (hd.2 hmem).2 hu

theorem spanIn_mono {R S : Subalgebra k K} (h : R ≤ S) (T : Set K) : spanIn R T ⊆ spanIn S T := by
  intro x hx
  change x ∈ Submodule.span R T at hx
  change x ∈ Submodule.span S T
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact (Submodule.span S T).zero_mem
  | add _ _ _ _ ha hb => exact (Submodule.span S T).add_mem ha hb
  | smul a y _ hy =>
    have e : (a • y : K) = (⟨(a : K), h a.2⟩ : S) • y := by
      rw [Subalgebra.smul_def, Subalgebra.smul_def]
    rw [e]
    exact (Submodule.span S T).smul_mem _ hy

theorem spanIn_spanIn_of_le {R S : Subalgebra k K} (h : R ≤ S) (T : Set K) :
    spanIn S (spanIn R T) = spanIn S T := by
  apply Set.Subset.antisymm
  · have hle : Submodule.span S (spanIn R T) ≤ Submodule.span S T := by
      rw [Submodule.span_le]
      exact spanIn_mono h T
    exact hle
  · exact Submodule.span_mono (Submodule.subset_span (R := R))

section
variable {σ : Type} [Finite σ]

theorem toFun_le_weightedGaussNorm_of_mem {R : Subalgebra k K} {w : SeminormPoint k K} (hw : w.HasCenterOn R) {τ : K → MvPowerSeries σ K} (h0 : IsConstantCoeffSection τ)
    (hk : Preserves τ (R : Set K)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {g : K} (hg : g ∈ R) :
    w.v g ≤ weightedGaussNorm w.v r (τ g) := by
  have hle := coeff_mul_pow_degree_le_weightedGaussNorm (GaussNorms.isNonarchimedeanMulSeminorm_toFun hw) (hk g hg) hr0 hr1 0
  rwa [coeff_zero_eq_constantCoeff_apply, h0 g, map_zero, pow_zero, mul_one] at hle

theorem weightedGaussNorm_weightedGaussNorm_eq_max {R : Subalgebra k K} {w : SeminormPoint k K} (hw : w.HasCenterOn R) {τ : K → MvPowerSeries σ K} (h0 : IsConstantCoeffSection τ)
    (hk : Preserves τ (R : Set K)) (ε : σ → Bool) (grp : ∀ f, compExpansion τ τ f = subst (mixedFormalGroupLaw ε (1 : K)) (τ f))
    {r r' : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hr0' : 0 ≤ r') (hr1' : r' ≤ 1) {f : K} (hf : f ∈ R) :
    weightedGaussNorm (fun g => weightedGaussNorm w.v r (τ g)) r' (τ f) = weightedGaussNorm w.v (max r r') (τ f) := by
  have h := GaussNorms.isNonarchimedeanMulSeminorm_toFun hw
  have hm0 : 0 ≤ max r r' := le_max_of_le_left hr0
  have hm1 : max r r' ≤ 1 := max_le hr1 hr1'
  have hb : ∀ d, weightedGaussNorm w.v r (τ (coeff d (τ f))) * r' ^ d.degree ≤ 1 := fun d =>
    mul_le_one₀ (weightedGaussNorm_le_one h (hk _ (hk f hf d)) hr0 hr1) (pow_nonneg hr0' _) (pow_le_one₀ hr0' hr1')
  apply le_antisymm
  · apply weightedGaussNorm_le_of_forall_le
    intro d
    rcases (pow_nonneg hr0' d.degree).eq_or_lt with h0' | hpos
    · rw [← h0', mul_zero]
      exact weightedGaussNorm_nonneg h (hk f hf) hm0 hm1
    rw [← le_div_iff₀ hpos]
    apply weightedGaussNorm_le_of_forall_le
    intro d'
    rw [le_div_iff₀ hpos]
    have hsb := coeff_subst_mixedFormalGroupLaw_le_weightedGaussNorm_max w hw ε (hk f hf) hr0 hr1 hr0' hr1' d' d
    rw [← grp f, coeff_sumFinsuppEquiv_symm_compExpansion] at hsb
    rwa [mul_assoc]
  · apply weightedGaussNorm_le_of_forall_le
    intro e
    rcases le_total r r' with hrr | hrr
    · rw [max_eq_right hrr]
      calc w.v (coeff e (τ f)) * r' ^ e.degree ≤ weightedGaussNorm w.v r (τ (coeff e (τ f))) * r' ^ e.degree :=
            mul_le_mul_of_nonneg_right (toFun_le_weightedGaussNorm_of_mem hw h0 hk hr0 hr1 (hk f hf e)) (pow_nonneg hr0' _)
        _ ≤ _ := coeff_mul_pow_degree_le_weightedGaussNorm_of_bdd (ν := fun g => weightedGaussNorm w.v r (τ g)) (F := τ f) hb e
    · rw [max_eq_left hrr]
      calc w.v (coeff e (τ f)) * r ^ e.degree ≤ weightedGaussNorm w.v r (τ f) := coeff_mul_pow_degree_le_weightedGaussNorm h (hk f hf) hr0 hr1 e
        _ = weightedGaussNorm w.v r (τ (coeff 0 (τ f))) * r' ^ (0 : σ →₀ ℕ).degree := by
            rw [coeff_zero_eq_constantCoeff_apply, h0 f, map_zero, pow_zero, mul_one]
        _ ≤ _ := coeff_mul_pow_degree_le_weightedGaussNorm_of_bdd (ν := fun g => weightedGaussNorm w.v r (τ g)) (F := τ f) hb 0

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.WeightedGaussNorm

end IteratedWeightedGaussNorm

end IteratedWeightedGaussNorm

section LogDirections

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.WeightedGaussNorm
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def isLogDirection {r c d : ℕ} : Fin r ⊕ Fin c ⊕ Fin d → Bool := Sum.elim (fun _ => true) (fun _ => false)

theorem compExpansion_self_eq_subst_mixedFormalGroupLaw (hLogCoordIsPBasis : LogCharts.LogCoordIsPBasis k) (hA : PowerSeriesMapProperties k) {π : IdealSheaf k K} {R : Subalgebra k K} (hpt : IsPoint R)
    (c : LogCoordinates R (π R)) (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K)
    (h0 : ∀ f, constantCoeff (τ f) = f) (hτ : IsLogTaylorTranslation c 1 τ) :
    ∀ f, compExpansion τ τ f = subst (mixedFormalGroupLaw isLogDirection (1 : K)) (τ f) := by
  have hsep := (hLogCoordIsPBasis K π R hpt c).2
  refine compExpansion_eq_subst_mixedFormalGroupLaw hA τ h0 (Sum.elim (fun i => (c.e i : K)) (Sum.elim c.y c.W)) isLogDirection 1 (Empty.elim : Empty → K)
    (by rw [map_one, map_one]) ?_ ?_ (fun b => b.elim)
  · have e : Set.range (Sum.elim (Sum.elim (fun i => (c.e i : K)) (Sum.elim c.y c.W)) (Empty.elim : Empty → K)) =
        Set.range (Sum.elim (fun i => (c.e i : K)) (Sum.elim c.y c.W)) := by
      ext y; simp
    show IsPGenerating (⊤ : Subalgebra k K) _
    rw [e]; exact Desingularization.LogResolution.FFiniteRings.PDegree.isPGenerating_top_of_pBasis c.dim.1 _ hsep
  · intro i
    rcases i with i | i | i
    · simp only [isLogDirection, Sum.elim_inl, if_true]; exact hτ.1 i
    · simp only [isLogDirection, Sum.elim_inr, Sum.elim_inl, Bool.false_eq_true, if_false]; exact hτ.2.1 i
    · simp only [isLogDirection, Sum.elim_inr, Bool.false_eq_true, if_false]; exact hτ.2.2 i

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.WeightedGaussNorm

end LogDirections

section GaussPointOfBall

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.WeightedGaussNorm
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem existsGaussPointOfBall_of_familyHypotheses (L : CommutativeAlgebraHypotheses k) (FC : FamilyHypotheses k) (T : DerivNormAndBallSupViaTaylor k) (D : LogOrderNumericalProperties k) : ExistsGaussPointOfBall k := by
  intro K _ _ j F s hPP hs w hw R hCn hGood r hr0 hr1
  classical
  set W := normalizedBlowup F.X s with hWdef
  have hWm : F.IsNormalizedBlowup W := ⟨s, hs, rfl⟩
  obtain ⟨hWv, -, hMod, hπW, -, hiff⟩ := L.model.var hWm
  have hWo : IsOpenIn W W := ⟨subset_rfl, fun R hR => L.var.pt hWv hR⟩
  have hRW : R ∈ W := hCn.1
  have hwR : w.HasCenterOn R := hCn.2
  obtain ⟨A, hA, hRA, hAW⟩ := L.var.pt hWv hRW
  have hRpt : IsPoint R := ⟨A, hA, hRA⟩
  obtain ⟨hRloc, -, -, hRN, -⟩ := L.base.pt hRpt
  let c := Classical.choice hGood
  obtain ⟨τ, h0, hτ, hk'⟩ := (L.taylorPt K _ R hRpt c).1 1
  have hk : Preserves τ (R : Set K) := hk' R.one_mem
  have hgrp := compExpansion_self_eq_subst_mixedFormalGroupLaw L.sepBasis FC.seriesExpansion_exists hRpt c τ h0 hτ
  set ν : K → ℝ := fun g => weightedGaussNorm w.v r (τ g) with hνdef
  have hSNw : IsNonarchimedeanMulSeminorm R w.v := FC.gauss.isNonarchimedeanMulSeminorm_of_hasCenter hwR
  have hSN : IsNonarchimedeanMulSeminorm R ν := by
    rcases hr1.lt_or_eq with hlt | heq
    · exact isNonarchimedeanMulSeminorm_weightedGaussNorm_comp τ hSNw hk hr0 hlt
    · have := FC.gauss.isNonarchimedeanMulSeminorm_gaussNorm_comp τ hRN hSNw hk
      have e : ν = fun f => Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.gaussNorm w.v (τ f) := by funext f; rw [hνdef, heq]; exact weightedGaussNorm_one_eq_gaussNorm _
      rw [e]; exact this
  obtain ⟨η, hηR, hηv, ξ, hξR, hηξ, hU⟩ := FC.gauss.exists_pt hSN
  obtain ⟨hξW, hRξ⟩ := (L.var.gen hWv hRW).1 hξR
  obtain ⟨hηW, hRη⟩ := (L.var.gen hWv hRW).1 hηR
  have hξgood : IsLogRegular (pullback F.X F.π) ξ := by
    obtain ⟨hopen, -⟩ := L.localResolutionHypotheses.go K j F W hWm
    obtain ⟨A', -, hRA', hA'⟩ := hopen.2 R ⟨hRW, hGood⟩
    exact (hA' (L.base.trans hRA' hξR)).2
  have hνge : ∀ g ∈ R, w.v g ≤ ν g := fun g hg => toFun_le_weightedGaussNorm_of_mem hwR h0 hk hr0 hr1 hg
  have hπR : pullback F.X F.π R ⊆ R := (L.idls.at_pt hWo hπW.1 hRW).1
  have hwRW : w.R ∈ W := ((hiff w.R).2 ⟨hw.1, hw.2.1⟩).1
  have h1w : (1 : K) ∈ pullback F.X F.π w.R := ((hiff w.R).2 ⟨hw.1, hw.2.1⟩).2
  have hexp : ∃ p ∈ pullback F.X F.π R, w.v p ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hsub : pullback F.X F.π R ⊆ nonUnitsIn w.R := fun p hp =>
      ⟨hwR.1 (hπR hp), (w.supp p (hwR.1 (hπR hp))).1 (hcon p hp)⟩
    rw [L.idls.gen hWv hπW.1 hRW hwRW hwR.1] at h1w
    have h1n : (1 : K) ∈ spanIn w.R (nonUnitsIn w.R) := Submodule.span_mono hsub h1w
    rw [L.base.nonU_add (L.valuation_point.loc w)] at h1n
    exact h1n.2 ⟨w.R.one_mem, one_ne_zero, by simp [w.R.one_mem]⟩
  obtain ⟨p, hpπ, hpv⟩ := hexp
  have hpR : p ∈ R := hπR hpπ
  have hηp : IsUnitIn η.R p := by
    have hpη : p ∈ η.R := hRη hpR
    by_contra hn
    have h0' := (η.supp p hpη).2 hn
    rw [hηv p hpR] at h0'
    exact hpv (le_antisymm (h0' ▸ hνge p hpR) (w.nonneg p))
  have h1η : (1 : K) ∈ pullback F.X F.π η.R := by
    rw [L.idls.gen hWv hπW.1 hRW hηW hRη]
    have hp' : p ∈ spanIn η.R (pullback F.X F.π R) := Submodule.subset_span hpπ
    have h2 := (Submodule.span η.R (pullback F.X F.π R)).smul_mem ⟨p⁻¹, hηp.2.2⟩ hp'
    rw [Subalgebra.smul_def] at h2
    rw [smul_eq_mul, inv_mul_cancel₀ hηp.2.1] at h2
    exact h2
  obtain ⟨R₀, hR₀X, hdom₀⟩ := hMod.1 ξ hξW
  have hηtube : η ∈ F.tube F.X := ⟨((hiff η.R).1 ⟨hηW, h1η⟩).1, ((hiff η.R).1 ⟨hηW, h1η⟩).2, R₀, hR₀X,
    Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.WeightedGaussNorm.hasCenter_of_dominates hηξ hdom₀⟩
  have hCnη : IsCenterOnBlowup F s η ξ := ⟨hξW, hηξ⟩
  have hξeq : r < 1 → ξ = R := by
    intro hlt
    have hkey : ∀ f ∈ R, ν f = 1 → w.v f = 1 := by
      intro f hf h1
      obtain ⟨d₀, hd₀⟩ := exists_weightedGaussNorm_eq_coeff_mul_pow hSNw (hk f hf) hr0 hlt
      by_cases hd : d₀ = 0
      · subst hd
        rw [← h1]
        show w.v f = weightedGaussNorm w.v r (τ f)
        rw [hd₀, coeff_zero_eq_constantCoeff_apply, h0 f, map_zero, pow_zero, mul_one]
      · exfalso
        have hdeg : 1 ≤ d₀.degree :=
          Nat.one_le_iff_ne_zero.2 (fun h => hd ((Finsupp.degree_eq_zero_iff d₀).1 h))
        have hle : ν f ≤ r := by
          show weightedGaussNorm w.v r (τ f) ≤ r
          rw [hd₀]
          exact (coeff_mul_pow_degree_le_pow_degree hSNw (hk f hf) hr0 d₀).trans (by simpa using pow_le_pow_of_le_one hr0 hlt.le hdeg)
        linarith
    have hdom : Dominates ξ R := by
      refine ⟨hRξ, fun f hf => ⟨hRξ hf.1, fun hu => ?_⟩⟩
      have h1 := hkey f hf.1 ((hU f hf.1).1 hu)
      have h2 := ((hwR.2 f hf.1).2).2 hf.2
      linarith
    exact (L.var.dom_eq hWv hRW hξW (L.valuation_point.cen_loc hηξ) hdom ⟨le_rfl, subset_rfl⟩).symm
  have hSNη : IsNonarchimedeanMulSeminorm ξ η.v := FC.gauss.isNonarchimedeanMulSeminorm_of_hasCenter hηξ
  have hsg : ∀ f ∈ R, ∀ r', 0 ≤ r' → r' ≤ 1 → weightedGaussNorm η.v r' (τ f) = weightedGaussNorm w.v (max r r') (τ f) := by
    intro f hf r' hr0' hr1'
    rw [← weightedGaussNorm_weightedGaussNorm_eq_max hwR h0 hk isLogDirection hgrp hr0 hr1 hr0' hr1' hf]
    unfold weightedGaussNorm; congr 1; funext d; rw [hηv _ (hk f hf d)]; rfl
  refine ⟨η, hηtube, ξ, hCnη, hRξ, hξgood, hξeq, ?_, fun J hJ => ?_⟩
  · intro m hm
    have hmR : m ∈ R := hm.1
    rw [hηv m hmR]
    refine le_antisymm ?_ (hνge m hmR)
    show weightedGaussNorm w.v r (τ m) ≤ w.v m
    have hcm := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.MonomialCoefficients.hasCoeffsIn_spanIn_of_mem_monomials FC.seriesExpansion_exists L.monoUnit hRpt c τ h0 hτ hk hm
    apply weightedGaussNorm_le_of_forall_le; intro d
    have hspan := (FC.gauss.span_le hSNw (Set.singleton_subset_iff.2 hmR) (w.nonneg m)
      (fun x hx => by rw [Set.mem_singleton_iff.1 hx])).1 _ (hcm d)
    calc w.v (coeff d (τ m)) * r ^ d.degree ≤ w.v m * 1 :=
          mul_le_mul hspan (pow_le_one₀ hr0 hr1) (pow_nonneg hr0 _) (w.nonneg m)
      _ = w.v m := mul_one _
  have hJW : F.IsAdmissibleIdeal W (pullback F.X J) := L.model.pullbackIdealQuasiCoherent K j F W W J hWm hWo hJ
  obtain ⟨hJR, -, T0, hT0f, ⟨g0, hg0T, -⟩, hT0⟩ := L.idls.at_pt hWo hJW.1 hRW
  have hJξ : pullback F.X J ξ = spanIn ξ (pullback F.X J R) := L.idls.gen hWv hJW.1 hRW hξW hRξ
  have hT0R : T0 ⊆ pullback F.X J R := fun x hx => by rw [hT0]; exact Submodule.subset_span hx
  have hTay := fun ρ (hρ0 : (0 : ℝ) ≤ ρ) (hρ1 : ρ ≤ 1) => (T K j F s J hs hJ w hw R hCn c τ h0 hτ).2 ρ hρ0 hρ1
  have hnorm : idealNorm F.X J η = ballSup F s J r w := by
    rw [← L.valuation_point.norm_pull F.var hWv hMod.1 hJ.1 ⟨ξ, hξW, hηξ⟩]
    have hξT : pullback F.X J ξ = spanIn ξ T0 := by rw [hJξ, hT0, spanIn_spanIn_of_le hRξ]
    obtain ⟨⟨g, hgT, hg⟩, hle⟩ := L.valuation_point.norm hWv hξW hηξ hT0f ⟨g0, hg0T⟩
      (fun x hx => hRξ (hJR (hT0R hx))) hξT
    apply le_antisymm
    · rw [hg, hηv g (hJR (hT0R hgT))]
      exact weightedGaussNorm_le_of_forall_le ((hTay r hr0 hr1).1 g (hT0R hgT))
    · obtain ⟨f0, hf0, d0, hd0⟩ := (hTay r hr0 hr1).2
      rw [← hd0]
      calc w.v (coeff d0 (τ f0)) * r ^ d0.degree ≤ ν f0 := coeff_mul_pow_degree_le_weightedGaussNorm hSNw (hk f0 (hJR hf0)) hr0 hr1 d0
        _ = η.v f0 := (hηv f0 (hJR hf0)).symm
        _ ≤ _ := hle f0 (by rw [hJξ]; exact Submodule.subset_span hf0)
  refine ⟨hnorm, fun r' hr0' hr1' => ?_⟩
  have hm0 : 0 ≤ max r r' := le_max_of_le_left hr0
  have hm1 : max r r' ≤ 1 := max_le hr1 hr1'
  rcases hr1.lt_or_eq with hlt | heq
  · have hCnηR : IsCenterOnBlowup F s η R := hξeq hlt ▸ hCnη
    have hTayη := fun ρ (hρ0 : (0 : ℝ) ≤ ρ) (hρ1 : ρ ≤ 1) =>
      (T K j F s J hs hJ η hηtube R hCnηR c τ h0 hτ).2 ρ hρ0 hρ1
    apply le_antisymm
    · obtain ⟨f0, hf0, d0, hd0⟩ := (hTayη r' hr0' hr1').2
      rw [← hd0]
      calc η.v (coeff d0 (τ f0)) * r' ^ d0.degree ≤ weightedGaussNorm η.v r' (τ f0) :=
            coeff_mul_pow_degree_le_weightedGaussNorm (FC.gauss.isNonarchimedeanMulSeminorm_of_hasCenter hCnηR.2) (hk f0 (hJR hf0)) hr0' hr1' d0
        _ = weightedGaussNorm w.v (max r r') (τ f0) := hsg f0 (hJR hf0) r' hr0' hr1'
        _ ≤ _ := weightedGaussNorm_le_of_forall_le ((hTay _ hm0 hm1).1 f0 hf0)
    · obtain ⟨f0, hf0, d0, hd0⟩ := (hTay _ hm0 hm1).2
      rw [← hd0]
      calc w.v (coeff d0 (τ f0)) * (max r r') ^ d0.degree ≤ weightedGaussNorm w.v (max r r') (τ f0) :=
            coeff_mul_pow_degree_le_weightedGaussNorm hSNw (hk f0 (hJR hf0)) hm0 hm1 d0
        _ = weightedGaussNorm η.v r' (τ f0) := (hsg f0 (hJR hf0) r' hr0' hr1').symm
        _ ≤ _ := weightedGaussNorm_le_of_forall_le ((hTayη r' hr0' hr1').1 f0 hf0)
  · have hGdη : IsLogRegularAtCenter F s η := ⟨ξ, hCnη, hξgood⟩
    obtain ⟨-, -, -, -, -, hB0, -, hmono, -⟩ := (D K j F s J hs hJ η hηtube).2 hGdη
    rw [heq, max_eq_left hr1']
    obtain ⟨S, hSf, hSA, -, hSgen⟩ := hπW.1 A hA hAW
    obtain ⟨s₀, hs₀A, hs₀U, a₀, hlog⟩ := L.goodChart K _ A R hA hRA ⟨S, hSf, hSA, hSgen⟩ c
    have haway := L.base.away_chart hA hs₀A hs₀U.2.1
    have hRaway : R ∈ spec (localizationAway A s₀) := by rw [haway.2]; exact ⟨hRA, hs₀U⟩
    have hξaway := L.base.trans hRaway hξR
    have hξpt : IsPoint ξ := ⟨localizationAway A s₀, haway.1, hξaway⟩
    obtain ⟨-, -, -, hξN, -⟩ := L.base.pt hξpt
    obtain ⟨c', -, -, -, -, -, hrep⟩ := L.chartGood K _ (localizationAway A s₀) c.r c.c c.d c.e c.Q c.y c.W a₀ hlog ξ hξaway
    obtain ⟨τ', h0', hτ', hk''⟩ := (L.taylorPt K _ ξ hξpt c').1 1
    have hk2 : Preserves τ' (ξ : Set K) := hk'' ξ.one_mem
    obtain ⟨cc, hccR, hcc⟩ := hrep τ τ' ⟨h0, hτ.1, hτ.2.1, hτ.2.2⟩ ⟨h0', hτ'.1, hτ'.2.1, hτ'.2.2⟩
    have hz : HasCoeffsIn (ξ : Set K) (0 : MvPowerSeries (Fin c'.r ⊕ Fin c'.c ⊕ Fin c'.d) K) := fun d => by
      rw [map_zero]; exact ξ.zero_mem
    obtain ⟨cc', hcc'R, hcc'⟩ := (L.reparam K ξ η hηξ cc 0 hccR.1 hz).2.2 hccR
    have hkξ : Preserves τ (ξ : Set K) := FC.keep.kloc τ h0 hk (L.base.spec_iff.1 hξR).2
    have hτ'eq : ∀ f ∈ ξ, τ' f = subst cc' (τ f) := by
      intro f hf; rw [hcc f]; exact (hcc' _ (hk2 f hf)).symm
    have hJξsub : pullback F.X J ξ ⊆ ξ := (L.idls.at_pt hWo hJW.1 hξW).1
    obtain ⟨f₁, hf₁, d₁, hd₁⟩ := (T K j F s J hs hJ w hw R hCn c τ h0 hτ).2 1 zero_le_one le_rfl |>.2
    have hBnn : 0 ≤ ballSup F s J 1 w := by rw [← hd₁]; exact coeff_mul_pow_degree_nonneg hSNw zero_le_one _ _
    have hgen : ∀ g ∈ pullback F.X J R, Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.gaussNorm η.v (τ g) ≤ ballSup F s J 1 w := by
      intro g hg
      have e1 : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.gaussNorm η.v (τ g) = weightedGaussNorm w.v (max r 1) (τ g) := by
        rw [← hsg g (hJR hg) 1 zero_le_one le_rfl]; exact (weightedGaussNorm_one_eq_gaussNorm _).symm
      rw [e1, heq, max_self]
      exact weightedGaussNorm_le_of_forall_le ((hTay 1 zero_le_one le_rfl).1 g hg)
    have hSNg := FC.gauss.isNonarchimedeanMulSeminorm_gaussNorm_comp τ hξN hSNη hkξ
    have hall : ∀ f ∈ pullback F.X J ξ, Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.gaussNorm η.v (τ f) ≤ ballSup F s J 1 w := by
      rw [hJξ]
      exact (FC.gauss.span_le hSNg (fun x hx => hRξ (hJR hx)) hBnn hgen).1
    have hup : ballSup F s J 1 η ≤ ballSup F s J 1 w := by
      obtain ⟨f₂, hf₂, d₂, hd₂⟩ := (T K j F s J hs hJ η hηtube ξ hCnη c' τ' h0' hτ').2 1 zero_le_one le_rfl |>.2
      rw [← hd₂, one_pow, mul_one]
      have hf₂ξ := hJξsub hf₂
      calc η.v (coeff d₂ (τ' f₂)) ≤ Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.gaussNorm η.v (τ' f₂) := (FC.gauss.le_gaussNorm hSNη (hk2 f₂ hf₂ξ)).1 d₂
        _ = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm η (subst cc' (τ f₂)) := by rw [hτ'eq f₂ hf₂ξ]; rfl
        _ ≤ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm η (τ f₂) := (L.reparam K ξ η hηξ cc' (τ f₂) hcc'R.1 (hkξ f₂ hf₂ξ)).1
        _ = Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.gaussNorm η.v (τ f₂) := rfl
        _ ≤ _ := hall f₂ hf₂
    apply le_antisymm
    · exact (hmono r' 1 hr0' hr1' le_rfl).trans hup
    · calc ballSup F s J 1 w = idealNorm F.X J η := by rw [hnorm, heq]
        _ = ballSup F s J 0 η := hB0.symm
        _ ≤ ballSup F s J r' η := hmono 0 r' le_rfl hr0' hr1'

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending

end GaussPointOfBall
