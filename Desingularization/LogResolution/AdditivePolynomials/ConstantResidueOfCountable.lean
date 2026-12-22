module

public import Desingularization.LogResolution.AdditivePolynomials.AffinoidGenerationOfDecomposition

@[expose] public section

section IntegralReduction

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.AffinoidGeneration
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E]

lemma mem_valuationSubring_iff_norm_le_one {x : E} : x ∈ (NormedField.valuation (K := E)).valuationSubring ↔ ‖x‖ ≤ 1 := by
  rw [Valuation.mem_valuationSubring_iff, NormedField.valuation_apply, ← NNReal.coe_le_coe,
    coe_nnnorm, NNReal.coe_one]

lemma isReduction_map_residue {σ : Type} (G : MvPolynomial σ (NormedField.valuation (K := E)).valuationSubring) :
    Desingularization.NonarchimedeanAnalysis.IsReduction ((MvPolynomial.map (algebraMap _ E) G : MvPolynomial σ E) : MvPowerSeries σ E)
      (MvPolynomial.map (IsLocalRing.residue _) G) := fun I =>
  ⟨G.coeff I, by simp [MvPolynomial.coeff_coe, MvPolynomial.coeff_map], by
    simp [MvPolynomial.coeff_map]⟩

end

variable {P : Type u} [NormedField P] [IsUltrametricDist P]

theorem isIntegral_X_of_monic_eval_eq_zero [CompleteSpace P] {K' : Subfield P} {AA CC : Subring P} {M : ℕ} {x : Fin M → P}
    (haff : IsAffinoidGenerated K' AA x) (hCA : ∀ y ∈ CC, y ∈ AA)
    (I : Ideal (MvPolynomial (Fin M) (Desingularization.NonarchimedeanAnalysis.NormResidueField K')))
    (I_eq : ∀ Gb, Gb ∈ I ↔ ∃ G : MvPolynomial (Fin M) K', Desingularization.NonarchimedeanAnalysis.IsReduction (G : MvPowerSeries (Fin M) K') Gb ∧
      ‖evalCoeffField K' x G‖ < 1)
    (Cb : Subalgebra (Desingularization.NonarchimedeanAnalysis.NormResidueField K') (MvPolynomial (Fin M) (Desingularization.NonarchimedeanAnalysis.NormResidueField K')))
    (Cb_eq : ∀ Gb, Gb ∈ Cb ↔ ∃ G : MvPolynomial (Fin M) K', Desingularization.NonarchimedeanAnalysis.IsReduction (G : MvPowerSeries (Fin M) K') Gb ∧
      ∃ y ∈ CC, ‖evalCoeffField K' x G - y‖ < 1)
    (a : Fin M) (f : Polynomial P) (hmon : f.Monic) (hcoef : ∀ i, f.coeff i ∈ CC ∧ ‖f.coeff i‖ ≤ 1)
    (hroot : f.eval (x a) = 0) :
    IsIntegral Cb (MvPolynomial.X a : MvPolynomial (Fin M) (Desingularization.NonarchimedeanAnalysis.NormResidueField K')) := by
  classical
  set Ov := (NormedField.valuation (K := K')).valuationSubring
  have hIC : ∀ Gb ∈ I, Gb ∈ Cb := fun Gb h => by
    obtain ⟨G, hR, hn⟩ := (I_eq Gb).1 h
    exact (Cb_eq Gb).2 ⟨G, hR, 0, CC.zero_mem, by simpa using hn⟩
  have happ : ∀ i : ℕ, ∃ (F : Finset (Fin M →₀ ℕ)) (c : (Fin M →₀ ℕ) → P),
      (∀ K, c K ∈ K' ∧ ‖c K‖ ≤ ‖f.coeff i‖) ∧ ‖f.coeff i - ∑ K ∈ F, c K * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval x K‖ ≤ 1 / 2 :=
    fun i => Desingularization.LogResolution.AnalyticFrames.ResidueActionPolynomial.exists_norm_sub_sum_monomialEval_le K' AA x haff _ (hCA _ (hcoef i).1) (1 / 2) (by norm_num)
  choose F c hc hap using happ
  let Go : ℕ → MvPolynomial (Fin M) Ov := fun i => ∑ K ∈ F i,
    MvPolynomial.monomial K ⟨⟨c i K, (hc i K).1⟩, mem_valuationSubring_iff_norm_le_one.2 ((hc i K).2.trans (hcoef i).2)⟩
  let ev : MvPolynomial (Fin M) Ov → P := fun G => evalCoeffField K' x (MvPolynomial.map (algebraMap Ov K') G)
  have hev : ∀ i, ev (Go i) = ∑ K ∈ F i, c i K * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval x K := by
    intro i
    simp only [ev, evalCoeffField, Go, map_sum, MvPolynomial.map_monomial, MvPolynomial.eval₂_sum,
      MvPolynomial.eval₂_monomial]
    rfl
  have hGbC : ∀ i, MvPolynomial.map (IsLocalRing.residue Ov) (Go i) ∈ Cb := fun i =>
    (Cb_eq _).2 ⟨_, isReduction_map_residue (Go i), f.coeff i, (hcoef i).1, by
      show ‖ev (Go i) - f.coeff i‖ < 1
      rw [hev, norm_sub_rev]; exact lt_of_le_of_lt (hap i) (by norm_num)⟩
  set d := f.natDegree with hd
  have hfe : f.eval (x a) = x a ^ d + ∑ i ∈ Finset.range d, f.coeff i * x a ^ i := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hmon.coeff_natDegree, one_mul, add_comm]
  have hd1 : d ≠ 0 := by
    intro h0
    have h1 := hfe
    rw [hroot, h0] at h1
    simp at h1
  let Ho : MvPolynomial (Fin M) Ov :=
    MvPolynomial.X a ^ d + ∑ i ∈ Finset.range d, Go i * MvPolynomial.X a ^ i
  have hevH : ev Ho = x a ^ d + ∑ i ∈ Finset.range d, ev (Go i) * x a ^ i := by
    simp only [ev, evalCoeffField, Ho, map_add, map_pow, map_sum, map_mul, MvPolynomial.map_X,
      MvPolynomial.eval₂_add, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X, MvPolynomial.eval₂_sum,
      MvPolynomial.eval₂_mul]
  have hHn : ‖ev Ho‖ < 1 := by
    have h0 := hfe
    rw [hroot] at h0
    have : ev Ho = ∑ i ∈ Finset.range d, (ev (Go i) - f.coeff i) * x a ^ i := by
      rw [hevH]
      simp only [sub_mul, Finset.sum_sub_distrib]
      linear_combination (-1 : P) * h0
    rw [this]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (by norm_num : (0 : ℝ) ≤ 1 / 2) fun i _ => ?_) (by norm_num)
    rw [norm_mul, norm_pow]
    have hx1 : ‖x a‖ ≤ 1 := (haff.1 a).2
    refine (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx1)).trans ?_
    rw [hev, norm_sub_rev]; exact hap i
  have hHI : MvPolynomial.map (IsLocalRing.residue Ov) Ho ∈ I := (I_eq _).2 ⟨_, isReduction_map_residue Ho, hHn⟩
  let gb : ℕ → Cb := fun i => ⟨_, hGbC i⟩
  let hb : Cb := ⟨_, hIC _ hHI⟩
  let p : Polynomial Cb := Polynomial.X ^ d +
    (∑ i ∈ Finset.range d, Polynomial.C (gb i) * Polynomial.X ^ i - Polynomial.C hb)
  refine ⟨p, Polynomial.monic_X_pow_add ?_, ?_⟩
  · rw [Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    simp only [Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C]
    rw [Finset.sum_eq_zero fun i hi => if_neg (by have := Finset.mem_range.1 hi; omega),
      if_neg (by omega), sub_zero]
  · simp only [p, Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow,
      Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C]
    have hal : ∀ z : Cb, algebraMap Cb (MvPolynomial (Fin M) (Desingularization.NonarchimedeanAnalysis.NormResidueField K')) z = z := fun z => rfl
    simp only [hal, gb, hb, Ho, map_add, map_pow, map_sum, map_mul, MvPolynomial.map_X]
    ring

end Desingularization.LogResolution.AnalyticFrames.AffinoidGeneration

end IntegralReduction

section GoodPointExtension

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.AffinoidGeneration
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma norm_le_one_of_pow_add_sum_eq_zero {u : P} {d : ℕ} {c : ℕ → P} (hc : ∀ i, ‖c i‖ ≤ 1)
    (h : u ^ d + ∑ i ∈ Finset.range d, c i * u ^ i = 0) : ‖u‖ ≤ 1 := by
  by_contra h1
  push Not at h1
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd; simp at h
  have hs : ‖∑ i ∈ Finset.range d, c i * u ^ i‖ ≤ ‖u‖ ^ (d - 1) :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi => by
      rw [norm_mul, norm_pow]
      have hi' : i ≤ d - 1 := by have := Finset.mem_range.1 hi; omega
      calc ‖c i‖ * ‖u‖ ^ i ≤ 1 * ‖u‖ ^ i := mul_le_mul_of_nonneg_right (hc i) (by positivity)
        _ = ‖u‖ ^ i := one_mul _
        _ ≤ ‖u‖ ^ (d - 1) := pow_le_pow_right₀ h1.le hi'
  have heq : u ^ d = -∑ i ∈ Finset.range d, c i * u ^ i := eq_neg_of_add_eq_zero_left h
  have h2 : ‖u‖ ^ d ≤ ‖u‖ ^ (d - 1) := by rw [← norm_pow, heq, norm_neg]; exact hs
  have h3 : ‖u‖ ^ (d - 1) < ‖u‖ ^ d := pow_lt_pow_right₀ h1 (by omega)
  linarith

lemma pow_natDegree_add_sum_eq_zero_of_monic {f : Polynomial P} (hmon : f.Monic) {u : P} (hroot : f.eval u = 0) :
    u ^ f.natDegree + ∑ i ∈ Finset.range f.natDegree, f.coeff i * u ^ i = 0 := by
  rw [← hroot, Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hmon.coeff_natDegree, one_mul,
    add_comm]

section
variable [IsAlgClosed P] {K' : Subfield P} {AA CC : Subring P} (hle : CC ≤ AA)
  (ι : K' →+* P) (hιC : ∀ g, ι g ∈ CC) {cι : ℝ} (hcι : cι < 1) (hι : ∀ g : K', ‖ι g - g‖ ≤ cι * ‖g‖)
include hle hιC hcι hι

theorem exists_extension_isGoodPoint {M D : ℕ} (x : Fin M → P) (hxA : ∀ a, x a ∈ AA)
    (hint : ∀ a, ∃ f : Polynomial P, f.Monic ∧ (∀ i, f.coeff i ∈ CC ∧ ‖f.coeff i‖ ≤ 1) ∧
      f.eval (x a) = 0)
    (hdecA : ∀ z ∈ AA, ∃ t : Fin (D ^ M) → P, (∀ J, t J ∈ CC ∧ ‖t J‖ ≤ ‖z‖) ∧
      z = ∑ J, t J * monomialBasis D x J)
    (xg : CC →+* P) (hg : IsGoodPoint ι.fieldRange CC xg) :
    ∃ x' : AA →+* P, IsGoodPoint K' AA x' ∧ ∀ y : CC, x' ⟨y, hle y.2⟩ = xg y := by
  classical
  let φ : CC →+* AA := Subring.inclusion hle
  have hφinj : Function.Injective φ := Subring.inclusion_injective hle
  choose f hmon hcoef hroot using hint
  let xA : Fin M → AA := fun a => ⟨x a, hxA a⟩
  let cA : Fin M → ℕ → CC := fun a i => ⟨(f a).coeff i, (hcoef a i).1⟩
  have heqA : ∀ a, xA a ^ (f a).natDegree +
      ∑ i ∈ Finset.range (f a).natDegree, φ (cA a i) * xA a ^ i = 0 := fun a => by
    apply Subtype.ext
    have := pow_natDegree_add_sum_eq_zero_of_monic (hmon a) (hroot a)
    simpa [xA, cA, φ] using this
  have hdecA' : ∀ z : AA, ∃ t : Fin (D ^ M) → CC, (∀ J, ‖(t J : P)‖ ≤ ‖(z : P)‖) ∧
      z = ∑ J, φ (t J) * ∏ b, xA b ^ ((finFunctionFinEquiv.symm J) b : ℕ) := fun z => by
    obtain ⟨t, ht, hz⟩ := hdecA z z.2
    refine ⟨fun J => ⟨t J, (ht J).1⟩, fun J => (ht J).2, Subtype.ext ?_⟩
    simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, SubmonoidClass.coe_finsetProd,
      SubmonoidClass.coe_pow]
    exact hz
  have hφint : φ.IsIntegral := by
    letI := φ.toAlgebra
    intro z
    obtain ⟨t, -, hz⟩ := hdecA' z
    have hxi : ∀ a, IsIntegral CC (xA a) := fun a => by
      refine ⟨Polynomial.X ^ (f a).natDegree +
        ∑ i ∈ Finset.range (f a).natDegree, Polynomial.C (cA a i) * Polynomial.X ^ i,
        Polynomial.monic_X_pow_add ?_, ?_⟩
      · rw [Polynomial.degree_lt_iff_coeff_zero]
        intro m hm
        simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
        exact Finset.sum_eq_zero fun i hi => if_neg (by have := Finset.mem_range.1 hi; omega)
      · simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum,
          Polynomial.eval₂_mul, Polynomial.eval₂_C]
        exact heqA a
    show IsIntegral CC z
    rw [hz]
    refine IsIntegral.sum _ fun J _ => IsIntegral.mul isIntegral_algebraMap ?_
    exact IsIntegral.prod _ fun b _ => (hxi b).pow _
  obtain ⟨g, hgφ⟩ := exists_ringHom_comp_eq_of_isIntegral φ hφinj hφint xg
  have hgC : ∀ y : CC, g ⟨y, hle y.2⟩ = xg y := fun y => RingHom.congr_fun hgφ y
  have hgC' : ∀ y : CC, g (φ y) = xg y := fun y => RingHom.congr_fun hgφ y
  have hgx : ∀ a, ‖g (xA a)‖ ≤ 1 := fun a => by
    refine norm_le_one_of_pow_add_sum_eq_zero (d := (f a).natDegree) (c := fun i => xg (cA a i))
      (fun i => (hg.1 _).trans (hcoef a i).2) ?_
    have := congrArg g (heqA a)
    simpa [map_add, map_sum, map_mul, map_pow, hgC'] using this
  have hbd : ∀ z : AA, ‖g z‖ ≤ ‖(z : P)‖ := fun z => by
    obtain ⟨t, ht, hz⟩ := hdecA' z
    nth_rw 1 [hz]
    rw [map_sum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun J _ => ?_
    rw [map_mul, map_prod, norm_mul, norm_prod, hgC']
    have hp : ∏ b, ‖g (xA b ^ ((finFunctionFinEquiv.symm J) b : ℕ))‖ ≤ 1 :=
      Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun b _ => by
        rw [map_pow, norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hgx b)
    calc ‖xg (t J)‖ * ∏ b, ‖g (xA b ^ ((finFunctionFinEquiv.symm J) b : ℕ))‖ ≤ ‖xg (t J)‖ :=
          mul_le_of_le_one_right (norm_nonneg _) hp
      _ ≤ ‖((t J : CC) : P)‖ := hg.1 _
      _ ≤ ‖(z : P)‖ := ht J
  refine ⟨g, ⟨hbd, ?_⟩, hgC⟩
  obtain ⟨c, hc1, hcm⟩ := hg.2
  refine ⟨max cι c, max_lt hcι hc1, fun z hz => ?_⟩
  let gz : K' := ⟨z, hz⟩
  let iA : AA := ⟨ι gz, hle (hιC gz)⟩
  let iC : CC := ⟨ι gz, hιC gz⟩
  have hn : ‖ι gz‖ = ‖(z : P)‖ := norm_embedding_apply ι hcι hι gz
  have h1 : ‖(z : P) - ι gz‖ ≤ cι * ‖(z : P)‖ := by rw [norm_sub_rev]; exact hι gz
  have hsplit : g z - z = g (z - iA) + (xg iC - ι gz) + (ι gz - z) := by
    have : g iA = xg iC := hgC iC
    rw [map_sub, this]; simp only [iA, iC]; ring
  rw [hsplit]
  have hm : 0 ≤ ‖(z : P)‖ := norm_nonneg _
  refine (Desingularization.LogResolution.AnalyticFrames.ResidueActionPolynomial.norm_add_le_max _ _).trans
    (max_le ((Desingularization.LogResolution.AnalyticFrames.ResidueActionPolynomial.norm_add_le_max _ _).trans (max_le ?_ ?_)) ?_)
  · refine (hbd _).trans ?_
    show ‖(z : P) - ι gz‖ ≤ _
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hm)
  · have := hcm iC ⟨gz, rfl⟩
    simp only [iC] at this
    rw [hn] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hm)
  · rw [norm_sub_rev]; exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hm)

theorem isGoodPoint_comp_inclusion (hKA : K'.toSubring ≤ AA) (x' : AA →+* P) (hx' : IsGoodPoint K' AA x') :
    IsGoodPoint ι.fieldRange CC (x'.comp (Subring.inclusion hle)) := by
  refine ⟨fun y => hx'.1 _, ?_⟩
  obtain ⟨c, hc1, hcm⟩ := hx'.2
  refine ⟨max cι c, max_lt hcι hc1, fun y hy => ?_⟩
  obtain ⟨g, hg⟩ := hy
  let gA : AA := ⟨g, hKA g.2⟩
  have hn : ‖ι g‖ = ‖(g : P)‖ := norm_embedding_apply ι hcι hι g
  have hyP : (y : P) = ι g := hg.symm
  have hsplit : (x'.comp (Subring.inclusion hle)) y - y =
      x' (Subring.inclusion hle y - gA) + (x' gA - g) + ((g : P) - y) := by
    simp only [RingHom.coe_comp, Function.comp_apply, map_sub]
    simp only [gA]; ring
  rw [hsplit]
  have hm : 0 ≤ ‖(y : P)‖ := norm_nonneg _
  have h1 : ‖(y : P) - g‖ ≤ cι * ‖(y : P)‖ := by rw [hyP, hn]; exact hι g
  refine (Desingularization.LogResolution.AnalyticFrames.ResidueActionPolynomial.norm_add_le_max _ _).trans
    (max_le ((Desingularization.LogResolution.AnalyticFrames.ResidueActionPolynomial.norm_add_le_max _ _).trans (max_le ?_ ?_)) ?_)
  · refine (hx'.1 _).trans ?_
    show ‖(y : P) - g‖ ≤ _
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hm)
  · have := hcm gA g.2
    simp only [gA] at this
    rw [hyP, hn]
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  · rw [norm_sub_rev]; exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hm)

end

end Desingularization.LogResolution.AnalyticFrames.AffinoidGeneration

end GoodPointExtension

section CommonDegreeIntegralRelation

open scoped NNReal

universe u
namespace Desingularization.LogResolution.AnalyticFrames.AffinoidGeneration
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

variable {P : Type u} [NormedField P] [IsUltrametricDist P]

theorem exists_common_degree_integral_relation {M : ℕ} (CC : Subring P) (x : Fin M → P)
    (hint : ∀ a, ∃ f : Polynomial P, f.Monic ∧ (∀ i, f.coeff i ∈ CC ∧ ‖f.coeff i‖ ≤ 1) ∧
      f.eval (x a) = 0) :
    ∃ (D' : ℕ) (a₀ : Fin (M * (D' + 1)) → P), (∀ ν, a₀ ν ∈ CC ∧ ‖a₀ ν‖ ≤ 1) ∧
      ∀ a, x a ^ (D' + 1) = ∑ i : Fin (D' + 1), a₀ (finProdFinEquiv (a, i)) * x a ^ (i : ℕ) := by
  classical
  choose f hmon hcoef hroot using hint
  set D' := Finset.univ.sup fun a => (f a).natDegree
  have hdle : ∀ a, (f a).natDegree ≤ D' + 1 := fun a =>
    (Finset.le_sup (f := fun a => (f a).natDegree) (Finset.mem_univ a)).trans (Nat.le_succ _)
  let g : Fin M → Polynomial P := fun a => Polynomial.X ^ (D' + 1 - (f a).natDegree) * f a
  have hgm : ∀ a, (g a).Monic := fun a => (Polynomial.monic_X_pow _).mul (hmon a)
  have hgd : ∀ a, (g a).natDegree = D' + 1 := fun a => by
    rw [(Polynomial.monic_X_pow _).natDegree_mul (hmon a), Polynomial.natDegree_X_pow]
    have := hdle a
    omega
  have hgr : ∀ a, (g a).eval (x a) = 0 := fun a => by simp [g, hroot a]
  have hgc : ∀ a i, (g a).coeff i ∈ CC ∧ ‖(g a).coeff i‖ ≤ 1 := fun a i => by
    simp only [g, Polynomial.coeff_X_pow_mul']
    split_ifs
    · exact hcoef a _
    · simp [CC.zero_mem]
  let a₀ : Fin (M * (D' + 1)) → P := fun ν =>
    -(g (finProdFinEquiv.symm ν).1).coeff (finProdFinEquiv.symm ν).2
  refine ⟨D', a₀, fun ν => ⟨CC.neg_mem (hgc _ _).1, by rw [norm_neg]; exact (hgc _ _).2⟩,
    fun a => ?_⟩
  have h := pow_natDegree_add_sum_eq_zero_of_monic (hgm a) (hgr a)
  rw [hgd a] at h
  simp only [a₀, Equiv.symm_apply_apply]
  rw [Fin.sum_univ_eq_sum_range (fun i => -(g a).coeff i * x a ^ i)]
  simp only [neg_mul, Finset.sum_neg_distrib]
  exact eq_neg_of_add_eq_zero_left h

end Desingularization.LogResolution.AnalyticFrames.AffinoidGeneration

end CommonDegreeIntegralRelation

section AffinoidCurveSubring

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AnalyticFrames.AffinoidGeneration

theorem affinoidOfCurveSubring_of_tateSubmoduleNormedGenerators {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hT : TateSubmoduleNormedGenerators.{u}) : AffinoidOfCurveSubring k p := by
  intro K P _ _ _ _ _ _ v η j U _ G
  classical
  have : CompleteSpace P := completeSpace_of_sphericallyComplete U.big.sph
  have : IsAlgClosed P := U.big.ac
  obtain ⟨cι, hcι, hι⟩ := G.ι_near
  set E : Subfield P := G.ι.fieldRange with hEdef
  have hE : IsClosed (E : Set P) := isClosed_fieldRange_of_sphericallyComplete G.ι hcι hι U.sph
  have hP0 : U.P₀ ≤ E := le_fieldRange_of_forall_exists_pow_eq G.ι hcι hι U.scal.1 U.le₁
  have hιE : ∀ g, G.ι g ∈ E := fun g => ⟨g, rfl⟩
  have hEC : E.toSubring ≤ G.subring := by
    rintro y ⟨g, rfl⟩
    exact G.ι_mem g
  have hELeAA : ∀ e ∈ E, e ∈ U.AA := fun e he => G.le (hEC he)
  have hval : ∀ ρ : ℝ, 0 ≤ ρ → ∃ l ∈ E, ‖l‖ = ρ := fun ρ hρ => by
    obtain ⟨l, hl, hln⟩ := U.scal.2 ρ hρ
    exact ⟨l, hP0 hl, hln⟩
  obtain ⟨D', a₀, ha₀, hx⟩ := exists_common_degree_integral_relation G.subring U.x G.int
  have hdec := exists_isRestricted_sum_evalTsum_monomialBasis U.aff E hELeAA G.ι hιE hcι hι a₀ (fun ν => G.le (ha₀ ν).1)
    (fun a i => finProdFinEquiv (a, i)) hx hE (fun ν => (ha₀ ν).2)
  have hw : ∀ J, ‖monomialBasis (D' + 1) U.x J‖ ≤ 1 :=
    fun J => norm_monomial_le_one U.x (fun a => (U.aff.1 a).2) _
  refine ⟨hE, isOrthonormalPBasis_fieldRange G.ι hcι hι U.u U.opb, hP0, fun a => ?_, ?_, ?_, ?_⟩
  · obtain ⟨f, hmon, hcoef, hroot⟩ := G.int a
    exact isIntegral_X_of_monic_eval_eq_zero U.aff (fun y hy => G.le hy) U.I U.I_eq G.Cb G.Cb_eq a f hmon hcoef hroot
  · obtain ⟨t, a, ha⟩ := exists_isAffinoidGenerated_of_restricted_decomposition hT G.subring G.closed E hE hEC hval a₀ ha₀ (monomialBasis (D' + 1) U.x) hw
      (fun y hy => hdec y (G.le hy))
    exact ⟨_, a, ha⟩
  · intro xg hg
    refine exists_extension_isGoodPoint (D := D' + 1) G.le G.ι G.ι_mem hcι hι U.x (fun a => (U.aff.1 a).1)
      G.int ?_ xg hg
    intro z hz
    obtain ⟨Z, hZr, hZc, hZe⟩ := hdec z hz
    refine ⟨fun J => Desingularization.NonarchimedeanAnalysis.evalTsum a₀ (Z J), fun J => ⟨?_, ?_⟩, hZe⟩
    · exact evalTsum_mem G.subring G.closed a₀ (fun ν => (ha₀ ν).1) _ fun I => hEC (hZc J I).1
    · exact norm_evalTsum_le (fun ν => (ha₀ ν).2) (norm_nonneg _) fun I => (hZc J I).2
  · intro x' hx'
    exact isGoodPoint_comp_inclusion G.le G.ι G.ι_mem hcι hι U.aff.2.2.1 x' hx'

end Desingularization.LogResolution.AnalyticFrames

end AffinoidCurveSubring

section RestrictedPowerSeriesEvaluation

open scoped NNReal
open Filter Topology

universe u
namespace Desingularization.LogResolution.AnalyticFrames.RestrictedSeriesEvaluation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

variable {P : Type u} [NormedField P] [IsUltrametricDist P]

noncomputable def tsumEval (f : PowerSeries P) (t : P) : P := ∑' m : ℕ, PowerSeries.coeff m f * t ^ m

def IsRestricted (f : PowerSeries P) : Prop := Tendsto (fun m => ‖PowerSeries.coeff m f‖) atTop (𝓝 0)

lemma norm_coeff_mul_pow_le {f : PowerSeries P} {t : P} (ht : ‖t‖ ≤ 1) (m : ℕ) :
    ‖PowerSeries.coeff m f * t ^ m‖ ≤ ‖PowerSeries.coeff m f‖ := by
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ht)

lemma summable_coeff_mul_pow [CompleteSpace P] {f : PowerSeries P} (hf : IsRestricted f) {t : P} (ht : ‖t‖ ≤ 1) :
    Summable (fun m => PowerSeries.coeff m f * t ^ m) := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [Nat.cofinite_eq_atTop]
  exact squeeze_zero_norm (fun m => norm_coeff_mul_pow_le ht m) hf

lemma norm_tsumEval_le {f : PowerSeries P} {t : P} (ht : ‖t‖ ≤ 1) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ m, ‖PowerSeries.coeff m f‖ ≤ C) : ‖tsumEval f t‖ ≤ C :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le hC fun m => (norm_coeff_mul_pow_le ht m).trans (h m)

lemma isRestricted_neg {f : PowerSeries P} (hf : IsRestricted f) : IsRestricted (-f) := by
  unfold IsRestricted at *
  simpa using hf

lemma isRestricted_C (c : P) : IsRestricted (PowerSeries.C c) := by
  refine tendsto_nhds_of_eventually_eq ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with m hm
  simp [PowerSeries.coeff_C, hm.ne']

lemma tsumEval_add [CompleteSpace P] {f g : PowerSeries P} (hf : IsRestricted f) (hg : IsRestricted g) {t : P}
    (ht : ‖t‖ ≤ 1) :
    tsumEval (f + g) t = tsumEval f t + tsumEval g t := by
  unfold tsumEval
  rw [← (summable_coeff_mul_pow hf ht).tsum_add (summable_coeff_mul_pow hg ht)]
  congr 1
  ext m
  simp [add_mul]

lemma tsumEval_neg {f : PowerSeries P} {t : P} : tsumEval (-f) t = - tsumEval f t := by
  unfold tsumEval
  rw [← tsum_neg]
  congr 1
  ext m
  simp

lemma tsumEval_sub [CompleteSpace P] {f g : PowerSeries P} (hf : IsRestricted f) (hg : IsRestricted g) {t : P}
    (ht : ‖t‖ ≤ 1) :
    tsumEval (f - g) t = tsumEval f t - tsumEval g t := by
  rw [sub_eq_add_neg, tsumEval_add hf (isRestricted_neg hg) ht, tsumEval_neg, sub_eq_add_neg]

lemma tsumEval_C (c : P) (t : P) : tsumEval (PowerSeries.C c) t = c := by
  unfold tsumEval
  rw [tsum_eq_single 0 (fun m hm => by simp [PowerSeries.coeff_C, hm])]
  simp

lemma tsumEval_one (t : P) : tsumEval (1 : PowerSeries P) t = 1 := by
  simpa using tsumEval_C (1 : P) t

lemma tsumEval_mul [CompleteSpace P] {f g : PowerSeries P} (hf : IsRestricted f) (hg : IsRestricted g) {t : P}
    (ht : ‖t‖ ≤ 1) :
    tsumEval (f * g) t = tsumEval f t * tsumEval g t := by
  have s1 := summable_coeff_mul_pow hf ht
  have s2 := summable_coeff_mul_pow hg ht
  have s3 := Summable.mul_of_nonarchimedean s1 s2
  have e := s1.tsum_mul_tsum_eq_tsum_sum_antidiagonal s2 s3
  unfold tsumEval
  rw [e]
  congr 1
  ext n
  rw [PowerSeries.coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [← hx, pow_add]
  ring

section
variable [CompleteSpace P] {C : Subring P} (φ : C →+* PowerSeries P)
  (hφ : ∀ y : C, IsRestrictedSeriesLE ⊤ ‖(y : P)‖ (φ y) ∧ PowerSeries.coeff 0 (φ y) = y) {t : P} (ht : ‖t‖ ≤ 1)

noncomputable def evalPoint : C →+* P where
  toFun y := tsumEval (φ y) t
  map_one' := by simp only [map_one, tsumEval_one]
  map_mul' a b := by simp only [map_mul]; exact tsumEval_mul (hφ a).1.2 (hφ b).1.2 ht
  map_zero' := by simp [tsumEval]
  map_add' a b := by simp only [map_add]; exact tsumEval_add (hφ a).1.2 (hφ b).1.2 ht

lemma evalPoint_apply (y : C) : evalPoint φ hφ ht y = tsumEval (φ y) t := rfl

lemma norm_evalPoint_le (y : C) : ‖evalPoint φ hφ ht y‖ ≤ ‖(y : P)‖ :=
  norm_tsumEval_le ht (norm_nonneg _) fun m => ((hφ y).1.1 m).2

lemma norm_evalPoint_sub_le {c : ℝ} (hc0 : 0 ≤ c) (y : C)
    (h : ∀ m, 0 < m → ‖PowerSeries.coeff m (φ y)‖ ≤ c * ‖(y : P)‖) :
    ‖evalPoint φ hφ ht y - y‖ ≤ c * ‖(y : P)‖ := by
  have e : evalPoint φ hφ ht y - y = tsumEval (φ y - PowerSeries.C (y : P)) t := by
    rw [tsumEval_sub (hφ y).1.2 (isRestricted_C _) ht, tsumEval_C]
    rfl
  rw [e]
  refine norm_tsumEval_le ht (by positivity) fun m => ?_
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    simp only [map_sub, PowerSeries.coeff_zero_C, (hφ y).2, sub_self, norm_zero]
    positivity
  · simp only [map_sub, PowerSeries.coeff_C, hm.ne', if_false, sub_zero]
    exact h m hm

end

end Desingularization.LogResolution.AnalyticFrames.RestrictedSeriesEvaluation

end RestrictedPowerSeriesEvaluation

section AffinoidApproximation

open scoped NNReal Cardinal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.RestrictedSeriesEvaluation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames.AffinoidGeneration

variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma norm_mul_sub_mul_le {A B A' B' : P} {ε : ℝ} (hA : ‖A - A'‖ ≤ ε) (hB : ‖B - B'‖ ≤ ε)
    (hB1 : ‖B‖ ≤ 1) (hA1 : ‖A'‖ ≤ 1) (hε : 0 ≤ ε) : ‖A * B - A' * B'‖ ≤ ε := by
  have hsplit : A * B - A' * B' = (A - A') * B + A' * (B - B') := by ring
  rw [hsplit]
  refine (Desingularization.LogResolution.AnalyticFrames.ResidueActionPolynomial.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hB1).trans hA
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hA1).trans hB

lemma norm_pow_sub_pow_le {u z : P} {ε : ℝ} (hε : 0 ≤ ε) (hu : ‖u‖ ≤ 1) (hz : ‖z‖ ≤ 1)
    (h : ‖u - z‖ ≤ ε) (n : ℕ) : ‖u ^ n - z ^ n‖ ≤ ε := by
  induction n with
  | zero => simpa using hε
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact norm_mul_sub_mul_le ih h hu (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz) hε

lemma norm_monomialEval_sub_le {σ : Type} {u z : σ → P} {ε : ℝ} (hε : 0 ≤ ε) (hu : ∀ a, ‖u a‖ ≤ 1)
    (hz : ∀ a, ‖z a‖ ≤ 1) (h : ∀ a, ‖u a - z a‖ ≤ ε) (K : σ →₀ ℕ) :
    ‖Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval u K - Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval z K‖ ≤ ε := by
  classical
  induction K using Finsupp.induction with
  | zero => simpa [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval] using hε
  | single_add a b f _ _ ih =>
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_add, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_add, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_single, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_single]
    exact norm_mul_sub_mul_le (norm_pow_sub_pow_le hε (hu a) (hz a) (h a) b) ih
      (AffinoidGeneration.norm_monomialEval_le_one u hu f)
      (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hz a)) hε

theorem exists_approx_of_isAffinoidGenerated [CompleteSpace P] {K' : Subfield P} {AA : Subring P} {M : ℕ} {x : Fin M → P}
    (haff : IsAffinoidGenerated K' AA x) (y : P) (hy : y ∈ AA) (hy1 : ‖y‖ ≤ 1) :
    ∃ Ψ : (Fin M → P) → P, ∀ x' : AA →+* P, IsGoodPoint K' AA x' → ∀ z : Fin M → P,
      (∀ a, ‖x' ⟨x a, (haff.1 a).1⟩ - z a‖ < 1) → ‖x' ⟨y, hy⟩ - Ψ z‖ < 1 := by
  classical
  obtain ⟨F, c, hc, hap⟩ := Desingularization.LogResolution.AnalyticFrames.ResidueActionPolynomial.exists_norm_sub_sum_monomialEval_le K' AA x haff y hy (1 / 2) (by norm_num)
  refine ⟨fun z => ∑ K ∈ F, c K * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval z K, fun x' hx' z hz => ?_⟩
  obtain ⟨c', hc'1, hc'⟩ := hx'.2
  obtain ⟨ε, hε0, hε1, hεz⟩ :=
    Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.exists_uniform_bound_lt_one_fin (fun a => ‖x' ⟨x a, (haff.1 a).1⟩ - z a‖) hz
  let xA : Fin M → AA := fun a => ⟨x a, (haff.1 a).1⟩
  let cA : (Fin M →₀ ℕ) → AA := fun K => ⟨c K, haff.2.2.1 (hc K).1⟩
  let u : Fin M → P := fun a => x' (xA a)
  have hu : ∀ a, ‖u a‖ ≤ 1 := fun a => (hx'.1 _).trans (haff.1 a).2
  have hz1 : ∀ a, ‖z a‖ ≤ 1 := fun a => by
    have hza : z a = u a - (u a - z a) := by ring
    rw [hza]
    exact (Desingularization.LogResolution.AnalyticFrames.ResidueActionPolynomial.norm_sub_le_max _ _).trans (max_le (hu a) (hz a).le)
  let yF : AA := ∑ K ∈ F, cA K * K.prod fun a e => xA a ^ e
  have hyF : (yF : P) = ∑ K ∈ F, c K * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval x K := by
    simp only [yF, cA, xA, AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval,
      Finsupp.prod, SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow]
  have hxyF : x' yF = ∑ K ∈ F, x' (cA K) * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval u K := by
    simp only [yF, map_sum, map_mul, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, Finsupp.prod, map_prod, map_pow, u]
  set θ := max (1 / 2 : ℝ) (max (max c' 0) ε)
  have hθ : θ < 1 := max_lt (by norm_num) (max_lt (max_lt hc'1 one_pos) hε1)
  have hsplit : x' ⟨y, hy⟩ - ∑ K ∈ F, c K * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval z K = x' (⟨y, hy⟩ - yF) +
      ∑ K ∈ F, ((x' (cA K) - c K) * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval u K + c K * (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval u K - Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval z K)) := by
    rw [map_sub, hxyF]
    simp only [Finset.sum_add_distrib, sub_mul, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [hsplit]
  refine lt_of_le_of_lt ((Desingularization.LogResolution.AnalyticFrames.ResidueActionPolynomial.norm_add_le_max _ _).trans (max_le ?_ ?_)) hθ
  · refine (hx'.1 _).trans ?_
    show ‖y - (yF : P)‖ ≤ θ
    rw [hyF]
    exact hap.trans (le_max_left _ _)
  · refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun K _ => ?_
    refine (Desingularization.LogResolution.AnalyticFrames.ResidueActionPolynomial.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      refine (mul_le_of_le_one_right (norm_nonneg _) (AffinoidGeneration.norm_monomialEval_le_one u hu K)).trans ?_
      have h1 := hc' (cA K) (hc K).1
      have hcK : ‖c K‖ ≤ 1 := (hc K).2.trans hy1
      calc ‖x' (cA K) - c K‖ ≤ c' * ‖c K‖ := h1
        _ ≤ max c' 0 * ‖c K‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
        _ ≤ max c' 0 * 1 := mul_le_mul_of_nonneg_left hcK (le_max_right _ _)
        _ ≤ θ := by rw [mul_one]; exact (le_max_left _ _).trans (le_max_right _ _)
    · rw [norm_mul]
      have hcK : ‖c K‖ ≤ 1 := (hc K).2.trans hy1
      refine (mul_le_of_le_one_left (norm_nonneg _) hcK).trans ?_
      exact (norm_monomialEval_sub_le hε0 hu hz1 hεz K).trans
        ((le_max_right _ _).trans (le_max_right _ _))

end Desingularization.LogResolution.AnalyticFrames.RestrictedSeriesEvaluation

end AffinoidApproximation

section CountableResidueEvaluation

open scoped NNReal Cardinal

universe u
namespace Desingularization.LogResolution.AnalyticFrames.RestrictedSeriesEvaluation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AnalyticFrames.AffinoidGeneration

theorem false_of_forall_eval_mem_countable {κ : Type u} [Field κ] (hκ : ℵ₀ < #κ) (F : Polynomial κ) {m : ℕ} (hm : 0 < m)
    (hF : F.coeff m ≠ 0) (T : Set κ) (hT : T.Countable) (h : ∀ τ, F.eval τ ∈ T) : False := by
  have hfin : ∀ w ∈ T, {τ | (F - Polynomial.C w).IsRoot τ}.Finite := fun w _ =>
    Polynomial.finite_setOf_isRoot (by
      intro h0; apply hF
      have := congrArg (fun q => AddMonoidAlgebra.coeff q m) h0
      simpa [Polynomial.coeff_C, hm.ne'] using this)
  have hU : (Set.univ : Set κ).Countable :=
    (hT.biUnion fun w hw => (hfin w hw).countable).mono fun τ _ =>
      Set.mem_biUnion (h τ) (by simp [Polynomial.IsRoot])
  have : Countable κ := Set.countable_univ_iff.1 hU
  exact absurd Cardinal.mk_le_aleph0 (not_le.2 hκ)

variable {P : Type u} [NormedField P] [IsUltrametricDist P]

noncomputable def residueOfNormLeOne (u : P) : Desingularization.NonarchimedeanAnalysis.NormResidueField P :=
  if h : ‖u‖ ≤ 1 then IsLocalRing.residue _ ⟨u, mem_valuationSubring_iff_norm_le_one.2 h⟩ else 0

lemma residueOfNormLeOne_coe (w : (NormedField.valuation (K := P)).valuationSubring) :
    residueOfNormLeOne (w : P) = IsLocalRing.residue _ w := by
  rw [residueOfNormLeOne, dif_pos (mem_valuationSubring_iff_norm_le_one.1 w.2)]

lemma residue_eq_of_norm_sub_lt_one {w w' : (NormedField.valuation (K := P)).valuationSubring}
    (h : ‖(w : P) - w'‖ < 1) : IsLocalRing.residue _ w = IsLocalRing.residue _ w' := by
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal,
    mem_nonunits_iff]
  rintro ⟨v, hv⟩
  have h1 : ‖(((v⁻¹ : _ˣ) : (NormedField.valuation (K := P)).valuationSubring) : P)‖ ≤ 1 :=
    mem_valuationSubring_iff_norm_le_one.1 (((v⁻¹ : _ˣ) : (NormedField.valuation (K := P)).valuationSubring)).2
  have h2 : (((v : (NormedField.valuation (K := P)).valuationSubring)) : P) *
      (((v⁻¹ : _ˣ) : (NormedField.valuation (K := P)).valuationSubring) : P) = 1 :=
    congrArg Subtype.val (Units.mul_inv v)
  rw [hv] at h2
  have h3 := congrArg norm h2
  rw [norm_mul, norm_one] at h3
  have : ‖(((w - w' : (NormedField.valuation (K := P)).valuationSubring)) : P)‖ < 1 := by
    simpa using h
  have h4 := mul_le_of_le_one_right
    (norm_nonneg (((w - w' : (NormedField.valuation (K := P)).valuationSubring)) : P)) h1
  linarith

lemma residueOfNormLeOne_eq_of_norm_sub_lt_one {u u' : P} (hu : ‖u‖ ≤ 1) (hu' : ‖u'‖ ≤ 1) (h : ‖u - u'‖ < 1) :
    residueOfNormLeOne u = residueOfNormLeOne u' := by
  rw [residueOfNormLeOne, residueOfNormLeOne, dif_pos hu, dif_pos hu']
  exact residue_eq_of_norm_sub_lt_one h

lemma residue_ne_zero_of_norm_eq_one {w : (NormedField.valuation (K := P)).valuationSubring}
    (h : ‖(w : P)‖ = 1) : IsLocalRing.residue _ w ≠ 0 := by
  rw [Ne, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
    not_not]
  have hw0 : (w : P) ≠ 0 := fun h0 => by rw [h0, norm_zero] at h; exact zero_ne_one h
  have hinv : ((w : P))⁻¹ ∈ (NormedField.valuation (K := P)).valuationSubring :=
    mem_valuationSubring_iff_norm_le_one.2 (by rw [norm_inv, h, inv_one])
  exact IsUnit.of_mul_eq_one
    (b := (⟨_, hinv⟩ : (NormedField.valuation (K := P)).valuationSubring))
    (Subtype.ext (mul_inv_cancel₀ hw0))

end Desingularization.LogResolution.AnalyticFrames.RestrictedSeriesEvaluation

end CountableResidueEvaluation

section ConstantResidueOfCountable

open scoped NNReal Cardinal
open Filter Topology

universe u
namespace Desingularization.LogResolution.AnalyticFrames
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AnalyticFrames.AffinoidGeneration Desingularization.LogResolution.AnalyticFrames.RestrictedSeriesEvaluation

theorem constantResidueOfCountable_of_tateSubmoduleNormedGenerators {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hT : TateSubmoduleNormedGenerators.{u}) : ConstantResidueOfCountable k p := by
  intro K P _ _ _ _ _ _ v η j U hv hCnt G φ hφ hKb hη y hy1 m hm
  classical
  have : CompleteSpace P := completeSpace_of_sphericallyComplete U.big.sph
  have : IsAlgClosed P := U.big.ac
  have hGA := affinoidOfCurveSubring_of_tateSubmoduleNormedGenerators (k := k) hT K P v η j U hv G
  have hext := hGA.2.2.2.2.2.1
  obtain ⟨cK, hcK1, hcK⟩ := hKb
  obtain ⟨cη, hcη1, hcη⟩ := hη
  obtain ⟨S, hS, hSz⟩ := hCnt
  obtain ⟨Ψ, hΨ⟩ := exists_approx_of_isAffinoidGenerated U.aff (y : P) (G.le y.2) hy1
  have key : ∀ t : P, ‖t‖ ≤ 1 → ∃ z ∈ S, ‖RestrictedSeriesEvaluation.tsumEval (φ y) t - Ψ z‖ < 1 := by
    intro t ht
    have hgood : IsGoodPoint G.ι.fieldRange G.subring (evalPoint φ hφ ht) := by
      refine ⟨norm_evalPoint_le φ hφ ht, max cK 0, max_lt hcK1 one_pos, fun u hu => ?_⟩
      exact norm_evalPoint_sub_le φ hφ ht (le_max_right _ _) u fun n hn =>
        (hcK u hu n hn).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    obtain ⟨x', hx'g, hx'e⟩ := hext _ hgood
    have hnear : Desingularization.NonarchimedeanAnalysis.DistLtOne (fun g => η g) (fun g => x' ⟨η g, U.hL g⟩) := by
      refine ⟨max cη 0, max_lt hcη1 one_pos, fun g => ?_⟩
      have e1 : x' ⟨η g, U.hL g⟩ = evalPoint φ hφ ht ⟨η g, G.hL g⟩ := hx'e ⟨η g, G.hL g⟩
      show ‖x' ⟨η g, U.hL g⟩ - η g‖ ≤ max cη 0 * ‖η g‖
      rw [e1]
      exact norm_evalPoint_sub_le φ hφ ht (le_max_right _ _) ⟨η g, G.hL g⟩ fun n hn =>
        (hcη ⟨η g, G.hL g⟩ ⟨g, rfl⟩ n hn).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    obtain ⟨z, hzS, hz⟩ := hSz x' hx'g hnear
    refine ⟨z, hzS, ?_⟩
    have e2 : x' ⟨(y : P), G.le y.2⟩ = evalPoint φ hφ ht y := hx'e y
    have := hΨ x' hx'g z hz
    rw [e2, evalPoint_apply] at this
    exact this
  by_contra hcon
  push Not at hcon
  set c : ℕ → P := fun n => PowerSeries.coeff n (φ y) with hc
  have hc1 : ∀ n, ‖c n‖ ≤ 1 := fun n => ((hφ y).1.1 n).2.trans hy1
  have hrst : RestrictedSeriesEvaluation.IsRestricted (φ y) := (hφ y).1.2
  obtain ⟨N, hN⟩ := (hrst.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists_forall_of_atTop
  have hmN : m < N := by
    by_contra h; push Not at h; have := hN m h; linarith
  let cO : ℕ → (NormedField.valuation (K := P)).valuationSubring := fun n => ⟨c n, mem_valuationSubring_iff_norm_le_one.2 (hc1 n)⟩
  let Fb : Polynomial (Desingularization.NonarchimedeanAnalysis.NormResidueField P) := ∑ n ∈ Finset.range N,
    Polynomial.C (IsLocalRing.residue _ (cO n)) * Polynomial.X ^ n
  have hFm : Fb.coeff m ≠ 0 := by
    simp only [Fb, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single m (fun n _ hn => if_neg (Ne.symm hn))
      (fun h => absurd (Finset.mem_range.2 hmN) h), if_pos rfl]
    exact residue_ne_zero_of_norm_eq_one (le_antisymm (hc1 m) hcon)
  refine false_of_forall_eval_mem_countable U.small.1 Fb hm hFm ((fun z => residueOfNormLeOne (Ψ z)) '' S) (hS.image _) fun τ => ?_
  obtain ⟨tO, rfl⟩ := IsLocalRing.residue_surjective τ
  have ht : ‖(tO : P)‖ ≤ 1 := mem_valuationSubring_iff_norm_le_one.1 tO.2
  obtain ⟨z, hzS, hz⟩ := key _ ht
  refine ⟨z, hzS, ?_⟩
  have hF1 : ‖RestrictedSeriesEvaluation.tsumEval (φ y) tO‖ ≤ 1 := norm_tsumEval_le ht zero_le_one hc1
  have hΨ1 : ‖Ψ z‖ ≤ 1 := by
    have : Ψ z = RestrictedSeriesEvaluation.tsumEval (φ y) tO - (RestrictedSeriesEvaluation.tsumEval (φ y) tO - Ψ z) := by ring
    rw [this]; exact (Desingularization.LogResolution.AnalyticFrames.ResidueActionPolynomial.norm_sub_le_max _ _).trans (max_le hF1 hz.le)
  have htail : ‖RestrictedSeriesEvaluation.tsumEval (φ y) tO - ∑ n ∈ Finset.range N, c n * (tO : P) ^ n‖ ≤ 1 / 2 :=
    Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.norm_tsum_sub_sum_le (summable_coeff_mul_pow hrst ht) _ (by norm_num) fun n hn =>
      (norm_coeff_mul_pow_le ht n).trans (hN n (by simpa using hn)).le
  have hsumO : ((∑ n ∈ Finset.range N, cO n * tO ^ n :
      (NormedField.valuation (K := P)).valuationSubring) : P) =
      ∑ n ∈ Finset.range N, c n * (tO : P) ^ n := by
    push_cast; rfl
  have hsum1 : ‖∑ n ∈ Finset.range N, c n * (tO : P) ^ n‖ ≤ 1 := by
    rw [← hsumO]; exact mem_valuationSubring_iff_norm_le_one.1 (Subtype.property _)
  calc residueOfNormLeOne (Ψ z) = residueOfNormLeOne (RestrictedSeriesEvaluation.tsumEval (φ y) tO) := (residueOfNormLeOne_eq_of_norm_sub_lt_one hF1 hΨ1 hz).symm
    _ = residueOfNormLeOne (∑ n ∈ Finset.range N, c n * (tO : P) ^ n) :=
        residueOfNormLeOne_eq_of_norm_sub_lt_one hF1 hsum1 (lt_of_le_of_lt htail (by norm_num))
    _ = IsLocalRing.residue _ (∑ n ∈ Finset.range N, cO n * tO ^ n) := by rw [← hsumO, residueOfNormLeOne_coe]
    _ = Fb.eval (IsLocalRing.residue _ tO) := by
        simp [Fb, Polynomial.eval_finsetSum, map_sum, map_mul, map_pow]

end Desingularization.LogResolution.AnalyticFrames

end ConstantResidueOfCountable
