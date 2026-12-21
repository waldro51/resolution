module

public import Desingularization.CompleteValuedFields.SupNormMul
public import Mathlib.RingTheory.MvPowerSeries.Expand

@[expose] public section

section WeightedSupNorm

open MvPowerSeries Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm

variable {n : ℕ} {E : Type u} [NormedField E] [IsUltrametricDist E] {r : ℝ}

noncomputable def weightedSupNorm (r : ℝ) (f : MvPowerSeries (Fin n) E) : ℝ :=
  ⨆ I : Fin n →₀ ℕ, ‖coeff I f‖ * r ^ I.degree

lemma norm_coeff_mul_pow_le_supNorm {f : MvPowerSeries (Fin n) E} (hf : HasBoundedCoeffs f) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (I : Fin n →₀ ℕ) : ‖coeff I f‖ * r ^ I.degree ≤ supNorm f :=
  (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hr0 hr1)).trans (norm_coeff_le_supNorm hf I)

lemma bddAbove_range_norm_coeff_mul_pow {f : MvPowerSeries (Fin n) E} (hf : HasBoundedCoeffs f) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    BddAbove (Set.range fun I : Fin n →₀ ℕ => ‖coeff I f‖ * r ^ I.degree) :=
  ⟨supNorm f, by rintro _ ⟨I, rfl⟩; exact norm_coeff_mul_pow_le_supNorm hf hr0 hr1 I⟩

lemma le_weightedSupNorm {f : MvPowerSeries (Fin n) E} (hf : HasBoundedCoeffs f) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (I : Fin n →₀ ℕ) : ‖coeff I f‖ * r ^ I.degree ≤ weightedSupNorm r f :=
  le_ciSup (bddAbove_range_norm_coeff_mul_pow hf hr0 hr1) I

lemma weightedSupNorm_le {f : MvPowerSeries (Fin n) E} {C : ℝ} (h : ∀ I : Fin n →₀ ℕ, ‖coeff I f‖ * r ^ I.degree ≤ C) :
    weightedSupNorm r f ≤ C := ciSup_le h

lemma weightedSupNorm_nonneg (hr0 : 0 ≤ r) (f : MvPowerSeries (Fin n) E) : 0 ≤ weightedSupNorm r f :=
  Real.iSup_nonneg fun _ => mul_nonneg (norm_nonneg _) (pow_nonneg hr0 _)

lemma weightedSupNorm_zero : weightedSupNorm r (0 : MvPowerSeries (Fin n) E) = 0 := by simp [weightedSupNorm]

lemma weightedSupNorm_eq_zero {f : MvPowerSeries (Fin n) E} (hf : HasBoundedCoeffs f) (hr0 : 0 < r) (hr1 : r ≤ 1) :
    weightedSupNorm r f = 0 ↔ f = 0 := by
  constructor
  · intro h
    ext I
    have h1 := le_weightedSupNorm hf hr0.le hr1 I
    rw [h] at h1
    have h2 : ‖coeff I f‖ * r ^ I.degree = 0 :=
      le_antisymm h1 (mul_nonneg (norm_nonneg _) (pow_nonneg hr0.le _))
    rcases mul_eq_zero.1 h2 with h3 | h3
    · simpa using h3
    · exact absurd h3 (pow_pos hr0 _).ne'
  · rintro rfl; exact weightedSupNorm_zero

lemma weightedSupNorm_add_le_max (hr0 : 0 ≤ r) (f g : MvPowerSeries (Fin n) E) (hf : HasBoundedCoeffs f) (hg : HasBoundedCoeffs g)
    (hr1 : r ≤ 1) : weightedSupNorm r (f + g) ≤ max (weightedSupNorm r f) (weightedSupNorm r g) := by
  refine weightedSupNorm_le fun I => ?_
  rw [map_add]
  calc ‖coeff I f + coeff I g‖ * r ^ I.degree
      ≤ max ‖coeff I f‖ ‖coeff I g‖ * r ^ I.degree :=
        mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _) (pow_nonneg hr0 _)
    _ = max (‖coeff I f‖ * r ^ I.degree) (‖coeff I g‖ * r ^ I.degree) :=
        max_mul_of_nonneg _ _ (pow_nonneg hr0 _)
    _ ≤ _ := max_le_max (le_weightedSupNorm hf hr0 hr1 I) (le_weightedSupNorm hg hr0 hr1 I)

lemma weightedSupNorm_mul_le {f g : MvPowerSeries (Fin n) E} (hf : HasBoundedCoeffs f) (hg : HasBoundedCoeffs g) (hr0 : 0 < r)
    (hr1 : r ≤ 1) : weightedSupNorm r (f * g) ≤ weightedSupNorm r f * weightedSupNorm r g := by
  refine weightedSupNorm_le fun K => ?_
  have hK : 0 < r ^ K.degree := pow_pos hr0 _
  rw [← le_div_iff₀ hK, coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (div_nonneg (mul_nonneg (weightedSupNorm_nonneg hr0.le f) (weightedSupNorm_nonneg hr0.le g)) hK.le) fun x hx => ?_
  rw [le_div_iff₀ hK, norm_mul]
  have hx' : x.1 + x.2 = K := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  rw [← hx', map_add, pow_add]
  calc ‖coeff x.1 f‖ * ‖coeff x.2 g‖ * (r ^ x.1.degree * r ^ x.2.degree)
      = (‖coeff x.1 f‖ * r ^ x.1.degree) * (‖coeff x.2 g‖ * r ^ x.2.degree) := by ring
    _ ≤ weightedSupNorm r f * weightedSupNorm r g := mul_le_mul (le_weightedSupNorm hf hr0.le hr1 _) (le_weightedSupNorm hg hr0.le hr1 _)
        (mul_nonneg (norm_nonneg _) (pow_nonneg hr0.le _)) (weightedSupNorm_nonneg hr0.le f)

lemma weightedSupNorm_one_eq_supNorm (f : MvPowerSeries (Fin n) E) : weightedSupNorm 1 f = supNorm f := by
  simp [weightedSupNorm, supNorm]

lemma weightedSupNorm_eq_weightedCoeffNorm {f : MvPowerSeries (Fin n) E} (hf : HasBoundedCoeffs f) (hr0 : 0 < r) (hr1 : r ≤ 1) {I : Fin n →₀ ℕ}
    (hI : ∀ J, weightedCoeffNorm r f J ≤ weightedCoeffNorm r f I) : weightedSupNorm r f = weightedCoeffNorm r f I :=
  le_antisymm (weightedSupNorm_le hI) (le_weightedSupNorm hf hr0.le hr1 I)

theorem weightedSupNorm_mul {f g : MvPowerSeries (Fin n) E} (hf : HasBoundedCoeffs f) (hg : HasBoundedCoeffs g) (hr0 : 0 < r)
    (hr1 : r ≤ 1) : weightedSupNorm r (f * g) = weightedSupNorm r f * weightedSupNorm r g := by
  refine le_antisymm (weightedSupNorm_mul_le hf hg hr0 hr1) ?_
  rcases hr1.lt_or_eq with hr | rfl
  · rcases eq_or_ne f 0 with rfl | hf0
    · simp [weightedSupNorm_zero]
    rcases eq_or_ne g 0 with rfl | hg0
    · simp [weightedSupNorm_zero]
    obtain ⟨I, hI⟩ := exists_max_weightedCoeffNorm hf hf0 hr0 hr
    obtain ⟨J, hJ⟩ := exists_max_weightedCoeffNorm hg hg0 hr0 hr
    have heq : ‖coeff (I + J) (f * g)‖ = ‖coeff I f * coeff J g‖ := by
      rw [coeff_mul]
      refine IsNonarchimedean.apply_sum_eq_of_lt IsUltrametricDist.isNonarchimedean_norm
        (fun a => (norm_neg a).symm) (k := (I, J)) (Finset.HasAntidiagonal.mem_antidiagonal.2 rfl) ?_
      intro p hp hne
      exact norm_coeff_mul_lt_of_weightedCoeffNorm_max hr0 hI hJ p (Finset.HasAntidiagonal.mem_antidiagonal.1 hp) hne
    rw [weightedSupNorm_eq_weightedCoeffNorm hf hr0 hr1 hI.2.1, weightedSupNorm_eq_weightedCoeffNorm hg hr0 hr1 hJ.2.1]
    calc weightedCoeffNorm r f I * weightedCoeffNorm r g J = ‖coeff (I + J) (f * g)‖ * r ^ (I + J).degree := by
          rw [heq, map_add, pow_add, norm_mul]; simp only [weightedCoeffNorm]; ring
      _ ≤ _ := le_weightedSupNorm (hasBoundedCoeffs_mul hf hg) hr0.le hr1 _
  · rw [weightedSupNorm_one_eq_supNorm, weightedSupNorm_one_eq_supNorm, weightedSupNorm_one_eq_supNorm, supNorm_mul hf hg]

theorem weightedSupNorm_pow {f : MvPowerSeries (Fin n) E} (hf : HasBoundedCoeffs f) (hr0 : 0 < r) (hr1 : r ≤ 1) (k : ℕ) :
    weightedSupNorm r (f ^ k) = weightedSupNorm r f ^ k := by
  induction k with
  | zero =>
    simp only [pow_zero]
    refine le_antisymm (weightedSupNorm_le fun I => ?_) ?_
    · rw [coeff_one]; split_ifs with h
      · subst h; simp
      · simp
    · simpa using le_weightedSupNorm (f := (1 : MvPowerSeries (Fin n) E)) hasBoundedCoeffs_one hr0.le hr1 0
  | succ k ih => rw [pow_succ, weightedSupNorm_mul (hasBoundedCoeffs_pow hf k) hf hr0 hr1, ih, pow_succ]

lemma weightedSupNorm_one (hr0 : 0 < r) (hr1 : r ≤ 1) : weightedSupNorm r (1 : MvPowerSeries (Fin n) E) = 1 := by
  simpa using weightedSupNorm_pow (f := (1 : MvPowerSeries (Fin n) E)) hasBoundedCoeffs_one hr0 hr1 0

end Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm

end WeightedSupNorm

section PthRootDecomposition

open MvPowerSeries Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm

section
variable {n p : ℕ} [hp : Fact p.Prime]

noncomputable def reducedExponent (K : Fin n → Fin p) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun s => (K s : ℕ)

lemma reducedExponent_apply (K : Fin n → Fin p) (s : Fin n) : reducedExponent K s = K s := by simp [reducedExponent]

def exponentMod (M : Fin n →₀ ℕ) : Fin n → Fin p := fun s => ⟨M s % p, Nat.mod_lt _ hp.out.pos⟩

noncomputable def exponentDiv (p : ℕ) (M : Fin n →₀ ℕ) : Fin n →₀ ℕ :=
  Finsupp.mapRange (fun k => k / p) (Nat.zero_div p) M

lemma reducedExponent_exponentMod_add_smul_exponentDiv (M : Fin n →₀ ℕ) : reducedExponent (exponentMod (p := p) M) + p • exponentDiv p M = M := by
  ext s; simp [reducedExponent, exponentMod, exponentDiv, Nat.mod_add_div]

lemma not_dvd_add_mul_sub {k j l : ℕ} (hk : k < p) (hj : j < p) (hne : k ≠ j) (hjl : j ≤ k + p * l) :
    ¬ p ∣ (k + p * l - j) := by
  rintro ⟨q, hq⟩
  have h1 : k + p * l = j + p * q := by omega
  have h2 := congrArg (· % p) h1
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hj] at h2
  exact hne h2

variable {R : Type u} [CommRing R] [CharP R p]

lemma coeff_pow_eq_coeff_expand_pow (g : MvPowerSeries (Fin n) R) (M : Fin n →₀ ℕ) :
    coeff M (g ^ p) = (coeff M (expand p hp.out.ne_zero g)) ^ p := by
  haveI : ExpChar R p := ExpChar.prime hp.out
  rw [← map_frobenius_expand p hp.out.ne_zero, coeff_map, frobenius_def]

theorem coeff_sum_monomial_mul_pow (g : (Fin n → Fin p) → MvPowerSeries (Fin n) R) (K : Fin n → Fin p)
    (L : Fin n →₀ ℕ) :
    coeff (reducedExponent K + p • L) (∑ J, monomial (reducedExponent J) (1 : R) * g J ^ p) = (coeff L (g K)) ^ p := by
  rw [map_sum, Finset.sum_eq_single K]
  · rw [coeff_monomial_mul, if_pos le_self_add, one_mul, add_tsub_cancel_left, coeff_pow_eq_coeff_expand_pow,
      coeff_expand_smul]
  · intro J _ hJK
    rw [coeff_monomial_mul]
    split_ifs with hle
    · obtain ⟨s, hs⟩ : ∃ s, J s ≠ K s := by
        by_contra h; push Not at h; exact hJK (funext h)
      have hle' := Finsupp.le_def.1 hle s
      simp only [reducedExponent_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hle'
      rw [coeff_pow_eq_coeff_expand_pow, coeff_expand_of_not_dvd p hp.out.ne_zero _ (i := s), zero_pow hp.out.ne_zero,
        mul_zero]
      simp only [Finsupp.tsub_apply, reducedExponent_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
      exact not_dvd_add_mul_sub (K s).2 (J s).2 (fun h => hs (Fin.ext h).symm) hle'
    · rfl
  · intro h; exact absurd (Finset.mem_univ K) h

end

section
variable {n p : ℕ} [hp : Fact p.Prime] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CharP Ω p]

noncomputable def pthRootPart (rt : Ω → Ω) (f : MvPowerSeries (Fin n) Ω) (K : Fin n → Fin p) :
    MvPowerSeries (Fin n) Ω := fun L => rt (coeff (reducedExponent K + p • L) f)

lemma coeff_pthRootPart (rt : Ω → Ω) (f : MvPowerSeries (Fin n) Ω) (K : Fin n → Fin p) (L : Fin n →₀ ℕ) :
    coeff L (pthRootPart rt f K) = rt (coeff (reducedExponent K + p • L) f) := rfl

theorem eq_sum_monomial_mul_pthRootPart_pow (rt : Ω → Ω) (hrt : ∀ c, rt c ^ p = c) (f : MvPowerSeries (Fin n) Ω) :
    f = ∑ J : Fin n → Fin p, monomial (reducedExponent J) (1 : Ω) * pthRootPart rt f J ^ p := by
  ext M
  rw [← reducedExponent_exponentMod_add_smul_exponentDiv (p := p) M, coeff_sum_monomial_mul_pow, coeff_pthRootPart, hrt]

lemma hasBoundedCoeffs_pthRootPart (rt : Ω → Ω) (hrt : ∀ c, rt c ^ p = c) {f : MvPowerSeries (Fin n) Ω} (hf : HasBoundedCoeffs f)
    (K : Fin n → Fin p) : HasBoundedCoeffs (pthRootPart rt f K) := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨max 1 C, fun L => ?_⟩
  rw [coeff_pthRootPart]
  set c := coeff (reducedExponent K + p • L) f
  have h1 : ‖rt c‖ ^ p = ‖c‖ := by rw [← norm_pow, hrt]
  by_cases h : ‖rt c‖ ≤ 1
  · exact le_max_of_le_left h
  · exact le_max_of_le_right ((le_self_pow₀ (not_le.1 h).le hp.out.ne_zero).trans (h1 ▸ hC _))

lemma hasBoundedCoeffs_monomial (e : Fin n →₀ ℕ) : HasBoundedCoeffs (monomial e (1 : Ω)) :=
  ⟨1, fun I => by rw [coeff_monomial]; split_ifs <;> simp⟩

lemma hasBoundedCoeffs_sum_monomial_mul_pow (g : (Fin n → Fin p) → MvPowerSeries (Fin n) Ω) (hg : ∀ J, HasBoundedCoeffs (g J)) :
    HasBoundedCoeffs (∑ J, monomial (reducedExponent J) (1 : Ω) * g J ^ p) :=
  hasBoundedCoeffs_sum _ _ fun J _ => hasBoundedCoeffs_mul (hasBoundedCoeffs_monomial _) (hasBoundedCoeffs_pow (hg J) _)

theorem pow_mul_weightedSupNorm_pow_le {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) (g : (Fin n → Fin p) → MvPowerSeries (Fin n) Ω)
    (hg : ∀ J, HasBoundedCoeffs (g J)) (K : Fin n → Fin p) :
    r ^ (reducedExponent K).degree * weightedSupNorm r (g K) ^ p ≤ weightedSupNorm r (∑ J, monomial (reducedExponent J) (1 : Ω) * g J ^ p) := by
  have hy := hasBoundedCoeffs_sum_monomial_mul_pow g hg
  have hK : 0 < r ^ (reducedExponent K).degree := pow_pos hr0 _
  rw [← weightedSupNorm_pow (hg K) hr0 hr1, mul_comm, ← le_div_iff₀ hK]
  refine weightedSupNorm_le fun M => ?_
  by_cases hM : ∀ s, p ∣ M s
  · obtain ⟨L, hL⟩ : ∃ L, M = p • L := ⟨exponentDiv p M, by
      ext s; simp [exponentDiv]; exact (Nat.mul_div_cancel' (hM s)).symm⟩
    subst hL
    rw [coeff_pow_eq_coeff_expand_pow, coeff_expand_smul, le_div_iff₀ hK]
    have h2 := le_weightedSupNorm hy hr0.le hr1 (reducedExponent K + p • L)
    rw [coeff_sum_monomial_mul_pow] at h2
    calc ‖coeff L (g K) ^ p‖ * r ^ (p • L).degree * r ^ (reducedExponent K).degree
        = ‖coeff L (g K) ^ p‖ * r ^ (reducedExponent K + p • L).degree := by
          rw [map_add, pow_add]; ring
      _ ≤ _ := h2
  · push Not at hM
    obtain ⟨s, hs⟩ := hM
    rw [coeff_pow_eq_coeff_expand_pow, coeff_expand_of_not_dvd p hp.out.ne_zero _ hs, zero_pow hp.out.ne_zero,
      norm_zero, zero_mul]
    exact div_nonneg (weightedSupNorm_nonneg hr0.le _) hK.le

end
end Desingularization.PowerSeriesHomomorphisms.WeightedSupNorm

end PthRootDecomposition
