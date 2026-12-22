module

public import Desingularization.LogResolution.PurelyInseparableApproximation.FieldTower
public import Desingularization.CompleteValuedFields.SupNormEvalTsum
public import Mathlib.Analysis.Normed.Field.Instances
public import Mathlib.Analysis.Normed.Field.WithAbs
public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.RingTheory.Valuation.ExtendToLocalization
public import Mathlib.RingTheory.MvPowerSeries.Expand

@[expose] public section

section BoundedSeriesCompletion

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.SeriesFieldCompletion
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable (σ : Type) [Fintype σ] (N : Type u) [NormedField N] [IsUltrametricDist N]

noncomputable abbrev boundedSubring : Subring (MvPowerSeries σ N) := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries σ N).toSubring

variable {σ N}

lemma mem_boundedSubring {f : MvPowerSeries σ N} : f ∈ boundedSubring σ N ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f := Iff.rfl

lemma supNorm_mul {f g : MvPowerSeries σ N} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) :
    Desingularization.NonarchimedeanAnalysis.supNorm (f * g) = Desingularization.NonarchimedeanAnalysis.supNorm f * Desingularization.NonarchimedeanAnalysis.supNorm g := by
  let _ : LinearOrder σ := LinearOrder.lift' (Fintype.equivFin σ) (Fintype.equivFin σ).injective
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_mul hf hg

lemma hasBoundedCoeffs_coe (f : boundedSubring σ N) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f : MvPowerSeries σ N) := f.2

noncomputable def supNorm (f : boundedSubring σ N) : ℝ≥0 := ⟨Desingularization.NonarchimedeanAnalysis.supNorm (f : MvPowerSeries σ N), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _⟩

lemma coe_supNorm (f : boundedSubring σ N) : (supNorm f : ℝ) = Desingularization.NonarchimedeanAnalysis.supNorm (f : MvPowerSeries σ N) := rfl

variable (σ N)

noncomputable def supValuation : Valuation (boundedSubring σ N) ℝ≥0 where
  toFun f := supNorm f
  map_zero' := by apply NNReal.eq; rw [coe_supNorm]; simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_zero]
  map_one' := by apply NNReal.eq; rw [coe_supNorm]; simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_one]
  map_mul' f g := by
    apply NNReal.eq; rw [NNReal.coe_mul, coe_supNorm, coe_supNorm, coe_supNorm]
    exact supNorm_mul (hasBoundedCoeffs_coe f) (hasBoundedCoeffs_coe g)
  map_add_le_max' f g := by
    have h := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_add_le (hasBoundedCoeffs_coe f) (hasBoundedCoeffs_coe g)
    show supNorm (f + g) ≤ max (supNorm f) (supNorm g)
    rw [← NNReal.coe_le_coe, NNReal.coe_max, coe_supNorm, coe_supNorm, coe_supNorm]
    simpa using h

variable {σ N}

lemma supValuation_apply (f : boundedSubring σ N) : (supValuation σ N f : ℝ) = Desingularization.NonarchimedeanAnalysis.supNorm (f : MvPowerSeries σ N) := rfl

lemma nonZeroDivisors_le_primeCompl_supp_supValuation : nonZeroDivisors (boundedSubring σ N) ≤ (supValuation σ N).supp.primeCompl := by
  intro f hf hmem'
  have hmem : supValuation σ N f = 0 := (Valuation.mem_supp_iff _ _).1 hmem'
  have h0 : Desingularization.NonarchimedeanAnalysis.supNorm (f : MvPowerSeries σ N) = 0 := by
    have := congrArg (fun x : ℝ≥0 => (x : ℝ)) hmem; simpa [supValuation_apply] using this
  have : (f : MvPowerSeries σ N) = 0 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_supNorm_eq_zero (hasBoundedCoeffs_coe f) h0
  exact nonZeroDivisors.ne_zero hf (Subtype.ext this)

variable (σ N)

abbrev fractionField := FractionRing (boundedSubring σ N)

noncomputable def fractionFieldValuation : Valuation (fractionField σ N) ℝ≥0 := (supValuation σ N).extendToLocalization nonZeroDivisors_le_primeCompl_supp_supValuation (fractionField σ N)

noncomputable def supAbsoluteValue : AbsoluteValue (fractionField σ N) ℝ where
  toFun x := (fractionFieldValuation σ N x : ℝ)
  map_mul' x y := by simp [map_mul]
  nonneg' x := (fractionFieldValuation σ N x).2
  eq_zero' x := by simp
  add_le' x y := by
    have h := (fractionFieldValuation σ N).map_add x y
    have h' : (fractionFieldValuation σ N (x + y) : ℝ) ≤ max (fractionFieldValuation σ N x : ℝ) (fractionFieldValuation σ N y) := by exact_mod_cast h
    exact h'.trans (max_le_add_of_nonneg (fractionFieldValuation σ N x).2 (fractionFieldValuation σ N y).2)

abbrev completion := UniformSpace.Completion (WithAbs (supAbsoluteValue σ N))

variable {σ N}

lemma supAbsoluteValue_add_le_max (x y : fractionField σ N) : supAbsoluteValue σ N (x + y) ≤ max (supAbsoluteValue σ N x) (supAbsoluteValue σ N y) := by
  have h := (fractionFieldValuation σ N).map_add x y
  show (fractionFieldValuation σ N (x + y) : ℝ) ≤ max (fractionFieldValuation σ N x : ℝ) (fractionFieldValuation σ N y)
  exact_mod_cast h

lemma supAbsoluteValue_algebraMap (f : boundedSubring σ N) : supAbsoluteValue σ N (algebraMap (boundedSubring σ N) (fractionField σ N) f) = Desingularization.NonarchimedeanAnalysis.supNorm (f : MvPowerSeries σ N) := by
  show (fractionFieldValuation σ N _ : ℝ) = _
  rw [fractionFieldValuation, Valuation.extendToLocalization_apply_map_apply]; rfl

instance instIsUltrametricDistCompletion : IsUltrametricDist (completion σ N) := by
  apply IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
  intro x y
  refine UniformSpace.Completion.induction_on₂ x y ?_ ?_
  · exact isClosed_le (continuous_norm.comp continuous_add)
      ((continuous_norm.comp continuous_fst).max (continuous_norm.comp continuous_snd))
  · intro a b
    rw [← UniformSpace.Completion.coe_add, UniformSpace.Completion.norm_coe,
      UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe,
      WithAbs.norm_eq_apply_ofAbs, WithAbs.norm_eq_apply_ofAbs, WithAbs.norm_eq_apply_ofAbs,
      WithAbs.ofAbs_add]
    exact supAbsoluteValue_add_le_max _ _

variable (σ N)

noncomputable def fractionFieldToCompletion : fractionField σ N →+* completion σ N :=
  (UniformSpace.Completion.coeRingHom).comp
    ((WithAbs.equiv (supAbsoluteValue σ N)).symm : fractionField σ N ≃+* WithAbs (supAbsoluteValue σ N)).toRingHom

noncomputable def toCompletion : boundedSubring σ N →+* completion σ N := (fractionFieldToCompletion σ N).comp (algebraMap (boundedSubring σ N) (fractionField σ N))

variable {σ N}

lemma norm_toCompletion (f : boundedSubring σ N) : ‖toCompletion σ N f‖ = Desingularization.NonarchimedeanAnalysis.supNorm (f : MvPowerSeries σ N) := by
  show ‖((WithAbs.toAbs (supAbsoluteValue σ N) (algebraMap (boundedSubring σ N) (fractionField σ N) f) : WithAbs _) : completion σ N)‖ = _
  rw [UniformSpace.Completion.norm_coe, WithAbs.norm_toAbs_eq, supAbsoluteValue_algebraMap]

lemma exists_norm_sub_toCompletion_div_lt (x : completion σ N) (e : ℝ) (he : 0 < e) :
    ∃ f g : boundedSubring σ N, ‖x - toCompletion σ N f / toCompletion σ N g‖ < e := by
  obtain ⟨y, hy⟩ := Metric.denseRange_iff.1 (UniformSpace.Completion.denseRange_coe
    (α := WithAbs (supAbsoluteValue σ N))) x e he
  obtain ⟨a, b, _, hab⟩ := IsFractionRing.div_surjective (A := boundedSubring σ N) (WithAbs.ofAbs y)
  refine ⟨a, b, ?_⟩
  have : toCompletion σ N a / toCompletion σ N b = (y : completion σ N) := by
    have h1 : toCompletion σ N a / toCompletion σ N b =
        fractionFieldToCompletion σ N (algebraMap (boundedSubring σ N) (fractionField σ N) a / algebraMap (boundedSubring σ N) (fractionField σ N) b) := by
      rw [map_div₀]; rfl
    rw [h1, hab]; rfl
  rw [this, ← dist_eq_norm]; exact hy
end
end Desingularization.LogResolution.DeckTransformations.SeriesFieldCompletion

end BoundedSeriesCompletion

section PBasisDigitExpansion

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.SeriesFieldCompletion
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {N : Type u} [NormedField N] [IsUltrametricDist N]
  {p : ℕ} [hp : Fact p.Prime] [CharP N p]

noncomputable def exponentOfDigits (J : σ → Fin p) : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun m => (J m : ℕ)

lemma exponentOfDigits_apply (J : σ → Fin p) (m : σ) : exponentOfDigits J m = J m := by simp [exponentOfDigits]

lemma pow_char_eq_map_frobenius_expand (g : MvPowerSeries σ N) :
    g ^ p = map (frobenius N p) (expand p hp.out.ne_zero g) := by
  haveI : ExpChar N p := ExpChar.prime hp.out
  exact (map_frobenius_expand p _).symm

lemma coeff_smul_pow_char (g : MvPowerSeries σ N) (K' : σ →₀ ℕ) : coeff (p • K') (g ^ p) = coeff K' g ^ p := by
  rw [pow_char_eq_map_frobenius_expand, coeff_map, coeff_expand_smul, frobenius_def]

lemma coeff_pow_char_eq_zero_of_not_dvd (g : MvPowerSeries σ N) {K : σ →₀ ℕ} {m : σ} (h : ¬ p ∣ K m) :
    coeff K (g ^ p) = 0 := by
  rw [pow_char_eq_map_frobenius_expand, coeff_map, coeff_expand_of_not_dvd _ _ _ h, map_zero]

lemma eq_of_lt_of_dvd_add_mul_sub {a b c : ℕ} (ha : a < p) (hb : b < p) (hle : a ≤ b + p * c) (hd : p ∣ b + p * c - a) :
    a = b := by
  obtain ⟨e, he⟩ := hd
  have h1 : b + p * c = a + p * e := by omega
  have h2 := congrArg (· % p) h1
  simp only [Nat.add_mul_mod_self_left] at h2
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, eq_comm] at h2

lemma coeff_monomial_mul_pow_char (J J' : σ → Fin p) (K' : σ →₀ ℕ) (g : MvPowerSeries σ N) :
    coeff (exponentOfDigits J' + p • K') (monomial (exponentOfDigits J) (1 : N) * g ^ p) = if J = J' then coeff K' g ^ p else 0 := by
  classical
  rw [coeff_monomial_mul]
  by_cases hJ : J = J'
  · subst hJ
    rw [if_pos le_self_add, if_pos rfl, add_tsub_cancel_left, one_mul, coeff_smul_pow_char]
  · rw [if_neg hJ]
    split_ifs with hle
    · obtain ⟨m, hm⟩ := Function.ne_iff.1 hJ
      rw [coeff_pow_char_eq_zero_of_not_dvd (m := m), mul_zero]
      intro hd
      apply hm
      have hle' := hle m
      simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        exponentOfDigits_apply] at hle'
      simp only [Finsupp.coe_tsub, Finsupp.coe_add, Finsupp.coe_smul, Pi.sub_apply, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, exponentOfDigits_apply] at hd
      exact Fin.ext (eq_of_lt_of_dvd_add_mul_sub (J m).2 (J' m).2 hle' hd)
    · rfl

def digits (K : σ →₀ ℕ) : σ → Fin p := fun m => ⟨K m % p, Nat.mod_lt _ hp.out.pos⟩

noncomputable def divExponent (K : σ →₀ ℕ) : σ →₀ ℕ := Finsupp.mapRange (· / p) (Nat.zero_div p) K

lemma exponentOfDigits_digits_add_smul_divExponent (K : σ →₀ ℕ) : exponentOfDigits (digits (p := p) K) + p • divExponent (p := p) K = K := by
  ext m
  simp [exponentOfDigits_apply, digits, divExponent, Nat.mod_add_div]

end

section
variable {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] {N : Type u}
  [NormedField N] [IsUltrametricDist N] {p : ℕ} [hp : Fact p.Prime] [CharP N p]

def digitMonomial (u : τ → N) (I : τ → Fin p) : N := ∏ i, u i ^ (I i : ℕ)

noncomputable def pBasisExpansion (u : τ → N) (f : (τ → Fin p) → (σ → Fin p) → MvPowerSeries σ N) :
    MvPowerSeries σ N :=
  ∑ I, ∑ J, C (digitMonomial u I) * (monomial (exponentOfDigits J) (1 : N) * f I J ^ p)

lemma coeff_pBasisExpansion (u : τ → N) (f : (τ → Fin p) → (σ → Fin p) → MvPowerSeries σ N) (J' : σ → Fin p)
    (K' : σ →₀ ℕ) : coeff (exponentOfDigits J' + p • K') (pBasisExpansion u f) = ∑ I, digitMonomial u I * coeff K' (f I J') ^ p := by
  simp only [pBasisExpansion, map_sum, coeff_C_mul, coeff_monomial_mul_pow_char]
  simp [mul_ite, Finset.sum_ite_eq']

lemma le_rpow_inv_of_pow_le {a B : ℝ} (ha : 0 ≤ a) (hB : 0 ≤ B) (h : a ^ p ≤ B) :
    a ≤ B ^ ((p : ℝ)⁻¹) := by
  have hp0 : p ≠ 0 := hp.out.ne_zero
  rw [← pow_le_pow_iff_left₀ ha (Real.rpow_nonneg hB _) hp0, Real.rpow_inv_natCast_pow hB hp0]
  exact h

lemma supNorm_pow_le_supNorm_pBasisExpansion {u : τ → N} (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u)
    (f : (τ → Fin p) → (σ → Fin p) → MvPowerSeries σ N) (hS : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (pBasisExpansion u f))
    (I₀ : τ → Fin p) (J₀ : σ → Fin p) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f I₀ J₀) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (f I₀ J₀) ^ p ≤ Desingularization.NonarchimedeanAnalysis.supNorm (pBasisExpansion u f) := by
  have hc : ∀ K', ‖coeff K' (f I₀ J₀)‖ ^ p ≤ Desingularization.NonarchimedeanAnalysis.supNorm (pBasisExpansion u f) := by
    intro K'
    have h1 := (hu.2 (fun I => coeff K' (f I J₀)) I₀).1
    have h3 : ‖∑ I, digitMonomial u I * coeff K' (f I J₀) ^ p‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (pBasisExpansion u f) := by
      rw [← coeff_pBasisExpansion]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hS _
    exact h1.trans h3
  have hB := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg (pBasisExpansion u f)
  have hle : ∀ K', ‖coeff K' (f I₀ J₀)‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (pBasisExpansion u f) ^ ((p : ℝ)⁻¹) := fun K' =>
    le_rpow_inv_of_pow_le (norm_nonneg _) hB (hc K')
  refine ⟨⟨_, hle⟩, ?_⟩
  have h2 : Desingularization.NonarchimedeanAnalysis.supNorm (f I₀ J₀) ≤ _ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Real.rpow_nonneg hB _) hle
  calc Desingularization.NonarchimedeanAnalysis.supNorm (f I₀ J₀) ^ p ≤ (Desingularization.NonarchimedeanAnalysis.supNorm (pBasisExpansion u f) ^ ((p : ℝ)⁻¹)) ^ p :=
        pow_le_pow_left₀ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) h2 p
    _ = _ := Real.rpow_inv_natCast_pow hB hp.out.ne_zero

lemma exists_eq_pBasisExpansion {u : τ → N} (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) (F : MvPowerSeries σ N) (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) :
    ∃ f : (τ → Fin p) → (σ → Fin p) → MvPowerSeries σ N, (∀ I J, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f I J)) ∧ F = pBasisExpansion u f := by
  choose a ha using hu.1
  let f : (τ → Fin p) → (σ → Fin p) → MvPowerSeries σ N :=
    fun I J K' => a (coeff (exponentOfDigits J + p • K') F) I
  have hS : F = pBasisExpansion u f := by
    ext K
    rw [← exponentOfDigits_digits_add_smul_divExponent (p := p) K, coeff_pBasisExpansion]
    exact ha _
  refine ⟨f, fun I J => ?_, hS⟩
  exact (supNorm_pow_le_supNorm_pBasisExpansion hu f (hS ▸ hF) I J).1

lemma hasBoundedCoeffs_monomial (n : σ →₀ ℕ) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (monomial n (1 : N)) := by
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_of_norm_coeff_le (C := 1) fun K => ?_
  rw [coeff_monomial]; split_ifs <;> simp

lemma hasBoundedCoeffs_pBasisExpansion (u : τ → N) (f : (τ → Fin p) → (σ → Fin p) → MvPowerSeries σ N)
    (hf : ∀ I J, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f I J)) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (pBasisExpansion u f) := by
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun I _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun J _ => ?_
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hasBoundedCoeffs_monomial _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow (hf I J) p))

end
end Desingularization.LogResolution.DeckTransformations.SeriesFieldCompletion

end PBasisDigitExpansion

section PBasisSum

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.SeriesFieldCompletion
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] {N : Type u}
  [NormedField N] [IsUltrametricDist N] {p : ℕ} [hp : Fact p.Prime] [CharP N p]

lemma prod_monomial_single (J : σ → ℕ) (s : Finset σ) :
    ∏ m ∈ s, (monomial (Finsupp.single m (J m)) (1 : N) : MvPowerSeries σ N) =
      monomial (∑ m ∈ s, Finsupp.single m (J m)) 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, monomial_mul_monomial, one_mul]

lemma prod_X_pow_eq_monomial (J : σ → Fin p) :
    ∏ m, (X m : MvPowerSeries σ N) ^ (J m : ℕ) = monomial (exponentOfDigits J) 1 := by
  simp_rw [X_pow_eq]
  rw [prod_monomial_single (fun m => (J m : ℕ)), exponentOfDigits, Finsupp.equivFunOnFinite_symm_eq_sum]

lemma sum_sumElim {M : Type*} [AddCommMonoid M] (g : (τ ⊕ σ → Fin p) → M) :
    ∑ I, g I = ∑ I : τ → Fin p, ∑ J : σ → Fin p, g (Sum.elim I J) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow τ σ (Fin p)).symm _ _ fun x => rfl).symm

variable (σ N) in
noncomputable def constBounded : N →+* boundedSubring σ N where
  toFun a := ⟨C a, mem_boundedSubring.2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C a)⟩
  map_one' := Subtype.ext (map_one (C (σ := σ) (R := N)))
  map_mul' a b := Subtype.ext (map_mul (C (σ := σ) (R := N)) a b)
  map_zero' := Subtype.ext (map_zero (C (σ := σ) (R := N)))
  map_add' a b := Subtype.ext (map_add (C (σ := σ) (R := N)) a b)

lemma norm_toCompletion_constBounded (a : N) : ‖toCompletion σ N (constBounded σ N a)‖ = ‖a‖ := by
  rw [norm_toCompletion]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_C a

lemma charP_completion : CharP (completion σ N) p := by
  have hinj : Function.Injective ((toCompletion σ N).comp (constBounded σ N)) := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have h := norm_toCompletion_constBounded (σ := σ) a
    rw [show toCompletion σ N (constBounded σ N a) = 0 from ha, norm_zero] at h
    exact norm_eq_zero.1 h.symm
  exact charP_of_injective_ringHom hinj p

noncomputable def boundedX (m : σ) : boundedSubring σ N := ⟨X m, mem_boundedSubring.2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m)⟩

variable (σ N) in
noncomputable def basisFamily (u : τ → N) : τ ⊕ σ → completion σ N :=
  Sum.elim (fun i => toCompletion σ N (constBounded σ N (u i))) fun m => toCompletion σ N (boundedX m)

variable (σ N p) in
noncomputable def pBasisSum (u : τ → N) (a : (τ ⊕ σ → Fin p) → completion σ N) : completion σ N :=
  ∑ I, (∏ m, basisFamily σ N u m ^ (I m : ℕ)) * a I ^ p

lemma prod_basisFamily_pow (u : τ → N) (I : τ → Fin p) (J : σ → Fin p) :
    ∏ m, basisFamily σ N u m ^ ((Sum.elim I J m : Fin p) : ℕ) =
      toCompletion σ N ⟨C (digitMonomial u I) * monomial (exponentOfDigits J) (1 : N), mem_boundedSubring.2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (hasBoundedCoeffs_monomial _))⟩ := by
  rw [Fintype.prod_sum_type]
  simp only [basisFamily, Sum.elim_inl, Sum.elim_inr]
  have h1 : ∏ i, toCompletion σ N (constBounded σ N (u i)) ^ (I i : ℕ) = toCompletion σ N (constBounded σ N (digitMonomial u I)) := by
    rw [digitMonomial, map_prod, map_prod]; simp [map_pow]
  have h2 : ∏ m, toCompletion σ N (boundedX m) ^ (J m : ℕ) =
      toCompletion σ N ⟨monomial (exponentOfDigits J) (1 : N), mem_boundedSubring.2 (hasBoundedCoeffs_monomial _)⟩ := by
    simp_rw [← map_pow, ← map_prod]
    congr 1; apply Subtype.ext
    have hx := prod_X_pow_eq_monomial (N := N) J
    show (boundedSubring σ N).subtype (∏ m, boundedX m ^ (J m : ℕ)) = monomial (exponentOfDigits J) (1 : N)
    rw [map_prod]; simp only [map_pow]; exact hx
  rw [h1, h2, ← map_mul]; rfl

lemma pBasisSum_toCompletion (u : τ → N) (a : (τ ⊕ σ → Fin p) → boundedSubring σ N) :
    pBasisSum σ N p u (fun I => toCompletion σ N (a I)) =
      toCompletion σ N ⟨pBasisExpansion u (fun I J => (a (Sum.elim I J) : MvPowerSeries σ N)),
        mem_boundedSubring.2 (hasBoundedCoeffs_pBasisExpansion u _ fun _ _ => hasBoundedCoeffs_coe _)⟩ := by
  rw [pBasisSum, sum_sumElim]
  simp only [prod_basisFamily_pow]
  simp_rw [← map_pow, ← map_mul, ← map_sum]
  congr 1; apply Subtype.ext
  simp [pBasisExpansion, mul_assoc]

lemma pBasisSum_mul_right (u : τ → N) (a : (τ ⊕ σ → Fin p) → completion σ N) (y : completion σ N) :
    pBasisSum σ N p u (fun I => a I * y) = pBasisSum σ N p u a * y ^ p := by
  simp only [pBasisSum, mul_pow, Finset.sum_mul, mul_assoc]

end
end Desingularization.LogResolution.DeckTransformations.SeriesFieldCompletion

end PBasisSum

section PBasisSumDensity

open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.LogResolution.DeckTransformations.SeriesFieldCompletion
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] {N : Type u}
  [NormedField N] [IsUltrametricDist N] {p : ℕ} [hp : Fact p.Prime] [CharP N p]

lemma norm_toCompletion_pow_le_norm_pBasisSum {u : τ → N} (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) (a : (τ ⊕ σ → Fin p) → boundedSubring σ N)
    (J : τ ⊕ σ → Fin p) : ‖toCompletion σ N (a J)‖ ^ p ≤ ‖pBasisSum σ N p u (fun I => toCompletion σ N (a I))‖ := by
  rw [pBasisSum_toCompletion, norm_toCompletion, norm_toCompletion]
  have h := (supNorm_pow_le_supNorm_pBasisExpansion hu (fun I J => (a (Sum.elim I J) : MvPowerSeries σ N))
    (hasBoundedCoeffs_pBasisExpansion u _ fun _ _ => hasBoundedCoeffs_coe _) (fun i => J (Sum.inl i)) (fun m => J (Sum.inr m))).2
  have hJ : Sum.elim (fun i => J (Sum.inl i)) (fun m => J (Sum.inr m)) = J :=
    Sum.elim_comp_inl_inr J
  rw [hJ] at h
  exact h

lemma fractionFieldToCompletion_algebraMap (f : boundedSubring σ N) : fractionFieldToCompletion σ N (algebraMap (boundedSubring σ N) (fractionField σ N) f) = toCompletion σ N f := rfl

lemma norm_fractionFieldToCompletion_pow_le_norm_pBasisSum {u : τ → N} (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) (x : (τ ⊕ σ → Fin p) → fractionField σ N)
    (J : τ ⊕ σ → Fin p) : ‖fractionFieldToCompletion σ N (x J)‖ ^ p ≤ ‖pBasisSum σ N p u (fun I => fractionFieldToCompletion σ N (x I))‖ := by
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (boundedSubring σ N)) Finset.univ x
  choose y hy using fun I => hd I (Finset.mem_univ I)
  have hd0 : algebraMap (boundedSubring σ N) (fractionField σ N) (d : boundedSubring σ N) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors d.2
  have hz0 : toCompletion σ N (d : boundedSubring σ N) ≠ 0 := by
    rw [← fractionFieldToCompletion_algebraMap]; exact (map_ne_zero (fractionFieldToCompletion σ N)).2 hd0
  have hx : ∀ I, fractionFieldToCompletion σ N (x I) = toCompletion σ N (y I) * (toCompletion σ N (d : boundedSubring σ N))⁻¹ := by
    intro I
    rw [eq_mul_inv_iff_mul_eq₀ hz0, ← fractionFieldToCompletion_algebraMap, ← fractionFieldToCompletion_algebraMap, ← map_mul, hy I, Algebra.smul_def,
      mul_comm]
  simp_rw [hx]
  rw [pBasisSum_mul_right, norm_mul, norm_mul, norm_pow, mul_pow]
  exact mul_le_mul_of_nonneg_right (norm_toCompletion_pow_le_norm_pBasisSum hu y J) (pow_nonneg (norm_nonneg _) _)

lemma denseRange_fractionFieldToCompletion : DenseRange (fractionFieldToCompletion σ N) := by
  have : Set.range (fractionFieldToCompletion σ N) = Set.range ((↑) : WithAbs (supAbsoluteValue σ N) → completion σ N) := by
    ext z; constructor
    · rintro ⟨y, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨y, rfl⟩; exact ⟨WithAbs.ofAbs y, rfl⟩
  show Dense (Set.range _)
  rw [this]; exact UniformSpace.Completion.denseRange_coe

lemma continuous_pBasisSum (u : τ → N) : Continuous (pBasisSum σ N p u) := by
  unfold pBasisSum
  exact continuous_finsetSum _ fun I _ => continuous_const.mul ((continuous_apply I).pow p)

lemma norm_pow_le_norm_pBasisSum {u : τ → N} (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) (a : (τ ⊕ σ → Fin p) → completion σ N)
    (J : τ ⊕ σ → Fin p) : ‖a J‖ ^ p ≤ ‖pBasisSum σ N p u a‖ := by
  have hd : DenseRange (Pi.map fun _ : τ ⊕ σ → Fin p => fractionFieldToCompletion σ N) :=
    DenseRange.piMap fun _ => denseRange_fractionFieldToCompletion
  refine hd.induction_on (p := fun a => ‖a J‖ ^ p ≤ ‖pBasisSum σ N p u a‖) a ?_ ?_
  · exact isClosed_le (((continuous_apply J).norm).pow p) (continuous_pBasisSum u).norm
  · intro x; exact norm_fractionFieldToCompletion_pow_le_norm_pBasisSum hu x J

lemma pBasisSum_sub (u : τ → N) (a b : (τ ⊕ σ → Fin p) → completion σ N) :
    pBasisSum σ N p u (a - b) = pBasisSum σ N p u a - pBasisSum σ N p u b := by
  have := charP_completion (σ := σ) (N := N) (p := p)
  simp only [pBasisSum, Pi.sub_apply, sub_pow_char, mul_sub, Finset.sum_sub_distrib]

lemma pBasisSum_zero (u : τ → N) : pBasisSum σ N p u 0 = 0 := by
  simp [pBasisSum, zero_pow hp.out.ne_zero]

end
end Desingularization.LogResolution.DeckTransformations.SeriesFieldCompletion

end PBasisSumDensity

section PBasisSumRepresentation

open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.LogResolution.DeckTransformations.SeriesFieldCompletion
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] {N : Type u}
  [NormedField N] [IsUltrametricDist N] {p : ℕ} [hp : Fact p.Prime] [CharP N p]

lemma exists_pBasisSum_eq_toCompletion {u : τ → N} (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) (F : boundedSubring σ N) :
    ∃ a, pBasisSum σ N p u a = toCompletion σ N F := by
  obtain ⟨f, hf, hF⟩ := exists_eq_pBasisExpansion hu (F : MvPowerSeries σ N) (hasBoundedCoeffs_coe F)
  let aO : (τ ⊕ σ → Fin p) → boundedSubring σ N := fun I =>
    ⟨f (fun i => I (Sum.inl i)) (fun m => I (Sum.inr m)), mem_boundedSubring.2 (hf _ _)⟩
  refine ⟨fun I => toCompletion σ N (aO I), ?_⟩
  rw [pBasisSum_toCompletion]
  congr 1
  apply Subtype.ext
  exact hF.symm

lemma exists_norm_sub_pBasisSum_lt {u : τ → N} (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) (x : completion σ N) (e : ℝ) (he : 0 < e) :
    ∃ a, ‖x - pBasisSum σ N p u a‖ < e := by
  obtain ⟨f, g, hfg⟩ := exists_norm_sub_toCompletion_div_lt x e he
  by_cases hg : toCompletion σ N g = 0
  · refine ⟨0, ?_⟩
    rw [pBasisSum_zero]
    rw [hg, div_zero] at hfg
    exact hfg
  · obtain ⟨a, ha⟩ := exists_pBasisSum_eq_toCompletion (σ := σ) hu (f * g ^ (p - 1))
    refine ⟨fun I => a I * (toCompletion σ N g)⁻¹, ?_⟩
    obtain ⟨q, hq⟩ : ∃ q, p = q + 1 := ⟨p - 1, (Nat.succ_pred_eq_of_pos hp.out.pos).symm⟩
    have hz : toCompletion σ N g ^ q * ((toCompletion σ N g)⁻¹) ^ (q + 1) = (toCompletion σ N g)⁻¹ := by
      rw [inv_pow, pow_succ, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero q hg), one_mul]
    have key : toCompletion σ N (f * g ^ (p - 1)) * ((toCompletion σ N g)⁻¹) ^ p = toCompletion σ N f / toCompletion σ N g := by
      rw [map_mul, map_pow, hq, Nat.add_sub_cancel, mul_assoc, hz, div_eq_mul_inv]
    rw [pBasisSum_mul_right, ha, key]
    exact hfg

lemma exists_eq_pBasisSum {u : τ → N} (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) (x : completion σ N) : ∃ a, x = pBasisSum σ N p u a := by
  have hp0 : p ≠ 0 := hp.out.ne_zero
  have hr : ∀ n : ℕ, 0 < ((1 / 2 : ℝ) ^ n) ^ p := fun n => by positivity
  choose a ha using fun n : ℕ => exists_norm_sub_pBasisSum_lt (σ := σ) hu x _ (hr n)
  have hstep : ∀ n I, dist (a n I) (a (n + 1) I) ≤ 2 / 2 / 2 ^ n := by
    intro n I
    rw [dist_eq_norm]
    have h1 := norm_pow_le_norm_pBasisSum hu (a n - a (n + 1)) I
    rw [pBasisSum_sub, Pi.sub_apply] at h1
    have h2 : ‖pBasisSum σ N p u (a n) - pBasisSum σ N p u (a (n + 1))‖ < ((1 / 2 : ℝ) ^ n) ^ p := by
      have e : pBasisSum σ N p u (a n) - pBasisSum σ N p u (a (n + 1)) =
          (x - pBasisSum σ N p u (a (n + 1))) - (x - pBasisSum σ N p u (a n)) := by ring
      rw [e]
      have hm := IsUltrametricDist.norm_add_le_max (x - pBasisSum σ N p u (a (n + 1)))
        (-(x - pBasisSum σ N p u (a n)))
      rw [norm_neg, ← sub_eq_add_neg] at hm
      refine lt_of_le_of_lt hm (max_lt ?_ (ha n))
      refine lt_of_lt_of_le (ha (n + 1)) ?_
      apply pow_le_pow_left₀ (by positivity)
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)
    have h3 : ‖a n I - a (n + 1) I‖ < (1 / 2 : ℝ) ^ n :=
      (pow_lt_pow_iff_left₀ (norm_nonneg _) (by positivity) hp0).1 (h1.trans_lt h2)
    have : (2 : ℝ) / 2 / 2 ^ n = (1 / 2) ^ n := by rw [one_div_pow]; ring
    rw [this]
    exact h3.le
  choose b hb using fun I => cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric_two (fun n => hstep n I))
  have hab : Tendsto a atTop (𝓝 b) := tendsto_pi_nhds.2 hb
  have h1 : Tendsto (fun n => pBasisSum σ N p u (a n)) atTop (𝓝 (pBasisSum σ N p u b)) :=
    ((continuous_pBasisSum u).tendsto b).comp hab
  have h2 : Tendsto (fun n => pBasisSum σ N p u (a n)) atTop (𝓝 x) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Tendsto (fun n : ℕ => ((1 / 2 : ℝ) ^ n) ^ p) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).pow p
      rwa [zero_pow hp0] at this
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) h0
    rw [norm_sub_rev]
    exact (ha n).le
  exact ⟨b, tendsto_nhds_unique h2 h1⟩

end
end Desingularization.LogResolution.DeckTransformations.SeriesFieldCompletion

end PBasisSumRepresentation

section CompletedBoundedSeriesField

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.DeckTransformations.SeriesFieldCompletion

theorem completedBoundedSeriesFieldExists {p : ℕ} [Fact p.Prime] : CompletedBoundedSeriesFieldExists.{u} p := by
  intro N _ _ _ σ τ _ _ _ _ u hu
  refine ⟨completion σ N, inferInstance, inferInstance, inferInstance, boundedSubring σ N, toCompletion σ N, boundedX,
    fun f => mem_boundedSubring, norm_toCompletion, fun m => rfl, exists_norm_sub_toCompletion_div_lt, ?_⟩
  intro c hc
  have hcO : ∀ i, c i = constBounded σ N (u i) := fun i => Subtype.ext (hc i)
  have he : (Sum.elim (fun i => toCompletion σ N (c i)) fun m => toCompletion σ N (boundedX m)) = basisFamily σ N u := by
    funext m
    cases m with
    | inl i => simp only [Sum.elim_inl, basisFamily, hcO]
    | inr m => simp only [Sum.elim_inr, basisFamily]
  rw [he]
  refine ⟨fun x => exists_eq_pBasisSum hu x, fun a J => ⟨norm_pow_le_norm_pBasisSum hu a J, fun m => ?_⟩⟩
  cases m with
  | inl i =>
    simp only [basisFamily, Sum.elim_inl]
    rw [norm_toCompletion_constBounded]
    exact (hu.2 0 0).2 i
  | inr m =>
    simp only [basisFamily, Sum.elim_inr]
    rw [norm_toCompletion]
    exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_X m).le

end Desingularization.LogResolution.DeckTransformations

end CompletedBoundedSeriesField
