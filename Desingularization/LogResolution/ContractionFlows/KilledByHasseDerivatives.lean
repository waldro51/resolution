module

public import Desingularization.LogResolution.ContractionFlows.RadicialFibrations
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.RingTheory.MvPowerSeries.Expand
public import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

@[expose] public section

section HasseDerivAlong

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Finset.HasAntidiagonal

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.HasseDerivativeAlong

lemma charP_mvPowerSeries {σ : Type*} {R : Type*} [CommRing R] (p : ℕ) [CharP R p] :
    CharP (MvPowerSeries σ R) p :=
  have hi : Function.Injective (algebraMap R (MvPowerSeries σ R)) := by
    intro a b h
    rw [MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply] at h
    simpa using MvPowerSeries.C_injective h
  charP_of_injective_algebraMap hi p

section
variable {j : ℕ} {P : Type u} [NormedField P]
  (T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))

noncomputable def hasseDeriv (K : Fin j →₀ ℕ) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := coeff K (T f)

noncomputable def hasseDerivAlong (i : Fin j) (n : ℕ) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := hasseDeriv T (Finsupp.single i n) f

variable {T}

lemma hasseDeriv_add (K : Fin j →₀ ℕ) (f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : hasseDeriv T K (f + g) = hasseDeriv T K f + hasseDeriv T K g := by
  simp [hasseDeriv]

lemma hasseDeriv_sub (K : Fin j →₀ ℕ) (f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : hasseDeriv T K (f - g) = hasseDeriv T K f - hasseDeriv T K g := by
  simp [hasseDeriv]

lemma hasseDeriv_neg (K : Fin j →₀ ℕ) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : hasseDeriv T K (-f) = -hasseDeriv T K f := by
  simp [hasseDeriv]

lemma hasseDeriv_zero (K : Fin j →₀ ℕ) : hasseDeriv T K 0 = 0 := by simp [hasseDeriv]

lemma hasseDeriv_smul (K : Fin j →₀ ℕ) (c : P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : hasseDeriv T K (c • f) = c • hasseDeriv T K f := by
  simp only [hasseDeriv, map_smul]
  rw [Algebra.smul_def, MvPowerSeries.algebraMap_apply, coeff_C_mul, Algebra.smul_def]

lemma hasseDeriv_sum {ι : Type*} (s : Finset ι) (K : Fin j →₀ ℕ) (f : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    hasseDeriv T K (∑ x ∈ s, f x) = ∑ x ∈ s, hasseDeriv T K (f x) := by
  simp [hasseDeriv, map_sum]

lemma hasseDeriv_mul (K : Fin j →₀ ℕ) (f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    hasseDeriv T K (f * g) = ∑ x ∈ antidiagonal K, hasseDeriv T x.1 f * hasseDeriv T x.2 g := by
  simp [hasseDeriv, map_mul, coeff_mul]

lemma hasseDeriv_algebraMap (K : Fin j →₀ ℕ) (c : P) :
    hasseDeriv T K (algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) c) = if K = 0 then algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) c else 0 := by
  simp only [hasseDeriv, AlgHom.commutes]
  rw [MvPowerSeries.algebraMap_apply, coeff_C]

lemma hasseDeriv_one (K : Fin j →₀ ℕ) : hasseDeriv T K 1 = if K = 0 then 1 else 0 := by
  simpa using hasseDeriv_algebraMap (T := T) K 1

lemma hasseDeriv_order_zero_eq_self (hT : ∀ f, constantCoeff (T f) = f) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : hasseDeriv T 0 f = f := by
  simp [hasseDeriv, hT]

lemma hasseDerivAlong_add (i : Fin j) (n : ℕ) (f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : hasseDerivAlong T i n (f + g) = hasseDerivAlong T i n f + hasseDerivAlong T i n g :=
  hasseDeriv_add _ f g

lemma hasseDerivAlong_sub (i : Fin j) (n : ℕ) (f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : hasseDerivAlong T i n (f - g) = hasseDerivAlong T i n f - hasseDerivAlong T i n g :=
  hasseDeriv_sub _ f g

lemma hasseDerivAlong_smul (i : Fin j) (n : ℕ) (c : P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : hasseDerivAlong T i n (c • f) = c • hasseDerivAlong T i n f :=
  hasseDeriv_smul _ c f

lemma hasseDerivAlong_zero (i : Fin j) (n : ℕ) : hasseDerivAlong T i n 0 = 0 := hasseDeriv_zero _

lemma hasseDerivAlong_sum {ι : Type*} (s : Finset ι) (i : Fin j) (n : ℕ) (f : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    hasseDerivAlong T i n (∑ x ∈ s, f x) = ∑ x ∈ s, hasseDerivAlong T i n (f x) := hasseDeriv_sum s _ f

lemma hasseDerivAlong_mul (i : Fin j) (n : ℕ) (f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    hasseDerivAlong T i n (f * g) = ∑ x ∈ antidiagonal n, hasseDerivAlong T i x.1 f * hasseDerivAlong T i x.2 g := by
  simp only [hasseDerivAlong, hasseDeriv_mul, Finsupp.antidiagonal_single, Finset.sum_map]
  rfl

lemma hasseDerivAlong_order_zero_eq_self (hT : ∀ f, constantCoeff (T f) = f) (i : Fin j) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    hasseDerivAlong T i 0 f = f := by
  simp [hasseDerivAlong, hasseDeriv_order_zero_eq_self hT]

lemma hasseDerivAlong_algebraMap (i : Fin j) (n : ℕ) (c : P) :
    hasseDerivAlong T i n (algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) c) = if n = 0 then algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) c else 0 := by
  simp [hasseDerivAlong, hasseDeriv_algebraMap]

lemma hasseDerivAlong_one (i : Fin j) (n : ℕ) : hasseDerivAlong T i n 1 = if n = 0 then 1 else 0 := by
  simpa using hasseDerivAlong_algebraMap (T := T) i n 1

lemma hasseDerivAlong_C (i : Fin j) (n : ℕ) (c : P) : hasseDerivAlong T i n (C c) = if n = 0 then C c else 0 := by
  have := hasseDerivAlong_algebraMap (T := T) i n c
  rwa [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply] at this

lemma hasseDerivAlong_coord {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hT : IsTaylorExpansionInCoords β T) (i m : Fin j) (n : ℕ) :
    hasseDerivAlong T i n (β m) = if n = 0 then β m else if n = 1 ∧ m = i then 1 else 0 := by
  simp only [hasseDerivAlong, hasseDeriv, hT.2 m, map_add, coeff_C, coeff_X]
  by_cases hn : n = 0
  · subst hn
    have : ¬ (0 : Fin j →₀ ℕ) = Finsupp.single m 1 := by
      intro h
      have := congrArg (fun F : Fin j →₀ ℕ => F m) h
      simp at this
    simp [this]
  · have h1 : Finsupp.single i n ≠ 0 := by simpa using hn
    simp only [h1, if_false, zero_add, hn, Finsupp.single_eq_single_iff]
    by_cases h : n = 1 ∧ m = i
    · rw [if_pos (Or.inl ⟨h.2.symm, h.1⟩), if_pos h]
    · rw [if_neg, if_neg h]
      rintro (⟨h2, h3⟩ | ⟨h2, _⟩)
      · exact h ⟨h3, h2.symm⟩
      · exact h2

section
variable {p : ℕ} [Fact p.Prime] [CharP P p]

lemma hasseDerivAlong_pow_char_pow_mul (i : Fin j) (e n : ℕ) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    hasseDerivAlong T i (p ^ e * n) (f ^ p ^ e) = (hasseDerivAlong T i n f) ^ p ^ e := by
  haveI : CharP (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) p := charP_mvPowerSeries p
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  simp only [hasseDerivAlong, hasseDeriv, map_pow]
  rw [← map_iterateFrobenius_expand p hp (T f) e, coeff_map]
  have : Finsupp.single i (p ^ e * n) = (p ^ e) • Finsupp.single i n := by
    simp [Finsupp.smul_single]
  rw [this, coeff_expand_smul, iterateFrobenius_def]

lemma hasseDerivAlong_pow_char_pow_of_not_dvd (i : Fin j) (e m : ℕ) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (h : ¬ p ^ e ∣ m) :
    hasseDerivAlong T i m (f ^ p ^ e) = 0 := by
  haveI : CharP (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) p := charP_mvPowerSeries p
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  simp only [hasseDerivAlong, hasseDeriv, map_pow]
  rw [← map_iterateFrobenius_expand p hp (T f) e, coeff_map,
    coeff_expand_of_not_dvd _ _ _ (i := i) (by simpa using h), map_zero]

end
end

end Desingularization.LogResolution.ArtinSchreierFlows.HasseDerivativeAlong

end HasseDerivAlong

section LineTaylorCoeff

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Finset.HasAntidiagonal

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.HasseDerivativeAlong

lemma sum_antidiagonal_antidiagonal_reindex {R : Type*} [AddCommMonoid R] (n : ℕ) (X : ℕ → ℕ → ℕ → ℕ → R) :
    ∑ ab ∈ antidiagonal n, ∑ aa ∈ antidiagonal ab.1, ∑ bb ∈ antidiagonal ab.2,
      X aa.1 bb.1 aa.2 bb.2 =
    ∑ nn ∈ antidiagonal n, ∑ x ∈ antidiagonal nn.1, ∑ y ∈ antidiagonal nn.2, X x.1 x.2 y.1 y.2 := by
  conv_lhs => rw [Finset.sum_congr rfl (fun ab _ => (Finset.sum_product' (antidiagonal ab.1)
    (antidiagonal ab.2) (fun aa bb => X aa.1 bb.1 aa.2 bb.2)).symm)]
  conv_rhs => rw [Finset.sum_congr rfl (fun nn _ => (Finset.sum_product' (antidiagonal nn.1)
    (antidiagonal nn.2) (fun x y => X x.1 x.2 y.1 y.2)).symm)]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  let F : (_ : ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ)) → (_ : ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ)) := fun x =>
    ⟨(x.2.1.1 + x.2.2.1, x.2.1.2 + x.2.2.2), ((x.2.1.1, x.2.2.1), (x.2.1.2, x.2.2.2))⟩
  apply Finset.sum_nbij' F F
  all_goals (try rintro ⟨⟨a, b⟩, ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩⟩ h)
  all_goals (try simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_product, mem_antidiagonal] at h)
  all_goals (try simp only [F, Finset.mem_coe, Finset.mem_sigma, Finset.mem_product, mem_antidiagonal,
    Sigma.mk.injEq, Prod.mk.injEq, heq_eq_eq])
  all_goals (try (obtain ⟨h1, h2, h3⟩ := h; simp only [and_true]; first | omega | (constructor <;> omega)))

section
variable {j : ℕ} {P : Type u} [NormedField P] {T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)}

variable (T) in
noncomputable def lineTaylorCoeff (i : Fin j) (s : P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (n : ℕ) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P :=
  ∑ x ∈ antidiagonal n, (s ^ x.1 * (1 - s) ^ x.2) • hasseDerivAlong T i x.1 (hasseDerivAlong T i x.2 f)

lemma hasseDerivAlong_hasseDerivAlong_mul (i : Fin j) (a b : ℕ) (f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    hasseDerivAlong T i a (hasseDerivAlong T i b (f * g)) = ∑ aa ∈ antidiagonal a, ∑ bb ∈ antidiagonal b,
      hasseDerivAlong T i aa.1 (hasseDerivAlong T i bb.1 f) * hasseDerivAlong T i aa.2 (hasseDerivAlong T i bb.2 g) := by
  rw [hasseDerivAlong_mul, hasseDerivAlong_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun bb _ => ?_)
  rw [hasseDerivAlong_mul]

lemma lineTaylorCoeff_mul (i : Fin j) (s : P) (f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (n : ℕ) :
    lineTaylorCoeff T i s (f * g) n = ∑ y ∈ antidiagonal n, lineTaylorCoeff T i s f y.1 * lineTaylorCoeff T i s g y.2 := by
  let X : ℕ → ℕ → ℕ → ℕ → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun a1 b1 a2 b2 =>
    ((s ^ a1 * (1 - s) ^ b1) • hasseDerivAlong T i a1 (hasseDerivAlong T i b1 f)) * ((s ^ a2 * (1 - s) ^ b2) • hasseDerivAlong T i a2 (hasseDerivAlong T i b2 g))
  have hL : lineTaylorCoeff T i s (f * g) n = ∑ ab ∈ antidiagonal n, ∑ aa ∈ antidiagonal ab.1,
      ∑ bb ∈ antidiagonal ab.2, X aa.1 bb.1 aa.2 bb.2 := by
    unfold lineTaylorCoeff
    refine Finset.sum_congr rfl (fun ab _ => ?_)
    rw [hasseDerivAlong_hasseDerivAlong_mul, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun aa haa => ?_)
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl (fun bb hbb => ?_)
    rw [mem_antidiagonal] at haa hbb
    simp only [X, smul_mul_smul_comm]
    congr 1
    rw [← haa, ← hbb]; ring
  rw [hL, sum_antidiagonal_antidiagonal_reindex]
  unfold lineTaylorCoeff
  refine Finset.sum_congr rfl (fun nn _ => ?_)
  rw [Finset.sum_mul_sum]

lemma lineTaylorCoeff_add (i : Fin j) (s : P) (f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (n : ℕ) :
    lineTaylorCoeff T i s (f + g) n = lineTaylorCoeff T i s f n + lineTaylorCoeff T i s g n := by
  simp only [lineTaylorCoeff, hasseDerivAlong_add, smul_add, Finset.sum_add_distrib]

lemma lineTaylorCoeff_algebraMap (i : Fin j) (s c : P) (n : ℕ) :
    lineTaylorCoeff T i s (algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) c) n = if n = 0 then algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) c else 0 := by
  unfold lineTaylorCoeff
  by_cases hn : n = 0
  · subst hn; simp [hasseDerivAlong_algebraMap]
  · rw [if_neg hn]
    refine Finset.sum_eq_zero (fun x hx => ?_)
    rw [mem_antidiagonal] at hx
    rw [hasseDerivAlong_algebraMap]
    split_ifs with h1
    · rw [hasseDerivAlong_algebraMap, if_neg (by omega), smul_zero]
    · rw [hasseDerivAlong_zero, smul_zero]

lemma lineTaylorCoeff_zero_eq_self (hT : ∀ f, constantCoeff (T f) = f) (i : Fin j) (s : P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    lineTaylorCoeff T i s f 0 = f := by
  simp [lineTaylorCoeff, hasseDerivAlong_order_zero_eq_self hT]

lemma erase_add_single_apply (i : Fin j) (K : Fin j →₀ ℕ) : K.erase i + Finsupp.single i (K i) = K := by
  ext m
  by_cases h : m = i
  · subst h; simp [Finsupp.erase_same]
  · simp [Finsupp.erase_ne h, Finsupp.single_apply, Ne.symm h]

lemma add_single_apply_self (i : Fin j) (z : Fin j →₀ ℕ) (a : ℕ) : (z + Finsupp.single i a) i = z i + a := by
  simp

lemma erase_add_single_of_apply_eq_zero (i : Fin j) (z : Fin j →₀ ℕ) (a : ℕ) (hz : z i = 0) :
    (z + Finsupp.single i a).erase i = z := by
  ext m
  by_cases h : m = i
  · subst h; simp [Finsupp.erase_same, hz]
  · simp [Finsupp.erase_ne h, Finsupp.single_apply, Ne.symm h]

variable (T) in
noncomputable def lineTaylorMap (i : Fin j) (s : P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :=
  fun K => hasseDeriv T (K.erase i) (lineTaylorCoeff T i s f (K i))

lemma coeff_lineTaylorMap (i : Fin j) (s : P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (K : Fin j →₀ ℕ) :
    coeff K (lineTaylorMap T i s f) = hasseDeriv T (K.erase i) (lineTaylorCoeff T i s f (K i)) := rfl

lemma lineTaylorMap_mul (i : Fin j) (s : P) (f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : lineTaylorMap T i s (f * g) = lineTaylorMap T i s f * lineTaylorMap T i s g := by
  refine MvPowerSeries.ext (fun K => ?_)
  rw [coeff_lineTaylorMap, lineTaylorCoeff_mul, hasseDeriv_sum, coeff_mul]
  simp only [hasseDeriv_mul]
  rw [← Finset.sum_product']
  apply Finset.sum_nbij'
      (fun x : (ℕ × ℕ) × ((Fin j →₀ ℕ) × (Fin j →₀ ℕ)) =>
        (x.2.1 + Finsupp.single i x.1.1, x.2.2 + Finsupp.single i x.1.2))
      (fun w : (Fin j →₀ ℕ) × (Fin j →₀ ℕ) => ((w.1 i, w.2 i), (w.1.erase i, w.2.erase i)))
  · rintro ⟨⟨a, b⟩, ⟨z1, z2⟩⟩ h
    simp only [Finset.mem_coe, Finset.mem_product, mem_antidiagonal] at h ⊢
    obtain ⟨h1, h2⟩ := h
    rw [show z1 + Finsupp.single i a + (z2 + Finsupp.single i b) = (z1 + z2) + Finsupp.single i (a + b) by
      rw [Finsupp.single_add]; abel, h2, h1, erase_add_single_apply]
  · rintro ⟨w1, w2⟩ h
    simp only [Finset.mem_coe, Finset.mem_product, mem_antidiagonal] at h ⊢
    subst h
    refine ⟨by simp, ?_⟩
    ext m; by_cases hm : m = i
    · subst hm; simp [Finsupp.erase_same]
    · simp [Finsupp.erase_ne hm]
  · rintro ⟨⟨a, b⟩, ⟨z1, z2⟩⟩ h
    simp only [Finset.mem_coe, Finset.mem_product, mem_antidiagonal] at h
    obtain ⟨h1, h2⟩ := h
    have hz : z1 i + z2 i = 0 := by
      have := congrArg (fun F : Fin j →₀ ℕ => F i) h2; simpa [Finsupp.erase_same] using this
    simp only [add_single_apply_self, erase_add_single_of_apply_eq_zero i z1 a (by omega),
      erase_add_single_of_apply_eq_zero i z2 b (by omega)]
    refine Prod.ext (Prod.ext ?_ ?_) rfl
    · show z1 i + a = a; omega
    · show z2 i + b = b; omega
  · rintro ⟨w1, w2⟩ _
    simp only [Prod.mk.injEq]
    exact ⟨erase_add_single_apply i w1, erase_add_single_apply i w2⟩
  · rintro ⟨⟨a, b⟩, ⟨z1, z2⟩⟩ h
    simp only [Finset.mem_product, mem_antidiagonal] at h
    obtain ⟨h1, h2⟩ := h
    have hz : z1 i + z2 i = 0 := by
      have := congrArg (fun F : Fin j →₀ ℕ => F i) h2; simpa [Finsupp.erase_same] using this
    simp only [coeff_lineTaylorMap, add_single_apply_self, erase_add_single_of_apply_eq_zero i z1 a (by omega),
      erase_add_single_of_apply_eq_zero i z2 b (by omega)]
    rw [show z1 i = 0 by omega, show z2 i = 0 by omega, zero_add, zero_add]
end

end Desingularization.LogResolution.ArtinSchreierFlows.HasseDerivativeAlong

end LineTaylorCoeff

section LineTaylorAlgHom

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Finset.HasAntidiagonal

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.HasseDerivativeAlong

section
variable {j : ℕ} {P : Type u} [NormedField P] {T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)}

lemma erase_eq_self_of_apply_eq_zero (i : Fin j) (K : Fin j →₀ ℕ) (h : K i = 0) : K.erase i = K := by
  have := erase_add_single_apply i K
  rw [h, Finsupp.single_zero, add_zero] at this
  exact this

lemma eq_zero_iff_erase_eq_zero_and_apply_eq_zero (i : Fin j) (K : Fin j →₀ ℕ) : K = 0 ↔ K.erase i = 0 ∧ K i = 0 := by
  constructor
  · rintro rfl; simp
  · rintro ⟨h1, h2⟩
    rw [← erase_add_single_apply i K, h1, h2]; simp

lemma lineTaylorMap_algebraMap (i : Fin j) (s c : P) :
    lineTaylorMap T i s (algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) c) = algebraMap P (MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) c := by
  refine MvPowerSeries.ext (fun K => ?_)
  have hA : (algebraMap P (MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))) c = C (algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) c) :=
    MvPowerSeries.algebraMap_apply
  rw [coeff_lineTaylorMap, lineTaylorCoeff_algebraMap, hA, coeff_C]
  by_cases h : K i = 0
  · rw [if_pos h, hasseDeriv_algebraMap]
    by_cases h0 : K = 0
    · subst h0; simp
    · rw [if_neg h0, if_neg (fun h' => h0 ((eq_zero_iff_erase_eq_zero_and_apply_eq_zero i K).2 ⟨h', h⟩))]
  · rw [if_neg h, hasseDeriv_zero, if_neg (fun h' => h ((eq_zero_iff_erase_eq_zero_and_apply_eq_zero i K).1 h').2)]

lemma lineTaylorMap_add (i : Fin j) (s : P) (f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : lineTaylorMap T i s (f + g) = lineTaylorMap T i s f + lineTaylorMap T i s g := by
  refine MvPowerSeries.ext (fun K => ?_)
  rw [map_add, coeff_lineTaylorMap, coeff_lineTaylorMap, coeff_lineTaylorMap, lineTaylorCoeff_add, hasseDeriv_add]

lemma lineTaylorCoeff_zero (i : Fin j) (s : P) (n : ℕ) : lineTaylorCoeff T i s 0 n = 0 := by
  simp [lineTaylorCoeff, hasseDerivAlong_zero]

variable (T) in
noncomputable def lineTaylorAlgHom (i : Fin j) (s : P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) where
  toFun := lineTaylorMap T i s
  map_one' := by simpa using lineTaylorMap_algebraMap (T := T) i s 1
  map_mul' := lineTaylorMap_mul i s
  map_zero' := by
    refine MvPowerSeries.ext (fun K => ?_)
    rw [coeff_lineTaylorMap, lineTaylorCoeff_zero, hasseDeriv_zero, map_zero]
  map_add' := lineTaylorMap_add i s
  commutes' := lineTaylorMap_algebraMap i s

lemma lineTaylorCoeff_coord {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hT : IsTaylorExpansionInCoords β T) (i m : Fin j) (s : P) (n : ℕ) :
    lineTaylorCoeff T i s (β m) n = if n = 0 then β m else if n = 1 ∧ m = i then 1 else 0 := by
  have hc := hT.1
  by_cases hn : n = 0
  · subst hn; rw [lineTaylorCoeff_zero_eq_self hc, if_pos rfl]
  rw [if_neg hn]
  unfold lineTaylorCoeff
  by_cases h1 : n = 1 ∧ m = i
  · obtain ⟨rfl, rfl⟩ := h1
    rw [if_pos ⟨rfl, rfl⟩]
    rw [Finset.Nat.antidiagonal_succ]
    simp [hasseDerivAlong_coord hT, hasseDerivAlong_one, hasseDerivAlong_order_zero_eq_self hc]
    rw [← add_smul, sub_add_cancel, one_smul]
  · rw [if_neg h1]
    refine Finset.sum_eq_zero (fun x hx => ?_)
    rw [mem_antidiagonal] at hx
    rw [hasseDerivAlong_coord hT]
    by_cases hb : x.2 = 0
    · rw [if_pos hb, hasseDerivAlong_coord hT, if_neg (by omega)]
      rw [if_neg (fun h => h1 ⟨by omega, h.2⟩), smul_zero]
    · rw [if_neg hb]
      split_ifs with h2
      · rw [hasseDerivAlong_one, if_neg (by omega), smul_zero]
      · rw [hasseDerivAlong_zero, smul_zero]

lemma isTaylorExpansionInCoords_lineTaylorAlgHom {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hT : IsTaylorExpansionInCoords β T) (i : Fin j) (s : P) :
    IsTaylorExpansionInCoords β (lineTaylorAlgHom T i s) := by
  have hc := hT.1
  refine ⟨fun f => ?_, fun m => ?_⟩
  · show constantCoeff (lineTaylorMap T i s f) = f
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_lineTaylorMap]
    simp [lineTaylorCoeff_zero_eq_self hc, hasseDeriv_order_zero_eq_self hc]
  · show lineTaylorMap T i s (β m) = C (β m) + X m
    refine MvPowerSeries.ext (fun K => ?_)
    rw [coeff_lineTaylorMap, lineTaylorCoeff_coord hT, map_add, coeff_C, coeff_X]
    by_cases h0 : K i = 0
    · rw [if_pos h0, erase_eq_self_of_apply_eq_zero i K h0]
      show coeff K (T (β m)) = _
      rw [hT.2 m, map_add, coeff_C, coeff_X]
    · rw [if_neg h0]
      have hK0 : K ≠ 0 := fun h => h0 (by simp [h])
      rw [if_neg hK0, zero_add]
      by_cases h1 : K i = 1 ∧ m = i
      · obtain ⟨hk, rfl⟩ := h1
        rw [if_pos ⟨hk, rfl⟩, hasseDeriv_one]
        have : K.erase m = 0 ↔ K = Finsupp.single m 1 := by
          constructor
          · intro h; rw [← erase_add_single_apply m K, h, hk, zero_add]
          · rintro rfl; simp
        by_cases h2 : K.erase m = 0
        · rw [if_pos h2, if_pos (this.1 h2)]
        · rw [if_neg h2, if_neg (fun h => h2 (this.2 h))]
      · rw [if_neg h1, hasseDeriv_zero, if_neg]
        rintro rfl
        apply h1
        by_cases hm : m = i
        · subst hm; simp at h0 ⊢
        · simp [Finsupp.single_apply, Ne.symm hm] at h0

lemma lineTaylorCoeff_eq_hasseDerivAlong {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hT : IsTaylorExpansionInCoords β T) (huniq : ∀ T', IsTaylorExpansionInCoords β T' → T' = T)
    (i : Fin j) (s : P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (n : ℕ) : lineTaylorCoeff T i s f n = hasseDerivAlong T i n f := by
  have h := huniq _ (isTaylorExpansionInCoords_lineTaylorAlgHom hT i s)
  have h2 : coeff (Finsupp.single i n) (lineTaylorAlgHom T i s f) = coeff (Finsupp.single i n) (T f) := by
    rw [h]
  change coeff _ (lineTaylorMap T i s f) = _ at h2
  rw [coeff_lineTaylorMap] at h2
  rw [Finsupp.erase_single, Finsupp.single_eq_same, hasseDeriv_order_zero_eq_self hT.1] at h2
  exact h2

end

lemma bernstein_coeffs_eq_zero_of_sum_eq_zero {R : Type*} [CommRing R] (n : ℕ) (e : ℕ → R)
    (h : ∑ a ∈ Finset.range (n + 1),
      Polynomial.C (e a) * Polynomial.X ^ a * (1 - Polynomial.X) ^ (n - a) = 0) :
    ∀ a ≤ n, e a = 0 := by
  intro a
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro ha
    have := congrArg (fun Q => AddMonoidAlgebra.coeff Q a) h
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at this
    rw [Finset.sum_eq_single a] at this
    · rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul', if_pos le_rfl,
        Nat.sub_self, Polynomial.coeff_zero_eq_eval_zero] at this
      simpa using this
    · intro b hb hba
      rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
      rcases lt_or_gt_of_ne hba with hlt | hgt
      · rw [ih b hlt (by omega), zero_mul]
      · rw [if_neg (by omega), mul_zero]
    · intro h'; exact absurd (Finset.mem_range.2 (by omega)) h'

section
variable {j : ℕ} {P : Type u} [NormedField P] {T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)}

theorem hasseDerivAlong_hasseDerivAlong {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hT : IsTaylorExpansionInCoords β T) (huniq : ∀ T', IsTaylorExpansionInCoords β T' → T' = T)
    [Infinite P] (i : Fin j) (a b : ℕ) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    hasseDerivAlong T i a (hasseDerivAlong T i b f) = ((a + b).choose a : P) • hasseDerivAlong T i (a + b) f := by
  haveI : IsDomain (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := NoZeroDivisors.to_isDomain _
  set n := a + b with hn
  let e : ℕ → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun a' =>
    hasseDerivAlong T i a' (hasseDerivAlong T i (n - a') f) - ((n.choose a' : P) • hasseDerivAlong T i n f)
  let Q : Polynomial (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := ∑ a' ∈ Finset.range (n + 1),
    Polynomial.C (e a') * Polynomial.X ^ a' * (1 - Polynomial.X) ^ (n - a')
  have hroot : ∀ s : P, Q.IsRoot (algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) s) := by
    intro s
    have h1 := lineTaylorCoeff_eq_hasseDerivAlong hT huniq i s f n
    unfold lineTaylorCoeff at h1
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h1
    have h2 : (∑ m ∈ Finset.range (n + 1), s ^ m * (1 - s) ^ (n - m) * (n.choose m : P)) = 1 := by
      rw [← add_pow]; simp
    simp only [Polynomial.IsRoot, Q, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub,
      Polynomial.eval_one, e]
    have h3 : ∀ m, (hasseDerivAlong T i m (hasseDerivAlong T i (n - m) f) - (n.choose m : P) • hasseDerivAlong T i n f) *
        algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) s ^ m * (1 - algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) s) ^ (n - m) =
        (s ^ m * (1 - s) ^ (n - m)) • hasseDerivAlong T i m (hasseDerivAlong T i (n - m) f) -
          (s ^ m * (1 - s) ^ (n - m) * (n.choose m : P)) • hasseDerivAlong T i n f := by
      intro m
      simp only [Algebra.smul_def, map_mul, map_pow, map_sub, map_one, map_natCast]
      ring
    simp only [h3, Finset.sum_sub_distrib, ← Finset.sum_smul, h2, one_smul]
    rw [h1, sub_self]
  have hQ : Q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.Infinite.mono (s := Set.range (algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)))
    · rintro _ ⟨s, rfl⟩; exact hroot s
    · exact Set.infinite_range_of_injective (algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)).injective
  have := bernstein_coeffs_eq_zero_of_sum_eq_zero n e hQ a (by omega)
  simp only [e, sub_eq_zero] at this
  rwa [show n - a = b by omega] at this
end

end Desingularization.LogResolution.ArtinSchreierFlows.HasseDerivativeAlong

end LineTaylorAlgHom

section KilledByHasseDerivatives

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Finset.HasAntidiagonal

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.HasseDerivativeAlong

section
variable {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] [CharP R p]

lemma one_add_X_pow_charPow (N : ℕ) :
    (1 + Polynomial.X : Polynomial R) ^ p ^ N = 1 + Polynomial.X ^ p ^ N := by
  rw [add_pow_char_pow, one_pow]

lemma choose_mul_charPow_add_eq_one (N a b : ℕ) (hb : b < p ^ N) : ((a * p ^ N + b).choose b : R) = 1 := by
  have h1 : (1 + Polynomial.X : Polynomial R) ^ (a * p ^ N + b) =
      (1 + Polynomial.X ^ p ^ N) ^ a * (1 + Polynomial.X) ^ b := by
    rw [pow_add, mul_comm a, pow_mul, one_add_X_pow_charPow]
  obtain ⟨G, hG⟩ : (Polynomial.X ^ p ^ N : Polynomial R) ∣ (1 + Polynomial.X ^ p ^ N) ^ a - 1 := by
    have := sub_dvd_pow_sub_pow (1 + Polynomial.X ^ p ^ N : Polynomial R) 1 a
    simpa using this
  have h2 : (1 + Polynomial.X ^ p ^ N : Polynomial R) ^ a = 1 + Polynomial.X ^ p ^ N * G := by
    rw [← hG]; ring
  have := congrArg (fun F => AddMonoidAlgebra.coeff F b) h1
  simp only [Polynomial.coeff_one_add_X_pow] at this
  rw [this, h2, add_mul, one_mul, Polynomial.coeff_add, Polynomial.coeff_one_add_X_pow, mul_assoc,
    Polynomial.coeff_X_pow_mul', if_neg (by omega)]
  simp

lemma choose_succ_mul_charPow_charPow (N k : ℕ) : (((k + 1) * p ^ N).choose (p ^ N) : R) = k + 1 := by
  have hq : 0 < p ^ N := pow_pos (Fact.out : p.Prime).pos N
  have h1 : (1 + Polynomial.X : Polynomial R) ^ ((k + 1) * p ^ N) =
      Polynomial.expand R (p ^ N) ((1 + Polynomial.X) ^ (k + 1)) := by
    rw [mul_comm, pow_mul, one_add_X_pow_charPow]; simp
  have := congrArg (fun F => AddMonoidAlgebra.coeff F (p ^ N)) h1
  simp only [Polynomial.coeff_one_add_X_pow] at this
  rw [this]
  have h3 := Polynomial.coeff_expand_mul (R := R) hq ((1 + Polynomial.X) ^ (k + 1)) 1
  rw [one_mul] at h3
  rw [h3, Polynomial.coeff_one_add_X_pow]
  simp
end

section
variable {j : ℕ} {P : Type u} [NormedField P] {T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →ₐ[P] MvPowerSeries (Fin j) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)}
  {p : ℕ} [Fact p.Prime] [CharP P p]

lemma hasseDerivAlong_eq_zero_of_isKilledByHasseDerivatives {i : Fin j} {q : ℕ} {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : IsKilledByHasseDerivatives T i q f) {n : ℕ} (h0 : 0 < n) (hn : n < q) :
    hasseDerivAlong T i n f = 0 := hf n h0 hn

section
variable {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hT : IsTaylorExpansionInCoords β T) (huniq : ∀ T', IsTaylorExpansionInCoords β T' → T' = T) [Infinite P]
include hT huniq

lemma iterate_hasseDerivAlong_charPow_eq_factorial_smul (i : Fin j) (N k : ℕ) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    (hasseDerivAlong T i (p ^ N))^[k] f = (k.factorial : P) • hasseDerivAlong T i (k * p ^ N) f := by
  induction k with
  | zero => simp [hasseDerivAlong_order_zero_eq_self hT.1]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, hasseDerivAlong_smul, hasseDerivAlong_hasseDerivAlong hT huniq, smul_smul,
      show p ^ N + k * p ^ N = (k + 1) * p ^ N by ring, choose_succ_mul_charPow_charPow, Nat.factorial_succ]
    congr 1; push_cast; ring

lemma iterate_char_hasseDerivAlong_charPow_eq_zero (i : Fin j) (N : ℕ) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : (hasseDerivAlong T i (p ^ N))^[p] f = 0 := by
  rw [iterate_hasseDerivAlong_charPow_eq_factorial_smul hT huniq, (CharP.cast_eq_zero_iff P p _).2
    (Nat.dvd_factorial (Fact.out : p.Prime).pos le_rfl), zero_smul]

lemma isKilledByHasseDerivatives_hasseDerivAlong (i : Fin j) (N : ℕ) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hf : IsKilledByHasseDerivatives T i (p ^ N) f) :
    IsKilledByHasseDerivatives T i (p ^ N) (hasseDerivAlong T i (p ^ N) f) := by
  intro n hn0 hn
  show hasseDerivAlong T i n _ = 0
  have h1 := hasseDerivAlong_hasseDerivAlong hT huniq i (p ^ N) n f
  rw [hasseDerivAlong_eq_zero_of_isKilledByHasseDerivatives hf hn0 hn, hasseDerivAlong_zero, add_comm] at h1
  have h2 := hasseDerivAlong_hasseDerivAlong hT huniq i n (p ^ N) f
  have hc : ((n + p ^ N).choose n : P) = 1 := by
    have := choose_mul_charPow_add_eq_one (R := P) N 1 n hn; rwa [one_mul, add_comm] at this
  have hc' : ((n + p ^ N).choose (p ^ N) : P) = 1 := by
    rw [← Nat.choose_symm_add]; exact hc
  show hasseDerivAlong T i n (hasseDerivAlong T i (p ^ N) f) = 0
  rw [h2, hc, one_smul]
  rw [hc', one_smul] at h1
  exact h1.symm

lemma isKilledByHasseDerivatives_succ_of_hasseDeriv_eq_zero (i : Fin j) (N : ℕ) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hf : IsKilledByHasseDerivatives T i (p ^ N) f) (h0 : hasseDerivAlong T i (p ^ N) f = 0) :
    IsKilledByHasseDerivatives T i (p ^ (N + 1)) f := by
  have hp := (Fact.out : p.Prime)
  have hq : 0 < p ^ N := pow_pos hp.pos N
  intro n hn0 hn
  show hasseDerivAlong T i n _ = 0
  have hn' : n = n / p ^ N * p ^ N + n % p ^ N := by rw [Nat.div_add_mod']
  have ha : n / p ^ N < p := by
    rw [Nat.div_lt_iff_lt_mul hq]; rw [pow_succ] at hn; linarith
  have hb : n % p ^ N < p ^ N := Nat.mod_lt _ hq
  by_cases hb0 : n % p ^ N = 0
  · have ha0 : 0 < n / p ^ N := by
      rcases Nat.eq_zero_or_pos (n / p ^ N) with h | h
      · rw [h, hb0] at hn'; omega
      · exact h
    have h1 := iterate_hasseDerivAlong_charPow_eq_factorial_smul hT huniq i N (n / p ^ N) f
    obtain ⟨c, hc⟩ : ∃ c, n / p ^ N = c + 1 := ⟨n / p ^ N - 1, by omega⟩
    rw [hc, Function.iterate_succ_apply, h0, Function.iterate_fixed (hasseDerivAlong_zero i _) c, ← hc] at h1
    have hfac : ((n / p ^ N).factorial : P) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff P p, hp.dvd_factorial]; omega
    have := (smul_eq_zero.1 h1.symm).resolve_left hfac
    rw [hn']; rw [hb0, add_zero]; exact this
  · have h1 := hasseDerivAlong_hasseDerivAlong hT huniq i (n / p ^ N * p ^ N) (n % p ^ N) f
    rw [hasseDerivAlong_eq_zero_of_isKilledByHasseDerivatives hf (Nat.pos_of_ne_zero hb0) hb, hasseDerivAlong_zero, Nat.choose_symm_add, ← hn'] at h1
    have hc := choose_mul_charPow_add_eq_one (R := P) N (n / p ^ N) (n % p ^ N) hb
    rw [← hn'] at hc
    rw [hc, one_smul] at h1
    exact h1.symm

lemma isKilledByHasseDerivatives_and_hasseDerivAlong_eq_zero (i : Fin j) (N : ℕ) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hf : IsKilledByHasseDerivatives T i (p ^ (N + 1)) f) :
    IsKilledByHasseDerivatives T i (p ^ N) f ∧ hasseDerivAlong T i (p ^ N) f = 0 := by
  have hp := (Fact.out : p.Prime)
  have hlt : p ^ N < p ^ (N + 1) := Nat.pow_lt_pow_right hp.one_lt (by omega)
  exact ⟨fun n h0 hn => hf n h0 (by omega), hf _ (pow_pos hp.pos N) hlt⟩
end

lemma isKilledByHasseDerivatives_pow_charPow (i : Fin j) (N : ℕ) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : IsKilledByHasseDerivatives T i (p ^ N) (f ^ p ^ N) := by
  intro n hn0 hn
  show hasseDerivAlong T i n _ = 0
  exact hasseDerivAlong_pow_char_pow_of_not_dvd i N n f (fun h => by
    have := Nat.le_of_dvd hn0 h; omega)

lemma isKilledByHasseDerivatives_pow_char (i : Fin j) (N : ℕ) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hf : IsKilledByHasseDerivatives T i (p ^ N) f) :
    IsKilledByHasseDerivatives T i (p ^ (N + 1)) (f ^ p) := by
  have hp := (Fact.out : p.Prime)
  intro n hn0 hn
  show hasseDerivAlong T i n _ = 0
  by_cases hd : p ∣ n
  · obtain ⟨m, rfl⟩ := hd
    have h := hasseDerivAlong_pow_char_pow_mul (T := T) i 1 m f
    rw [pow_one] at h
    rw [h, hasseDerivAlong_eq_zero_of_isKilledByHasseDerivatives hf (by rcases Nat.eq_zero_or_pos m with h | h <;> simp_all)
      (by rw [pow_succ] at hn; nlinarith [hp.pos]), zero_pow hp.ne_zero]
  · have h := hasseDerivAlong_pow_char_pow_of_not_dvd (T := T) i 1 n f (by rwa [pow_one])
    rwa [pow_one] at h

lemma isKilledByHasseDerivatives_add (i : Fin j) (q : ℕ) {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : IsKilledByHasseDerivatives T i q f) (hg : IsKilledByHasseDerivatives T i q g) :
    IsKilledByHasseDerivatives T i q (f + g) := fun n h0 hn => by
  show hasseDerivAlong T i n (f + g) = 0; rw [hasseDerivAlong_add, hasseDerivAlong_eq_zero_of_isKilledByHasseDerivatives hf h0 hn, hasseDerivAlong_eq_zero_of_isKilledByHasseDerivatives hg h0 hn, add_zero]

lemma isKilledByHasseDerivatives_sub (i : Fin j) (q : ℕ) {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : IsKilledByHasseDerivatives T i q f) (hg : IsKilledByHasseDerivatives T i q g) :
    IsKilledByHasseDerivatives T i q (f - g) := fun n h0 hn => by
  show hasseDerivAlong T i n (f - g) = 0; rw [hasseDerivAlong_sub, hasseDerivAlong_eq_zero_of_isKilledByHasseDerivatives hf h0 hn, hasseDerivAlong_eq_zero_of_isKilledByHasseDerivatives hg h0 hn, sub_zero]

lemma isKilledByHasseDerivatives_smul (i : Fin j) (q : ℕ) (c : P) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : IsKilledByHasseDerivatives T i q f) :
    IsKilledByHasseDerivatives T i q (c • f) := fun n h0 hn => by
  show hasseDerivAlong T i n (c • f) = 0; rw [hasseDerivAlong_smul, hasseDerivAlong_eq_zero_of_isKilledByHasseDerivatives hf h0 hn, smul_zero]

lemma isKilledByHasseDerivatives_mul (i : Fin j) (q : ℕ) {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : IsKilledByHasseDerivatives T i q f) (hg : IsKilledByHasseDerivatives T i q g) :
    IsKilledByHasseDerivatives T i q (f * g) := fun n h0 hn => by
  show hasseDerivAlong T i n (f * g) = 0
  rw [hasseDerivAlong_mul]
  refine Finset.sum_eq_zero (fun x hx => ?_)
  rw [mem_antidiagonal] at hx
  rcases Nat.eq_zero_or_pos x.1 with h | h
  · rw [hasseDerivAlong_eq_zero_of_isKilledByHasseDerivatives hg (by omega) (by omega), mul_zero]
  · rw [hasseDerivAlong_eq_zero_of_isKilledByHasseDerivatives hf h (by omega), zero_mul]

lemma isKilledByHasseDerivatives_algebraMap (i : Fin j) (q : ℕ) (c : P) : IsKilledByHasseDerivatives T i q (algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) c) :=
  fun n h0 _ => by show hasseDerivAlong T i n _ = 0; rw [hasseDerivAlong_algebraMap, if_neg (by omega)]

lemma isKilledByHasseDerivatives_C (i : Fin j) (q : ℕ) (c : P) : IsKilledByHasseDerivatives T i q (C c) :=
  fun n h0 _ => by show hasseDerivAlong T i n _ = 0; rw [hasseDerivAlong_C, if_neg (by omega)]

lemma isKilledByHasseDerivatives_one (i : Fin j) (q : ℕ) : IsKilledByHasseDerivatives T i q (1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  simpa using isKilledByHasseDerivatives_algebraMap (T := T) i q 1

lemma isKilledByHasseDerivatives_of_le (i : Fin j) {q q' : ℕ} (h : q' ≤ q) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : IsKilledByHasseDerivatives T i q f) : IsKilledByHasseDerivatives T i q' f :=
  fun n h0 hn => hf n h0 (by omega)

lemma hasseDerivAlong_mul_of_isKilledByHasseDerivatives (hT1 : ∀ f, constantCoeff (T f) = f) (i : Fin j) (q : ℕ) (hq : 0 < q) {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hf : IsKilledByHasseDerivatives T i q f) (hg : IsKilledByHasseDerivatives T i q g) :
    hasseDerivAlong T i q (f * g) = hasseDerivAlong T i q f * g + f * hasseDerivAlong T i q g := by
  rw [hasseDerivAlong_mul, Finset.sum_eq_add_of_mem (q, 0) (0, q) (by simp) (by simp)
    (by simp; omega)]
  · rw [hasseDerivAlong_order_zero_eq_self hT1, hasseDerivAlong_order_zero_eq_self hT1]
  · intro x hx hne
    rw [mem_antidiagonal] at hx
    rcases Nat.eq_zero_or_pos x.1 with h | h
    · exfalso; apply hne.2; ext <;> simp <;> omega
    · rcases Nat.eq_zero_or_pos x.2 with h' | h'
      · exfalso; apply hne.1; ext <;> simp <;> omega
      · rw [hasseDerivAlong_eq_zero_of_isKilledByHasseDerivatives hf h (by omega), zero_mul]
end

end Desingularization.LogResolution.ArtinSchreierFlows.HasseDerivativeAlong

end KilledByHasseDerivatives
