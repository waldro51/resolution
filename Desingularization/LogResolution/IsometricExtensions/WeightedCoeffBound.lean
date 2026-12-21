module

public import Desingularization.LogResolution.IsometricExtensions.FiberSystem

@[expose] public section

section FormalInverseLowDegree

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.FiberSystems.NewtonFormalInverse

section
variable {τ : Type} {K : Type u} [CommRing K]

def VanishesBelowDegree (d : ℕ) (f : MvPowerSeries τ K) : Prop := ∀ J : τ →₀ ℕ, J.degree < d → coeff J f = 0

lemma vanishesBelowDegree_zero_left (f : MvPowerSeries τ K) : VanishesBelowDegree 0 f := fun _ h => absurd h (Nat.not_lt_zero _)

lemma VanishesBelowDegree.mono {d e : ℕ} {f : MvPowerSeries τ K} (h : VanishesBelowDegree d f) (he : e ≤ d) : VanishesBelowDegree e f :=
  fun J hJ => h J (lt_of_lt_of_le hJ he)

lemma vanishesBelowDegree_zero_right (d : ℕ) : VanishesBelowDegree d (0 : MvPowerSeries τ K) := fun J _ => by simp

lemma VanishesBelowDegree.add {d : ℕ} {f g : MvPowerSeries τ K} (hf : VanishesBelowDegree d f) (hg : VanishesBelowDegree d g) : VanishesBelowDegree d (f + g) :=
  fun J hJ => by rw [map_add, hf J hJ, hg J hJ, add_zero]

lemma VanishesBelowDegree.neg {d : ℕ} {f : MvPowerSeries τ K} (hf : VanishesBelowDegree d f) : VanishesBelowDegree d (-f) :=
  fun J hJ => by rw [map_neg, hf J hJ, neg_zero]

lemma VanishesBelowDegree.sub {d : ℕ} {f g : MvPowerSeries τ K} (hf : VanishesBelowDegree d f) (hg : VanishesBelowDegree d g) : VanishesBelowDegree d (f - g) :=
  fun J hJ => by rw [map_sub, hf J hJ, hg J hJ, sub_zero]

lemma VanishesBelowDegree.smul {d : ℕ} {f : MvPowerSeries τ K} (a : K) (hf : VanishesBelowDegree d f) : VanishesBelowDegree d (a • f) :=
  fun J hJ => by simp [hf J hJ]

lemma vanishesBelowDegree_sum {ι : Type*} (s : Finset ι) {d : ℕ} (f : ι → MvPowerSeries τ K)
    (h : ∀ i ∈ s, VanishesBelowDegree d (f i)) : VanishesBelowDegree d (∑ i ∈ s, f i) := fun J hJ => by
  rw [map_sum]; exact Finset.sum_eq_zero fun i hi => h i hi J hJ

lemma VanishesBelowDegree.mul {d e : ℕ} {f g : MvPowerSeries τ K} (hf : VanishesBelowDegree d f) (hg : VanishesBelowDegree e g) :
    VanishesBelowDegree (d + e) (f * g) := by
  classical
  intro J hJ
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hx' : x.1 + x.2 = J := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have : x.1.degree + x.2.degree = J.degree := by rw [← map_add, hx']
  by_cases h1 : x.1.degree < d
  · rw [hf _ h1, zero_mul]
  · rw [hg _ (by omega), mul_zero]

lemma vanishesBelowDegree_one_iff {f : MvPowerSeries τ K} : VanishesBelowDegree 1 f ↔ constantCoeff f = 0 := by
  constructor
  · intro h; rw [← coeff_zero_eq_constantCoeff_apply]; exact h 0 (by simp)
  · intro h J hJ
    have : J = 0 := (Finsupp.degree_eq_zero_iff J).1 (by omega)
    subst this; rw [coeff_zero_eq_constantCoeff_apply, h]

lemma vanishesBelowDegree_one_X (i : τ) : VanishesBelowDegree 1 (X i : MvPowerSeries τ K) := vanishesBelowDegree_one_iff.2 (by simp)

lemma eq_of_forall_vanishesBelowDegree_sub {f g : MvPowerSeries τ K} (h : ∀ d, VanishesBelowDegree d (f - g)) : f = g := by
  ext J; have := h (J.degree + 1) J (by omega); rwa [map_sub, sub_eq_zero] at this

lemma vanishesBelowDegree_multiset_prod {ι : Type*} (a : ι → MvPowerSeries τ K) (ha : ∀ i, VanishesBelowDegree 1 (a i))
    (s : Multiset ι) : VanishesBelowDegree (Multiset.card s) (s.map a).prod := by
  induction s using Multiset.induction_on with
  | empty => exact vanishesBelowDegree_zero_left _
  | cons i s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, add_comm]
    exact (ha i).mul ih

lemma vanishesBelowDegree_multiset_prod_sub {ι : Type*} (a b : ι → MvPowerSeries τ K) (ha : ∀ i, VanishesBelowDegree 1 (a i))
    (hb : ∀ i, VanishesBelowDegree 1 (b i)) {k : ℕ} (hab : ∀ i, VanishesBelowDegree k (a i - b i)) (s : Multiset ι) :
    VanishesBelowDegree (k + Multiset.card s - 1) ((s.map a).prod - (s.map b).prod) := by
  induction s using Multiset.induction_on with
  | empty => simp only [Multiset.map_zero, Multiset.prod_zero, sub_self]; exact vanishesBelowDegree_zero_right _
  | cons i s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
      Multiset.card_cons]
    have e : a i * (s.map a).prod - b i * (s.map b).prod =
        a i * ((s.map a).prod - (s.map b).prod) + (a i - b i) * (s.map b).prod := by ring
    rw [e]
    refine VanishesBelowDegree.add ?_ (((hab i).mul (vanishesBelowDegree_multiset_prod b hb s)).mono (by omega))
    rcases Nat.eq_zero_or_pos (Multiset.card s) with h0 | h0
    · rw [Multiset.card_eq_zero.1 h0]
      simp only [Multiset.map_zero, Multiset.prod_zero, sub_self, mul_zero]
      exact vanishesBelowDegree_zero_right _
    · exact ((ha i).mul ih).mono (by omega)

lemma finsuppProd_pow_eq_toMultiset_prod {σ R : Type*} [CommMonoid R] (a : σ → R) (I : σ →₀ ℕ) :
    (I.prod fun c e => a c ^ e) = (Finsupp.toMultiset I |>.map a).prod := by
  classical
  induction I using Finsupp.induction with
  | zero => simp
  | single_add c n I hc hn ih =>
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _), ih,
      map_add, Multiset.map_add, Multiset.prod_add,
      Finsupp.toMultiset_single, Multiset.map_nsmul, Multiset.prod_nsmul, Multiset.map_singleton,
      Multiset.prod_singleton]
    simp [Finsupp.prod_single_index]

lemma card_toMultiset_eq_degree {σ : Type*} (I : σ →₀ ℕ) :
    Multiset.card (Finsupp.toMultiset I) = I.degree := by
  rw [Finsupp.card_toMultiset, Finsupp.degree_apply]; rfl

end

section
variable {σ τ : Type} [Finite σ] {K : Type u} [CommRing K]

lemma hasSubst_of_vanishesBelowDegree_one {a : σ → MvPowerSeries τ K} (ha : ∀ i, VanishesBelowDegree 1 (a i)) : HasSubst a :=
  hasSubst_of_constantCoeff_zero fun i => vanishesBelowDegree_one_iff.1 (ha i)

lemma vanishesBelowDegree_subst_sub {a b : σ → MvPowerSeries τ K} (ha : ∀ i, VanishesBelowDegree 1 (a i))
    (hb : ∀ i, VanishesBelowDegree 1 (b i)) {k m : ℕ} (hm : 1 ≤ m) (hab : ∀ i, VanishesBelowDegree k (a i - b i))
    (f : MvPowerSeries σ K) (hf : ∀ J : σ →₀ ℕ, J ≠ 0 → J.degree < m → coeff J f = 0) :
    VanishesBelowDegree (k + m - 1) (subst a f - subst b f) := by
  intro J hJ
  rw [map_sub, coeff_subst (hasSubst_of_vanishesBelowDegree_one ha), coeff_subst (hasSubst_of_vanishesBelowDegree_one hb), sub_eq_zero]
  refine finsum_congr fun I => ?_
  by_cases hI0 : I = 0
  · subst hI0; simp
  by_cases hI : I.degree < m
  · rw [hf I hI0 hI, zero_smul, zero_smul]
  · congr 1
    rw [finsuppProd_pow_eq_toMultiset_prod, finsuppProd_pow_eq_toMultiset_prod, ← sub_eq_zero, ← map_sub]
    refine vanishesBelowDegree_multiset_prod_sub a b ha hb hab _ J ?_
    rw [card_toMultiset_eq_degree]; omega

end

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {R : Type u} [CommRing R]

lemma exists_eq_single_of_degree_eq_one (J : σ →₀ ℕ) (h : J.degree = 1) :
    ∃ l, J = Finsupp.single l 1 := by
  rw [Finsupp.degree_eq_sum] at h
  obtain ⟨i, hi⟩ : ∃ i, J i ≠ 0 := by
    by_contra hc; push Not at hc; simp [hc] at h
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h
  have hJi : J i = 1 := by omega
  have hrest : ∀ j ∈ Finset.univ.erase i, J j = 0 := Finset.sum_eq_zero_iff.1 (by omega)
  refine ⟨i, Finsupp.ext fun j => ?_⟩
  by_cases hj : j = i
  · subst hj; simp [hJi]
  · rw [Finsupp.single_apply, if_neg (Ne.symm hj)]
    exact hrest j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩)

variable (E : σ → MvPowerSeries σ R) (A B : Matrix σ σ R)

noncomputable def nonlinearPart (m : σ) : MvPowerSeries σ R := E m - ∑ l, A m l • X l

noncomputable def newtonStep (G : σ → MvPowerSeries σ R) : σ → MvPowerSeries σ R :=
  fun m => ∑ l, B m l • (X l - subst G (nonlinearPart E A l))

noncomputable def newtonIterate : ℕ → σ → MvPowerSeries σ R
  | 0 => 0
  | k + 1 => newtonStep E A B (newtonIterate k)

noncomputable def formalInverse (m : σ) : MvPowerSeries σ R := fun K => newtonIterate E A B (K.degree + 1) m K

lemma coeff_eq_apply (f : MvPowerSeries σ R) (K : σ →₀ ℕ) : coeff K f = f K := rfl

lemma formalInverse_apply (m : σ) (K : σ →₀ ℕ) : formalInverse E A B m K = newtonIterate E A B (K.degree + 1) m K := rfl

lemma coeff_formalInverse (m : σ) (K : σ →₀ ℕ) :
    coeff K (formalInverse E A B m) = coeff K (newtonIterate E A B (K.degree + 1) m) := by
  rw [coeff_eq_apply, coeff_eq_apply, formalInverse_apply]

variable {E A B}
variable (hE0 : ∀ m, constantCoeff (E m) = 0)
  (hE1 : ∀ m l, coeff (Finsupp.single l 1) (E m) = A m l)
include hE0 hE1

lemma coeff_nonlinearPart_of_degree_lt_two (m : σ) (J : σ →₀ ℕ) (hJ : J ≠ 0) (hJ2 : J.degree < 2) :
    coeff J (nonlinearPart E A m) = 0 := by
  have h1 : J.degree = 1 := by
    have : J.degree ≠ 0 := fun h => hJ ((Finsupp.degree_eq_zero_iff J).1 h)
    omega
  obtain ⟨l, rfl⟩ := exists_eq_single_of_degree_eq_one J h1
  simp only [nonlinearPart, map_sub, map_sum, coeff_smul, coeff_X, hE1]
  rw [Finset.sum_eq_single l]
  · simp
  · intro b _ hb
    rw [if_neg]; · simp
    intro h; exact hb (Finsupp.single_left_injective one_ne_zero h).symm
  · simp

lemma constantCoeff_nonlinearPart (m : σ) : constantCoeff (nonlinearPart E A m) = 0 := by
  simp [nonlinearPart, hE0, map_sum]

lemma vanishesBelowDegree_two_subst_nonlinearPart (m : σ) (G : σ → MvPowerSeries σ R) (hG : ∀ i, VanishesBelowDegree 1 (G i)) :
    VanishesBelowDegree 2 (subst G (nonlinearPart E A m)) := by
  have := vanishesBelowDegree_subst_sub (k := 1) (m := 2) hG (fun _ => vanishesBelowDegree_zero_right 1) (by norm_num)
    (fun i => by simpa using hG i) (nonlinearPart E A m) (coeff_nonlinearPart_of_degree_lt_two hE0 hE1 m)
  intro K hK
  have h0 : coeff K (subst (fun _ : σ => (0 : MvPowerSeries σ R)) (nonlinearPart E A m)) = 0 := by
    rw [coeff_subst HasSubst.zero]
    refine finsum_eq_zero_of_forall_eq_zero fun J => ?_
    by_cases hJ : J = 0
    · subst hJ; simp [coeff_zero_eq_constantCoeff_apply, constantCoeff_nonlinearPart hE0 hE1]
    · obtain ⟨i, hi⟩ : ∃ i, J i ≠ 0 := by
        by_contra hc; push Not at hc; exact hJ (Finsupp.ext hc)
      rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi), map_zero, smul_zero]
  have := this K (by omega)
  rwa [map_sub, h0, sub_zero] at this

lemma vanishesBelowDegree_one_newtonStep (G : σ → MvPowerSeries σ R) (hG : ∀ i, VanishesBelowDegree 1 (G i)) (m : σ) :
    VanishesBelowDegree 1 (newtonStep E A B G m) := by
  refine vanishesBelowDegree_sum _ _ fun l _ => VanishesBelowDegree.smul _ ((vanishesBelowDegree_one_X l).sub ?_)
  exact vanishesBelowDegree_one_iff.2 (constantCoeff_subst_eq_zero (hasSubst_of_vanishesBelowDegree_one hG)
    (fun i => vanishesBelowDegree_one_iff.1 (hG i)) (constantCoeff_nonlinearPart hE0 hE1 _))

lemma vanishesBelowDegree_one_newtonIterate : ∀ k m, VanishesBelowDegree 1 (newtonIterate E A B k m)
  | 0, m => by simpa [newtonIterate] using vanishesBelowDegree_zero_right 1
  | k + 1, m => vanishesBelowDegree_one_newtonStep hE0 hE1 _ (vanishesBelowDegree_one_newtonIterate k) m

lemma vanishesBelowDegree_newtonStep_sub {d : ℕ} (G G' : σ → MvPowerSeries σ R) (hG : ∀ i, VanishesBelowDegree 1 (G i))
    (hG' : ∀ i, VanishesBelowDegree 1 (G' i)) (hd : ∀ i, VanishesBelowDegree (d + 1) (G i - G' i)) (m : σ) :
    VanishesBelowDegree (d + 2) (newtonStep E A B G m - newtonStep E A B G' m) := by
  simp only [newtonStep, ← Finset.sum_sub_distrib, ← smul_sub]
  refine vanishesBelowDegree_sum _ _ fun l _ => VanishesBelowDegree.smul _ ?_
  have := vanishesBelowDegree_subst_sub (m := 2) hG hG' (by norm_num) hd (nonlinearPart E A l) (coeff_nonlinearPart_of_degree_lt_two hE0 hE1 l)
  have h : X l - subst G (nonlinearPart E A l) - (X l - subst G' (nonlinearPart E A l)) =
      -(subst G (nonlinearPart E A l) - subst G' (nonlinearPart E A l)) := by ring
  rw [h]; exact (this.mono (by omega)).neg

lemma vanishesBelowDegree_newtonIterate_sub_succ : ∀ k m, VanishesBelowDegree (k + 1) (newtonIterate E A B (k + 1) m - newtonIterate E A B (k + 2) m)
  | 0, m => (vanishesBelowDegree_one_newtonIterate hE0 hE1 1 m).sub (vanishesBelowDegree_one_newtonIterate hE0 hE1 2 m)
  | k + 1, m => vanishesBelowDegree_newtonStep_sub hE0 hE1 _ _ (vanishesBelowDegree_one_newtonIterate hE0 hE1 _) (vanishesBelowDegree_one_newtonIterate hE0 hE1 _) (vanishesBelowDegree_newtonIterate_sub_succ k) m

lemma coeff_newtonIterate_eq_of_degree_lt (K : σ →₀ ℕ) (m : σ) :
    ∀ j, K.degree + 1 ≤ j → coeff K (newtonIterate E A B j m) = coeff K (newtonIterate E A B (K.degree + 1) m) := by
  intro j hj
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le hj with h | h
    · rw [h]
    · have hj1 : K.degree + 1 ≤ j := by omega
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have := vanishesBelowDegree_newtonIterate_sub_succ (B := B) hE0 hE1 j' m K (by omega)
      rw [map_sub, sub_eq_zero] at this
      rw [← this, ih hj1]

end

end Desingularization.LogResolution.FiberSystems.NewtonFormalInverse

end FormalInverseLowDegree

section WeightedCoeffBound

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.FiberSystems.NewtonFormalInverse

section
variable {τ : Type} {K : Type u} [NormedField K] [IsUltrametricDist K]

def WeightedCoeffBound (γ C : ℝ) (g : MvPowerSeries τ K) : Prop := ∀ J, ‖coeff J g‖ * γ ^ (2 * J.degree) ≤ C

variable {γ C D : ℝ} {g h : MvPowerSeries τ K}

lemma weightedCoeffBound_zero (hC : 0 ≤ C) : WeightedCoeffBound γ C (0 : MvPowerSeries τ K) := fun J => by simp [hC]

lemma WeightedCoeffBound.add (hγ : 0 ≤ γ) (hg : WeightedCoeffBound γ C g) (hh : WeightedCoeffBound γ C h) : WeightedCoeffBound γ C (g + h) := fun J => by
  rw [map_add]
  calc ‖coeff J g + coeff J h‖ * γ ^ (2 * J.degree)
      ≤ max ‖coeff J g‖ ‖coeff J h‖ * γ ^ (2 * J.degree) :=
        mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _) (pow_nonneg hγ _)
    _ = max (‖coeff J g‖ * γ ^ (2 * J.degree)) (‖coeff J h‖ * γ ^ (2 * J.degree)) :=
        max_mul_of_nonneg _ _ (pow_nonneg hγ _)
    _ ≤ C := max_le (hg J) (hh J)

lemma WeightedCoeffBound.neg (hg : WeightedCoeffBound γ C g) : WeightedCoeffBound γ C (-g) := fun J => by rw [map_neg, norm_neg]; exact hg J

lemma WeightedCoeffBound.sub (hγ : 0 ≤ γ) (hg : WeightedCoeffBound γ C g) (hh : WeightedCoeffBound γ C h) : WeightedCoeffBound γ C (g - h) := by
  rw [sub_eq_add_neg]; exact hg.add hγ hh.neg

lemma WeightedCoeffBound.mono (hg : WeightedCoeffBound γ C g) (hCD : C ≤ D) : WeightedCoeffBound γ D g := fun J => (hg J).trans hCD

lemma WeightedCoeffBound.smul (a : K) (hg : WeightedCoeffBound γ C g) : WeightedCoeffBound γ (‖a‖ * C) (a • g) := fun J => by
  rw [coeff_smul, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hg J) (norm_nonneg _)

lemma weightedCoeffBound_sum (hγ : 0 ≤ γ) (hC : 0 ≤ C) {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries τ K)
    (h : ∀ i ∈ s, WeightedCoeffBound γ C (f i)) : WeightedCoeffBound γ C (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using weightedCoeffBound_zero hC
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add hγ (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma WeightedCoeffBound.mul (hγ : 0 ≤ γ) (hg : WeightedCoeffBound γ C g) (hh : WeightedCoeffBound γ D h) (hC : 0 ≤ C) (hD : 0 ≤ D) :
    WeightedCoeffBound γ (C * D) (g * h) := fun J => by
  classical
  rw [coeff_mul]
  calc _ ≤ (C * D / γ ^ (2 * J.degree)) * γ ^ (2 * J.degree) := by
        rcases (pow_nonneg hγ (2 * J.degree)).eq_or_lt with h0 | hpos
        · rw [← h0]; simp
        refine mul_le_mul_of_nonneg_right ?_ hpos.le
        refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
          (div_nonneg (mul_nonneg hC hD) hpos.le) fun x hx => ?_
        have hx' := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
        have hdeg : x.1.degree + x.2.degree = J.degree := by rw [← map_add, hx']
        rw [le_div_iff₀ hpos, norm_mul, ← hdeg, mul_add, pow_add]
        calc ‖coeff x.1 g‖ * ‖coeff x.2 h‖ * (γ ^ (2 * x.1.degree) * γ ^ (2 * x.2.degree))
            = (‖coeff x.1 g‖ * γ ^ (2 * x.1.degree)) * (‖coeff x.2 h‖ * γ ^ (2 * x.2.degree)) := by
              ring
          _ ≤ C * D := mul_le_mul (hg _) (hh _) (mul_nonneg (norm_nonneg _) (pow_nonneg hγ _)) hC
    _ ≤ C * D := by
        rcases (pow_nonneg hγ (2 * J.degree)).eq_or_lt with h0 | hpos
        · rw [← h0]; simp [mul_nonneg hC hD]
        rw [div_mul_cancel₀ _ hpos.ne']

lemma weightedCoeffBound_one : WeightedCoeffBound γ 1 (1 : MvPowerSeries τ K) := fun J => by
  classical
  rw [coeff_one]
  split_ifs with h
  · subst h; simp
  · simp

lemma weightedCoeffBound_X (hγ : 0 ≤ γ) (l : τ) : WeightedCoeffBound γ (γ ^ 2) (X l : MvPowerSeries τ K) := fun J => by
  classical
  rw [coeff_X]
  split_ifs with h
  · subst h; simp
  · simp [pow_nonneg hγ]

lemma weightedCoeffBound_multiset_prod (hγ : 0 ≤ γ) {ι : Type*} (a : ι → MvPowerSeries τ K) (ha : ∀ i, WeightedCoeffBound γ γ (a i))
    (s : Multiset ι) : WeightedCoeffBound γ (γ ^ Multiset.card s) (s.map a).prod := by
  induction s using Multiset.induction_on with
  | empty => simpa using weightedCoeffBound_one
  | cons i s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ, mul_comm (γ ^ _)]
    exact (ha i).mul hγ ih hγ (pow_nonneg hγ _)

lemma weightedCoeffBound_subst {σ : Type} [Finite σ] (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) {G : σ → MvPowerSeries τ K}
    (hG1 : ∀ i, VanishesBelowDegree 1 (G i)) (hG : ∀ i, WeightedCoeffBound γ γ (G i)) {f : MvPowerSeries σ K}
    (hf : ∀ I, ‖coeff I f‖ ≤ 1) (hf2 : VanishesBelowDegree 2 f) : WeightedCoeffBound γ (γ ^ 2) (subst G f) := by
  intro J
  have has := hasSubst_of_vanishesBelowDegree_one hG1
  rw [coeff_subst has, finsum_eq_sum _ (coeff_subst_finite has f J)]
  rcases (pow_nonneg hγ (2 * J.degree)).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]; exact pow_nonneg hγ _
  rw [← le_div_iff₀ hpos]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (div_nonneg (pow_nonneg hγ _) hpos.le) fun I _ => ?_
  rw [le_div_iff₀ hpos, smul_eq_mul, norm_mul, finsuppProd_pow_eq_toMultiset_prod]
  by_cases hI : I.degree < 2
  · rw [hf2 I hI, norm_zero, zero_mul, zero_mul]; exact pow_nonneg hγ _
  have hw := weightedCoeffBound_multiset_prod hγ G hG (Finsupp.toMultiset I) J
  rw [card_toMultiset_eq_degree] at hw
  calc ‖coeff I f‖ * ‖coeff J ((Finsupp.toMultiset I).map G).prod‖ * γ ^ (2 * J.degree)
      ≤ 1 * γ ^ I.degree := by
        rw [mul_assoc]
        exact mul_le_mul (hf I) hw (mul_nonneg (norm_nonneg _) hpos.le) zero_le_one
    _ ≤ γ ^ 2 := by rw [one_mul]; exact pow_le_pow_of_le_one hγ hγ1 (by omega)

end

end Desingularization.LogResolution.FiberSystems.NewtonFormalInverse

end WeightedCoeffBound
