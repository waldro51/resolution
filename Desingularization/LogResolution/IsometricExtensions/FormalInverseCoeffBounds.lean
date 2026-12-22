module

public import Desingularization.LogResolution.IsometricExtensions.FiberSystem
public import Desingularization.LogResolution.UniformizationStates.TwistedDerivation
public import Mathlib.Analysis.Normed.Ring.Ultra

@[expose] public section

section FormalInverseOrder

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.FiberSystems.VirtualCoordinateFiberSystem

section
variable {τ : Type} {K : Type u} [CommRing K]

def HasOrderAtLeast (d : ℕ) (f : MvPowerSeries τ K) : Prop := ∀ J : τ →₀ ℕ, J.degree < d → coeff J f = 0

lemma hasOrderAtLeast_zero (f : MvPowerSeries τ K) : HasOrderAtLeast 0 f := fun _ h => absurd h (Nat.not_lt_zero _)

lemma HasOrderAtLeast.mono {d e : ℕ} {f : MvPowerSeries τ K} (h : HasOrderAtLeast d f) (he : e ≤ d) : HasOrderAtLeast e f :=
  fun J hJ => h J (lt_of_lt_of_le hJ he)

lemma zero_hasOrderAtLeast (d : ℕ) : HasOrderAtLeast d (0 : MvPowerSeries τ K) := fun J _ => by simp

lemma HasOrderAtLeast.add {d : ℕ} {f g : MvPowerSeries τ K} (hf : HasOrderAtLeast d f) (hg : HasOrderAtLeast d g) : HasOrderAtLeast d (f + g) :=
  fun J hJ => by rw [map_add, hf J hJ, hg J hJ, add_zero]

lemma HasOrderAtLeast.neg {d : ℕ} {f : MvPowerSeries τ K} (hf : HasOrderAtLeast d f) : HasOrderAtLeast d (-f) :=
  fun J hJ => by rw [map_neg, hf J hJ, neg_zero]

lemma HasOrderAtLeast.sub {d : ℕ} {f g : MvPowerSeries τ K} (hf : HasOrderAtLeast d f) (hg : HasOrderAtLeast d g) : HasOrderAtLeast d (f - g) :=
  fun J hJ => by rw [map_sub, hf J hJ, hg J hJ, sub_zero]

lemma HasOrderAtLeast.smul {d : ℕ} {f : MvPowerSeries τ K} (a : K) (hf : HasOrderAtLeast d f) : HasOrderAtLeast d (a • f) :=
  fun J hJ => by simp [hf J hJ]

lemma hasOrderAtLeast_sum {ι : Type*} (s : Finset ι) {d : ℕ} (f : ι → MvPowerSeries τ K)
    (h : ∀ i ∈ s, HasOrderAtLeast d (f i)) : HasOrderAtLeast d (∑ i ∈ s, f i) := fun J hJ => by
  rw [map_sum]; exact Finset.sum_eq_zero fun i hi => h i hi J hJ

lemma HasOrderAtLeast.mul {d e : ℕ} {f g : MvPowerSeries τ K} (hf : HasOrderAtLeast d f) (hg : HasOrderAtLeast e g) :
    HasOrderAtLeast (d + e) (f * g) := by
  classical
  intro J hJ
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hx' : x.1 + x.2 = J := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have : x.1.degree + x.2.degree = J.degree := by rw [← map_add, hx']
  by_cases h1 : x.1.degree < d
  · rw [hf _ h1, zero_mul]
  · rw [hg _ (by omega), mul_zero]

lemma hasOrderAtLeast_one_iff {f : MvPowerSeries τ K} : HasOrderAtLeast 1 f ↔ constantCoeff f = 0 := by
  constructor
  · intro h; rw [← coeff_zero_eq_constantCoeff_apply]; exact h 0 (by simp)
  · intro h J hJ
    have : J = 0 := (Finsupp.degree_eq_zero_iff J).1 (by omega)
    subst this; rw [coeff_zero_eq_constantCoeff_apply, h]

lemma hasOrderAtLeast_one_X (i : τ) : HasOrderAtLeast 1 (X i : MvPowerSeries τ K) := hasOrderAtLeast_one_iff.2 (by simp)

lemma hasOrderAtLeast_multiset_prod {ι : Type*} (a : ι → MvPowerSeries τ K) (ha : ∀ i, HasOrderAtLeast 1 (a i))
    (s : Multiset ι) : HasOrderAtLeast (Multiset.card s) (s.map a).prod := by
  induction s using Multiset.induction_on with
  | empty => exact hasOrderAtLeast_zero _
  | cons i s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, add_comm]
    exact (ha i).mul ih

lemma hasOrderAtLeast_multiset_prod_sub {ι : Type*} (a b : ι → MvPowerSeries τ K) (ha : ∀ i, HasOrderAtLeast 1 (a i))
    (hb : ∀ i, HasOrderAtLeast 1 (b i)) {k : ℕ} (hab : ∀ i, HasOrderAtLeast k (a i - b i)) (s : Multiset ι) :
    HasOrderAtLeast (k + Multiset.card s - 1) ((s.map a).prod - (s.map b).prod) := by
  induction s using Multiset.induction_on with
  | empty => simp only [Multiset.map_zero, Multiset.prod_zero, sub_self]; exact zero_hasOrderAtLeast _
  | cons i s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
      Multiset.card_cons]
    have e : a i * (s.map a).prod - b i * (s.map b).prod =
        a i * ((s.map a).prod - (s.map b).prod) + (a i - b i) * (s.map b).prod := by ring
    rw [e]
    refine HasOrderAtLeast.add ?_ (((hab i).mul (hasOrderAtLeast_multiset_prod b hb s)).mono (by omega))
    rcases Nat.eq_zero_or_pos (Multiset.card s) with h0 | h0
    · rw [Multiset.card_eq_zero.1 h0]
      simp only [Multiset.map_zero, Multiset.prod_zero, sub_self, mul_zero]
      exact zero_hasOrderAtLeast _
    · exact ((ha i).mul ih).mono (by omega)

lemma finsupp_prod_pow_eq_multiset_prod {σ R : Type*} [CommMonoid R] (a : σ → R) (I : σ →₀ ℕ) :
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

lemma hasSubst_of_hasOrderAtLeast_one {a : σ → MvPowerSeries τ K} (ha : ∀ i, HasOrderAtLeast 1 (a i)) : HasSubst a :=
  hasSubst_of_constantCoeff_zero fun i => hasOrderAtLeast_one_iff.1 (ha i)

lemma hasOrderAtLeast_subst_sub {a b : σ → MvPowerSeries τ K} (ha : ∀ i, HasOrderAtLeast 1 (a i))
    (hb : ∀ i, HasOrderAtLeast 1 (b i)) {k m : ℕ} (hm : 1 ≤ m) (hab : ∀ i, HasOrderAtLeast k (a i - b i))
    (f : MvPowerSeries σ K) (hf : ∀ J : σ →₀ ℕ, J ≠ 0 → J.degree < m → coeff J f = 0) :
    HasOrderAtLeast (k + m - 1) (subst a f - subst b f) := by
  intro J hJ
  rw [map_sub, coeff_subst (hasSubst_of_hasOrderAtLeast_one ha), coeff_subst (hasSubst_of_hasOrderAtLeast_one hb), sub_eq_zero]
  refine finsum_congr fun I => ?_
  by_cases hI0 : I = 0
  · subst hI0; simp
  by_cases hI : I.degree < m
  · rw [hf I hI0 hI, zero_smul, zero_smul]
  · congr 1
    rw [finsupp_prod_pow_eq_multiset_prod, finsupp_prod_pow_eq_multiset_prod, ← sub_eq_zero, ← map_sub]
    refine hasOrderAtLeast_multiset_prod_sub a b ha hb hab _ J ?_
    rw [card_toMultiset_eq_degree]; omega

lemma hasOrderAtLeast_subst {a : σ → MvPowerSeries τ K} (ha : ∀ i, HasOrderAtLeast 1 (a i)) {d : ℕ}
    (f : MvPowerSeries σ K) (hf : HasOrderAtLeast d f) : HasOrderAtLeast d (subst a f) := by
  intro J hJ
  rw [coeff_subst (hasSubst_of_hasOrderAtLeast_one ha)]
  refine finsum_eq_zero_of_forall_eq_zero fun I => ?_
  by_cases hI : I.degree < d
  · rw [hf I hI, zero_smul]
  · rw [finsupp_prod_pow_eq_multiset_prod, hasOrderAtLeast_multiset_prod a ha _ J (by rw [card_toMultiset_eq_degree]; omega),
      smul_zero]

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

lemma coeff_nonlinearPart_eq_zero_of_degree_lt_two (m : σ) (J : σ →₀ ℕ) (hJ : J ≠ 0) (hJ2 : J.degree < 2) :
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

lemma hasOrderAtLeast_two_subst_nonlinearPart (m : σ) (G : σ → MvPowerSeries σ R) (hG : ∀ i, HasOrderAtLeast 1 (G i)) :
    HasOrderAtLeast 2 (subst G (nonlinearPart E A m)) := by
  have := hasOrderAtLeast_subst_sub (k := 1) (m := 2) hG (fun _ => zero_hasOrderAtLeast 1) (by norm_num)
    (fun i => by simpa using hG i) (nonlinearPart E A m) (coeff_nonlinearPart_eq_zero_of_degree_lt_two hE0 hE1 m)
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

lemma hasOrderAtLeast_one_newtonStep (G : σ → MvPowerSeries σ R) (hG : ∀ i, HasOrderAtLeast 1 (G i)) (m : σ) :
    HasOrderAtLeast 1 (newtonStep E A B G m) := by
  refine hasOrderAtLeast_sum _ _ fun l _ => HasOrderAtLeast.smul _ ((hasOrderAtLeast_one_X l).sub ?_)
  exact hasOrderAtLeast_one_iff.2 (constantCoeff_subst_eq_zero (hasSubst_of_hasOrderAtLeast_one hG)
    (fun i => hasOrderAtLeast_one_iff.1 (hG i)) (constantCoeff_nonlinearPart hE0 hE1 _))

lemma hasOrderAtLeast_one_newtonIterate : ∀ k m, HasOrderAtLeast 1 (newtonIterate E A B k m)
  | 0, m => by simpa [newtonIterate] using zero_hasOrderAtLeast 1
  | k + 1, m => hasOrderAtLeast_one_newtonStep hE0 hE1 _ (hasOrderAtLeast_one_newtonIterate k) m

lemma hasOrderAtLeast_newtonStep_sub {d : ℕ} (G G' : σ → MvPowerSeries σ R) (hG : ∀ i, HasOrderAtLeast 1 (G i))
    (hG' : ∀ i, HasOrderAtLeast 1 (G' i)) (hd : ∀ i, HasOrderAtLeast (d + 1) (G i - G' i)) (m : σ) :
    HasOrderAtLeast (d + 2) (newtonStep E A B G m - newtonStep E A B G' m) := by
  simp only [newtonStep, ← Finset.sum_sub_distrib, ← smul_sub]
  refine hasOrderAtLeast_sum _ _ fun l _ => HasOrderAtLeast.smul _ ?_
  have := hasOrderAtLeast_subst_sub (m := 2) hG hG' (by norm_num) hd (nonlinearPart E A l) (coeff_nonlinearPart_eq_zero_of_degree_lt_two hE0 hE1 l)
  have h : X l - subst G (nonlinearPart E A l) - (X l - subst G' (nonlinearPart E A l)) =
      -(subst G (nonlinearPart E A l) - subst G' (nonlinearPart E A l)) := by ring
  rw [h]; exact (this.mono (by omega)).neg

lemma hasOrderAtLeast_newtonIterate_sub_succ : ∀ k m, HasOrderAtLeast (k + 1) (newtonIterate E A B (k + 1) m - newtonIterate E A B (k + 2) m)
  | 0, m => (hasOrderAtLeast_one_newtonIterate hE0 hE1 1 m).sub (hasOrderAtLeast_one_newtonIterate hE0 hE1 2 m)
  | k + 1, m => hasOrderAtLeast_newtonStep_sub hE0 hE1 _ _ (hasOrderAtLeast_one_newtonIterate hE0 hE1 _) (hasOrderAtLeast_one_newtonIterate hE0 hE1 _) (hasOrderAtLeast_newtonIterate_sub_succ k) m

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
      have := hasOrderAtLeast_newtonIterate_sub_succ (B := B) hE0 hE1 j' m K (by omega)
      rw [map_sub, sub_eq_zero] at this
      rw [← this, ih hj1]

end

end Desingularization.LogResolution.FiberSystems.VirtualCoordinateFiberSystem

end FormalInverseOrder

section FormalInverseCoeffBounds

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.FiberSystems.VirtualCoordinateFiberSystem

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {R : Type u} [CommRing R]

lemma sum_smul_sum_smul_of_mul_eq_one {A B : Matrix σ σ R} (hAB : A * B = 1) (Y : σ → MvPowerSeries σ R)
    (m : σ) : ∑ l, A m l • ∑ l', B l l' • Y l' = Y m := by
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  have : ∀ l', ∑ l, A m l * B l l' = (A * B) m l' := fun l' => (Matrix.mul_apply).symm
  simp only [this, hAB, Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true]

lemma subst_sum_smul_X_add {τ : Type} {G : σ → MvPowerSeries τ R} (hG : ∀ i, HasOrderAtLeast 1 (G i))
    (c : σ → R) (f : MvPowerSeries σ R) :
    subst G (∑ l, c l • X l + f) = ∑ l, c l • G l + subst G f := by
  have hs := hasSubst_of_hasOrderAtLeast_one hG
  rw [← substAlgHom_apply hs, map_add, map_sum]
  simp only [map_smul, substAlgHom_apply, subst_X hs]

theorem formalInverse_spec {E : σ → MvPowerSeries σ R} {A B : Matrix σ σ R}
    (hE0 : ∀ m, constantCoeff (E m) = 0) (hE1 : ∀ m l, coeff (Finsupp.single l 1) (E m) = A m l)
    (hAB : A * B = 1) :
    (∀ m, HasOrderAtLeast 1 (formalInverse E A B m)) ∧
      (∀ m l, coeff (Finsupp.single l 1) (formalInverse E A B m) = B m l) ∧
      ∀ m, subst (formalInverse E A B) (E m) = X m := by
  have hGc : ∀ m K, coeff K (formalInverse E A B m) = coeff K (newtonIterate E A B (K.degree + 1) m) :=
    fun m K => coeff_formalInverse E A B m K
  have hGj : ∀ j m, HasOrderAtLeast (j + 1) (formalInverse E A B m - newtonIterate E A B (j + 1) m) := by
    intro j m K hK
    rw [map_sub, hGc, coeff_newtonIterate_eq_of_degree_lt hE0 hE1 K m (j + 1) (by omega), sub_self]
  have hG0 : ∀ m, HasOrderAtLeast 1 (formalInverse E A B m) := fun m => by
    intro K hK
    rw [hGc]; exact hasOrderAtLeast_one_newtonIterate hE0 hE1 _ m K hK
  refine ⟨hG0, fun m l => ?_, fun m => ?_⟩
  · rw [hGc, Finsupp.degree_single]
    show coeff _ (newtonStep E A B (newtonIterate E A B 1) m) = _
    simp only [newtonStep, map_sum, coeff_smul, map_sub, coeff_X]
    have h2 : ∀ l', coeff (Finsupp.single l 1) (subst (newtonIterate E A B 1) (nonlinearPart E A l')) = 0 := fun l' =>
      hasOrderAtLeast_two_subst_nonlinearPart hE0 hE1 l' _ (hasOrderAtLeast_one_newtonIterate hE0 hE1 1) _ (by rw [Finsupp.degree_single]; norm_num)
    simp only [h2, sub_zero]
    rw [Finset.sum_eq_single l]
    · simp
    · intro b _ hb; rw [if_neg]; · simp
      intro h; exact hb (Finsupp.single_left_injective one_ne_zero h).symm
    · simp
  · ext K
    set j := K.degree
    have h1 := hasOrderAtLeast_subst_sub (k := j + 1) (m := 1) hG0 (hasOrderAtLeast_one_newtonIterate hE0 hE1 (j + 1)) le_rfl
      (fun i => hGj j i) (E m)
      (fun J hJ hJ1 => absurd ((Finsupp.degree_eq_zero_iff J).1 (by omega)) hJ) K (by omega)
    rw [map_sub, sub_eq_zero] at h1
    rw [h1]
    have hE : E m = ∑ l, A m l • X l + nonlinearPart E A m := by simp [nonlinearPart]
    rw [hE, subst_sum_smul_X_add (hasOrderAtLeast_one_newtonIterate hE0 hE1 (j + 1))]
    have hX : X m = ∑ l, A m l • newtonIterate E A B (j + 2) l + subst (newtonIterate E A B (j + 1)) (nonlinearPart E A m) := by
      show X m = ∑ l, A m l • newtonStep E A B (newtonIterate E A B (j + 1)) l + _
      simp only [newtonStep]
      rw [sum_smul_sum_smul_of_mul_eq_one hAB (fun l' => X l' - subst (newtonIterate E A B (j + 1)) (nonlinearPart E A l')) m]
      ring
    rw [hX, map_add, map_add, map_sum, map_sum, add_left_inj]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [coeff_smul, coeff_smul]
    have := hasOrderAtLeast_newtonIterate_sub_succ hE0 hE1 (B := B) j l K (by omega)
    rw [map_sub, sub_eq_zero] at this
    rw [this]

end

section
variable {τ : Type} {K : Type u} [NormedField K] [IsUltrametricDist K]
open Desingularization.LogResolution.AlgClosedValuedFields (CoeffNormLeOne)

lemma coeffNormLeOne_zero : CoeffNormLeOne (0 : MvPowerSeries τ K) := fun I => by simp

lemma coeffNormLeOne_one : CoeffNormLeOne (1 : MvPowerSeries τ K) := fun I => by
  classical
  rw [coeff_one]; split_ifs <;> simp

lemma coeffNormLeOne_X (i : τ) : CoeffNormLeOne (X i : MvPowerSeries τ K) := fun I => by
  classical
  rw [coeff_X]; split_ifs <;> simp

lemma coeffNormLeOne_add {f g : MvPowerSeries τ K} (hf : CoeffNormLeOne f) (hg : CoeffNormLeOne g) : CoeffNormLeOne (f + g) := fun I => by
  rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf I) (hg I))

lemma coeffNormLeOne_neg {f : MvPowerSeries τ K} (hf : CoeffNormLeOne f) : CoeffNormLeOne (-f) := fun I => by
  rw [map_neg, norm_neg]; exact hf I

lemma coeffNormLeOne_sub {f g : MvPowerSeries τ K} (hf : CoeffNormLeOne f) (hg : CoeffNormLeOne g) : CoeffNormLeOne (f - g) := by
  rw [sub_eq_add_neg]; exact coeffNormLeOne_add hf (coeffNormLeOne_neg hg)

lemma coeffNormLeOne_smul {a : K} (ha : ‖a‖ ≤ 1) {f : MvPowerSeries τ K} (hf : CoeffNormLeOne f) : CoeffNormLeOne (a • f) :=
  fun I => by rw [coeff_smul, norm_mul]; exact mul_le_one₀ ha (norm_nonneg _) (hf I)

lemma coeffNormLeOne_sum {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries τ K) (h : ∀ i ∈ s, CoeffNormLeOne (f i)) :
    CoeffNormLeOne (∑ i ∈ s, f i) := fun I => by
  rw [map_sum]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i hi => h i hi I

lemma coeffNormLeOne_mul {f g : MvPowerSeries τ K} (hf : CoeffNormLeOne f) (hg : CoeffNormLeOne g) : CoeffNormLeOne (f * g) := by
  classical
  intro J; rw [coeff_mul]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun x _ => by
    rw [norm_mul]; exact mul_le_one₀ (hf _) (norm_nonneg _) (hg _)

lemma coeffNormLeOne_multiset_prod {ι : Type*} (a : ι → MvPowerSeries τ K) (ha : ∀ i, CoeffNormLeOne (a i))
    (s : Multiset ι) : CoeffNormLeOne (s.map a).prod := by
  induction s using Multiset.induction_on with
  | empty => simpa using coeffNormLeOne_one
  | cons i s ih => rw [Multiset.map_cons, Multiset.prod_cons]; exact coeffNormLeOne_mul (ha i) ih

lemma coeffNormLeOne_subst {σ : Type} [Finite σ] {a : σ → MvPowerSeries τ K} (ha1 : ∀ i, HasOrderAtLeast 1 (a i))
    (ha : ∀ i, CoeffNormLeOne (a i)) {f : MvPowerSeries σ K} (hf : CoeffNormLeOne f) : CoeffNormLeOne (subst a f) := by
  intro J
  have has := hasSubst_of_hasOrderAtLeast_one ha1
  rw [coeff_subst has, finsum_eq_sum _ (coeff_subst_finite has f J)]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun I _ => ?_
  rw [smul_eq_mul, norm_mul, finsupp_prod_pow_eq_multiset_prod]
  exact mul_le_one₀ (hf I) (norm_nonneg _) (coeffNormLeOne_multiset_prod a ha _ J)

variable {σ : Type} [Fintype σ] [DecidableEq σ]

lemma norm_det_le_one (M : Matrix σ σ K) (h : ∀ i j, ‖M i j‖ ≤ 1) : ‖M.det‖ ≤ 1 := by
  rw [Matrix.det_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun s _ => ?_
  rw [Units.smul_def, zsmul_eq_mul, norm_mul]
  refine mul_le_one₀ (IsUltrametricDist.norm_intCast_le_one K _) (norm_nonneg _) ?_
  rw [norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => h _ _)

lemma norm_inv_apply_le_one (M : Matrix σ σ K) (h : ∀ i j, ‖M i j‖ ≤ 1) (hd : ‖M.det‖ = 1) (i j : σ) :
    ‖M⁻¹ i j‖ ≤ 1 := by
  have hd0 : M.det ≠ 0 := by intro h0; rw [h0, norm_zero] at hd; exact zero_ne_one hd
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', norm_mul, norm_inv, hd,
    inv_one, one_mul, Matrix.adjugate_apply]
  refine norm_det_le_one _ fun a b => ?_
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]; split_ifs <;> simp
  · exact h _ _

lemma coeffNormLeOne_nonlinearPart {E : σ → MvPowerSeries σ K} {A : Matrix σ σ K} (hE : ∀ m, CoeffNormLeOne (E m))
    (hA : ∀ m l, ‖A m l‖ ≤ 1) (m : σ) : CoeffNormLeOne (nonlinearPart E A m) :=
  coeffNormLeOne_sub (hE m) (coeffNormLeOne_sum _ _ fun l _ => coeffNormLeOne_smul (hA m l) (coeffNormLeOne_X l))

lemma coeffNormLeOne_newtonIterate {E : σ → MvPowerSeries σ K} {A B : Matrix σ σ K}
    (hE0 : ∀ m, constantCoeff (E m) = 0) (hE1 : ∀ m l, coeff (Finsupp.single l 1) (E m) = A m l)
    (hE : ∀ m, CoeffNormLeOne (E m)) (hB : ∀ m l, ‖B m l‖ ≤ 1) : ∀ k m, CoeffNormLeOne (newtonIterate E A B k m)
  | 0, m => by simpa [newtonIterate] using coeffNormLeOne_zero
  | k + 1, m => by
    have hA : ∀ m l, ‖A m l‖ ≤ 1 := fun m l => by rw [← hE1]; exact hE m _
    refine coeffNormLeOne_sum _ _ fun l _ => coeffNormLeOne_smul (hB m l) (coeffNormLeOne_sub (coeffNormLeOne_X l) ?_)
    exact coeffNormLeOne_subst (hasOrderAtLeast_one_newtonIterate hE0 hE1 k) (coeffNormLeOne_newtonIterate hE0 hE1 hE hB k) (coeffNormLeOne_nonlinearPart hE hA l)

lemma coeffNormLeOne_formalInverse {E : σ → MvPowerSeries σ K} {A B : Matrix σ σ K}
    (hE0 : ∀ m, constantCoeff (E m) = 0) (hE1 : ∀ m l, coeff (Finsupp.single l 1) (E m) = A m l)
    (hE : ∀ m, CoeffNormLeOne (E m)) (hB : ∀ m l, ‖B m l‖ ≤ 1) (m : σ) : CoeffNormLeOne (formalInverse E A B m) :=
  fun K => by rw [coeff_formalInverse]; exact coeffNormLeOne_newtonIterate hE0 hE1 hE hB (K.degree + 1) m K

end

end Desingularization.LogResolution.FiberSystems.VirtualCoordinateFiberSystem

end FormalInverseCoeffBounds
