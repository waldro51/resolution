module

public import Desingularization.BoundedPowerSeries.ChooseModPrime
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Tactic.LinearCombination

@[expose] public section

section AdditivePolynomial

namespace Desingularization.NonarchimedeanAnalysis.AdditiveCurves
open Polynomial

variable {κ : Type*} [Field κ]

def IsAdditive (P : κ[X]) : Prop := ∀ a b : κ, P.eval (a + b) = P.eval a + P.eval b

lemma IsAdditive.eval_zero {P : κ[X]} (h : IsAdditive P) : P.eval 0 = 0 := by
  have := h 0 0; simp at this; exact this

lemma isAdditive_zero : IsAdditive (0 : κ[X]) := fun a b => by simp

lemma IsAdditive.add {P Q : κ[X]} (hP : IsAdditive P) (hQ : IsAdditive Q) : IsAdditive (P + Q) := fun a b => by
  simp [hP a b, hQ a b]; ring

lemma IsAdditive.comp {P Q : κ[X]} (hP : IsAdditive P) (hQ : IsAdditive Q) : IsAdditive (P.comp Q) := fun a b => by
  simp only [eval_comp]; rw [hQ a b, hP]

lemma isAdditive_X : IsAdditive (X : κ[X]) := fun a b => by simp

lemma isAdditive_C_mul_X_pow_char_pow (p : ℕ) [Fact p.Prime] [CharP κ p] (c : κ) (e : ℕ) :
    IsAdditive (C c * X ^ (p ^ e) : κ[X]) := fun a b => by
  simp [add_pow_char_pow, mul_add]

lemma exists_natDegree_eq_pow_of_isAdditive [Infinite κ] (p : ℕ) [Fact p.Prime] [CharP κ p] {P : κ[X]} (hP : IsAdditive P)
    (h0 : P ≠ 0) : ∃ e, P.natDegree = p ^ e := by
  set D := P.natDegree with hDdef
  have hD : 1 ≤ D := by
    by_contra h
    have h' : P.natDegree = 0 := by omega
    rw [Polynomial.natDegree_eq_zero] at h'
    obtain ⟨x, hx⟩ := h'
    have := hP.eval_zero
    rw [← hx] at this; simp at this
    exact h0 (by rw [← hx, this]; simp)
  by_contra hne
  push Not at hne
  obtain ⟨j, hj0, hjD, hnd⟩ := Desingularization.PolydiscAutomorphisms.AdditiveSubstitution.exists_not_dvd_choose_of_ne_pow p D hD (fun e h => hne e h)
  have hz : hasseDeriv j P - C (P.coeff j) = 0 := by
    apply Polynomial.funext
    intro b
    simp only [eval_sub, eval_C, eval_zero]
    rw [← taylor_coeff]
    have ht : taylor b P = P + C (P.eval b) := by
      apply Polynomial.funext; intro a
      simp [taylor_eval, hP a b]
    rw [ht, coeff_add, coeff_C, if_neg (by omega)]; simp
  have h1 := congrArg (fun Q => Q.coeff (D - j)) hz
  simp only [coeff_sub, hasseDeriv_coeff, coeff_C, coeff_zero] at h1
  rw [if_neg (by omega), Nat.sub_add_cancel hjD.le] at h1
  have hlc : P.coeff D ≠ 0 := by
    rw [hDdef]; exact Polynomial.leadingCoeff_ne_zero.mpr h0
  have h2 : ((D.choose j : ℕ) : κ) = 0 := by
    have : ((D.choose j : ℕ) : κ) * P.coeff D = 0 := by simpa using h1
    exact (mul_eq_zero.mp this).resolve_right hlc
  exact hnd ((CharP.cast_eq_zero_iff κ p _).mp h2)

lemma eval_aeval_polynomial {n : ℕ} (c : Fin n → κ[X]) (g : MvPolynomial (Fin n) κ) (a : κ) :
    (MvPolynomial.aeval c g).eval a = MvPolynomial.eval (fun i => (c i).eval a) g := by
  induction g using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

lemma eval_aeval_mvPolynomial {n m : ℕ} (h : Fin n → MvPolynomial (Fin m) κ) (g : MvPolynomial (Fin n) κ)
    (x : Fin m → κ) :
    MvPolynomial.eval x (MvPolynomial.aeval h g) =
      MvPolynomial.eval (fun i => MvPolynomial.eval x (h i)) g := by
  induction g using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.eval_X]

noncomputable def translate {n : ℕ} (b : Fin n → κ) (f : MvPolynomial (Fin n) κ) :
    MvPolynomial (Fin n) κ :=
  MvPolynomial.aeval (fun i => MvPolynomial.X i + MvPolynomial.C (b i)) f

lemma eval_translate {n : ℕ} (b x : Fin n → κ) (f : MvPolynomial (Fin n) κ) :
    MvPolynomial.eval x (translate b f) = MvPolynomial.eval (x + b) f := by
  rw [translate, eval_aeval_mvPolynomial]
  have : (fun i => MvPolynomial.eval x (MvPolynomial.X i + MvPolynomial.C (b i))) = x + b := by
    ext i; simp
  rw [this]

end Desingularization.NonarchimedeanAnalysis.AdditiveCurves

end AdditivePolynomial

section TranslateTotalDegree

namespace Desingularization.NonarchimedeanAnalysis.AdditiveCurves
open Polynomial

variable {κ : Type*} [Field κ]

lemma totalDegree_sum_le {σ ι : Type*} (s : Finset ι) (g : ι → MvPolynomial σ κ) (d : ℕ)
    (h : ∀ i ∈ s, (g i).totalDegree ≤ d) : (∑ i ∈ s, g i).totalDegree ≤ d := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (h a (by simp)) (ih fun i hi => h i (by simp [hi])))

lemma totalDegree_translate_monomial_sub_le {n : ℕ} (b : Fin n → κ) (s : Fin n →₀ ℕ) (a : κ) :
    (translate b (MvPolynomial.monomial s a) - MvPolynomial.monomial s a).totalDegree ≤
      (MvPolynomial.monomial s a : MvPolynomial (Fin n) κ).totalDegree - 1 := by
  refine MvPolynomial.induction_on_monomial
    (motive := fun q => (translate b q - q).totalDegree ≤ q.totalDegree - 1) ?_ ?_ s a
  · intro a; simp [translate]
  · intro p i hp
    by_cases hp0 : p = 0
    · simp [hp0, translate]
    have hdeg : (p * MvPolynomial.X i).totalDegree = p.totalDegree + 1 := by
      rw [MvPolynomial.totalDegree_mul_of_isDomain hp0 (MvPolynomial.X_ne_zero i),
        MvPolynomial.totalDegree_X]
    have he : translate b (p * MvPolynomial.X i) - p * MvPolynomial.X i =
        (translate b p - p) * (MvPolynomial.X i + MvPolynomial.C (b i)) + p * MvPolynomial.C (b i) := by
      simp only [translate, map_mul, MvPolynomial.aeval_X]; ring
    rw [he, hdeg, Nat.add_sub_cancel]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · have h1 : (MvPolynomial.X i + MvPolynomial.C (b i) : MvPolynomial (Fin n) κ).totalDegree ≤ 1 := by
        refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
        · rw [MvPolynomial.totalDegree_X]
        · rw [MvPolynomial.totalDegree_C]; omega
      have h2 : p.totalDegree ≠ 0 ∨ translate b p - p = 0 := by
        by_cases h : p.totalDegree = 0
        · right
          have hc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h
          rw [hc]; simp [translate]
        · left; exact h
      rcases h2 with h2 | h2
      · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        omega
      · rw [h2, zero_mul, MvPolynomial.totalDegree_zero]; omega
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C]; omega

lemma totalDegree_translate_sub_le {n : ℕ} (b : Fin n → κ) (f : MvPolynomial (Fin n) κ) :
    (translate b f - f).totalDegree ≤ f.totalDegree - 1 := by
  conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff f]
  rw [translate, map_sum, ← Finset.sum_sub_distrib]
  apply totalDegree_sum_le
  intro s hs
  refine (totalDegree_translate_monomial_sub_le b s (AddMonoidAlgebra.coeff f s)).trans ?_
  apply Nat.sub_le_sub_right
  exact (MvPolynomial.totalDegree_monomial_le _ _).trans (MvPolynomial.le_totalDegree hs)

end Desingularization.NonarchimedeanAnalysis.AdditiveCurves

end TranslateTotalDegree

section AdditiveRelation

namespace Desingularization.NonarchimedeanAnalysis.AdditiveCurves
open Polynomial

variable {κ : Type*} [Field κ]

def IsAdditiveRelation {n : ℕ} (A : AddSubgroup (Fin n → κ)) (χ : Fin n → κ[X]) : Prop :=
  (∀ i, IsAdditive (χ i)) ∧ χ ≠ 0 ∧ ∀ x ∈ A, ∑ i, (χ i).eval (x i) = 0

lemma eq_sum_single_of_map_add {n : ℕ} (F : (Fin n → κ) → κ) (hF : ∀ x y, F (x + y) = F x + F y)
    (x : Fin n → κ) : F x = ∑ i, F (Pi.single i (x i)) := by
  let G : (Fin n → κ) →+ κ := AddMonoidHom.mk' F hF
  have h1 : F x = G x := rfl
  rw [h1]
  conv_lhs => rw [← Finset.univ_sum_single x]
  rw [map_sum]; rfl

theorem exists_isAdditiveRelation_of_eval_eq_zero [Infinite κ] {n : ℕ} (A : AddSubgroup (Fin n → κ))
    (f : MvPolynomial (Fin n) κ) (hf0 : f ≠ 0) (hfA : ∀ x ∈ A, MvPolynomial.eval x f = 0) :
    ∃ χ, IsAdditiveRelation A χ := by
  classical
  have hex : ∃ d, ∃ g : MvPolynomial (Fin n) κ, g ≠ 0 ∧ (∀ x ∈ A, MvPolynomial.eval x g = 0) ∧
      g.totalDegree = d := ⟨_, f, hf0, hfA, rfl⟩
  obtain ⟨g, hg0, hgA, hgd⟩ := Nat.find_spec hex
  set d := Nat.find hex
  have hmin : ∀ h : MvPolynomial (Fin n) κ, (∀ x ∈ A, MvPolynomial.eval x h = 0) →
      h.totalDegree < d → h = 0 := by
    intro h hA hd
    by_contra h0
    exact Nat.find_min hex hd ⟨h, h0, hA, rfl⟩
  have hd1 : 1 ≤ d := by
    by_contra hlt
    have h0 : g.totalDegree = 0 := by omega
    have hc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
    have h2 := hgA 0 A.zero_mem
    rw [hc] at h2 hg0; simp at h2
    exact hg0 (by rw [h2]; simp)
  have hsd : ∀ b, (translate b g - g).totalDegree < d := fun b => by
    have := totalDegree_translate_sub_le b g; omega
  have step1 : ∀ b ∈ A, ∀ a, MvPolynomial.eval (a + b) g = MvPolynomial.eval a g := by
    intro b hb a
    have h := hmin (translate b g - g) (fun x hx => by
      simp only [map_sub, eval_translate, hgA x hx, hgA _ (A.add_mem hx hb), sub_zero]) (hsd b)
    have h2 := congrArg (MvPolynomial.eval a) h
    simp only [map_sub, eval_translate, map_zero, sub_eq_zero] at h2
    exact h2
  have step2 : ∀ a y, MvPolynomial.eval (y + a) g =
      MvPolynomial.eval y g + MvPolynomial.eval a g := by
    intro a y
    have hdeg : (translate a g - g - MvPolynomial.C (MvPolynomial.eval a g)).totalDegree < d :=
      lt_of_le_of_lt (MvPolynomial.totalDegree_sub_C_le _ _) (hsd a)
    have h := hmin _ (fun x hx => by
      simp only [map_sub, eval_translate, MvPolynomial.eval_C, hgA x hx, add_comm x a, step1 x hx a]
      ring) hdeg
    have h2 := congrArg (MvPolynomial.eval y) h
    simp only [map_sub, eval_translate, MvPolynomial.eval_C, map_zero] at h2
    linear_combination h2
  set F : (Fin n → κ) → κ := fun x => MvPolynomial.eval x g with hFdef
  have hF : ∀ x y, F (x + y) = F x + F y := fun x y => step2 y x
  set χ : Fin n → κ[X] := fun i => MvPolynomial.aeval (fun j => if j = i then X else 0) g
  have hχ : ∀ i t, (χ i).eval t = F (Pi.single i t) := by
    intro i t
    simp only [χ, eval_aeval_polynomial, hFdef]
    have he : (fun j => eval t (if j = i then (X : κ[X]) else 0)) = Pi.single i t := by
      ext j
      rcases eq_or_ne j i with rfl | hj
      · simp
      · simp [hj]
    rw [he]
  refine ⟨χ, fun i a b => ?_, ?_, ?_⟩
  · rw [hχ, hχ, hχ, Pi.single_add, hF]
  · intro h
    apply hg0
    apply MvPolynomial.funext
    intro x
    have hx := eq_sum_single_of_map_add F hF x
    simp only [hFdef] at hx
    rw [hx]
    simp only [map_zero]
    apply Finset.sum_eq_zero
    intro i _
    have := hχ i (x i)
    rw [show χ i = 0 from congrFun h i] at this
    simp only [Polynomial.eval_zero] at this
    exact this.symm
  · intro x hx
    simp only [hχ]
    rw [← eq_sum_single_of_map_add F hF x]
    exact hgA x hx

end Desingularization.NonarchimedeanAnalysis.AdditiveCurves

end AdditiveRelation

section AdditiveCurveInClosure

namespace Desingularization.NonarchimedeanAnalysis.AdditiveCurves
open Polynomial

variable {κ : Type*} [Field κ]

def IsAdditiveCurveInClosure {n : ℕ} (A : AddSubgroup (Fin n → κ)) (c : Fin n → κ[X]) : Prop :=
  c ≠ 0 ∧ (∀ i, IsAdditive (c i)) ∧ ∀ f : MvPolynomial (Fin n) κ, (∀ x ∈ A, MvPolynomial.eval x f = 0) →
    ∀ a : κ, MvPolynomial.eval (fun i => (c i).eval a) f = 0

noncomputable def evalTuple {n : ℕ} (ψ : Fin n → MvPolynomial (Fin n) κ) (y : Fin n → κ) : Fin n → κ :=
  fun k => MvPolynomial.eval y (ψ k)

lemma exists_eval_ne_zero_of_ne_zero [Infinite κ] {n : ℕ} {c : Fin n → κ[X]} (hc : c ≠ 0) :
    ∃ a : κ, (fun i => (c i).eval a) ≠ 0 := by
  obtain ⟨k, hk⟩ : ∃ k, c k ≠ 0 := by
    by_contra h; push Not at h; exact hc (funext h)
  by_contra h
  push Not at h
  apply hk
  apply Polynomial.funext
  intro a
  have := congrFun (h a) k
  simpa using this

lemma infinite_map_of_injective {n : ℕ} (A : AddSubgroup (Fin n → κ)) (φ : (Fin n → κ) →+ (Fin n → κ))
    (hφ : Function.Injective φ) (hA : (A : Set (Fin n → κ)).Infinite) :
    ((A.map φ : AddSubgroup (Fin n → κ)) : Set (Fin n → κ)).Infinite := by
  rw [AddSubgroup.coe_map]
  exact hA.image hφ.injOn

lemma isAdditiveCurveInClosure_of_map [Infinite κ] {n : ℕ} (A : AddSubgroup (Fin n → κ))
    (φ : (Fin n → κ) →+ (Fin n → κ)) (ψ : Fin n → MvPolynomial (Fin n) κ)
    (h1 : ∀ x, evalTuple ψ (φ x) = x) (h2 : ∀ y, φ (evalTuple ψ y) = y)
    (hadd : ∀ y z, evalTuple ψ (y + z) = evalTuple ψ y + evalTuple ψ z)
    (c' : Fin n → κ[X]) (hc' : IsAdditiveCurveInClosure (A.map φ) c') :
    IsAdditiveCurveInClosure A (fun k => MvPolynomial.aeval c' (ψ k)) := by
  obtain ⟨hc0, hcadd, hcf⟩ := hc'
  have hev : ∀ a, (fun k => (MvPolynomial.aeval c' (ψ k)).eval a) =
      evalTuple ψ (fun i => (c' i).eval a) := by
    intro a; ext k; simp only [evalTuple, eval_aeval_polynomial]
  refine ⟨?_, ?_, ?_⟩
  · intro h
    obtain ⟨a, ha⟩ := exists_eval_ne_zero_of_ne_zero hc0
    apply ha
    have h3 := congrArg φ (hev a)
    rw [h2] at h3
    have hz : (fun k => (MvPolynomial.aeval c' (ψ k)).eval a) = 0 := by
      ext k; rw [show MvPolynomial.aeval c' (ψ k) = 0 from congrFun h k]; simp
    rw [← h3, hz, map_zero]
  · intro k a b
    have := congrFun (hev (a + b)) k
    rw [this, congrFun (hev a) k, congrFun (hev b) k]
    have e : (fun i => (c' i).eval (a + b)) = (fun i => (c' i).eval a) + (fun i => (c' i).eval b) := by
      ext i; simp [hcadd i a b]
    rw [e, hadd]; rfl
  · intro f hf a
    have h3 := hcf (MvPolynomial.aeval ψ f) (by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := AddSubgroup.mem_map.mp hx
      rw [eval_aeval_mvPolynomial]
      show MvPolynomial.eval (evalTuple ψ (φ y)) f = 0
      rw [h1]; exact hf y hy) a
    rw [eval_aeval_mvPolynomial] at h3
    rw [hev a]; exact h3

end Desingularization.NonarchimedeanAnalysis.AdditiveCurves

end AdditiveCurveInClosure
