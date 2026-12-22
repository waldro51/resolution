module

public import Desingularization.BoundedPowerSeries.NewtonInverse
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.CharP.Lemmas

@[expose] public section

section UncurryPowerSeries

open MvPowerSeries
universe u
namespace Desingularization.PolydiscAutomorphisms.SeriesInTwoVariableSets

variable {R : Type u} [CommRing R] {σ : Type} [DecidableEq σ]

noncomputable def inlPart (M : σ ⊕ σ →₀ ℕ) : σ →₀ ℕ := M.comapDomain Sum.inl Sum.inl_injective.injOn

noncomputable def inrPart (M : σ ⊕ σ →₀ ℕ) : σ →₀ ℕ := M.comapDomain Sum.inr Sum.inr_injective.injOn

@[simp] lemma inlPart_apply (M : σ ⊕ σ →₀ ℕ) (s : σ) : inlPart M s = M (Sum.inl s) := rfl

@[simp] lemma inrPart_apply (M : σ ⊕ σ →₀ ℕ) (s : σ) : inrPart M s = M (Sum.inr s) := rfl

@[simp] lemma inlPart_add (M N : σ ⊕ σ →₀ ℕ) : inlPart (M + N) = inlPart M + inlPart N := by
  ext s
  simp

@[simp] lemma inrPart_add (M N : σ ⊕ σ →₀ ℕ) : inrPart (M + N) = inrPart M + inrPart N := by
  ext s
  simp

@[simp] lemma inlPart_sumElim (A B : σ →₀ ℕ) : inlPart (Finsupp.sumElim A B) = A := by
  ext s
  simp

@[simp] lemma inrPart_sumElim (A B : σ →₀ ℕ) : inrPart (Finsupp.sumElim A B) = B := by
  ext s
  simp

lemma sumElim_inlPart_inrPart (M : σ ⊕ σ →₀ ℕ) : Finsupp.sumElim (inlPart M) (inrPart M) = M := by
  ext (s | s) <;> simp

@[simp] lemma inlPart_zero : inlPart (0 : σ ⊕ σ →₀ ℕ) = 0 := by
  ext s
  simp

@[simp] lemma inrPart_zero : inrPart (0 : σ ⊕ σ →₀ ℕ) = 0 := by
  ext s
  simp

noncomputable def uncurry (F : MvPowerSeries σ (MvPowerSeries σ R)) : MvPowerSeries (σ ⊕ σ) R :=
  fun M => coeff (inlPart M) (coeff (inrPart M) F)

lemma coeff_uncurry (F : MvPowerSeries σ (MvPowerSeries σ R)) (M : σ ⊕ σ →₀ ℕ) :
    coeff M (uncurry F) = coeff (inlPart M) (coeff (inrPart M) F) := rfl

lemma uncurry_mul (F1 F2 : MvPowerSeries σ (MvPowerSeries σ R)) :
    uncurry (F1 * F2) = uncurry F1 * uncurry F2 := by
  ext M
  rw [coeff_uncurry, coeff_mul, map_sum, coeff_mul]
  simp_rw [coeff_mul]
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun pq => (Finsupp.sumElim pq.2.1 pq.1.1, Finsupp.sumElim pq.2.2 pq.1.2))
    (fun P => ((inrPart P.1, inrPart P.2), (inlPart P.1, inlPart P.2))) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ h
    simp only [Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal] at h ⊢
    rw [← sumElim_inlPart_inrPart M, ← h.1, ← h.2]
    ext (s | s) <;> simp
  · rintro ⟨P, Q⟩ h
    simp only [Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal] at h ⊢
    rw [← h]
    simp
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ _
    simp
  · rintro ⟨P, Q⟩ _
    simp [sumElim_inlPart_inrPart]
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ _
    simp [coeff_uncurry]

noncomputable def uncurryRingHom : MvPowerSeries σ (MvPowerSeries σ R) →+* MvPowerSeries (σ ⊕ σ) R where
  toFun := uncurry
  map_one' := by
    ext M
    rw [coeff_uncurry, coeff_one, coeff_one]
    by_cases h : M = 0
    · subst h; simp
    · have : ¬ (inlPart M = 0 ∧ inrPart M = 0) := by
        rintro ⟨h1, h2⟩; apply h; rw [← sumElim_inlPart_inrPart M, h1, h2]; ext (s | s) <;> simp
      by_cases h2 : inrPart M = 0
      · rw [if_pos h2, coeff_one, if_neg (fun h1 => this ⟨h1, h2⟩), if_neg h]
      · rw [if_neg h2, map_zero, if_neg h]
  map_mul' := uncurry_mul
  map_zero' := by ext M; simp [coeff_uncurry]
  map_add' F1 F2 := by ext M; simp [coeff_uncurry]

lemma coeff_uncurryRingHom (F : MvPowerSeries σ (MvPowerSeries σ R)) (M : σ ⊕ σ →₀ ℕ) :
    coeff M (uncurryRingHom F) = coeff (inlPart M) (coeff (inrPart M) F) := rfl

lemma eq_iff_inlPart_eq_and_inrPart_eq (M N : σ ⊕ σ →₀ ℕ) : M = N ↔ inlPart M = inlPart N ∧ inrPart M = inrPart N :=
  ⟨fun h => by subst h; simp, fun ⟨h1, h2⟩ => by rw [← sumElim_inlPart_inrPart M, ← sumElim_inlPart_inrPart N, h1, h2]⟩

@[simp] lemma inlPart_single_inl (m : σ) (k : ℕ) :
    inlPart (Finsupp.single (Sum.inl m) k) = Finsupp.single m k := by
  ext s
  simp [Finsupp.single_apply]

@[simp] lemma inrPart_single_inl (m : σ) (k : ℕ) : inrPart (Finsupp.single (Sum.inl m) k) = 0 := by
  ext s
  simp

@[simp] lemma inlPart_single_inr (m : σ) (k : ℕ) : inlPart (Finsupp.single (Sum.inr m) k) = 0 := by
  ext s
  simp

@[simp] lemma inrPart_single_inr (m : σ) (k : ℕ) :
    inrPart (Finsupp.single (Sum.inr m) k) = Finsupp.single m k := by
  ext s
  simp [Finsupp.single_apply]

lemma uncurryRingHom_C_C (r : R) : uncurryRingHom (C (C r) : MvPowerSeries σ (MvPowerSeries σ R)) = C r := by
  ext M
  rw [coeff_uncurryRingHom, coeff_C, coeff_C]
  simp only [eq_iff_inlPart_eq_and_inrPart_eq M]
  by_cases h2 : inrPart M = 0 <;> by_cases h1 : inlPart M = 0 <;> simp [h1, h2, coeff_C]

lemma uncurryRingHom_C_X (m : σ) :
    uncurryRingHom (C (X m) : MvPowerSeries σ (MvPowerSeries σ R)) = X (Sum.inl m) := by
  ext M
  rw [coeff_uncurryRingHom, coeff_C, coeff_X]
  simp only [eq_iff_inlPart_eq_and_inrPart_eq M]
  by_cases h2 : inrPart M = 0 <;> by_cases h1 : inlPart M = Finsupp.single m 1 <;> simp [h1, h2, coeff_X]

lemma uncurryRingHom_X (m : σ) : uncurryRingHom (X m : MvPowerSeries σ (MvPowerSeries σ R)) = X (Sum.inr m) := by
  ext M
  rw [coeff_uncurryRingHom, coeff_X, coeff_X]
  simp only [eq_iff_inlPart_eq_and_inrPart_eq M]
  by_cases h2 : inrPart M = Finsupp.single m 1 <;> by_cases h1 : inlPart M = 0 <;> simp [h1, h2, coeff_one]

end Desingularization.PolydiscAutomorphisms.SeriesInTwoVariableSets

end UncurryPowerSeries

section SplitExponent

open MvPowerSeries
universe u
namespace Desingularization.PolydiscAutomorphisms.SeriesInTwoVariableSets

variable {R : Type u} [CommRing R] {σ : Type} [Fintype σ] [DecidableEq σ]

lemma prod_monomial {τ ι : Type} (s : Finset ι) (m : ι → (τ →₀ ℕ)) (c : ι → R) :
    ∏ i ∈ s, (monomial (m i) (c i) : MvPowerSeries τ R) = monomial (∑ i ∈ s, m i) (∏ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi, ih, monomial_mul_monomial]

lemma X_inl_add_X_inr_pow (s : σ) (n : ℕ) :
    (X (Sum.inl s) + X (Sum.inr s) : MvPowerSeries (σ ⊕ σ) R) ^ n =
      ∑ k ∈ Finset.range (n + 1),
        monomial (Finsupp.single (Sum.inl s) k + Finsupp.single (Sum.inr s) (n - k)) (n.choose k : R) := by
  rw [add_pow]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [X_pow_eq, X_pow_eq, monomial_mul_monomial, one_mul, ← map_natCast (C (σ := σ ⊕ σ) (R := R)),
    ← monomial_zero_eq_C_apply, monomial_mul_monomial, add_zero, one_mul]

noncomputable def splitExponent (d : σ →₀ ℕ) (k : σ → ℕ) : σ ⊕ σ →₀ ℕ :=
  ∑ s, (Finsupp.single (Sum.inl s) (k s) + Finsupp.single (Sum.inr s) (d s - k s))

lemma splitExponent_inl (d : σ →₀ ℕ) (k : σ → ℕ) (t : σ) : splitExponent d k (Sum.inl t) = k t := by
  simp [splitExponent, Finsupp.finsetSum_apply, Finsupp.single_apply]

lemma splitExponent_inr (d : σ →₀ ℕ) (k : σ → ℕ) (t : σ) : splitExponent d k (Sum.inr t) = d t - k t := by
  simp [splitExponent, Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [Finset.sum_eq_single t (fun b _ hb => by simp [hb]) (by simp)]
  simp

lemma finsuppProd_X_inl_add_X_inr_pow (d : σ →₀ ℕ) :
    (d.prod fun s n => (X (Sum.inl s) + X (Sum.inr s) : MvPowerSeries (σ ⊕ σ) R) ^ n) =
      ∑ k ∈ Fintype.piFinset (fun s => Finset.range (d s + 1)),
        monomial (splitExponent d k) (∏ s, ((d s).choose (k s) : R)) := by
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp_rw [X_inl_add_X_inr_pow]
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [prod_monomial]
  rfl

lemma coeff_prod_X_inl_add_X_inr_pow (d : σ →₀ ℕ) (e : σ ⊕ σ →₀ ℕ) :
    coeff e (d.prod fun s n => (X (Sum.inl s) + X (Sum.inr s) : MvPowerSeries (σ ⊕ σ) R) ^ n) =
      if d = inlPart e + inrPart e then ∏ s, ((d s).choose (inlPart e s) : R) else 0 := by
  rw [finsuppProd_X_inl_add_X_inr_pow, map_sum]
  simp_rw [coeff_monomial]
  split_ifs with hd
  · rw [Finset.sum_eq_single (fun s => inlPart e s)]
    · rw [if_pos]
      ext (t | t)
      · simp [splitExponent_inl]
      · simp [splitExponent_inr, hd]
    · intro k _ hne
      rw [if_neg]
      intro h
      apply hne
      funext t
      have := congrArg (· (Sum.inl t)) h
      simp only [splitExponent_inl] at this
      simp [this]
    · intro hnot
      exfalso
      apply hnot
      simp only [Fintype.mem_piFinset, Finset.mem_range, hd]
      intro s; simp
  · refine Finset.sum_eq_zero fun k hk => if_neg ?_
    intro h
    apply hd
    ext t
    have h1 := congrArg (· (Sum.inl t)) h
    have h2 := congrArg (· (Sum.inr t)) h
    simp only [splitExponent_inl, splitExponent_inr] at h1 h2
    rw [Fintype.mem_piFinset] at hk
    have := hk t
    simp only [Finset.mem_range] at this
    simp only [Finsupp.coe_add, Pi.add_apply, inlPart_apply, inrPart_apply]
    omega

lemma hasSubst_X_inl_add_X_inr :
    HasSubst (fun s : σ => (X (Sum.inl s) + X (Sum.inr s) : MvPowerSeries (σ ⊕ σ) R)) :=
  hasSubst_of_constantCoeff_zero (fun s => by simp)

lemma coeff_subst_X_inl_add_X_inr (f : MvPowerSeries σ R) (e : σ ⊕ σ →₀ ℕ) :
    coeff e (subst (fun s : σ => (X (Sum.inl s) + X (Sum.inr s) : MvPowerSeries (σ ⊕ σ) R)) f) =
      (∏ s, ((inlPart e s + inrPart e s).choose (inlPart e s) : R)) * coeff (inlPart e + inrPart e) f := by
  rw [coeff_subst hasSubst_X_inl_add_X_inr, finsum_eq_single _ (inlPart e + inrPart e)]
  · rw [coeff_prod_X_inl_add_X_inr_pow, if_pos rfl, smul_eq_mul, mul_comm]
    simp
  · intro d hd
    rw [coeff_prod_X_inl_add_X_inr_pow, if_neg hd, smul_zero]

end Desingularization.PolydiscAutomorphisms.SeriesInTwoVariableSets

end SplitExponent

open MvPowerSeries
universe u
namespace Desingularization.PolydiscAutomorphisms.SeriesInTwoVariableSets
open Desingularization.PolydiscAutomorphisms.SubstitutionInverse

lemma orderGE_pow {R : Type u} [CommRing R] {τ : Type} [Fintype τ] [DecidableEq τ]
    {a : ℕ} {f : MvPowerSeries τ R} (hf : OrderGE a f) : ∀ e : ℕ, OrderGE (a * e) (f ^ e)
  | 0 => orderGE_zero_left _
  | e + 1 => by rw [pow_succ, Nat.mul_succ]; exact (orderGE_pow hf e).mul hf

lemma charP_mvPowerSeries {R : Type u} [CommRing R] {τ : Type} (p : ℕ) [CharP R p] :
    CharP (MvPowerSeries τ R) p :=
  charP_of_injective_ringHom (f := (C : R →+* MvPowerSeries τ R)) C_injective p

theorem ringHom_eq_of_pBasis {p : ℕ} [Fact p.Prime] {E R : Type u} [Field E] [CommRing R] [CharP R p]
    {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ] (u : σ → E)
    (hu : ∀ x : E, ∃ a : (σ → Fin p) → E, x = ∑ I, (∏ m, u m ^ (I m : ℕ)) * a I ^ p)
    (φ ψ : E →+* MvPowerSeries τ R) (h0 : ∀ x, constantCoeff (φ x) = constantCoeff (ψ x))
    (hu' : ∀ m, φ (u m) = ψ (u m)) : φ = ψ := by
  have := charP_mvPowerSeries (τ := τ) (R := R) p
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have key : ∀ d : ℕ, ∀ x, OrderGE (d + 1) (φ x - ψ x) := by
    intro d
    induction d with
    | zero => intro x; exact orderGE_one_of_constantCoeff_eq_zero (by rw [map_sub, h0, sub_self])
    | succ d ih =>
      intro x
      obtain ⟨a, ha⟩ := hu x
      have hprod : ∀ I : σ → Fin p, φ (∏ m, u m ^ (I m : ℕ)) = ψ (∏ m, u m ^ (I m : ℕ)) := by
        intro I; simp only [map_prod, map_pow, hu']
      have : φ x - ψ x = ∑ I, φ (∏ m, u m ^ (I m : ℕ)) * (φ (a I) - ψ (a I)) ^ p := by
        rw [ha, map_sum, map_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [map_mul, map_mul, hprod I, sub_pow_char, map_pow, map_pow, mul_sub]
      rw [this]
      refine OrderGE.sum _ fun I _ => ?_
      have h1 := (orderGE_zero_left (φ (∏ m, u m ^ (I m : ℕ)))).mul (orderGE_pow (ih (a I)) p)
      refine h1.mono ?_
      nlinarith
  refine RingHom.ext fun x => MvPowerSeries.ext fun K => ?_
  have := key K.degree x K (by omega)
  rwa [map_sub, sub_eq_zero] at this

theorem coeff_coeff_eq_prod_choose_mul_coeff_add {p : ℕ} [Fact p.Prime] {E : Type u} [Field E] [CharP E p] {σ : Type} [Fintype σ]
    [DecidableEq σ] (u : σ → E)
    (hu : ∀ x : E, ∃ a : (σ → Fin p) → E, x = ∑ I, (∏ m, u m ^ (I m : ℕ)) * a I ^ p)
    (T : E →+* MvPowerSeries σ E) (hc : ∀ x, constantCoeff (T x) = x)
    (hgen : ∀ m, T (u m) = C (u m) + X m) (x : E) (J K : σ →₀ ℕ) :
    coeff K (T (coeff J (T x))) = (∏ s, ((J s + K s).choose (K s) : E)) * coeff (J + K) (T x) := by
  let φ : E →+* MvPowerSeries (σ ⊕ σ) E :=
    (substAlgHom (hasSubst_X_inl_add_X_inr (R := E) (σ := σ))).toRingHom.comp T
  let ψ : E →+* MvPowerSeries (σ ⊕ σ) E := uncurryRingHom.comp ((MvPowerSeries.map T).comp T)
  have hφ : ∀ y, φ y =
      subst (fun s : σ => (X (Sum.inl s) + X (Sum.inr s) : MvPowerSeries (σ ⊕ σ) E)) (T y) := by
    intro y
    show (substAlgHom (hasSubst_X_inl_add_X_inr (R := E) (σ := σ))) (T y) = _
    rw [coe_substAlgHom]
  have hψ : ∀ y, ψ y = uncurryRingHom (map T (T y)) := fun y => rfl
  have heq : φ = ψ := by
    refine ringHom_eq_of_pBasis (p := p) (R := E) u hu φ ψ ?_ ?_
    · intro y
      rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply, hφ, hψ,
        coeff_subst_X_inl_add_X_inr, coeff_uncurryRingHom]
      simp only [inlPart_zero, inrPart_zero, coeff_map, add_zero, Finsupp.coe_zero, Pi.zero_apply,
        Nat.choose_self, Nat.cast_one, Finset.prod_const_one, one_mul,
        coeff_zero_eq_constantCoeff_apply, hc]
    · intro m
      rw [hφ, hψ, hgen, subst_add hasSubst_X_inl_add_X_inr, subst_C, subst_X hasSubst_X_inl_add_X_inr, map_add, map_C,
        map_X, map_add, hgen, map_add, map_add, uncurryRingHom_C_C, uncurryRingHom_C_X, uncurryRingHom_X, add_assoc]
  have h := congrArg (fun F => coeff (Finsupp.sumElim K J) F) (congrArg (· x) heq)
  simp only [hφ, hψ, coeff_subst_X_inl_add_X_inr, coeff_uncurryRingHom, inlPart_sumElim, inrPart_sumElim, coeff_map] at h
  rw [← h, add_comm J K]
  congr 1
  exact Finset.prod_congr rfl fun s _ => by rw [add_comm]

end Desingularization.PolydiscAutomorphisms.SeriesInTwoVariableSets
