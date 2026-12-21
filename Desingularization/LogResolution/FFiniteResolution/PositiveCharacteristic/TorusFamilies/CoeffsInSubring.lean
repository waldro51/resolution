module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CoeffLinearExtension

@[expose] public section

section CoeffsVanishBelow

open MvPowerSeries Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.InverseSubstitution

section
variable {K : Type*} [CommRing K] {σ : Type*}

def CoeffsVanishBelow (n : ℕ) (A : MvPowerSeries σ K) : Prop := ∀ d : σ →₀ ℕ, d.degree < n → coeff d A = 0

theorem coeffsVanishBelow_add {n : ℕ} {A B : MvPowerSeries σ K} (hA : CoeffsVanishBelow n A) (hB : CoeffsVanishBelow n B) : CoeffsVanishBelow n (A + B) :=
  fun d hd => by rw [map_add, hA d hd, hB d hd, add_zero]

theorem coeffsVanishBelow_mono {m n : ℕ} {A : MvPowerSeries σ K} (h : CoeffsVanishBelow n A) (hmn : m ≤ n) : CoeffsVanishBelow m A :=
  fun d hd => h d (lt_of_lt_of_le hd hmn)

theorem coeffsVanishBelow_zero_degree (A : MvPowerSeries σ K) : CoeffsVanishBelow 0 A := fun _ hd => absurd hd (Nat.not_lt_zero _)

theorem coeffsVanishBelow_zero (n : ℕ) : CoeffsVanishBelow n (0 : MvPowerSeries σ K) := fun _ _ => map_zero _

theorem coeffsVanishBelow_mul {m n : ℕ} {A B : MvPowerSeries σ K} (hA : CoeffsVanishBelow m A) (hB : CoeffsVanishBelow n B) :
    CoeffsVanishBelow (m + n) (A * B) := by
  intro d hd
  classical
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  have : p.1.degree + p.2.degree = d.degree := by rw [← map_add, hp]
  by_cases h1 : p.1.degree < m
  · rw [hA _ h1, zero_mul]
  · rw [hB _ (by omega), mul_zero]

theorem coeffsVanishBelow_pow {m : ℕ} {A : MvPowerSeries σ K} (hA : CoeffsVanishBelow m A) : ∀ b : ℕ, CoeffsVanishBelow (m * b) (A ^ b)
  | 0 => by simpa using coeffsVanishBelow_zero_degree (1 : MvPowerSeries σ K)
  | b + 1 => by rw [pow_succ, Nat.mul_succ]; exact coeffsVanishBelow_mul (coeffsVanishBelow_pow hA b) hA

theorem coeffsVanishBelow_prod {ι : Type*} (s : Finset ι) (n : ι → ℕ) (A : ι → MvPowerSeries σ K)
    (h : ∀ i ∈ s, CoeffsVanishBelow (n i) (A i)) : CoeffsVanishBelow (∑ i ∈ s, n i) (∏ i ∈ s, A i) := by
  classical
  revert h
  refine Finset.induction_on s (fun _ => by simpa using coeffsVanishBelow_zero_degree (1 : MvPowerSeries σ K)) ?_
  intro j s hj ih h
  rw [Finset.sum_insert hj, Finset.prod_insert hj]
  exact coeffsVanishBelow_mul (h j (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem coeffsVanishBelow_mul_sub_mul {m n : ℕ} {A A' B B' : MvPowerSeries σ K} (hA' : CoeffsVanishBelow m A') (hB : CoeffsVanishBelow n B)
    (hdA : CoeffsVanishBelow (m + 1) (A - A')) (hdB : CoeffsVanishBelow (n + 1) (B - B')) : CoeffsVanishBelow (m + n + 1) (A * B - A' * B') := by
  have : A * B - A' * B' = (A - A') * B + A' * (B - B') := by ring
  rw [this]
  exact coeffsVanishBelow_add (coeffsVanishBelow_mono (coeffsVanishBelow_mul hdA hB) (by omega)) (coeffsVanishBelow_mono (coeffsVanishBelow_mul hA' hdB) (by omega))

theorem coeffsVanishBelow_one_of_constantCoeff_eq_zero {A : MvPowerSeries σ K} (h : constantCoeff A = 0) : CoeffsVanishBelow 1 A := by
  intro d hd
  have : d = 0 := (Finsupp.degree_eq_zero_iff d).1 (by omega)
  rw [this, coeff_zero_eq_constantCoeff_apply, h]

theorem constantCoeff_eq_zero_of_coeffsVanishBelow_one {A : MvPowerSeries σ K} (h : CoeffsVanishBelow 1 A) : constantCoeff A = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]; exact h 0 (by simp)

theorem coeffsVanishBelow_pow_sub_pow {A A' : MvPowerSeries σ K} (hA : CoeffsVanishBelow 1 A) (hA' : CoeffsVanishBelow 1 A') (h2 : CoeffsVanishBelow 2 (A - A')) :
    ∀ b : ℕ, CoeffsVanishBelow (b + 1) (A ^ b - A' ^ b)
  | 0 => by simpa using coeffsVanishBelow_zero (K := K) (σ := σ) 1
  | b + 1 => by
    rw [pow_succ, pow_succ]
    exact coeffsVanishBelow_mul_sub_mul (by simpa using coeffsVanishBelow_pow hA' b) hA (coeffsVanishBelow_pow_sub_pow hA hA' h2 b) h2

theorem coeffsVanishBelow_prod_sub_prod {ι : Type*} (s : Finset ι) (n : ι → ℕ) (A A' : ι → MvPowerSeries σ K)
    (hA : ∀ i ∈ s, CoeffsVanishBelow (n i) (A i)) (hA' : ∀ i ∈ s, CoeffsVanishBelow (n i) (A' i))
    (hd : ∀ i ∈ s, CoeffsVanishBelow (n i + 1) (A i - A' i)) :
    CoeffsVanishBelow (∑ i ∈ s, n i + 1) (∏ i ∈ s, A i - ∏ i ∈ s, A' i) := by
  classical
  revert hA hA' hd
  refine Finset.induction_on s (fun _ _ _ => by simpa using coeffsVanishBelow_zero (K := K) (σ := σ) 1) ?_
  intro j s hj ih hA hA' hd
  rw [Finset.sum_insert hj, Finset.prod_insert hj, Finset.prod_insert hj]
  have := coeffsVanishBelow_mul_sub_mul (hA' j (Finset.mem_insert_self _ _))
    (coeffsVanishBelow_prod s n A fun i hi => hA i (Finset.mem_insert_of_mem hi)) (hd j (Finset.mem_insert_self _ _))
    (ih (fun i hi => hA i (Finset.mem_insert_of_mem hi)) (fun i hi => hA' i (Finset.mem_insert_of_mem hi))
      (fun i hi => hd i (Finset.mem_insert_of_mem hi)))
  exact coeffsVanishBelow_mono this (by omega)

theorem coeffsVanishBelow_degree_prod_pow {τ : Type*} (a : τ → MvPowerSeries σ K) (ha : ∀ s, constantCoeff (a s) = 0) (e : τ →₀ ℕ) :
    CoeffsVanishBelow e.degree (e.prod fun s n => a s ^ n) := by
  rw [Finsupp.degree_apply]
  refine coeffsVanishBelow_prod _ _ _ fun s _ => ?_
  simpa using coeffsVanishBelow_pow (coeffsVanishBelow_one_of_constantCoeff_eq_zero (ha s)) (e s)

theorem coeffsVanishBelow_one_X (i : σ) : CoeffsVanishBelow 1 (X i : MvPowerSeries σ K) := coeffsVanishBelow_one_of_constantCoeff_eq_zero (by simp)

theorem coeffsVanishBelow_prod_pow_sub_prod_X_pow (h : σ → MvPowerSeries σ K) (hh : ∀ i, CoeffsVanishBelow 2 (h i - X i)) (e : σ →₀ ℕ) :
    CoeffsVanishBelow (e.degree + 1) ((e.prod fun s n => h s ^ n) - e.prod fun s n => (X s : MvPowerSeries σ K) ^ n) := by
  have h1 : ∀ i, CoeffsVanishBelow 1 (h i) := fun i => by
    have := coeffsVanishBelow_add (coeffsVanishBelow_mono (hh i) (by omega)) (coeffsVanishBelow_one_X (K := K) i)
    simpa using this
  rw [Finsupp.degree_apply]
  refine coeffsVanishBelow_prod_sub_prod _ _ _ _ (fun s _ => by simpa using coeffsVanishBelow_pow (h1 s) (e s))
    (fun s _ => by simpa using coeffsVanishBelow_pow (coeffsVanishBelow_one_X (K := K) s) (e s)) (fun s _ => coeffsVanishBelow_pow_sub_pow (h1 s) (coeffsVanishBelow_one_X s) (hh s) _)

theorem coeff_prod_pow_eq_ite_of_degree_le [DecidableEq σ] (h : σ → MvPowerSeries σ K) (hh : ∀ i, CoeffsVanishBelow 2 (h i - X i)) (e d : σ →₀ ℕ)
    (hd : d.degree ≤ e.degree) : coeff d (e.prod fun s n => h s ^ n) = if d = e then 1 else 0 := by
  have := coeffsVanishBelow_prod_pow_sub_prod_X_pow h hh e d (by omega)
  rw [map_sub, sub_eq_zero] at this
  rw [this, ← monomial_one_eq, coeff_monomial]

theorem exists_eq_single_of_degree_eq_one {d : σ →₀ ℕ} (hd : d.degree = 1) : ∃ j, d = Finsupp.single j 1 := by
  classical
  have hne : d ≠ 0 := by rintro rfl; simp at hd
  obtain ⟨j, hj⟩ : ∃ j, d j ≠ 0 := by
    by_contra hc; exact hne (Finsupp.ext fun i => by by_contra h'; exact hc ⟨i, h'⟩)
  have hle : Finsupp.single j 1 ≤ d := by rw [Finsupp.single_le_iff]; omega
  refine ⟨j, ?_⟩
  have h2 : (d - Finsupp.single j 1).degree = 0 := by
    have := congrArg Finsupp.degree (tsub_add_cancel_of_le hle)
    rw [map_add, Finsupp.degree_single, hd] at this; omega
  rw [Finsupp.degree_eq_zero_iff, tsub_eq_zero_iff_le] at h2
  exact le_antisymm h2 hle
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.InverseSubstitution

end CoeffsVanishBelow

section CoeffsInSubring

open MvPowerSeries Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.InverseSubstitution

section
variable {K : Type*} [Field K]

def coeffsInSubring (R : Subring K) (σ : Type*) : Subring (MvPowerSeries σ K) where
  carrier := {F | ∀ d, coeff d F ∈ R}
  mul_mem' := fun {F G} hF hG d => by
    classical
    rw [coeff_mul]; exact R.sum_mem fun p _ => R.mul_mem (hF _) (hG _)
  one_mem' := fun d => by
    classical
    rw [coeff_one]; split_ifs
    · exact R.one_mem
    · exact R.zero_mem
  add_mem' := fun hF hG d => by rw [map_add]; exact R.add_mem (hF d) (hG d)
  zero_mem' := fun d => by rw [map_zero]; exact R.zero_mem
  neg_mem' := fun hF d => by rw [map_neg]; exact R.neg_mem (hF d)

theorem prod_pow_mem_coeffsInSubring (R : Subring K) {σ τ : Type*} (a : τ → MvPowerSeries σ K) (ha : ∀ s, a s ∈ coeffsInSubring R σ)
    (e : τ →₀ ℕ) : (e.prod fun s n => a s ^ n) ∈ coeffsInSubring R σ :=
  Subring.prod_mem _ fun s _ => Subring.pow_mem _ (ha s) _

theorem X_mem_coeffsInSubring (R : Subring K) {σ : Type*} (i : σ) : (X i : MvPowerSeries σ K) ∈ coeffsInSubring R σ := by
  classical
  intro d; rw [coeff_X]; split_ifs
  · exact R.one_mem
  · exact R.zero_mem

theorem subst_mem_coeffsInSubring (R : Subring K) {σ τ : Type*} {a : σ → MvPowerSeries τ K} (ha : HasSubst a)
    (haR : ∀ i, a i ∈ coeffsInSubring R τ) {F : MvPowerSeries σ K} (hF : F ∈ coeffsInSubring R σ) : subst a F ∈ coeffsInSubring R τ := by
  intro d
  rw [coeff_subst ha, finsum_eq_sum _ (coeff_subst_finite ha F d)]
  exact R.sum_mem fun e _ => by rw [smul_eq_mul]; exact R.mul_mem (hF e) (prod_pow_mem_coeffsInSubring R a haR e d)

theorem exists_subst_eq_X_of_coeffsVanishBelow_two_sub_X {σ : Type*} [Finite σ] (R : Subring K) (h : σ → MvPowerSeries σ K)
    (hh : ∀ i, CoeffsVanishBelow 2 (h i - X i)) (hR : ∀ i, h i ∈ coeffsInSubring R σ) :
    ∃ e : σ → MvPowerSeries σ K, (∀ i, e i ∈ coeffsInSubring R σ) ∧ (∀ i, constantCoeff (e i) = 0) ∧
      ∀ i, subst e (h i) = X i := by
  classical
  have h1 : ∀ i, constantCoeff (h i) = 0 := fun i =>
    constantCoeff_eq_zero_of_coeffsVanishBelow_one (by simpa using coeffsVanishBelow_add (coeffsVanishBelow_mono (hh i) (by omega)) (coeffsVanishBelow_one_X (K := K) i))
  have hs : HasSubst h := hasSubst_of_constantCoeff_zero h1
  set w : (σ →₀ ℕ) → (σ →₀ ℕ) → K := fun d e => coeff d (e.prod fun s n => h s ^ n) with hw
  have hfin : ∀ d, (Function.support (w d)).Finite := by
    intro d
    have := coeff_subst_finite hs ((fun _ => (1 : K)) : MvPowerSeries σ K) d
    have heq : (fun e : σ →₀ ℕ => coeff e ((fun _ => (1 : K)) : MvPowerSeries σ K) •
        coeff d (e.prod fun s n => h s ^ n)) = w d := by
      funext e; show (1 : K) • _ = _; rw [one_smul]
    rw [heq] at this; exact this
  have hww : ∀ d e, d.degree ≤ e.degree → w d e = if d = e then 1 else 0 := fun d e hd => coeff_prod_pow_eq_ite_of_degree_le h hh e d hd
  let t : (σ →₀ ℕ) → Finset (σ →₀ ℕ) := fun d => (hfin d).toFinset.erase d
  let φ : (σ →₀ ℕ) → (σ →₀ ℕ) → K →+ K := fun d e => AddMonoidHom.mulRight (w d e)
  have hg : ∀ d, ∀ e ∈ t d, e.degree < d.degree := by
    intro d e he
    rw [Finset.mem_erase, Set.Finite.mem_toFinset, Function.mem_support] at he
    by_contra hc
    apply he.2
    rcases lt_or_eq_of_le (not_lt.1 hc) with hlt | heq
    · exact coeffsVanishBelow_degree_prod_pow h h1 e d hlt
    · rw [hww d e heq.le, if_neg (Ne.symm he.1)]
  let T : MvPowerSeries σ K →+ MvPowerSeries σ K := (substAlgHom (R := K) hs).toLinearMap.toAddMonoidHom
  have hTapp : ∀ x, T x = subst h x := fun x => congrFun (coe_substAlgHom hs) x
  have hT : ∀ F d, coeff d (T F) = coeff d F + ∑ e ∈ t d, φ d e (coeff e F) := by
    intro F d
    rw [hTapp, coeff_subst hs]
    have hsub : Function.support (fun e => coeff e F • w d e) ⊆ ((hfin d).toFinset : Set _) := by
      intro e he
      rw [Function.mem_support] at he
      rw [Finset.mem_coe, Set.Finite.mem_toFinset, Function.mem_support]
      intro h0; apply he; rw [h0, smul_zero]
    rw [finsum_eq_sum_of_support_subset _ hsub]
    have hdmem : d ∈ (hfin d).toFinset := by
      rw [Set.Finite.mem_toFinset, Function.mem_support, hww d d le_rfl, if_pos rfl]; exact one_ne_zero
    rw [← Finset.add_sum_erase _ _ hdmem]
    simp only [φ, AddMonoidHom.mulRight_apply, smul_eq_mul]
    rw [hww d d le_rfl, if_pos rfl, mul_one]
  have hbij := triangular_bijective t (fun _ e => e) φ hg T hT
  have hcoef := triangular_coeff_mem_iff t (fun _ e => e) φ hg T hT R.toAddSubgroup
    (fun d e _ x hx => R.mul_mem hx (prod_pow_mem_coeffsInSubring R h hR e d))
  choose e he using fun i => hbij.2 (X i)
  have heR : ∀ i, e i ∈ coeffsInSubring R σ := fun i =>
    (hcoef (e i)).1 (by rw [he i]; exact X_mem_coeffsInSubring R i)
  have ht0 : t 0 = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => by
    have := hg 0 x hx; simp at this
  have he0 : ∀ i, constantCoeff (e i) = 0 := by
    intro i
    have := hT (e i) 0
    rw [he i, ht0, Finset.sum_empty, add_zero] at this
    rw [← coeff_zero_eq_constantCoeff_apply, ← this]; simp
  have hse : HasSubst e := hasSubst_of_constantCoeff_zero he0
  refine ⟨e, heR, he0, fun i => hbij.1 ?_⟩
  rw [hTapp, hTapp, subst_comp_subst_apply hse hs, subst_X hs]
  have : (fun s => subst h (e s)) = X := funext fun s => by rw [← hTapp]; exact he s
  rw [this, subst_self]; rfl
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.InverseSubstitution

end CoeffsInSubring
