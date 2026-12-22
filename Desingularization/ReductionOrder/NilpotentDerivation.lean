module

public import Desingularization.CompleteValuedFields.AffineLineFibrationDefs
public import Desingularization.ReductionOrder.BijectiveSubst
public import Desingularization.ReductionOrder.PowerSeriesOrder
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.RingTheory.MvPowerSeries.Derivative

@[expose] public section

section IteratedDerivationPowers

section ExpandSubst

open MvPowerSeries

namespace Desingularization.NilpotentDerivations.OrderFiltration

variable {R : Type*} [CommRing R] {σ : Type*} [Fintype σ] [DecidableEq σ] (p : ℕ) (i : σ)

def expandWeight (s : σ) : ℕ := if s = i then p else 1

noncomputable def expandSubst : σ → MvPowerSeries σ R := fun s => X s ^ expandWeight p i s

noncomputable def expandExponent (d : σ →₀ ℕ) : σ →₀ ℕ := ∑ s, Finsupp.single s (expandWeight p i s * d s)

lemma expandExponent_apply (d : σ →₀ ℕ) (k : σ) : expandExponent p i d k = expandWeight p i k * d k := by
  simp [expandExponent, Finsupp.single_apply]

variable [hp : Fact p.Prime]

lemma expandWeight_pos (s : σ) : 0 < expandWeight p i s := by
  unfold expandWeight; split_ifs
  · exact hp.out.pos
  · exact Nat.one_pos

lemma expandExponent_injective : Function.Injective (expandExponent p i) := by
  intro d d' h
  ext k
  have := DFunLike.congr_fun h k
  rw [expandExponent_apply, expandExponent_apply] at this
  exact Nat.eq_of_mul_eq_mul_left (expandWeight_pos p i k) this

lemma prod_monomial_one (t : Finset σ) (m : σ → σ →₀ ℕ) :
    ∏ s ∈ t, (monomial (m s) (1 : R)) = monomial (∑ s ∈ t, m s) 1 := by
  induction t using Finset.induction_on with
  | empty => simp [monomial_zero_one]
  | insert a t ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, monomial_mul_monomial,
      mul_one]

lemma hasOrderGE_one_expandSubst (s : σ) : HasOrderGE 1 (expandSubst (R := R) p i s) :=
  hasOrderGE_mono (expandWeight_pos p i s) (hasOrderGE_pow (hasOrderGE_X s) _)

lemma hasSubst_expandSubst : HasSubst (expandSubst (R := R) p i) := hasSubst_of_hasOrderGE_one (hasOrderGE_one_expandSubst p i)

lemma finsuppProd_expandSubst_pow (d : σ →₀ ℕ) :
    (d.prod fun s e => expandSubst (R := R) p i s ^ e) = monomial (expandExponent p i d) (1 : R) := by
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  have h : ∀ s e, (X s ^ expandWeight p i s : MvPowerSeries σ R) ^ e =
      monomial (Finsupp.single s (expandWeight p i s * e)) 1 := fun s e => by rw [← pow_mul, X_pow_eq]
  simp only [expandSubst, h]
  rw [prod_monomial_one]; simp only [expandExponent]

lemma coeff_expandExponent_subst_expandSubst (g : MvPowerSeries σ R) (d : σ →₀ ℕ) :
    coeff (expandExponent p i d) (subst (expandSubst (R := R) p i) g) = coeff d g := by
  rw [coeff_subst (hasSubst_expandSubst (R := R) p i)]
  simp only [finsuppProd_expandSubst_pow, coeff_monomial]
  rw [finsum_eq_single _ d]
  · simp
  · intro d' hd'
    rw [if_neg (fun h => hd' (expandExponent_injective p i h).symm), smul_zero]

lemma coeff_subst_expandSubst_of_ne (g : MvPowerSeries σ R) (e : σ →₀ ℕ) (he : ∀ d, expandExponent p i d ≠ e) :
    coeff e (subst (expandSubst (R := R) p i) g) = 0 := by
  rw [coeff_subst (hasSubst_expandSubst (R := R) p i)]
  simp only [finsuppProd_expandSubst_pow, coeff_monomial]
  refine finsum_eq_zero_of_forall_eq_zero fun d => ?_
  rw [if_neg (fun h => he d h.symm), smul_zero]

lemma eq_zero_of_subst_expandSubst_eq_zero (g : MvPowerSeries σ R) (hg : subst (expandSubst (R := R) p i) g = 0) : g = 0 := by
  ext d; rw [← coeff_expandExponent_subst_expandSubst p i, hg]; simp

lemma isUnit_natCast_of_not_dvd {O : Type*} [CommRing O] [CharP O p] (n : ℕ) (hn : ¬ p ∣ n) :
    IsUnit (n : O) := by
  have h1 : (n : ZMod p) ≠ 0 := (CharP.cast_eq_zero_iff (ZMod p) p n).not.mpr hn
  have := (Ne.isUnit h1).map (ZMod.castHom (dvd_refl p) O)
  simpa using this

noncomputable def expandPreimage (f : MvPowerSeries σ R) : MvPowerSeries σ R := fun d => coeff (expandExponent p i d) f

lemma coeff_expandPreimage (f : MvPowerSeries σ R) (d : σ →₀ ℕ) : coeff d (expandPreimage p i f) = coeff (expandExponent p i d) f := by
  rw [coeff_apply (expandPreimage p i f)]; unfold expandPreimage; rfl

variable [CharP R p]

lemma exists_eq_subst_expandSubst_of_pderiv_eq_zero (f : MvPowerSeries σ R) (hf : pderiv (R := R) i f = 0) :
    ∃ g : MvPowerSeries σ R, f = subst (expandSubst (R := R) p i) g := by
  refine ⟨expandPreimage p i f, ?_⟩
  ext e
  by_cases he : ∃ d, expandExponent p i d = e
  · obtain ⟨d, rfl⟩ := he
    rw [coeff_expandExponent_subst_expandSubst, coeff_expandPreimage]
  · push Not at he
    rw [coeff_subst_expandSubst_of_ne p i _ e he]
    have hpi : ¬ p ∣ e i := by
      rintro ⟨m, hm⟩
      apply he (Finsupp.update e i m)
      ext k
      rw [expandExponent_apply]
      by_cases hk : k = i
      · subst hk; simp [expandWeight, hm]
      · simp [expandWeight, hk, Finsupp.update_apply]
    have hpos : 0 < e i := Nat.pos_of_ne_zero (fun h => hpi (h ▸ dvd_zero p))
    set e' := e - Finsupp.single i 1 with he'def
    have h1 : e' i + 1 = e i := by simp [e']; omega
    have he' : e' + Finsupp.single i 1 = e := by
      ext k
      by_cases hk : k = i
      · subst hk; simp only [Finsupp.add_apply, Finsupp.single_eq_same]; exact h1
      · simp [e', Finsupp.single_apply, Ne.symm hk]
    have := congrArg (coeff e') hf
    rw [coeff_pderiv, he', map_zero] at this
    have hu : IsUnit ((e' i : R) + 1) := by
      rw [show ((e' i : R) + 1) = ((e' i + 1 : ℕ) : R) by push_cast; ring, h1]
      exact isUnit_natCast_of_not_dvd p _ hpi
    exact hu.mul_left_eq_zero.mp this

lemma pderiv_subst_expandSubst (g : MvPowerSeries σ R) : pderiv (R := R) i (subst (expandSubst (R := R) p i) g) = 0 := by
  let Φ := substAlgHom (R := R) (hasSubst_expandSubst (R := R) p i)
  let E : MvPowerSeries σ R →ₗ[R] MvPowerSeries σ R := (pderiv (R := R) i).toLinearMap ∘ₗ Φ.toLinearMap
  have hE : ∀ f g, E (f * g) = Φ f * E g + Φ g * E f := by
    intro f g
    simp only [E, LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply, map_mul,
      Derivation.coeFn_coe, Derivation.leibniz, smul_eq_mul]
  have hX : ∀ k, E (X k) = 0 := by
    intro k
    simp only [E, LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
      Derivation.coeFn_coe, Φ, substAlgHom_X]
    simp only [expandSubst, Derivation.leibniz_pow]
    by_cases hk : k = i
    · subst hk
      simp only [expandWeight, if_true]
      rw [← Nat.cast_smul_eq_nsmul R, CharP.cast_eq_zero R p, zero_smul]
    · rw [pderiv_X_of_ne hk, smul_zero, smul_zero]
  have hΦ : ∀ k, HasOrderGE 1 (Φ (X k)) := fun k => by
    simp only [Φ, substAlgHom_X]; exact hasOrderGE_one_expandSubst p i k
  have := eq_zero_of_isDerivation_of_map_X_eq_zero Φ hΦ E hE hX g
  simpa [E, Φ, substAlgHom_apply] using this

end Desingularization.NilpotentDerivations.OrderFiltration

end ExpandSubst

section IteratedDerivationPowers

open MvPowerSeries

namespace Desingularization.NilpotentDerivations.OrderFiltration

section
variable {O : Type*} [CommRing O] {A : Type*} [CommRing A] [Algebra O A] (v : Derivation O A A)

lemma iterate_eq_pow_apply (k : ℕ) (y : A) : (⇑v)^[k] y = ((v : A →ₗ[O] A) ^ k) y := by
  rw [Module.End.pow_apply]; rfl

lemma iterate_succ_apply (k : ℕ) (y : A) : (⇑v)^[k + 1] y = v ((⇑v)^[k] y) :=
  Function.iterate_succ_apply' _ _ _

lemma iterate_pow (x : A) (m : ℕ) : ∀ k, k ≤ m → ∃ s : A,
    (⇑v)^[k] (x ^ m) = x ^ (m - k) * ((m.descFactorial k : A) * v x ^ k + x * s) := by
  intro k
  induction k with
  | zero => intro _; exact ⟨0, by simp⟩
  | succ k ih =>
    intro hk
    obtain ⟨s, hs⟩ := ih (by omega)
    obtain ⟨n, hn⟩ : ∃ n, m - k = n + 1 := ⟨m - k - 1, by omega⟩
    refine ⟨v ((m.descFactorial k : A) * v x ^ k + x * s) + ((n + 1 : ℕ) : A) * v x * s, ?_⟩
    rw [iterate_succ_apply, hs, hn, show m - (k + 1) = n by omega, Derivation.leibniz,
      Derivation.leibniz_pow, Nat.descFactorial_succ, hn]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
    push_cast
    ring

lemma iterate_mul_pow (g h : A) (hg : v g = 0) (hh : v h = 1) (k : ℕ) :
    ∀ j, j ≤ k → (⇑v)^[j] (g * h ^ k) = (k.descFactorial j : A) * (g * h ^ (k - j)) := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    rw [iterate_succ_apply, ih (by omega)]
    obtain ⟨n, hn⟩ : ∃ n, k - j = n + 1 := ⟨k - j - 1, by omega⟩
    rw [hn, show k - (j + 1) = n by omega, Nat.descFactorial_succ, hn]
    rw [Derivation.leibniz, Derivation.leibniz, Derivation.leibniz_pow, hg, hh]
    simp only [smul_eq_mul, nsmul_eq_mul, Derivation.map_natCast, Nat.add_sub_cancel]
    push_cast
    ring

variable (p : ℕ) [hp : Fact p.Prime] [CharP O p]

lemma exists_eq_sum_range_mul_pow_of_iterate_eq_zero (h : A) (hh : v h = 1) : ∀ k, k ≤ p → ∀ f : A, (⇑v)^[k] f = 0 →
    ∃ c : ℕ → A, (∀ a, v (c a) = 0) ∧ f = ∑ a ∈ Finset.range k, c a * h ^ a := by
  intro k
  induction k with
  | zero => intro _ f hf; exact ⟨0, by simp, by simpa using hf⟩
  | succ k ih =>
    intro hk f hf
    have hu : IsUnit (k.factorial : O) :=
      isUnit_natCast_of_not_dvd p _ (by rw [hp.out.dvd_factorial]; omega)
    obtain ⟨g, hgdef⟩ : ∃ g, g = (⇑v)^[k] f := ⟨_, rfl⟩
    have hg : v g = 0 := by rw [hgdef, ← iterate_succ_apply]; exact hf
    obtain ⟨ki, hki⟩ : ∃ ki : O, ki * (k.factorial : O) = 1 := ⟨_, hu.val_inv_mul⟩
    have hf' : (⇑v)^[k] (f - ki • (g * h ^ k)) = 0 := by
      rw [iterate_eq_pow_apply, map_sub, map_smul, ← iterate_eq_pow_apply, ← iterate_eq_pow_apply, iterate_mul_pow v g h hg hh k k le_rfl,
        Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one, ← hgdef,
        show ((k.factorial : ℕ) : A) * g = ((k.factorial : O)) • g by
          rw [Algebra.smul_def, map_natCast],
        smul_smul, hki, one_smul, sub_self]
    obtain ⟨c, hc, hcf⟩ := ih (by omega) _ hf'
    refine ⟨Function.update c k (ki • g), fun a => ?_, ?_⟩
    · by_cases ha : a = k
      · subst ha; rw [Function.update_self, v.map_smul, hg, smul_zero]
      · rw [Function.update_of_ne ha]; exact hc a
    · rw [Finset.sum_range_succ, Function.update_self]
      have : ∑ a ∈ Finset.range k, Function.update c k (ki • g) a * h ^ a =
          ∑ a ∈ Finset.range k, c a * h ^ a :=
        Finset.sum_congr rfl fun a ha => by
          rw [Function.update_of_ne (by have := Finset.mem_range.mp ha; omega)]
      rw [this, ← hcf, smul_mul_assoc]; abel

theorem exists_eq_sum_mul_pow_of_map_eq_one (h : A) (hh : v h = 1) (hnil : ∀ f, (⇑v)^[p] f = 0) (f : A) :
    ∃ c : Fin p → A, (∀ a, v (c a) = 0) ∧ f = ∑ a, c a * h ^ (a : ℕ) := by
  obtain ⟨c, hc, hcf⟩ := exists_eq_sum_range_mul_pow_of_iterate_eq_zero v p h hh p le_rfl f (hnil f)
  refine ⟨fun a => c a, fun a => hc a, ?_⟩
  rw [hcf, Fin.sum_univ_eq_sum_range (fun a => c a * h ^ a) p]

end

section
variable {O : Type*} [CommRing O] (p : ℕ) [hp : Fact p.Prime] [CharP O p]
  {σ : Type*} [Fintype σ] [DecidableEq σ]
  (v : Derivation O (MvPowerSeries σ O) (MvPowerSeries σ O)) (i : σ)

theorem exists_map_X_mul_eq_one (hnil : ∀ f, (⇑v)^[p] f = 0) (hu : IsUnit (v (X i))) :
    ∃ q : MvPowerSeries σ O, v (X i * q) = 1 := by
  have hp2 : 2 ≤ p := hp.out.two_le
  obtain ⟨s1, hs1⟩ := iterate_pow v (X i : MvPowerSeries σ O) (p - 1) (p - 1) le_rfl
  obtain ⟨s2, hs2⟩ := iterate_pow v (X i : MvPowerSeries σ O) (p - 1) (p - 2) (by omega)
  set a := (⇑v)^[p - 1] ((X i : MvPowerSeries σ O) ^ (p - 1)) with ha_def
  set b := (⇑v)^[p - 2] ((X i : MvPowerSeries σ O) ^ (p - 1)) with hb_def
  have hva : v a = 0 := by
    rw [ha_def, ← iterate_succ_apply, show p - 1 + 1 = p by omega, hnil]
  have hvb : v b = a := by
    rw [hb_def, ← iterate_succ_apply, show p - 2 + 1 = p - 1 by omega]
  have hau : IsUnit a := by
    rw [isUnit_iff_constantCoeff, hs1]
    simp only [Nat.sub_self, pow_zero, one_mul, Nat.descFactorial_self, map_add, map_mul,
      map_natCast, map_pow, constantCoeff_X, zero_mul, add_zero]
    exact (isUnit_natCast_of_not_dvd p _ (by rw [hp.out.dvd_factorial]; omega)).mul
      ((hu.map constantCoeff).pow _)
  obtain ⟨ai, hai⟩ : ∃ ai, a * ai = 1 := ⟨_, hau.mul_val_inv⟩
  have hvai : v ai = 0 := by
    have h1 := congrArg v hai
    rw [Derivation.leibniz, hva, smul_zero, add_zero, Derivation.map_one_eq_zero, smul_eq_mul] at h1
    calc v ai = ai * (a * v ai) := by rw [← mul_assoc, mul_comm ai a, hai, one_mul]
      _ = 0 := by rw [h1, mul_zero]
  refine ⟨((((p - 1).descFactorial (p - 2) : ℕ) : MvPowerSeries σ O) * v (X i) ^ (p - 2) +
    X i * s2) * ai, ?_⟩
  have hb : b = X i * ((((p - 1).descFactorial (p - 2) : ℕ) : MvPowerSeries σ O) *
      v (X i) ^ (p - 2) + X i * s2) := by
    rw [hs2, show p - 1 - (p - 2) = 1 by omega, pow_one]
  rw [← mul_assoc, ← hb, Derivation.leibniz, hvai, smul_zero, zero_add, hvb, smul_eq_mul,
    mul_comm, hai]

end

end Desingularization.NilpotentDerivations.OrderFiltration

end IteratedDerivationPowers

end IteratedDerivationPowers

section DerivationKernel

open MvPowerSeries

namespace Desingularization.NilpotentDerivations.OrderFiltration

section
variable {O : Type*} [CommRing O] (p : ℕ) [hp : Fact p.Prime] [CharP O p]
  {σ : Type*} [Fintype σ] [DecidableEq σ]
  (v : Derivation O (MvPowerSeries σ O) (MvPowerSeries σ O)) (i : σ)

lemma subst_zero_of_hasSubst {a : σ → MvPowerSeries σ O} (ha : HasSubst a) :
    subst a (0 : MvPowerSeries σ O) = 0 := by
  rw [← substAlgHom_apply ha, map_zero]

lemma exists_eq_add_mul_of_map_eq_one (h : MvPowerSeries σ O) (hh : v h = 1) (hnil : ∀ f, (⇑v)^[p] f = 0)
    (f : MvPowerSeries σ O) : ∃ w R : MvPowerSeries σ O, v w = 0 ∧ f = w + h * R := by
  obtain ⟨c, hc, hcf⟩ := exists_eq_sum_range_mul_pow_of_iterate_eq_zero v p h hh p le_rfl f (hnil f)
  obtain ⟨n, hn⟩ : ∃ n, p = n + 1 := ⟨p - 1, by have := hp.out.two_le; omega⟩
  refine ⟨c 0, ∑ a ∈ Finset.range n, c (a + 1) * h ^ a, hc 0, ?_⟩
  have e : ∀ a, c (a + 1) * h ^ (a + 1) = h * (c (a + 1) * h ^ a) := fun a => by ring
  rw [hcf, hn, Finset.sum_range_succ', Finset.mul_sum]
  simp only [e, pow_zero, mul_one]
  ring

theorem exists_kernel_eq_range_subst_of_iterate_eq_zero (hnil : ∀ f, (⇑v)^[p] f = 0) (hu : IsUnit (v (X i))) :
    ∃ (h : MvPowerSeries σ O) (w : σ → MvPowerSeries σ O), v h = 1 ∧ constantCoeff h = 0 ∧
      (∀ j, constantCoeff (w j) = 0) ∧ w i = h ^ p ∧
      (∀ f, v f = 0 ↔ ∃ g : MvPowerSeries σ O, f = subst w g) ∧
      (∀ g : MvPowerSeries σ O, subst w g = (0 : MvPowerSeries σ O) → g = 0) ∧
      ∀ f, ∃ c : Fin p → MvPowerSeries σ O, (∀ a, v (c a) = 0) ∧ f = ∑ a, c a * h ^ (a : ℕ) := by
  obtain ⟨q, hq⟩ := exists_map_X_mul_eq_one p v i hnil hu
  obtain ⟨h, hh_def⟩ : ∃ h, h = X i * q := ⟨_, rfl⟩
  have hvh : v h = 1 := by rw [hh_def]; exact hq
  have hh0 : HasOrderGE 1 h := by rw [hh_def]; exact hasOrderGE_mul_right (hasOrderGE_X i) q
  have hconst_h : constantCoeff h = 0 := (hasOrderGE_one_iff _).mp hh0
  obtain ⟨c, hc⟩ : ∃ c : σ → O, ∀ k, c k = constantCoeff (v (X k)) := ⟨_, fun _ => rfl⟩
  obtain ⟨lam, hlam⟩ : ∃ lam, lam = constantCoeff q := ⟨_, rfl⟩
  have hlam1 : lam * c i = 1 := by
    have := congrArg constantCoeff hq
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, constantCoeff_X, zero_mul,
      zero_add, map_one] at this
    rw [hlam, hc]; exact this
  choose w R hw hwR using fun j => exists_eq_add_mul_of_map_eq_one p v h hvh hnil (X j)
  have hw0 : ∀ j, constantCoeff (w j) = 0 := fun j => by
    have := congrArg constantCoeff (hwR j)
    rw [map_add, map_mul, hconst_h, zero_mul, add_zero, constantCoeff_X] at this
    exact this.symm
  have hR : ∀ j, constantCoeff (R j) = c j := fun j => by
    have := congrArg (fun f => constantCoeff (v f)) (hwR j)
    simp only [map_add, hw j, zero_add, Derivation.leibniz, hvh, smul_eq_mul, mul_one, map_mul,
      hconst_h, zero_mul] at this
    rw [hc j, this]
  let F : σ → MvPowerSeries σ O := fun k => if k = i then h else w k
  let T : σ → MvPowerSeries σ O := fun k => if k = i then c i • h else w k + c k • h
  have hT : ∀ k, HasOrderGE 2 (T k - X k) := by
    intro k
    by_cases hk : k = i
    · simp only [T, if_pos hk]
      rw [hk]
      have e : c i • h - X i = X i * (C (c i) * q - 1) := by rw [hh_def, smul_eq_C_mul]; ring
      rw [e]
      refine hasOrderGE_mul (hasOrderGE_X i) ((hasOrderGE_one_iff _).mpr ?_)
      rw [map_sub, map_mul, constantCoeff_C, map_one, ← hlam, mul_comm, hlam1, sub_self]
    · simp only [T, if_neg hk]
      have e : w k + c k • h - X k = h * (C (c k) - R k) := by
        rw [hwR k, smul_eq_C_mul]; ring
      rw [e]
      refine hasOrderGE_mul hh0 ((hasOrderGE_one_iff _).mpr ?_)
      rw [map_sub, constantCoeff_C, hR k, sub_self]
  obtain ⟨hT1, hTbij⟩ := bijective_subst_of_hasOrderGE_two_sub_X T hT
  let L : σ → MvPowerSeries σ O := fun k => if k = i then lam • X i else X k - (c k * lam) • X i
  let L' : σ → MvPowerSeries σ O := fun k => if k = i then c i • X i else X k + c k • X i
  have hL1 : ∀ k, HasOrderGE 1 (L k) := by
    intro k; simp only [L]; split_ifs
    · exact hasOrderGE_smul _ (hasOrderGE_X i)
    · exact hasOrderGE_sub (hasOrderGE_X k) (hasOrderGE_smul _ (hasOrderGE_X i))
  have hL'1 : ∀ k, HasOrderGE 1 (L' k) := by
    intro k; simp only [L']; split_ifs
    · exact hasOrderGE_smul _ (hasOrderGE_X i)
    · exact hasOrderGE_add (hasOrderGE_X k) (hasOrderGE_smul _ (hasOrderGE_X i))
  have hsL := hasSubst_of_hasOrderGE_one hL1
  have hsL' := hasSubst_of_hasOrderGE_one hL'1
  have hLL' : ∀ k, subst L' (L k) = X k := by
    intro k
    by_cases hk : k = i
    · simp only [L, if_pos hk]
      rw [subst_smul hsL', subst_X hsL']
      simp only [L', if_pos rfl]
      rw [smul_smul, hlam1, one_smul, hk]
    · simp only [L, if_neg hk]
      rw [subst_sub hsL', subst_smul hsL', subst_X hsL', subst_X hsL']
      simp only [L', if_neg hk, if_pos rfl]
      rw [smul_smul, mul_assoc, hlam1, mul_one]; abel
  have hL'L : ∀ k, subst L (L' k) = X k := by
    intro k
    by_cases hk : k = i
    · simp only [L', if_pos hk]
      rw [subst_smul hsL, subst_X hsL]
      simp only [L, if_pos rfl]
      rw [smul_smul, mul_comm, hlam1, one_smul, hk]
    · simp only [L', if_neg hk]
      rw [subst_add hsL, subst_smul hsL, subst_X hsL, subst_X hsL]
      simp only [L, if_neg hk, if_pos rfl]
      rw [smul_smul]; abel
  have hLbij := bijective_subst_of_subst_eq_X hL1 hL'1 hLL' hL'L
  have hsT := hasSubst_of_hasOrderGE_one hT1
  have hTL : ∀ k, subst T (L k) = F k := by
    intro k
    by_cases hk : k = i
    · simp only [L, F, if_pos hk]
      rw [subst_smul hsT, subst_X hsT]
      simp only [T, if_pos rfl]
      rw [smul_smul, hlam1, one_smul]
    · simp only [L, F, if_neg hk]
      rw [subst_sub hsT, subst_smul hsT, subst_X hsT, subst_X hsT]
      simp only [T, if_neg hk, if_pos rfl]
      rw [smul_smul, mul_assoc, hlam1, mul_one]; abel
  have hF1 : ∀ k, HasOrderGE 1 (F k) := fun k => by
    simp only [F]; split_ifs
    · exact hh0
    · exact (hasOrderGE_one_iff _).mpr (hw0 k)
  have hsF := hasSubst_of_hasOrderGE_one hF1
  have hFbij : Function.Bijective (fun f : MvPowerSeries σ O => subst F f) := by
    have : (fun f : MvPowerSeries σ O => subst F f) =
        (fun f : MvPowerSeries σ O => subst T f) ∘ (fun f : MvPowerSeries σ O => subst L f) := by
      funext f
      simp only [Function.comp_apply]
      rw [subst_comp_subst_apply hsL hsT, show (fun s => subst T (L s)) = F from funext hTL]
    rw [this]; exact hTbij.comp hLbij
  have hder : ∀ g, v (subst F g) = subst F (pderiv (R := O) i g) := by
    let Φ := substAlgHom (R := O) hsF
    let E : MvPowerSeries σ O →ₗ[O] MvPowerSeries σ O :=
      (v : MvPowerSeries σ O →ₗ[O] MvPowerSeries σ O) ∘ₗ Φ.toLinearMap -
        Φ.toLinearMap ∘ₗ (pderiv (R := O) i : MvPowerSeries σ O →ₗ[O] MvPowerSeries σ O)
    have hE : ∀ f g, E (f * g) = Φ f * E g + Φ g * E f := by
      intro f g
      simp only [E, LinearMap.sub_apply, LinearMap.coe_comp, Function.comp_apply,
        AlgHom.toLinearMap_apply, Derivation.coeFn_coe, map_mul, Derivation.leibniz, smul_eq_mul,
        map_add]
      ring
    have hX : ∀ k, E (X k) = 0 := by
      intro k
      simp only [E, LinearMap.sub_apply, LinearMap.coe_comp, Function.comp_apply,
        AlgHom.toLinearMap_apply, Derivation.coeFn_coe, Φ, substAlgHom_X]
      by_cases hk : k = i
      · simp only [F, if_pos hk]
        rw [hk, pderiv_X_self, map_one, hvh, sub_self]
      · simp only [F, if_neg hk]
        rw [pderiv_X_of_ne hk, map_zero, hw k, sub_self]
    have hΦ1 : ∀ k, HasOrderGE 1 (Φ (X k)) := fun k => by
      simp only [Φ, substAlgHom_X]; exact hF1 k
    intro g
    have := eq_zero_of_isDerivation_of_map_X_eq_zero Φ hΦ1 E hE hX g
    simp only [E, LinearMap.sub_apply, LinearMap.coe_comp, Function.comp_apply,
      AlgHom.toLinearMap_apply, Derivation.coeFn_coe, Φ, substAlgHom_apply, sub_eq_zero] at this
    exact this
  let W : σ → MvPowerSeries σ O := fun k => if k = i then h ^ p else w k
  have hSubstExpandComp : ∀ g : MvPowerSeries σ O, subst W g = subst F (subst (expandSubst (R := O) p i) g) := by
    intro g
    rw [subst_comp_subst_apply (hasSubst_expandSubst (R := O) p i) hsF]
    have : W = fun s => subst F (expandSubst (R := O) p i s) := funext fun s => by
      simp only [W, expandSubst, expandWeight]
      rw [← substAlgHom_apply hsF, map_pow, substAlgHom_X]
      by_cases hs : s = i
      · simp only [F, if_pos hs]
      · simp only [F, if_neg hs, pow_one]
    rw [this]
  refine ⟨h, W, hvh, hconst_h, ?_, by simp only [W, if_pos rfl], ?_, ?_, ?_⟩
  · intro j; simp only [W]; split_ifs
    · rw [map_pow, hconst_h, zero_pow hp.out.ne_zero]
    · exact hw0 j
  · intro f; constructor
    · intro hf
      obtain ⟨g0, rfl⟩ := hFbij.2 f
      have h1 : subst F (pderiv (R := O) i g0) = subst F (0 : MvPowerSeries σ O) := by
        rw [← hder, subst_zero_of_hasSubst hsF]; exact hf
      have h2 : pderiv (R := O) i g0 = 0 := hFbij.1 h1
      obtain ⟨g, hg⟩ := exists_eq_subst_expandSubst_of_pderiv_eq_zero p i g0 h2
      exact ⟨g, by rw [hSubstExpandComp, ← hg]⟩
    · rintro ⟨g, rfl⟩
      rw [hSubstExpandComp, hder, pderiv_subst_expandSubst, subst_zero_of_hasSubst hsF]
  · intro g hg
    rw [hSubstExpandComp] at hg
    apply eq_zero_of_subst_expandSubst_eq_zero p i g
    apply hFbij.1
    show subst F _ = subst F (0 : MvPowerSeries σ O)
    rw [hg, subst_zero_of_hasSubst hsF]
  · intro f; exact exists_eq_sum_mul_pow_of_map_eq_one v p h hvh hnil f

end

end Desingularization.NilpotentDerivations.OrderFiltration

end DerivationKernel

universe u

namespace Desingularization.NilpotentDerivations

theorem nilpotentDerivationHasSlice {p : ℕ} [Fact p.Prime] : NonarchimedeanAnalysis.NilpotentDerivationHasSlice.{u} p := by
  intro O _ _ _ σ _ _ v i hnil hu
  exact OrderFiltration.exists_kernel_eq_range_subst_of_iterate_eq_zero p v i hnil hu

end Desingularization.NilpotentDerivations
