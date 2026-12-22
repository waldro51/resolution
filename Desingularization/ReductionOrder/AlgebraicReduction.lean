module

public import Desingularization.ReductionOrder.UnitBallReduction
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.MvPowerSeries.Substitution

@[expose] public section

section AlgebraicIndependentAlgHom

open MvPowerSeries

namespace Desingularization.NilpotentDerivations.Reduction

theorem map_aeval {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) {σ ι : Type*}
    (f : ι → MvPowerSeries σ A) (G : MvPolynomial ι A) :
    map φ (MvPolynomial.aeval f G) = MvPolynomial.aeval (fun a => map φ (f a)) (MvPolynomial.map φ G) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp; exact MvPowerSeries.map_C φ a
  | add p q hp hq => simp [hp, hq]
  | mul_X p n hp => simp [hp]

theorem algHom_aeval {κ L L' : Type*} [Field κ] [CommRing L] [CommRing L'] [Algebra κ L]
    [Algebra κ L'] (φ : L →ₐ[κ] L') {ι : Type*} (Y : ι → L) (G : MvPolynomial ι κ) :
    φ (MvPolynomial.aeval Y G) = MvPolynomial.aeval (fun l => φ (Y l)) G := by
  rw [← MvPolynomial.comp_aeval]; rfl

theorem algebraicIndependent_cons_of_algHom {κ L L' : Type*} [Field κ] [CommRing L] [IsDomain L] [CommRing L'] [Algebra κ L]
    [Algebra κ L'] (τb : L →ₐ[κ] L') {n : ℕ} (Y : Fin n → L) (β : L) (b : κ)
    (hβ : τb β = algebraMap κ L' b) (hne : β ≠ algebraMap κ L b)
    (hY : AlgebraicIndependent κ (fun l => τb (Y l))) :
    AlgebraicIndependent κ (Fin.cons β Y : Fin (n + 1) → L) := by
  have hY' : AlgebraicIndependent κ Y := AlgebraicIndependent.of_comp τb hY
  set S : Subalgebra κ L := Algebra.adjoin κ (Set.range Y) with hS
  have injS : ∀ s : S, τb (s : L) = 0 → s = 0 := by
    intro s hs
    have hmem : (s : L) ∈ (MvPolynomial.aeval (R := κ) Y).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]; exact s.2
    obtain ⟨G, hG⟩ := hmem
    change MvPolynomial.aeval Y G = (s : L) at hG
    rw [← hG, algHom_aeval] at hs
    have : G = 0 := (algebraicIndependent_iff.1 hY) G hs
    apply Subtype.ext
    rw [← hG, this, map_zero]; rfl
  have htr : Transcendental S β := by
    intro halg
    obtain ⟨p, hp0, hpe⟩ := halg
    obtain ⟨q, hpq, hndvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp0
      (algebraMap κ S b)
    have hbL : algebraMap S L (algebraMap κ S b) = algebraMap κ L b :=
      (IsScalarTower.algebraMap_apply κ S L b).symm
    have hq : Polynomial.aeval β q = 0 := by
      rw [hpq, map_mul, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, hbL] at hpe
      rcases mul_eq_zero.1 hpe with h | h
      · exact absurd (pow_eq_zero_iff'.1 h).1 (sub_ne_zero.2 hne)
      · exact h
    have hev : Polynomial.eval (algebraMap κ S b) q ≠ 0 := by
      intro h; exact hndvd (Polynomial.dvd_iff_isRoot.2 h)
    apply hev
    apply injS
    have e1 : τb (Polynomial.aeval β q) = τb (Polynomial.aeval (algebraMap κ L b) q) := by
      rw [Polynomial.aeval_def, Polynomial.aeval_def]
      rw [show (τb : L → L') = τb.toRingHom from rfl, Polynomial.hom_eval₂, Polynomial.hom_eval₂]
      congr 1
      show τb β = τb (algebraMap κ L b)
      rw [hβ, AlgHom.commutes]
    rw [hq, map_zero, ← hbL, Polynomial.aeval_algebraMap_apply] at e1
    have e2 : Polynomial.aeval (algebraMap κ S b) q = Polynomial.eval (algebraMap κ S b) q := by
      rw [Polynomial.coe_aeval_eq_eval]
    rw [e2] at e1
    exact e1.symm
  have h1 : AlgebraicIndependent κ (fun o : Option (Fin n) => o.elim β Y) :=
    AlgebraicIndependent.option_iff.2 ⟨hY', htr⟩
  have h2 := h1.comp (finSuccEquiv n) (finSuccEquiv n).injective
  convert h2 using 1
  funext j
  refine Fin.cases ?_ (fun l => ?_) j <;> simp

theorem exists_algebraicIndependent_subset {κ L : Type*} [Field κ] [CommRing L] [IsDomain L] [Algebra κ L]
    (S : Set L) {n : ℕ} (w : Fin n → L) (hw : AlgebraicIndependent κ w)
    (halg : ∀ l, IsAlgebraic (Algebra.adjoin κ S) (w l)) :
    ∃ z : Fin n → L, (∀ l, z l ∈ S) ∧ AlgebraicIndependent κ z := by
  set M := AlgebraicIndependent.matroid κ L
  have hI : M.Indep (Set.range w) := AlgebraicIndependent.matroid_indep_iff.2 hw.to_subtype_range
  have hsub : Set.range w ⊆ M.closure S := by
    rw [AlgebraicIndependent.matroid_closure_eq]
    rintro _ ⟨l, rfl⟩
    exact (Subalgebra.mem_algebraicClosure _ _).2 (halg l)
  have henc : (Set.range w).encard = n := by
    rw [← Set.image_univ, hw.injective.encard_image, Set.encard_univ]; simp
  have hle : ((n : ℕ) : ℕ∞) ≤ M.eRk S := by
    rw [← M.eRk_closure_eq S, ← henc]; exact hI.encard_le_eRk_of_subset hsub
  obtain ⟨B, hB⟩ := M.exists_isBasis S (by simp [M])
  rw [← hB.encard_eq_eRk] at hle
  obtain ⟨t, htB, htc⟩ := Set.exists_subset_encard_eq hle
  have ht_ind : M.Indep t := hB.indep.subset htB
  have ht_fin : t.Finite := Set.finite_of_encard_eq_coe htc
  have : Finite t := ht_fin.to_subtype
  have hcard : Nat.card t = n := by
    rw [Nat.card_coe_set_eq, Set.ncard_def, htc]; rfl
  let e : t ≃ Fin n := (Finite.equivFin t).trans (finCongr hcard)
  refine ⟨fun l => (e.symm l : L), fun l => hB.subset (htB (e.symm l).2), ?_⟩
  have := (AlgebraicIndependent.matroid_indep_iff.1 ht_ind)
  exact this.comp e.symm e.symm.injective

end Desingularization.NilpotentDerivations.Reduction

end AlgebraicIndependentAlgHom

section AlgebraicIndependentReduction

open MvPowerSeries

universe u
namespace Desingularization.NilpotentDerivations.Reduction

variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] {σ : Type*}

theorem reduction_aeval_map_subtype {ι : Type*} (F : ι → MvPowerSeries σ Q) (hF : ∀ a, HasIntegralCoeffs (F a))
    (G' : MvPolynomial ι (unitBall Q)) :
    HasIntegralCoeffs (MvPolynomial.aeval F (MvPolynomial.map (unitBall Q).subtype G')) ∧
      reduction (MvPolynomial.aeval F (MvPolynomial.map (unitBall Q).subtype G')) =
        MvPolynomial.aeval (fun a => reduction (F a)) (MvPolynomial.map (IsLocalRing.residue (unitBall Q)) G') := by
  have e : MvPolynomial.aeval F (MvPolynomial.map (unitBall Q).subtype G') =
      map (unitBall Q).subtype (MvPolynomial.aeval (fun a => liftToUnitBall (F a)) G') := by
    rw [map_aeval]
    congr 2
    funext a
    exact (map_subtype_liftToUnitBall (hF a)).symm
  rw [e]
  refine ⟨hasIntegralCoeffs_map_subtype _, ?_⟩
  rw [reduction_map_subtype, map_aeval]
  rfl

theorem exists_map_subtype_eq_of_norm_coeff_le_one {ι : Type*} (G : MvPolynomial ι Q) (hG : ∀ I, ‖G.coeff I‖ ≤ 1) :
    ∃ G' : MvPolynomial ι (unitBall Q), MvPolynomial.map (unitBall Q).subtype G' = G := by
  have : G ∈ Set.range (MvPolynomial.map (unitBall Q).subtype) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨I, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hc
    exact ⟨⟨_, mem_unitBall.2 (hG I)⟩, rfl⟩
  exact this

theorem reduction_subst {n m : ℕ} (τ : Fin n → MvPowerSeries (Fin m) Q) (hτ : ∀ l, HasIntegralCoeffs (τ l))
    (hτ0 : ∀ l, constantCoeff (τ l) = 0) (f : MvPowerSeries (Fin n) Q) (hf : HasIntegralCoeffs f) :
    HasIntegralCoeffs (subst τ f) ∧ reduction (subst τ f) = subst (fun l => reduction (τ l)) (reduction f) := by
  have h0 : ∀ l, constantCoeff (liftToUnitBall (τ l)) = 0 := by
    intro l
    have := congrArg constantCoeff (map_subtype_liftToUnitBall (hτ l))
    rw [constantCoeff_map, hτ0 l] at this
    exact Subtype.ext this
  have hs : HasSubst (fun l => liftToUnitBall (τ l)) := hasSubst_of_constantCoeff_zero h0
  have e : subst τ f = map (unitBall Q).subtype (subst (fun l => liftToUnitBall (τ l)) (liftToUnitBall f)) := by
    rw [map_subst hs, map_subtype_liftToUnitBall hf]
    congr 1
    funext l
    exact (map_subtype_liftToUnitBall (hτ l)).symm
  rw [e]
  refine ⟨hasIntegralCoeffs_map_subtype _, ?_⟩
  rw [reduction_map_subtype, map_subst hs]
  rfl

theorem hasSubst_reduction {n m : ℕ} (τ : Fin n → MvPowerSeries (Fin m) Q) (hτ : ∀ l, HasIntegralCoeffs (τ l))
    (hτ0 : ∀ l, constantCoeff (τ l) = 0) : HasSubst (fun l => reduction (τ l)) := by
  apply hasSubst_of_constantCoeff_zero
  intro l
  have := congrArg constantCoeff (map_subtype_liftToUnitBall (hτ l))
  rw [constantCoeff_map, hτ0 l] at this
  have h0 : constantCoeff (liftToUnitBall (τ l)) = 0 := Subtype.ext this
  rw [reduction, constantCoeff_map, h0, map_zero]

theorem hasIntegralCoeffs_sum_and_reduction_sum {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries σ Q) (hf : ∀ a ∈ s, HasIntegralCoeffs (f a)) :
    HasIntegralCoeffs (∑ a ∈ s, f a) ∧ reduction (∑ a ∈ s, f a) = ∑ a ∈ s, reduction (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun I => by simp, ?_⟩
    have : reduction (0 : MvPowerSeries σ Q) = 0 := by
      rw [show (0 : MvPowerSeries σ Q) = map (unitBall Q).subtype 0 from (map_zero _).symm, reduction_map_subtype, map_zero]
    simpa using this
  | insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih (fun b hb => hf b (Finset.mem_insert_of_mem hb))
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨hasIntegralCoeffs_add h1 h2.1, by rw [reduction_add h1 h2.1, h2.2]⟩

theorem hasIntegralCoeffs_pow_and_reduction_pow (f : MvPowerSeries σ Q) (hf : HasIntegralCoeffs f) (n : ℕ) :
    HasIntegralCoeffs (f ^ n) ∧ reduction (f ^ n) = reduction f ^ n := by
  have e : f ^ n = map (unitBall Q).subtype (liftToUnitBall f ^ n) := by rw [map_pow, map_subtype_liftToUnitBall hf]
  rw [e]
  refine ⟨hasIntegralCoeffs_map_subtype _, ?_⟩
  rw [reduction_map_subtype, map_pow]
  rfl

theorem norm_pow_sub_pow_lt_one {a b : Q} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hab : ‖a - b‖ < 1) (n : ℕ) :
    ‖a ^ n - b ^ n‖ < 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : a ^ (n + 1) - b ^ (n + 1) = a * (a ^ n - b ^ n) + (a - b) * b ^ n := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · rw [norm_mul]
      calc ‖a‖ * ‖a ^ n - b ^ n‖ ≤ 1 * ‖a ^ n - b ^ n‖ :=
            mul_le_mul_of_nonneg_right ha (norm_nonneg _)
        _ < 1 := by rwa [one_mul]
    · rw [norm_mul, norm_pow]
      calc ‖a - b‖ * ‖b‖ ^ n ≤ ‖a - b‖ * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hb) (norm_nonneg _)
        _ < 1 := by rwa [mul_one]

theorem norm_sum_lt_one {ι : Type*} (s : Finset ι) (f : ι → Q) (hf : ∀ a ∈ s, ‖f a‖ < 1) :
    ‖∑ a ∈ s, f a‖ < 1 := by
  rcases s.eq_empty_or_nonempty with h | h
  · simp [h]
  · obtain ⟨a, ha, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty h f
    exact hle.trans_lt (hf a ha)

theorem exists_norm_coeff_le_of_algebraicIndependent {ι : Type*} (hall : ∀ ρ : ℝ, 0 ≤ ρ → ∃ c : Q, ‖c‖ = ρ)
    (F : ι → MvPowerSeries σ Q) (hF : ∀ l, HasIntegralCoeffs (F l))
    (hind : AlgebraicIndependent (residueField Q) (fun l => reduction (F l))) (G : MvPolynomial ι Q) (I : ι →₀ ℕ) :
    ∃ I', ‖G.coeff I‖ ≤ ‖coeff I' (MvPolynomial.aeval F G)‖ := by
  classical
  by_cases hG : G.coeff I = 0
  · exact ⟨0, by rw [hG, norm_zero]; exact norm_nonneg _⟩
  obtain ⟨J₀, hJ₀, hmax⟩ := Finset.exists_max_image G.support (fun J => ‖G.coeff J‖)
    ⟨I, MvPolynomial.mem_support_iff.2 hG⟩
  set M := ‖G.coeff J₀‖ with hM
  have hMpos : 0 < M := norm_pos_iff.2 (MvPolynomial.mem_support_iff.1 hJ₀)
  obtain ⟨c, hc⟩ := hall M⁻¹ (inv_nonneg.2 hMpos.le)
  set G₁ := MvPolynomial.C c * G with hG₁
  have hcoef : ∀ J, ‖G₁.coeff J‖ ≤ 1 := by
    intro J
    rw [hG₁, MvPolynomial.coeff_C_mul, norm_mul, hc]
    by_cases hJ : J ∈ G.support
    · calc M⁻¹ * ‖G.coeff J‖ ≤ M⁻¹ * M :=
            mul_le_mul_of_nonneg_left (hmax J hJ) (inv_nonneg.2 hMpos.le)
        _ = 1 := inv_mul_cancel₀ hMpos.ne'
    · rw [MvPolynomial.notMem_support_iff.1 hJ, norm_zero, mul_zero]; exact zero_le_one
  obtain ⟨G', hG'⟩ := exists_map_subtype_eq_of_norm_coeff_le_one G₁ hcoef
  have hne : MvPolynomial.map (IsLocalRing.residue (unitBall Q)) G' ≠ 0 := by
    intro h0
    have := congrArg (AddMonoidAlgebra.coeff · J₀) h0
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero] at this
    have h1 : ‖((AddMonoidAlgebra.coeff G' J₀ : unitBall Q) : Q)‖ = 1 := by
      have e := congrArg (AddMonoidAlgebra.coeff · J₀) hG'
      rw [MvPolynomial.coeff_map] at e
      change ((AddMonoidAlgebra.coeff G' J₀ : unitBall Q) : Q) = _ at e
      rw [e, hG₁, MvPolynomial.coeff_C_mul, norm_mul, hc, ← hM]
      exact inv_mul_cancel₀ hMpos.ne'
    exact (residue_ne_zero_iff _).2 h1 this
  have hred := reduction_aeval_map_subtype F hF G'
  rw [hG'] at hred
  have hne2 : reduction (MvPolynomial.aeval F G₁) ≠ 0 := by
    rw [hred.2]
    intro h0
    exact hne ((algebraicIndependent_iff.1 hind) _ h0)
  obtain ⟨I', hI'⟩ := (reduction_ne_zero_iff hred.1).1 hne2
  refine ⟨I', ?_⟩
  have e : MvPolynomial.aeval F G₁ = C c * MvPolynomial.aeval F G := by
    rw [hG₁, map_mul, MvPolynomial.aeval_C]; rfl
  rw [e, coeff_C_mul, norm_mul, hc] at hI'
  have : ‖coeff I' (MvPolynomial.aeval F G)‖ = M := ((inv_mul_eq_one₀ hMpos.ne').1 hI').symm
  rw [this]
  exact hmax I (MvPolynomial.mem_support_iff.2 hG)

theorem algebraicIndependent_reduction_of_norm_coeff_le {ι : Type*} (F : ι → MvPowerSeries σ Q) (hF : ∀ l, HasIntegralCoeffs (F l))
    (h : ∀ (G : MvPolynomial ι Q) I, ∃ I', ‖G.coeff I‖ ≤ ‖coeff I' (MvPolynomial.aeval F G)‖) :
    AlgebraicIndependent (residueField Q) (fun l => reduction (F l)) := by
  rw [algebraicIndependent_iff]
  intro P hP
  by_contra hne
  obtain ⟨P', rfl⟩ := MvPolynomial.map_surjective _ (IsLocalRing.residue_surjective) P
  obtain ⟨J, hJ⟩ := MvPolynomial.ne_zero_iff.1 hne
  rw [MvPolynomial.coeff_map] at hJ
  have h1 := (residue_ne_zero_iff _).1 hJ
  have hred := reduction_aeval_map_subtype F hF P'
  rw [← hred.2] at hP
  have hlt := (reduction_eq_zero_iff hred.1).1 hP
  obtain ⟨I', hI'⟩ := h (MvPolynomial.map (unitBall Q).subtype P') J
  rw [MvPolynomial.coeff_map] at hI'
  change ‖((AddMonoidAlgebra.coeff P' J : unitBall Q) : Q)‖ ≤ _ at hI'
  rw [h1] at hI'
  exact absurd (hlt I') (not_lt.2 hI')

end Desingularization.NilpotentDerivations.Reduction

end AlgebraicIndependentReduction

section ReductionImage

open MvPowerSeries

universe u
namespace Desingularization.NilpotentDerivations.Reduction

variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q]

theorem exists_eq_div_of_mem_sup_closure (Ks : Subfield Q) (Lr : Subring Q) (x : Q)
    (hx : x ∈ Ks ⊔ Subfield.closure (Lr : Set Q)) :
    ∃ a ∈ Subring.closure ((Ks : Set Q) ∪ Lr), ∃ b ∈ Subring.closure ((Ks : Set Q) ∪ Lr),
      b ≠ 0 ∧ x = a / b := by
  have e : Ks ⊔ Subfield.closure (Lr : Set Q) = Subfield.closure ((Ks : Set Q) ∪ Lr) := by
    rw [Subfield.closure_union, Subfield.closure_eq]
  rw [e, Subfield.mem_closure_iff] at hx
  obtain ⟨y, hy, z, hz, rfl⟩ := hx
  by_cases hz0 : z = 0
  · exact ⟨0, Subring.zero_mem _, 1, Subring.one_mem _, one_ne_zero, by simp [hz0]⟩
  · exact ⟨y, hy, z, hz, hz0, rfl⟩

theorem exists_ne_zero_mul_mem_of_forall_eq_div (rg : Subring Q) (E : Set Q)
    (hE : ∀ x ∈ E, ∃ a ∈ rg, ∃ b ∈ rg, b ≠ 0 ∧ x = a / b) (s : Finset ℕ) (f : ℕ → Q)
    (hf : ∀ n ∈ s, f n ∈ E) : ∃ D ∈ rg, D ≠ 0 ∧ ∀ n ∈ s, D * f n ∈ rg := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, rg.one_mem, one_ne_zero, by simp⟩
  | insert m s hm ih =>
    obtain ⟨D, hD, hD0, hDs⟩ := ih (fun n hn => hf n (Finset.mem_insert_of_mem hn))
    obtain ⟨a, ha, b, hb, hb0, hab⟩ := hE _ (hf m (Finset.mem_insert_self m s))
    refine ⟨D * b, rg.mul_mem hD hb, mul_ne_zero hD0 hb0, ?_⟩
    intro n hn
    rcases Finset.mem_insert.1 hn with rfl | hn
    · rw [hab, show D * b * (a / b) = D * a by field_simp]
      exact rg.mul_mem hD ha
    · rw [show D * b * f n = b * (D * f n) by ring]
      exact rg.mul_mem hb (hDs n hn)

variable {σ : Type*} {N : Subfield Q} (R : N →+* MvPowerSeries σ Q)

theorem hasIntegralCoeffs_apply_of_norm_le_one (hR1 : ∀ (a : N) I, ‖coeff I (R a)‖ ≤ ‖(a : Q)‖) (a : N) (ha : ‖(a : Q)‖ ≤ 1) :
    HasIntegralCoeffs (R a) := fun I => (hR1 a I).trans ha

theorem reduction_apply_ne_zero_of_norm_eq_one (hR1 : ∀ (a : N) I, ‖coeff I (R a)‖ ≤ ‖(a : Q)‖)
    (hR2 : ∀ a, constantCoeff (R a) = a) (a : N) (ha : ‖(a : Q)‖ = 1) : reduction (R a) ≠ 0 := by
  rw [reduction_ne_zero_iff (hasIntegralCoeffs_apply_of_norm_le_one R hR1 a ha.le)]
  refine ⟨0, ?_⟩
  rw [coeff_zero_eq_constantCoeff_apply, hR2, ha]

theorem reduction_apply_eq_zero_of_norm_lt_one (hR1 : ∀ (a : N) I, ‖coeff I (R a)‖ ≤ ‖(a : Q)‖) (a : N) (ha : ‖(a : Q)‖ < 1) :
    reduction (R a) = 0 :=
  (reduction_eq_zero_iff (hasIntegralCoeffs_apply_of_norm_le_one R hR1 a ha.le)).2 fun I => (hR1 a I).trans_lt ha

def reductionImage (rg : Subring Q) : Set (MvPowerSeries σ (residueField Q)) :=
  {w | ∃ a : N, (a : Q) ∈ rg ∧ ‖(a : Q)‖ ≤ 1 ∧ reduction (R a) = w}

theorem isAlgebraic_reduction_of_norm_polynomial_lt_one (hR1 : ∀ (a : N) I, ‖coeff I (R a)‖ ≤ ‖(a : Q)‖)
    (hR2 : ∀ a, constantCoeff (R a) = a) (rg : Subring Q) (hrg : rg ≤ N.toSubring)
    (d : ℕ) (q : ℕ → Q) (hq : ∀ n, q n ∈ rg ∧ ‖q n‖ ≤ 1) (n₀ : ℕ) (hn₀ : n₀ ≤ d) (hq1 : ‖q n₀‖ = 1)
    (e : N) (he : ‖(e : Q)‖ ≤ 1) (hs : ‖∑ n ∈ Finset.range (d + 1), q n * (e : Q) ^ n‖ < 1) :
    IsAlgebraic (Algebra.adjoin (residueField Q) (reductionImage R rg)) (reduction (R e)) := by
  classical
  set S := Algebra.adjoin (residueField Q) (reductionImage R rg) with hS
  let qN : ℕ → N := fun n => ⟨q n, hrg (hq n).1⟩
  have hmem : ∀ n, reduction (R (qN n)) ∈ S := fun n =>
    Algebra.subset_adjoin ⟨qN n, (hq n).1, (hq n).2, rfl⟩
  let P : Polynomial S := ∑ n ∈ Finset.range (d + 1), Polynomial.monomial n ⟨_, hmem n⟩
  refine ⟨P, ?_, ?_⟩
  · intro h
    have := congrArg (fun P => AddMonoidAlgebra.coeff P n₀) h
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply,
      Polynomial.coeff_zero] at this
    rw [Finset.sum_eq_single n₀ (fun b _ hb => if_neg hb)
      (fun h' => absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hn₀)) h'), if_pos rfl] at this
    exact reduction_apply_ne_zero_of_norm_eq_one R hR1 hR2 (qN n₀) hq1 (congrArg Subtype.val this)
  · have hint : ∀ n ∈ Finset.range (d + 1), HasIntegralCoeffs (R (qN n) * R e ^ n) := fun n _ =>
      hasIntegralCoeffs_mul (hasIntegralCoeffs_apply_of_norm_le_one R hR1 _ (hq n).2) (hasIntegralCoeffs_pow_and_reduction_pow _ (hasIntegralCoeffs_apply_of_norm_le_one R hR1 e he) n).1
    have key := (hasIntegralCoeffs_sum_and_reduction_sum (Finset.range (d + 1)) (fun n => R (qN n) * R e ^ n) hint).2
    have hz : reduction (R (∑ n ∈ Finset.range (d + 1), qN n * e ^ n)) = 0 := by
      apply reduction_apply_eq_zero_of_norm_lt_one R hR1
      simpa [qN] using hs
    rw [map_sum] at hz
    simp_rw [map_mul, map_pow] at hz
    rw [key] at hz
    rw [← hz, map_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Polynomial.aeval_monomial, reduction_mul (hasIntegralCoeffs_apply_of_norm_le_one R hR1 _ (hq n).2)
      (hasIntegralCoeffs_pow_and_reduction_pow _ (hasIntegralCoeffs_apply_of_norm_le_one R hR1 e he) n).1, (hasIntegralCoeffs_pow_and_reduction_pow _ (hasIntegralCoeffs_apply_of_norm_le_one R hR1 e he) n).2]
    rfl

end Desingularization.NilpotentDerivations.Reduction

end ReductionImage

section AlgebraicReduction

open MvPowerSeries

universe u
namespace Desingularization.NilpotentDerivations.Reduction

variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q]
variable {σ : Type*} {N : Subfield Q} (R : N →+* MvPowerSeries σ Q)

theorem isAlgebraic_reduction_of_norm_sub_lt_one (hR1 : ∀ (a : N) I, ‖coeff I (R a)‖ ≤ ‖(a : Q)‖)
    (hR2 : ∀ a, constantCoeff (R a) = a) (Ks : Subfield Q) (Lr : Subring Q)
    (hrg : Subring.closure ((Ks : Set Q) ∪ Lr) ≤ N.toSubring)
    (hall : ∀ ρ : ℝ, 0 ≤ ρ → ∃ c ∈ Ks, ‖c‖ = ρ) (e : N) (he : ‖(e : Q)‖ ≤ 1) (x' : Q)
    (hx' : ‖x' - e‖ < 1) (halg : IsAlgebraic (Ks ⊔ Subfield.closure (Lr : Set Q) : Subfield Q) x') :
    IsAlgebraic (Algebra.adjoin (residueField Q) (reductionImage R (Subring.closure ((Ks : Set Q) ∪ Lr))))
      (reduction (R e)) := by
  classical
  set rg := Subring.closure ((Ks : Set Q) ∪ Lr) with hrg_def
  obtain ⟨p, hp0, hpx⟩ := halg
  set d := p.natDegree with hd
  obtain ⟨D, hD, hD0, hDf⟩ := exists_ne_zero_mul_mem_of_forall_eq_div rg _ (fun x hx => exists_eq_div_of_mem_sup_closure Ks Lr x hx)
    (Finset.range (d + 1)) (fun n => ((p.coeff n : _) : Q)) (fun n _ => (p.coeff n).2)
  set f : ℕ → Q := fun n => D * ((p.coeff n : _) : Q) with hf_def
  have hf0 : ∀ n, d < n → f n = 0 := by
    intro n hn
    simp [f, Polynomial.coeff_eq_zero_of_natDegree_lt hn]
  have hf_rg : ∀ n, f n ∈ rg := by
    intro n
    by_cases hn : n ≤ d
    · exact hDf n (Finset.mem_range.2 (Nat.lt_succ_of_le hn))
    · rw [hf0 n (not_le.1 hn)]; exact rg.zero_mem
  obtain ⟨n₀, hn₀, hmax⟩ := Finset.exists_max_image (Finset.range (d + 1)) (fun n => ‖f n‖)
    ⟨0, by simp⟩
  set M := ‖f n₀‖ with hM
  have hfd : f d ≠ 0 := by
    refine mul_ne_zero hD0 fun h => Polynomial.leadingCoeff_ne_zero.2 hp0 (Subtype.ext h)
  have hMpos : 0 < M :=
    lt_of_lt_of_le (norm_pos_iff.2 hfd) (hmax d (Finset.mem_range.2 (Nat.lt_succ_self d)))
  obtain ⟨c, hcK, hc⟩ := hall M⁻¹ (inv_nonneg.2 hMpos.le)
  have hc_rg : c ∈ rg := Subring.subset_closure (Or.inl hcK)
  set q : ℕ → Q := fun n => c * f n with hq_def
  have hq : ∀ n, q n ∈ rg ∧ ‖q n‖ ≤ 1 := by
    intro n
    refine ⟨rg.mul_mem hc_rg (hf_rg n), ?_⟩
    simp only [q, norm_mul, hc]
    by_cases hn : n ≤ d
    · calc M⁻¹ * ‖f n‖ ≤ M⁻¹ * M :=
            mul_le_mul_of_nonneg_left (hmax n (Finset.mem_range.2 (Nat.lt_succ_of_le hn)))
              (inv_nonneg.2 hMpos.le)
        _ = 1 := inv_mul_cancel₀ hMpos.ne'
    · rw [hf0 n (not_le.1 hn), norm_zero, mul_zero]; exact zero_le_one
  have hq1 : ‖q n₀‖ = 1 := by
    simp only [q, norm_mul, hc]; exact inv_mul_cancel₀ hMpos.ne'
  have hsum' : ∑ n ∈ Finset.range (d + 1), q n * x' ^ n = 0 := by
    have h := hpx
    rw [Polynomial.aeval_eq_sum_range] at h
    have e2 : ∑ n ∈ Finset.range (d + 1), q n * x' ^ n =
        c * D * ∑ n ∈ Finset.range (p.natDegree + 1), p.coeff n • x' ^ n := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Subfield.smul_def, smul_eq_mul]
      simp only [q, f]
      ring
    rw [e2, h, mul_zero]
  have hx'1 : ‖x'‖ ≤ 1 := by
    have : x' = (x' - e) + e := by ring
    rw [this]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx'.le he)
  have hs : ‖∑ n ∈ Finset.range (d + 1), q n * (e : Q) ^ n‖ < 1 := by
    have e3 : ∑ n ∈ Finset.range (d + 1), q n * (e : Q) ^ n =
        ∑ n ∈ Finset.range (d + 1), q n * ((e : Q) ^ n - x' ^ n) := by
      rw [← sub_zero (∑ n ∈ Finset.range (d + 1), q n * (e : Q) ^ n), ← hsum',
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      ring
    rw [e3]
    apply norm_sum_lt_one
    intro n _
    rw [norm_mul]
    have h1 := norm_pow_sub_pow_lt_one he hx'1 (by rw [norm_sub_rev]; exact hx') n
    calc ‖q n‖ * ‖(e : Q) ^ n - x' ^ n‖ ≤ 1 * ‖(e : Q) ^ n - x' ^ n‖ :=
          mul_le_mul_of_nonneg_right (hq n).2 (norm_nonneg _)
      _ < 1 := by rwa [one_mul]
  exact isAlgebraic_reduction_of_norm_polynomial_lt_one R hR1 hR2 rg hrg d q hq n₀
    (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn₀)) hq1 e he hs

end Desingularization.NilpotentDerivations.Reduction

end AlgebraicReduction
