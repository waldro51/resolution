module

public import Desingularization.ReductionOrder.PowApproxByPullback
public import Desingularization.CompleteValuedFields.WeightedCoeffBound
public import Desingularization.ReductionOrder.SumExponentTaylor

@[expose] public section

section CoeffsMem

open MvPowerSeries

universe u
namespace Desingularization.NilpotentDerivations.OrderIdeals
open Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {R : Type*} [CommRing R] (S : Subring R) {τ : Type*}

def CoeffsMem (F : MvPowerSeries τ R) : Prop := ∀ K, coeff K F ∈ S

variable {S}

lemma coeffsMem_add {F G : MvPowerSeries τ R} (hF : CoeffsMem S F) (hG : CoeffsMem S G) : CoeffsMem S (F + G) :=
  fun K => by rw [map_add]; exact S.add_mem (hF K) (hG K)

lemma coeffsMem_neg {F : MvPowerSeries τ R} (hF : CoeffsMem S F) : CoeffsMem S (-F) :=
  fun K => by rw [map_neg]; exact S.neg_mem (hF K)

lemma coeffsMem_sub {F G : MvPowerSeries τ R} (hF : CoeffsMem S F) (hG : CoeffsMem S G) : CoeffsMem S (F - G) := by
  rw [sub_eq_add_neg]; exact coeffsMem_add hF (coeffsMem_neg hG)

lemma coeffsMem_mul {F G : MvPowerSeries τ R} (hF : CoeffsMem S F) (hG : CoeffsMem S G) : CoeffsMem S (F * G) :=
  fun K => by
  classical
  rw [coeff_mul]; exact S.sum_mem fun x _ => S.mul_mem (hF _) (hG _)

lemma coeffsMem_zero : CoeffsMem S (0 : MvPowerSeries τ R) := fun K => by rw [map_zero]; exact S.zero_mem

lemma coeffsMem_one : CoeffsMem S (1 : MvPowerSeries τ R) := fun K => by
  classical
  rw [coeff_one]; split_ifs
  · exact S.one_mem
  · exact S.zero_mem

lemma coeffsMem_C {a : R} (ha : a ∈ S) : CoeffsMem S (C a : MvPowerSeries τ R) := fun K => by
  classical
  rw [coeff_C]; split_ifs
  · exact ha
  · exact S.zero_mem

lemma coeffsMem_X (s : τ) : CoeffsMem S (X s : MvPowerSeries τ R) := fun K => by
  classical
  rw [coeff_X]; split_ifs
  · exact S.one_mem
  · exact S.zero_mem

lemma coeffsMem_smul {a : R} (ha : a ∈ S) {F : MvPowerSeries τ R} (hF : CoeffsMem S F) : CoeffsMem S (a • F) :=
  fun K => by rw [coeff_smul]; exact S.mul_mem ha (hF K)

lemma coeffsMem_sum {ι : Type*} (s : Finset ι) {F : ι → MvPowerSeries τ R} (h : ∀ i ∈ s, CoeffsMem S (F i)) :
    CoeffsMem S (∑ i ∈ s, F i) := fun K => by
  rw [map_sum]; exact S.sum_mem fun i hi => h i hi K

lemma coeffsMem_pow {F : MvPowerSeries τ R} (hF : CoeffsMem S F) (n : ℕ) : CoeffsMem S (F ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact coeffsMem_one
  | succ n ih => rw [pow_succ]; exact coeffsMem_mul ih hF

lemma coeffsMem_prod {ι : Type*} (s : Finset ι) {F : ι → MvPowerSeries τ R} (h : ∀ i ∈ s, CoeffsMem S (F i)) :
    CoeffsMem S (∏ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact coeffsMem_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact coeffsMem_mul (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma coeffsMem_subst {σ : Type*} [Finite σ] {a : σ → MvPowerSeries τ R} (ha0 : ∀ m, constantCoeff (a m) = 0)
    (ha : ∀ m, CoeffsMem S (a m)) {f : MvPowerSeries σ R} (hf : CoeffsMem S f) : CoeffsMem S (subst a f) := by
  intro K
  have hs : HasSubst a := hasSubst_of_constantCoeff_zero ha0
  rw [coeff_subst hs, finsum_eq_sum _ (coeff_subst_finite hs f K)]
  refine S.sum_mem fun d _ => ?_
  rw [smul_eq_mul]
  refine S.mul_mem (hf d) ?_
  rw [Finsupp.prod]
  exact coeffsMem_prod _ (fun s _ => coeffsMem_pow (ha s) _) K

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j : ℕ}

lemma norm_coeff_inv_le {f : PolydiscSeries j P} (hf : HasConstantNorm f) (K : Fin j →₀ ℕ) :
    ‖coeff K f⁻¹‖ ≤ ‖constantCoeff f‖⁻¹ := by
  classical
  have hc : 0 < ‖constantCoeff f‖ := norm_pos_iff.2 hf.1
  have key : ∀ N, ∀ K : Fin j →₀ ℕ, K.degree ≤ N → ‖coeff K f⁻¹‖ ≤ ‖constantCoeff f‖⁻¹ := by
    intro N
    induction N with
    | zero =>
      intro K hK
      have : K = 0 := (Finsupp.degree_eq_zero_iff K).1 (by omega)
      rw [this, coeff_inv, if_pos rfl, norm_inv]
    | succ N ih =>
      intro K hK
      rw [coeff_inv]
      split_ifs with h0
      · rw [norm_inv]
      · rw [norm_mul, norm_neg, norm_inv]
        refine mul_le_of_le_one_right (inv_nonneg.2 hc.le) ?_
        refine Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.norm_sum_le_of_forall_norm_le _ _ zero_le_one fun x hx => ?_
        split_ifs with hlt
        · rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
          have hd : x.1.degree + x.2.degree = K.degree := by rw [← hx, map_add]
          have hx1 : x.1 ≠ 0 := by
            intro h1; rw [h1, zero_add] at hx; exact (ne_of_lt hlt) hx
          have hpos : 0 < x.1.degree := by
            rcases Nat.eq_zero_or_pos x.1.degree with h | h
            · exact absurd ((Finsupp.degree_eq_zero_iff _).1 h) hx1
            · exact h
          rw [norm_mul]
          calc ‖coeff x.1 f‖ * ‖coeff x.2 f⁻¹‖ ≤ ‖constantCoeff f‖ * ‖constantCoeff f‖⁻¹ :=
                mul_le_mul (hf.2 _) (ih _ (by omega)) (norm_nonneg _) hc.le
            _ = 1 := mul_inv_cancel₀ hc.ne'
        · simp
  exact key K.degree K le_rfl

lemma hasBoundedCoeffs_inv {f : PolydiscSeries j P} (hf : HasConstantNorm f) : HasBoundedCoeffs f⁻¹ := ⟨_, norm_coeff_inv_le hf⟩

lemma isUnit_of_hasConstantNorm {f : PolydiscSeries j P} (hf : HasConstantNorm f) : IsUnit f :=
  MvPowerSeries.isUnit_iff_constantCoeff.2 (isUnit_iff_ne_zero.2 hf.1)

end

end Desingularization.NilpotentDerivations.OrderIdeals

end CoeffsMem

open MvPowerSeries

universe u
namespace Desingularization.NilpotentDerivations.OrderIdeals
open Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [CommRing P] {j : ℕ}

noncomputable def taylorCurried : MvPowerSeries (Fin j) P →+* MvPowerSeries (Fin j) (MvPowerSeries (Fin j) P) :=
  (curryRingEquiv (σ := Fin j) (τ := Fin j) (R := P)).toRingHom.comp (taylorExpansion (σ := Fin j) (R := P)).toRingHom

lemma coeff_coeff_taylorCurried (f : MvPowerSeries (Fin j) P) (I J : Fin j →₀ ℕ) :
    coeff J (coeff I (taylorCurried f)) = prodChoose J I * coeff (J + I) f := by
  show coeff J (coeff I (curryRingEquiv (taylorExpansion f))) = _
  rw [coeff_coeff_curryRingEquiv, coeff_taylorExpansion]

lemma prodChoose_zero (J : Fin j →₀ ℕ) : prodChoose (R := P) J 0 = 1 := by simp [prodChoose]

lemma prodChoose_single (J : Fin j →₀ ℕ) (l : Fin j) : prodChoose (R := P) J (Finsupp.single l 1) = ((J l + 1 : ℕ) : P) := by
  classical
  rw [prodChoose, Finset.prod_eq_single l]
  · simp
  · intro b _ hb; rw [Finsupp.single_eq_of_ne hb]; simp
  · simp

lemma constantCoeff_taylorCurried (f : MvPowerSeries (Fin j) P) : constantCoeff (taylorCurried f) = f := by
  ext J
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_coeff_taylorCurried, prodChoose_zero, one_mul, add_zero]

lemma coeff_single_taylorCurried (f : MvPowerSeries (Fin j) P) (l : Fin j) :
    coeff (Finsupp.single l 1) (taylorCurried f) = pderiv (R := P) l f := by
  ext J
  rw [coeff_coeff_taylorCurried, prodChoose_single, coeff_pderiv]; push_cast; ring

lemma taylorCurried_C (a : P) : taylorCurried (C a : MvPowerSeries (Fin j) P) = C (C a) := by
  ext I J
  rw [coeff_coeff_taylorCurried]
  classical
  rw [coeff_C, coeff_C]
  by_cases hI : I = 0
  · subst hI; rw [if_pos rfl, coeff_C, prodChoose_zero, one_mul, add_zero]
  · rw [if_neg hI, map_zero, if_neg, mul_zero]
    intro h; apply hI
    exact (add_eq_zero.1 h).2

end

section
open Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm
variable {R : Type u} [CommRing R] {n : ℕ} {E : Fin n → MvPowerSeries (Fin n) R} {A B : Matrix (Fin n) (Fin n) R}

theorem constantCoeff_compInverse_eq_zero_and_subst_eq_X (hE0 : ∀ m, constantCoeff (E m) = 0) (hE1 : ∀ m l, coeff (Finsupp.single l 1) (E m) = A m l)
    (hAB : A * B = 1) :
    (∀ m, constantCoeff (compInverse E A B m) = 0) ∧ ∀ m, subst (compInverse E A B) (E m) = X m := by
  classical
  have hGj : ∀ j m, VanishesBelowDegree (j + 1) (compInverse E A B m - newtonIterate E A B (j + 1) m) := by
    intro j m K hK
    rw [map_sub, coeff_compInverse, coeff_newtonIterate_of_degree_lt hE0 hE1 K m (j + 1) (by omega), sub_self]
  have hG0 : ∀ m, constantCoeff (compInverse E A B m) = 0 := fun m => by
    have := hGj 0 m 0 (by simp)
    rw [map_sub, sub_eq_zero, coeff_zero_eq_constantCoeff_apply,
      coeff_zero_eq_constantCoeff_apply] at this
    rw [this, constantCoeff_newtonIterate hE0 hE1]
  refine ⟨hG0, fun m => ?_⟩
  ext K
  set j := K.degree
  have h1 := vanishesBelowDegree_subst_sub (d := j) (m := 1) le_rfl hG0 (constantCoeff_newtonIterate hE0 hE1 (j + 1))
    (fun i => hGj j i) (E m) (fun J hJ hJ1 => absurd ((Finsupp.degree_eq_zero_iff J).1 (by omega)) hJ)
    K (by omega)
  rw [map_sub, sub_eq_zero] at h1
  rw [h1]
  have hE : E m = ∑ l, A m l • X l + nonlinearPart E A m := by simp [nonlinearPart]
  rw [hE, subst_sum_smul_X_add (constantCoeff_newtonIterate hE0 hE1 (j + 1))]
  have hX : X m = ∑ l, A m l • newtonIterate E A B (j + 2) l + subst (newtonIterate E A B (j + 1)) (nonlinearPart E A m) := by
    rw [newtonIterate_succ]
    simp only [newtonStep]
    rw [sum_smul_sum_smul_eq_of_mul_eq_one hAB (fun l' => X l' - subst (newtonIterate E A B (j + 1)) (nonlinearPart E A l')) m, sub_add_cancel]
  have hsum : ∑ l, coeff K (A m l • newtonIterate E A B (j + 1) l) = ∑ l, coeff K (A m l • newtonIterate E A B (j + 2) l) := by
    refine Finset.sum_congr rfl fun l _ => ?_
    have := vanishesBelowDegree_newtonIterate_sub_succ hE0 hE1 (B := B) j l K (by omega)
    rw [map_sub, sub_eq_zero] at this
    rw [coeff_smul, coeff_smul, this]
  rw [hX, map_add, map_add, map_sum, map_sum, hsum]

lemma coeffsMem_compInverse (S : Subring R) (hE0 : ∀ m, constantCoeff (E m) = 0)
    (hE1 : ∀ m l, coeff (Finsupp.single l 1) (E m) = A m l) (hE : ∀ m, CoeffsMem S (E m))
    (hA : ∀ m l, A m l ∈ S) (hB : ∀ m l, B m l ∈ S) (m : Fin n) : CoeffsMem S (compInverse E A B m) := by
  have hsq : ∀ k m, CoeffsMem S (newtonIterate E A B k m) := by
    intro k
    induction k with
    | zero => intro m; exact coeffsMem_zero
    | succ k ih =>
      intro m
      rw [newtonIterate_succ]
      simp only [newtonStep]
      refine coeffsMem_sum _ fun l _ => coeffsMem_smul (hB m l) (coeffsMem_sub (coeffsMem_X l) ?_)
      refine coeffsMem_subst (constantCoeff_newtonIterate hE0 hE1 k) ih ?_
      simp only [nonlinearPart]
      exact coeffsMem_sub (hE l) (coeffsMem_sum _ fun l' _ => coeffsMem_smul (hA l l') (coeffsMem_X l'))
  intro K
  rw [coeff_compInverse]
  exact hsq _ m K

end

end Desingularization.NilpotentDerivations.OrderIdeals
