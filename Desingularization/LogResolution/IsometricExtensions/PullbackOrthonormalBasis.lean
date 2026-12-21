module

public import Desingularization.LogResolution.IsometricExtensions.CoeffCloseIntegralCoeffs

@[expose] public section

section ArtinSchreierResidueComponent

open scoped NNReal
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.ArtinSchreierTower

section
variable {j : ℕ} (p : ℕ) (a : Fin j)

noncomputable def updateMulAdd (m : ℕ) (J : Fin j →₀ ℕ) : Fin j →₀ ℕ := J.update a (p * J a + m)

noncomputable def updateMul (d : Fin j →₀ ℕ) : Fin j →₀ ℕ := d.update a (p * d a)

variable {p a}

lemma updateMulAdd_self (m : ℕ) (J : Fin j →₀ ℕ) : updateMulAdd p a m J a = p * J a + m := by
  classical simp [updateMulAdd, Finsupp.update_apply]

lemma updateMulAdd_of_ne {m : ℕ} {J : Fin j →₀ ℕ} {s : Fin j} (h : s ≠ a) : updateMulAdd p a m J s = J s := by
  classical simp [updateMulAdd, Finsupp.update_apply, h]

lemma updateMul_self (d : Fin j →₀ ℕ) : updateMul p a d a = p * d a := by
  classical simp [updateMul, Finsupp.update_apply]

lemma updateMul_of_ne {d : Fin j →₀ ℕ} {s : Fin j} (h : s ≠ a) : updateMul p a d s = d s := by
  classical simp [updateMul, Finsupp.update_apply, h]

lemma updateMul_zero : updateMul p a (0 : Fin j →₀ ℕ) = 0 := by
  ext s; by_cases h : s = a
  · subst h; simp [updateMul_self]
  · simp [updateMul_of_ne h]

lemma updateMul_add (d e : Fin j →₀ ℕ) : updateMul p a (d + e) = updateMul p a d + updateMul p a e := by
  ext s; by_cases h : s = a
  · subst h; simp only [updateMul_self, Finsupp.add_apply]; ring
  · simp [updateMul_of_ne h]

lemma updateMul_injective (hp : 0 < p) {d e : Fin j →₀ ℕ} (h : updateMul p a d = updateMul p a e) : d = e := by
  ext s; by_cases hs : s = a
  · subst hs; have := congrArg (fun f => f s) h; simp only [updateMul_self] at this
    exact Nat.eq_of_mul_eq_mul_left hp this
  · have := congrArg (fun f => f s) h; simpa [updateMul_of_ne hs] using this

lemma updateMulAdd_sub_single (m : ℕ) (J : Fin j →₀ ℕ) : updateMulAdd p a m J - Finsupp.single a m = updateMul p a J := by
  classical
  ext s; by_cases h : s = a
  · subst h; simp [updateMulAdd_self, updateMul_self]
  · simp [updateMulAdd_of_ne h, updateMul_of_ne h, Ne.symm h]

lemma single_le_updateMulAdd (m : ℕ) (J : Fin j →₀ ℕ) : Finsupp.single a m ≤ updateMulAdd p a m J := by
  classical
  intro s; by_cases h : s = a
  · subst h; simp [updateMulAdd_self]
  · simp [Ne.symm h]

lemma eq_updateMulAdd_of_sub_eq {m : ℕ} {K d : Fin j →₀ ℕ} (hK : Finsupp.single a m ≤ K)
    (h : K - Finsupp.single a m = updateMul p a d) : K = updateMulAdd p a m d := by
  classical
  ext s; have := congrArg (fun f => f s) h; have hs := hK s
  by_cases hsa : s = a
  · subst hsa; simp [updateMul_self, updateMulAdd_self] at this hs ⊢; omega
  · simpa [updateMulAdd_of_ne hsa, updateMul_of_ne hsa, Finsupp.single_apply, Ne.symm hsa] using this

lemma eq_and_eq_of_updateMulAdd_eq (hp : 0 < p) {m m' : ℕ} (hm : m < p) (hm' : m' < p) {J J' : Fin j →₀ ℕ}
    (h : updateMulAdd p a m J = updateMulAdd p a m' J') : m = m' ∧ J = J' := by
  have ha := congrArg (fun f => f a) h
  simp only [updateMulAdd_self] at ha
  have h1 : m = m' := by
    have e1 := Nat.add_mul_mod_self_left m p (J a)
    have e2 := Nat.add_mul_mod_self_left m' p (J' a)
    rw [Nat.mod_eq_of_lt hm] at e1; rw [Nat.mod_eq_of_lt hm'] at e2
    rw [← e1, ← e2, add_comm m, add_comm m', ha]
  subst h1
  refine ⟨rfl, ?_⟩
  ext s; by_cases hs : s = a
  · subst hs; have : p * J s = p * J' s := by omega
    exact Nat.eq_of_mul_eq_mul_left hp this
  · have := congrArg (fun f => f s) h; simpa [updateMulAdd_of_ne hs] using this

noncomputable def updateDiv (p : ℕ) (a : Fin j) (K : Fin j →₀ ℕ) : Fin j →₀ ℕ := K.update a (K a / p)

lemma updateMulAdd_updateDiv (K : Fin j →₀ ℕ) : updateMulAdd p a (K a % p) (updateDiv p a K) = K := by
  classical
  ext s; by_cases h : s = a
  · subst h; simp [updateMulAdd_self, updateDiv, Finsupp.update_apply, Nat.div_add_mod]
  · simp [updateMulAdd_of_ne h, updateDiv, Finsupp.update_apply, h]

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] {p : ℕ} [hp : Fact p.Prime]
  {a : Fin j}

lemma norm_sum_le_of_forall_norm_le {ι : Type*} (s : Finset ι) (f : ι → P) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i ∈ s, ‖f i‖ ≤ C) : ‖∑ i ∈ s, f i‖ ≤ C := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hC
  | insert b s hb ih =>
    rw [Finset.sum_insert hb]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (h b (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma artinSchreierSubst_zero_self : artinSchreierSubst p a (0 : P) a = X a ^ p := by
  rw [artinSchreierSubst_self, zero_pow (by have := hp.out.two_le; omega), map_zero, zero_mul, sub_zero]

lemma artinSchreierSubst_zero_pow (s : Fin j) (n : ℕ) :
    artinSchreierSubst p a (0 : P) s ^ n = monomial (updateMul p a (Finsupp.single s n)) 1 := by
  classical
  by_cases h : s = a
  · subst h; rw [artinSchreierSubst_zero_self, ← pow_mul, X_pow_eq]
    have e : updateMul p s (Finsupp.single s n) = Finsupp.single s (p * n) := by
      ext t; by_cases ht : t = s
      · subst ht; simp [updateMul_self]
      · simp [updateMul_of_ne ht, Ne.symm ht]
    rw [e]
  · rw [artinSchreierSubst_of_ne p 0 h, X_pow_eq]
    have e : updateMul p a (Finsupp.single s n) = Finsupp.single s n := by
      ext t; by_cases ht : t = a
      · subst ht; simp [updateMul_self, h]
      · simp [updateMul_of_ne ht]
    rw [e]

lemma prod_artinSchreierSubst_zero_pow (d : Fin j →₀ ℕ) :
    (d.prod fun s e => artinSchreierSubst p a (0 : P) s ^ e) = monomial (updateMul p a d) 1 := by
  refine Finsupp.induction d ?_ ?_
  · simp [updateMul_zero, monomial_zero_one]
  · intro s n d _ _ ih
    rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
      Finsupp.prod_single_index (h := fun s e => artinSchreierSubst p a (0 : P) s ^ e) (pow_zero _), ih,
      artinSchreierSubst_zero_pow, updateMul_add, monomial_mul_monomial, mul_one]

lemma constantCoeff_artinSchreierSubst_zero : ∀ m, constantCoeff (artinSchreierSubst p a (0 : P) m) = 0 := by
  intro m; by_cases h : m = a
  · subst h; rw [artinSchreierSubst_zero_self, map_pow, constantCoeff_X, zero_pow hp.out.ne_zero]
  · rw [artinSchreierSubst_of_ne p 0 h, constantCoeff_X]

lemma isAdmissibleSubst_artinSchreierSubst_zero : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 (artinSchreierSubst p a (0 : P)) := isAdmissibleSubst_artinSchreierSubst p hp.out.one_lt.le a (by simp)

lemma coeff_updateMul_comp_artinSchreierSubst_zero (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (d : Fin j →₀ ℕ) :
    coeff (updateMul p a d) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (artinSchreierSubst p a 0) g) = coeff d g := by
  classical
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst constantCoeff_artinSchreierSubst_zero, coeff_subst (hasSubst_of_constantCoeff_zero constantCoeff_artinSchreierSubst_zero)]
  simp_rw [prod_artinSchreierSubst_zero_pow, coeff_monomial]
  rw [finsum_eq_single _ d]
  · simp
  · intro d' hd'; rw [if_neg]; · simp
    intro h; exact hd' (updateMul_injective hp.out.pos h).symm

lemma coeff_comp_artinSchreierSubst_zero_of_forall_ne (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (L : Fin j →₀ ℕ) (h : ∀ d, updateMul p a d ≠ L) :
    coeff L (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (artinSchreierSubst p a 0) g) = 0 := by
  classical
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst constantCoeff_artinSchreierSubst_zero, coeff_subst (hasSubst_of_constantCoeff_zero constantCoeff_artinSchreierSubst_zero)]
  simp_rw [prod_artinSchreierSubst_zero_pow, coeff_monomial]
  exact finsum_eq_zero_of_forall_eq_zero fun d => by rw [if_neg (Ne.symm (h d))]; simp

lemma coeff_updateMulAdd_comp_mul_X_pow (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (m : ℕ) (J : Fin j →₀ ℕ) :
    coeff (updateMulAdd p a m J) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (artinSchreierSubst p a 0) g * X a ^ m) = coeff J g := by
  classical
  rw [X_pow_eq, coeff_mul_monomial, if_pos (single_le_updateMulAdd m J), updateMulAdd_sub_single, coeff_updateMul_comp_artinSchreierSubst_zero,
    mul_one]

lemma coeff_comp_mul_X_pow_of_forall_ne (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (m : ℕ) (K : Fin j →₀ ℕ) (h : ∀ J, K ≠ updateMulAdd p a m J) :
    coeff K (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (artinSchreierSubst p a 0) g * X a ^ m) = 0 := by
  classical
  rw [X_pow_eq, coeff_mul_monomial]
  split_ifs with hK
  · rw [coeff_comp_artinSchreierSubst_zero_of_forall_ne g _ (fun d hd => h d (eq_updateMulAdd_of_sub_eq hK hd.symm)), zero_mul]
  · rfl

variable (p a) in
noncomputable def sumCompMulXPow (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (G : Fin p → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P :=
  ∑ m : Fin p, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (G m) * X a ^ (m : ℕ)

variable (p a) in
noncomputable def residueComponent (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (m : Fin p) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun J => coeff (updateMulAdd p a m J) f

lemma coeff_residueComponent (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (m : Fin p) (J : Fin j →₀ ℕ) :
    coeff J (residueComponent p a f m) = coeff (updateMulAdd p a m J) f := rfl

lemma coeff_updateMulAdd_sumCompMulXPow (G : Fin p → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (m : Fin p) (J : Fin j →₀ ℕ) :
    coeff (updateMulAdd p a m J) (sumCompMulXPow p a (artinSchreierSubst p a 0) G) = coeff J (G m) := by
  rw [sumCompMulXPow, map_sum, Finset.sum_eq_single m]
  · exact coeff_updateMulAdd_comp_mul_X_pow _ _ _
  · intro m' _ hm'
    exact coeff_comp_mul_X_pow_of_forall_ne _ _ _ fun J' h => hm' (Fin.ext (eq_and_eq_of_updateMulAdd_eq hp.out.pos m.2 m'.2 h).1.symm)
  · simp

lemma residueComponent_sumCompMulXPow_artinSchreierSubst_zero (G : Fin p → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (m : Fin p) : residueComponent p a (sumCompMulXPow p a (artinSchreierSubst p a 0) G) m = G m := by
  ext J; rw [coeff_residueComponent, coeff_updateMulAdd_sumCompMulXPow]

lemma sumCompMulXPow_artinSchreierSubst_zero_residueComponent (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : sumCompMulXPow p a (artinSchreierSubst p a 0) (residueComponent p a f) = f := by
  ext K
  have hm : K a % p < p := Nat.mod_lt _ hp.out.pos
  have := coeff_updateMulAdd_sumCompMulXPow (a := a) (residueComponent p a f) ⟨K a % p, hm⟩ (updateDiv p a K)
  have e : updateMulAdd p a ((⟨K a % p, hm⟩ : Fin p) : ℕ) (updateDiv p a K) = K := updateMulAdd_updateDiv K
  rw [e] at this
  rw [this, coeff_residueComponent, e]

lemma hasBoundedCoeffs_residueComponent {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (m : Fin p) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (residueComponent p a f m) :=
  ⟨Desingularization.NonarchimedeanAnalysis.supNorm f, fun J => by rw [coeff_residueComponent]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf _⟩

lemma supNorm_residueComponent_le {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (m : Fin p) : Desingularization.NonarchimedeanAnalysis.supNorm (residueComponent p a f m) ≤ Desingularization.NonarchimedeanAnalysis.supNorm f :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f) fun J => by rw [coeff_residueComponent]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf _

lemma hasBoundedCoeffs_sumCompMulXPow {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 τ) {G : Fin p → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hG : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (G m)) :
    Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (sumCompMulXPow p a τ G) :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun m _ =>
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hτ le_rfl zero_le_one (hG m)) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X a) _)

lemma supNorm_sumCompMulXPow_le {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 τ) {G : Fin p → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hG : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (G m))
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (G m) ≤ M) : Desingularization.NonarchimedeanAnalysis.supNorm (sumCompMulXPow p a τ G) ≤ M := by
  classical
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le hM0 fun K => ?_
  rw [sumCompMulXPow, map_sum]
  refine norm_sum_le_of_forall_norm_le _ _ hM0 fun m _ => ?_
  have h1 : ∀ I, ‖coeff I (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (G m))‖ ≤ M := fun I =>
    (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hτ le_rfl zero_le_one (hG m)) I).trans
      ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_comp_le hτ le_rfl zero_le_one (hG m)).trans (hM m))
  simpa using Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_mul_le hM0 zero_le_one h1 (hasIntegralCoeffs_pow (hasIntegralCoeffs_X a) _) K

lemma supNorm_le_supNorm_sumCompMulXPow_artinSchreierSubst_zero {G : Fin p → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hG : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (G m)) (m : Fin p) :
    Desingularization.NonarchimedeanAnalysis.supNorm (G m) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (sumCompMulXPow p a (artinSchreierSubst p a 0) G) := by
  conv_lhs => rw [← residueComponent_sumCompMulXPow_artinSchreierSubst_zero (a := a) G m]
  exact supNorm_residueComponent_le (hasBoundedCoeffs_sumCompMulXPow isAdmissibleSubst_artinSchreierSubst_zero hG) m

lemma coeffClose_artinSchreierSubst {π : P} (m : Fin j) :
    CoeffClose (‖π‖ ^ (p - 1)) (artinSchreierSubst p a π m) (artinSchreierSubst p a 0 m) := by
  classical
  intro I
  by_cases h : m = a
  · subst h
    rw [artinSchreierSubst_self, artinSchreierSubst_zero_self, sub_sub_cancel_left, map_neg, norm_neg, coeff_C_mul, norm_mul,
      norm_pow]
    exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) (hasIntegralCoeffs_X m I)
  · rw [artinSchreierSubst_of_ne p π h, artinSchreierSubst_of_ne p 0 h, sub_self, map_zero, norm_zero]
    exact pow_nonneg (norm_nonneg _) _

end

end Desingularization.LogResolution.FiberSystems.ArtinSchreierTower

end ArtinSchreierResidueComponent

section ArtinSchreierDecomposition

open scoped NNReal Topology
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Filter

universe u
namespace Desingularization.LogResolution.FiberSystems.ArtinSchreierTower

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {p : ℕ}
  [hp : Fact p.Prime] {a : Fin j} {π : P}

lemma norm_coeff_sumCompMulXPow_sub_le (hπ : ‖π‖ ≤ 1) {G : Fin p → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hG : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (G m)) {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (G m) ≤ M) (K : Fin j →₀ ℕ) :
    ‖coeff K (sumCompMulXPow p a (artinSchreierSubst p a π) G - sumCompMulXPow p a (artinSchreierSubst p a 0) G)‖ ≤ ‖π‖ ^ (p - 1) * M := by
  classical
  have hε0 : 0 ≤ ‖π‖ ^ (p - 1) := pow_nonneg (norm_nonneg _) _
  rw [sumCompMulXPow, sumCompMulXPow, ← Finset.sum_sub_distrib, map_sum]
  refine norm_sum_le_of_forall_norm_le _ _ (mul_nonneg hε0 hM0) fun m _ => ?_
  rw [← sub_mul]
  have h1 : ∀ I, ‖coeff I (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (artinSchreierSubst p a π) (G m) - Desingularization.NonarchimedeanAnalysis.Polydisc.comp (artinSchreierSubst p a 0) (G m))‖ ≤ ‖π‖ ^ (p - 1) * M :=
    fun I => (norm_coeff_comp_sub_le_of_coeffClose hε0 (isAdmissibleSubst_artinSchreierSubst p hp.out.one_lt.le a hπ) (isAdmissibleSubst_artinSchreierSubst_zero (p := p) (a := a))
      (fun m' => coeffClose_artinSchreierSubst (p := p) (a := a) m') (hG m) I).trans
      (mul_le_mul_of_nonneg_left (hM m) hε0)
  simpa using Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_mul_le (mul_nonneg hε0 hM0) zero_le_one h1 (hasIntegralCoeffs_pow (hasIntegralCoeffs_X a) _) K

lemma norm_pow_pred_lt_one (hπ : ‖π‖ < 1) : ‖π‖ ^ (p - 1) < 1 :=
  pow_lt_one₀ (norm_nonneg _) hπ (by have := hp.out.two_le; omega)

theorem supNorm_le_supNorm_sumCompMulXPow (hπ : ‖π‖ < 1) {G : Fin p → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hG : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (G m)) (m : Fin p) :
    Desingularization.NonarchimedeanAnalysis.supNorm (G m) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (sumCompMulXPow p a (artinSchreierSubst p a π) G) := by
  set M := Desingularization.NonarchimedeanAnalysis.supNorm (sumCompMulXPow p a (artinSchreierSubst p a 0) G)
  have hM : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (G m) ≤ M := fun m => supNorm_le_supNorm_sumCompMulXPow_artinSchreierSubst_zero hG m
  have hM0 : 0 ≤ M := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _
  have hA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 (artinSchreierSubst p a π) := isAdmissibleSubst_artinSchreierSubst p hp.out.one_lt.le a hπ.le
  have hb1 := hasBoundedCoeffs_sumCompMulXPow (a := a) hA hG
  have hb0 := hasBoundedCoeffs_sumCompMulXPow (a := a) (isAdmissibleSubst_artinSchreierSubst_zero (p := p) (a := a)) hG
  have hd : Desingularization.NonarchimedeanAnalysis.supNorm (sumCompMulXPow p a (artinSchreierSubst p a π) G - sumCompMulXPow p a (artinSchreierSubst p a 0) G) ≤ ‖π‖ ^ (p - 1) * M :=
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (mul_nonneg (pow_nonneg (norm_nonneg _) _) hM0) (norm_coeff_sumCompMulXPow_sub_le hπ.le hG hM0 hM)
  have e : sumCompMulXPow p a (artinSchreierSubst p a 0) G
      = sumCompMulXPow p a (artinSchreierSubst p a π) G - (sumCompMulXPow p a (artinSchreierSubst p a π) G - sumCompMulXPow p a (artinSchreierSubst p a 0) G) := by
    ring
  have h2 : M ≤ max (Desingularization.NonarchimedeanAnalysis.supNorm (sumCompMulXPow p a (artinSchreierSubst p a π) G)) (‖π‖ ^ (p - 1) * M) := by
    calc M = Desingularization.NonarchimedeanAnalysis.supNorm (sumCompMulXPow p a (artinSchreierSubst p a π) G - (sumCompMulXPow p a (artinSchreierSubst p a π) G - sumCompMulXPow p a (artinSchreierSubst p a 0) G)) := by
            rw [← e]
      _ ≤ _ := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_sub_le hb1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hb1 hb0)).trans (max_le_max le_rfl hd)
  refine (hM m).trans ?_
  rcases le_max_iff.1 h2 with h | h
  · exact h
  · have : M ≤ 0 := by
      have h3 := norm_pow_pred_lt_one (p := p) hπ
      nlinarith
    exact this.trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)

lemma sumCompMulXPow_add {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 τ) {G H : Fin p → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hG : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (G m))
    (hH : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (H m)) : sumCompMulXPow p a τ (G + H) = sumCompMulXPow p a τ G + sumCompMulXPow p a τ H := by
  simp only [sumCompMulXPow, Pi.add_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add hτ le_rfl zero_lt_one (hG _) (hH _), add_mul,
    Finset.sum_add_distrib]

lemma sumCompMulXPow_neg {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 τ) {G : Fin p → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hG : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (G m)) :
    sumCompMulXPow p a τ (-G) = -sumCompMulXPow p a τ G := by
  have h0 : sumCompMulXPow p a τ (G + -G) = 0 := by
    simp [sumCompMulXPow, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_zero]
  rw [sumCompMulXPow_add (H := -G) hτ hG (fun m => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_neg (hG m))] at h0
  exact (neg_eq_of_add_eq_zero_right h0).symm

lemma sumCompMulXPow_sub {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 τ) {G H : Fin p → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hG : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (G m))
    (hH : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (H m)) : sumCompMulXPow p a τ (G - H) = sumCompMulXPow p a τ G - sumCompMulXPow p a τ H := by
  rw [sub_eq_add_neg, sumCompMulXPow_add (H := -H) hτ hG (fun m => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_neg (hH m)), sumCompMulXPow_neg hτ hH,
    ← sub_eq_add_neg]

lemma sumCompMulXPow_zero {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} : sumCompMulXPow p a τ (0 : Fin p → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0 := by
  simp [sumCompMulXPow, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_zero]

lemma summable_of_norm_le_geometric {t : ℕ → P} {ε S : ℝ} (hε0 : 0 ≤ ε) (hε : ε < 1)
    (h : ∀ n, ‖t n‖ ≤ ε ^ n * S) : Summable t := by
  apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
  rw [Nat.cofinite_eq_atTop]
  apply squeeze_zero_norm h
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hε0 hε).mul_const S

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {p : ℕ}
  [hp : Fact p.Prime] {a : Fin j} {π : P}

theorem exists_sumCompMulXPow_eq (hπ : ‖π‖ < 1) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    ∃ G : Fin p → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, (∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (G m)) ∧ sumCompMulXPow p a (artinSchreierSubst p a π) G = f := by
  classical
  set ε : ℝ := ‖π‖ ^ (p - 1) with hεdef
  have hε0 : 0 ≤ ε := pow_nonneg (norm_nonneg _) _
  have hε1 : ε < 1 := norm_pow_pred_lt_one hπ
  have hA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 (artinSchreierSubst p a π) := isAdmissibleSubst_artinSchreierSubst p hp.out.one_lt.le a hπ.le
  have hA0 : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 (artinSchreierSubst p a (0 : P)) := isAdmissibleSubst_artinSchreierSubst_zero (p := p) (a := a)
  set S := Desingularization.NonarchimedeanAnalysis.supNorm f with hSdef
  have hS0 : 0 ≤ S := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg f
  set T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun g => g - sumCompMulXPow p a (artinSchreierSubst p a π) (residueComponent p a g) with hT
  set fs : ℕ → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun n => T^[n] f with hfs
  have fs_succ : ∀ n, fs (n + 1) = fs n - sumCompMulXPow p a (artinSchreierSubst p a π) (residueComponent p a (fs n)) := fun n =>
    Function.iterate_succ_apply' T n f
  have fs_bd : ∀ n, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (fs n) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (fs n) ≤ ε ^ n * S := by
    intro n
    induction n with
    | zero => exact ⟨hf, by simp [hfs, hSdef]⟩
    | succ n ih =>
      obtain ⟨hb, hs⟩ := ih
      have hG := hasBoundedCoeffs_residueComponent (a := a) (p := p) hb
      have e : fs (n + 1)
          = -(sumCompMulXPow p a (artinSchreierSubst p a π) (residueComponent p a (fs n)) - sumCompMulXPow p a (artinSchreierSubst p a 0) (residueComponent p a (fs n))) := by
        rw [fs_succ]; nth_rewrite 1 [← sumCompMulXPow_artinSchreierSubst_zero_residueComponent (p := p) (a := a) (fs n)]; ring
      refine ⟨by rw [e]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_neg (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hasBoundedCoeffs_sumCompMulXPow hA hG) (hasBoundedCoeffs_sumCompMulXPow hA0 hG)), ?_⟩
      refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (by positivity) fun K => ?_
      rw [e, map_neg, norm_neg]
      refine (norm_coeff_sumCompMulXPow_sub_le hπ.le hG (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) (supNorm_residueComponent_le hb) K).trans ?_
      calc ε * Desingularization.NonarchimedeanAnalysis.supNorm (fs n) ≤ ε * (ε ^ n * S) := mul_le_mul_of_nonneg_left hs hε0
        _ = ε ^ (n + 1) * S := by ring
  have Gs_bd : ∀ n m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (residueComponent p a (fs n) m) ∧ ∀ J, ‖coeff J (residueComponent p a (fs n) m)‖ ≤ ε ^ n * S :=
    fun n m => ⟨hasBoundedCoeffs_residueComponent (fs_bd n).1 m, fun J =>
      (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hasBoundedCoeffs_residueComponent (fs_bd n).1 m) J).trans ((supNorm_residueComponent_le (fs_bd n).1 m).trans (fs_bd n).2)⟩
  have hsum : ∀ m J, Summable fun n => coeff J (residueComponent p a (fs n) m) := fun m J =>
    summable_of_norm_le_geometric hε0 hε1 fun n => (Gs_bd n m).2 J
  set G : Fin p → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun m => fun J => ∑' n, coeff J (residueComponent p a (fs n) m) with hGdef
  have coeff_G : ∀ m J, coeff J (G m) = ∑' n, coeff J (residueComponent p a (fs n) m) := fun _ _ => rfl
  have hpow : ∀ n, ε ^ n * S ≤ S := fun n => mul_le_of_le_one_left hS0 (pow_le_one₀ hε0 hε1.le)
  have hGb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (G m) := fun m => ⟨S, fun J => by
    rw [coeff_G]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le hS0 fun n => ((Gs_bd n m).2 J).trans (hpow n)⟩
  set SN : ℕ → Fin p → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun N m => ∑ n ∈ Finset.range N, residueComponent p a (fs n) m with hSN
  have SN_bd : ∀ N m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (SN N m) := fun N m => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun n _ => (Gs_bd n m).1
  have tail : ∀ N m J, ‖coeff J (G m - SN N m)‖ ≤ ε ^ N * S := by
    intro N m J
    rw [map_sub, map_sum, coeff_G, ← (hsum m J).sum_add_tsum_nat_add N, add_sub_cancel_left]
    refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (by positivity) fun n => ((Gs_bd (n + N) m).2 J).trans ?_
    exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hε0 hε1.le (by omega)) hS0
  have TSN : ∀ N, sumCompMulXPow p a (artinSchreierSubst p a π) (SN N) = f - fs N := by
    intro N
    induction N with
    | zero =>
      have : SN 0 = 0 := by funext m; simp [hSN]
      rw [this, sumCompMulXPow_zero]; simp [hfs]
    | succ N ih =>
      have : SN (N + 1) = SN N + residueComponent p a (fs N) := by funext m; simp [hSN, Finset.sum_range_succ]
      rw [this, sumCompMulXPow_add hA (SN_bd N) (Gs_bd N · |>.1), ih, fs_succ]; ring
  refine ⟨G, hGb, ?_⟩
  have key : ∀ N K, ‖coeff K (sumCompMulXPow p a (artinSchreierSubst p a π) G - f)‖ ≤ S * ε ^ N := by
    intro N K
    have hdiff : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (G m - SN N m) := fun m => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hGb m) (SN_bd N m)
    have e : sumCompMulXPow p a (artinSchreierSubst p a π) G - f = sumCompMulXPow p a (artinSchreierSubst p a π) (G - SN N) - fs N := by
      rw [sumCompMulXPow_sub hA hGb (SN_bd N), TSN]; ring
    rw [e, map_sub]
    have h1 : Desingularization.NonarchimedeanAnalysis.supNorm (sumCompMulXPow p a (artinSchreierSubst p a π) (G - SN N)) ≤ ε ^ N * S :=
      supNorm_sumCompMulXPow_le hA hdiff (by positivity) fun m => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (by positivity) (tail N m)
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [mul_comm]; exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hasBoundedCoeffs_sumCompMulXPow hA hdiff) K).trans h1
    · rw [norm_neg, mul_comm]; exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (fs_bd N).1 K).trans (fs_bd N).2
  refine sub_eq_zero.1 (MvPowerSeries.ext fun K => ?_)
  rw [map_zero]
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_norm_le_mul_pow hε0 hε1 fun N => key N K

end

end Desingularization.LogResolution.FiberSystems.ArtinSchreierTower

end ArtinSchreierDecomposition

section PullbackOrthonormalBasis

open scoped NNReal Topology
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Filter

universe u
namespace Desingularization.LogResolution.FiberSystems.ArtinSchreierTower

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

lemma isAdmissibleSubst_of_isAutFixingOrigin {v : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hv : IsAutFixingOrigin v) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 v :=
  isAdmissibleSubst_zero_iff.2 fun m => ⟨(hv.1.1 m).1, hv.2 m⟩

lemma exists_inverse_of_isAutFixingOrigin {v : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hv : IsAutFixingOrigin v) : ∃ u : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 u ∧
    (∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp v (u m) = X m) ∧ ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp u (v m) = X m := by
  obtain ⟨σ', hσ, h1, h2⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_inverse_of_isPolydiscAutomorphism hv.1
  have h0 : ∀ m, constantCoeff (σ' m) = 0 := fun m => by
    have := constantCoeff_comp (isAdmissibleSubst_of_isAutFixingOrigin hv) (f := σ' m) (HasIntegralCoeffs.hasBoundedCoeffs (hσ.1 m).1)
    rw [h1, constantCoeff_X] at this
    exact this.symm
  exact ⟨σ', isAdmissibleSubst_zero_iff.2 fun m => ⟨(hσ.1 m).1, h0 m⟩, h1, h2⟩

lemma hasIntegralCoeffs_comp {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 τ) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f) := fun I => by
  simpa using Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isCoeffBoundedPow_comp hτ le_rfl zero_le_one zero_le_one (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isCoeffBoundedPow_exponent_zero_of_norm_coeff_le (ρ := 0) hf) I

lemma comp_sum {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 τ) {ι : Type*} (s : Finset ι) (F : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    (hF : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (F i)) : Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (∑ i ∈ s, F i) = ∑ i ∈ s, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_zero]
  | insert b s hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb,
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add hτ le_rfl zero_lt_one (hF b) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun i _ => hF i), ih]

lemma comp_pow {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 τ) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (n : ℕ) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (f ^ n) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f ^ n := by
  induction n with
  | zero => simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_one]
  | succ n ih => rw [pow_succ, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_mul hτ le_rfl zero_lt_one (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow hf n) hf, ih, pow_succ]

lemma comp_sub {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 τ) {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (f - g) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ f - Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ g := by
  have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add hτ le_rfl zero_lt_one (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hf hg) hg
  rw [sub_add_cancel] at this
  rw [this]
  ring

lemma comp_comp {w u : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hw : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 w) (hu : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 u) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp w (u m)) f = Desingularization.NonarchimedeanAnalysis.Polydisc.comp w (Desingularization.NonarchimedeanAnalysis.Polydisc.comp u f) :=
  (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp hw hu le_rfl zero_lt_one hf).symm

lemma isAdmissibleSubst_comp {w u : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hw : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 w) (hu : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 u) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp w (u m) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_comp hw hu le_rfl zero_le_one

def IsPullbackIsometry (w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Prop := ∀ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g → Desingularization.NonarchimedeanAnalysis.supNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.comp w g) = Desingularization.NonarchimedeanAnalysis.supNorm g

lemma isPullbackIsometry_comp {w u : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hw : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 w) (hu : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 u) (h1 : IsPullbackIsometry w) (h2 : IsPullbackIsometry u) :
    IsPullbackIsometry fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp w (u m) := fun g hg => by
  rw [comp_comp hw hu hg, h1 _ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hu le_rfl zero_le_one hg), h2 g hg]

lemma isPullbackIsometry_of_isAutFixingOrigin {v : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hv : IsAutFixingOrigin v) : IsPullbackIsometry v := fun g hg => by
  obtain ⟨u, hu, _, h2⟩ := exists_inverse_of_isAutFixingOrigin hv
  refine le_antisymm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_comp_le (isAdmissibleSubst_of_isAutFixingOrigin hv) le_rfl zero_le_one hg) ?_
  have e : Desingularization.NonarchimedeanAnalysis.Polydisc.comp u (Desingularization.NonarchimedeanAnalysis.Polydisc.comp v g) = g := by
    rw [← comp_comp hu (isAdmissibleSubst_of_isAutFixingOrigin hv) hg, funext h2, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self]
  conv_lhs => rw [← e]
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_comp_le hu le_rfl zero_le_one (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp (isAdmissibleSubst_of_isAutFixingOrigin hv) le_rfl zero_le_one hg)

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

def IsPullbackOrthonormalBasis (w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) {ι : Type} [Fintype ι] (bas : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Prop :=
  (∀ i, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (bas i)) ∧
  (∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → ∃ c : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, (∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c i)) ∧ f = ∑ i, Desingularization.NonarchimedeanAnalysis.Polydisc.comp w (c i) * bas i) ∧
  ∀ c : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, (∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c i)) → ∀ i, Desingularization.NonarchimedeanAnalysis.supNorm (c i) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ i', Desingularization.NonarchimedeanAnalysis.Polydisc.comp w (c i') * bas i')

lemma isPullbackOrthonormalBasis_reindex {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {ι ι' : Type} [Fintype ι] [Fintype ι'] (e : ι ≃ ι')
    {bas : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : IsPullbackOrthonormalBasis w bas) : IsPullbackOrthonormalBasis w (bas ∘ e.symm) := by
  refine ⟨fun i => h.1 _, fun f hf => ?_, fun c hc i => ?_⟩
  · obtain ⟨c, hc, rfl⟩ := h.2.1 f hf
    refine ⟨c ∘ e.symm, fun i => hc _, ?_⟩
    exact (Equiv.sum_comp e.symm (fun i => Desingularization.NonarchimedeanAnalysis.Polydisc.comp w (c i) * bas i)).symm
  · have := h.2.2 (c ∘ e) (fun i => hc _) (e.symm i)
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
    refine this.trans (le_of_eq ?_)
    rw [← Equiv.sum_comp e (fun i' => Desingularization.NonarchimedeanAnalysis.Polydisc.comp w (c i') * (bas ∘ e.symm) i')]
    simp

lemma isPullbackOrthonormalBasis_comp {w u : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hw : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 w) (hu : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 u) {ι ι' : Type} [Fintype ι]
    [Fintype ι'] {b : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {b' : ι' → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h1 : IsPullbackOrthonormalBasis w b) (h2 : IsPullbackOrthonormalBasis u b') :
    IsPullbackOrthonormalBasis (fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp w (u m)) (fun k : ι × ι' => Desingularization.NonarchimedeanAnalysis.Polydisc.comp w (b' k.2) * b k.1) := by
  classical
  have hb' : ∀ i', Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (b' i') := fun i' => HasIntegralCoeffs.hasBoundedCoeffs (h2.1 i')
  have expand : ∀ c : ι × ι' → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, (∀ k, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c k)) →
      ∑ k : ι × ι', Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => Desingularization.NonarchimedeanAnalysis.Polydisc.comp w (u m)) (c k) * (Desingularization.NonarchimedeanAnalysis.Polydisc.comp w (b' k.2) * b k.1) =
        ∑ i, Desingularization.NonarchimedeanAnalysis.Polydisc.comp w (∑ i', Desingularization.NonarchimedeanAnalysis.Polydisc.comp u (c (i, i')) * b' i') * b i := by
    intro c hc
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hbd : ∀ i', Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.comp u (c (i, i')) * b' i') := fun i' =>
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hu le_rfl zero_le_one (hc _)) (hb' i')
    rw [comp_sum hw _ _ hbd, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_mul hw le_rfl zero_lt_one (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hu le_rfl zero_le_one (hc _)) (hb' i'),
      comp_comp hw hu (hc _)]
    ring
  refine ⟨fun k => hasIntegralCoeffs_mul (hasIntegralCoeffs_comp hw (h2.1 _)) (h1.1 _), fun f hf => ?_, fun c hc k => ?_⟩
  · obtain ⟨c, hc, rfl⟩ := h1.2.1 f hf
    choose c' hc' hce using fun i => h2.2.1 (c i) (hc i)
    refine ⟨fun k => c' k.1 k.2, fun k => hc' _ _, ?_⟩
    rw [expand _ (fun k => hc' _ _)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hce i]
  · rw [expand c hc]
    have hC : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ i', Desingularization.NonarchimedeanAnalysis.Polydisc.comp u (c (i, i')) * b' i') := fun i =>
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun i' _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hu le_rfl zero_le_one (hc _)) (hb' i')
    exact (h2.2.2 (fun i' => c (k.1, i')) (fun i' => hc _) k.2).trans
      (h1.2.2 (fun i => ∑ i', Desingularization.NonarchimedeanAnalysis.Polydisc.comp u (c (i, i')) * b' i') hC k.1)

lemma isPullbackOrthonormalBasis_one_of_isAutFixingOrigin {v : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hv : IsAutFixingOrigin v) : IsPullbackOrthonormalBasis v (fun _ : Unit => (1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) := by
  obtain ⟨u, hu, h1, h2⟩ := exists_inverse_of_isAutFixingOrigin hv
  refine ⟨fun _ => hasIntegralCoeffs_one, fun f hf => ⟨fun _ => Desingularization.NonarchimedeanAnalysis.Polydisc.comp u f, fun _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hu le_rfl zero_le_one hf, ?_⟩,
    fun c hc i => ?_⟩
  · simp only [Finset.univ_unique, Finset.sum_singleton, mul_one]
    rw [← comp_comp (isAdmissibleSubst_of_isAutFixingOrigin hv) hu hf, funext h1, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self]
  · simp only [Finset.univ_unique, Finset.sum_singleton, mul_one]
    exact (isPullbackIsometry_of_isAutFixingOrigin hv (c i) (hc i)).ge.trans (le_of_eq (by rfl))

end

end Desingularization.LogResolution.FiberSystems.ArtinSchreierTower

end PullbackOrthonormalBasis
