module

public import Desingularization.LogResolution.ContractionFlows.InfiniteZeroSet

@[expose] public section

section BoundedDegreePolynomial

open Filter Polynomial
open scoped Topology

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.LineSubstitution
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

noncomputable def powModCoeff (F : Polynomial P) : ℕ → ℕ → Polynomial P
  | 0, a => if a = 0 then 1 else 0
  | n + 1, a => (if a = 0 then 0 else powModCoeff F n (a - 1)) + powModCoeff F n (F.natDegree - 1) *
      ((if a = 0 then Polynomial.C F.leadingCoeff⁻¹ * X else 0) - Polynomial.C (F.leadingCoeff⁻¹ * F.coeff a))

lemma pow_eq_sum_eval_powModCoeff_mul_pow (F : Polynomial P) {e' : ℕ} (he : F.natDegree = e' + 1) (n : ℕ) (t : P) :
    t ^ n = ∑ a ∈ Finset.range (e' + 1), (powModCoeff F n a).eval (F.eval t) * t ^ a := by
  have hlc : F.leadingCoeff ≠ 0 := by
    intro h; rw [leadingCoeff_eq_zero] at h; rw [h, natDegree_zero] at he; omega
  set b := F.eval t with hbdef
  have hb : b = ∑ a ∈ Finset.range (e' + 1), F.coeff a * t ^ a + F.leadingCoeff * t ^ (e' + 1) := by
    rw [hbdef, eval_eq_sum_range, he, Finset.sum_range_succ, leadingCoeff, he]
  have key : ∑ a ∈ Finset.range (e' + 1),
      ((if a = 0 then Polynomial.C F.leadingCoeff⁻¹ * X else 0) - Polynomial.C (F.leadingCoeff⁻¹ * F.coeff a)).eval b * t ^ a
      = t ^ (e' + 1) := by
    simp only [eval_sub, eval_C, apply_ite (eval b), eval_mul, eval_X, eval_zero, sub_mul,
      Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single 0 (fun a _ ha => by rw [if_neg ha, zero_mul])
      (fun h => absurd (Finset.mem_range.2 (Nat.succ_pos _)) h), if_pos rfl, pow_zero, mul_one, hb]
    simp only [mul_assoc, ← Finset.mul_sum]
    field_simp
    ring
  induction n with
  | zero =>
    rw [Finset.sum_eq_single 0 (fun a _ ha => by simp [powModCoeff, ha])
      (fun h => absurd (Finset.mem_range.2 (Nat.succ_pos _)) h)]
    simp [powModCoeff]
  | succ n ih =>
    have he1 : F.natDegree - 1 = e' := by omega
    have hS1 : ∑ a ∈ Finset.range (e' + 1), (if a = 0 then 0 else powModCoeff F n (a - 1)).eval b * t ^ a =
        ∑ a ∈ Finset.range e', (powModCoeff F n a).eval b * t ^ (a + 1) := by
      rw [Finset.sum_range_succ']; simp
    have hS2 : ∑ a ∈ Finset.range (e' + 1), (powModCoeff F n (F.natDegree - 1) *
        ((if a = 0 then Polynomial.C F.leadingCoeff⁻¹ * X else 0) -
          Polynomial.C (F.leadingCoeff⁻¹ * F.coeff a))).eval b * t ^ a =
        (powModCoeff F n e').eval b * t ^ (e' + 1) := by
      rw [he1, ← key, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by rw [eval_mul]; ring
    simp only [powModCoeff, eval_add, add_mul, Finset.sum_add_distrib]
    rw [hS1, hS2, pow_succ, ih, Finset.sum_mul, Finset.sum_range_succ]
    congr 1
    · exact Finset.sum_congr rfl fun a _ => by ring
    · ring

def CoeffNormLeOneDegreeLe (n : ℕ) (p : Polynomial P) : Prop := ∀ j, ‖p.coeff j‖ ≤ 1 ∧ (n < j → p.coeff j = 0)

lemma coeffNormLeOneDegreeLe_add {n : ℕ} {p p' : Polynomial P} (hp : CoeffNormLeOneDegreeLe n p) (hp' : CoeffNormLeOneDegreeLe n p') : CoeffNormLeOneDegreeLe n (p + p') := fun j =>
  ⟨by rw [coeff_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hp j).1 (hp' j).1),
   fun h => by rw [coeff_add, (hp j).2 h, (hp' j).2 h, add_zero]⟩

lemma coeffNormLeOneDegreeLe_mono {n n' : ℕ} {p : Polynomial P} (hp : CoeffNormLeOneDegreeLe n p) (h : n ≤ n') : CoeffNormLeOneDegreeLe n' p := fun j =>
  ⟨(hp j).1, fun hj => (hp j).2 (by omega)⟩

lemma coeffNormLeOneDegreeLe_mul {n k : ℕ} {p c : Polynomial P} (hp : CoeffNormLeOneDegreeLe n p) (hc : CoeffNormLeOneDegreeLe k c) : CoeffNormLeOneDegreeLe (n + k) (p * c) := fun j => by
  rw [coeff_mul]
  refine ⟨IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun x _ => ?_, fun hj => ?_⟩
  · rw [norm_mul]; exact mul_le_one₀ (hp x.1).1 (norm_nonneg _) (hc x.2).1
  · refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    by_cases h1 : n < x.1
    · rw [(hp x.1).2 h1, zero_mul]
    · rw [(hc x.2).2 (by omega), mul_zero]

lemma coeffNormLeOneDegreeLe_zero (n : ℕ) : CoeffNormLeOneDegreeLe n (0 : Polynomial P) := fun j => by simp

lemma coeffNormLeOneDegreeLe_C {c : P} (hc : ‖c‖ ≤ 1) (n : ℕ) : CoeffNormLeOneDegreeLe n (Polynomial.C c) := fun j => by
  rw [coeff_C]; split_ifs with h
  · exact ⟨hc, fun hj => by omega⟩
  · simp

lemma coeffNormLeOneDegreeLe_X : CoeffNormLeOneDegreeLe 1 (X : Polynomial P) := fun j => by
  rw [coeff_X]; split_ifs with h
  · subst h; simp
  · simp

lemma coeffNormLeOneDegreeLe_powModCoeff (F : Polynomial P) (hlc : ‖F.leadingCoeff‖ = 1) (hc : ∀ j, ‖F.coeff j‖ ≤ 1) :
    ∀ n a, CoeffNormLeOneDegreeLe n (powModCoeff F n a) := by
  have hinv : ‖F.leadingCoeff⁻¹‖ = 1 := by rw [norm_inv, hlc, inv_one]
  intro n
  induction n with
  | zero =>
    intro a; simp only [powModCoeff]; split_ifs
    · simpa using coeffNormLeOneDegreeLe_C (P := P) (c := 1) (by simp) 0
    · exact coeffNormLeOneDegreeLe_zero 0
  | succ n ih =>
    intro a; simp only [powModCoeff]
    refine coeffNormLeOneDegreeLe_add ?_ ?_
    · split_ifs
      · exact coeffNormLeOneDegreeLe_zero _
      · exact coeffNormLeOneDegreeLe_mono (ih _) (Nat.le_succ n)
    · refine coeffNormLeOneDegreeLe_mul (ih _) ?_
      refine fun j => ?_
      have h1 : CoeffNormLeOneDegreeLe 1 ((if a = 0 then Polynomial.C F.leadingCoeff⁻¹ * X else 0) - Polynomial.C (F.leadingCoeff⁻¹ * F.coeff a)) := by
        rw [sub_eq_add_neg, ← Polynomial.C_neg]
        refine coeffNormLeOneDegreeLe_add ?_ (coeffNormLeOneDegreeLe_C (by rw [norm_neg, norm_mul, hinv, one_mul]; exact hc a) 1)
        split_ifs
        · simpa using coeffNormLeOneDegreeLe_mul (coeffNormLeOneDegreeLe_C (n := 0) hinv.le) coeffNormLeOneDegreeLe_X
        · exact coeffNormLeOneDegreeLe_zero 1
      exact h1 j

lemma norm_eval_le_one_of_coeffNormLeOneDegreeLe {p : Polynomial P} {n : ℕ} (hp : CoeffNormLeOneDegreeLe n p) {b : P} (hb : ‖b‖ ≤ 1) :
    ‖p.eval b‖ ≤ 1 := by
  rw [eval_eq_sum_range]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
  rw [norm_mul, norm_pow]; exact mul_le_one₀ (hp i).1 (by positivity) (pow_le_one₀ (norm_nonneg _) hb)

end

end Desingularization.LogResolution.ArtinSchreierFlows.LineSubstitution

end BoundedDegreePolynomial

section SeriesDivision

open Filter Polynomial
open scoped Topology

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.LineSubstitution
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

noncomputable def divisionQuotient (F : Polynomial P) (u : PowerSeries P) (a : ℕ) : PowerSeries P :=
  PowerSeries.mk fun j => ∑' n, PowerSeries.coeff n u * (powModCoeff F n a).coeff j

lemma coeff_divisionQuotient (F : Polynomial P) (u : PowerSeries P) (a j : ℕ) :
    PowerSeries.coeff j (divisionQuotient F u a) = ∑' n, PowerSeries.coeff n u * (powModCoeff F n a).coeff j :=
  PowerSeries.coeff_mk _ _

variable {F : Polynomial P} (hqb : ∀ n a, CoeffNormLeOneDegreeLe n (powModCoeff F n a))
include hqb

lemma norm_coeff_divisionQuotient_le {u : PowerSeries P} {θ : ℝ} (hθ : 0 ≤ θ) (hu : ∀ n, ‖PowerSeries.coeff n u‖ ≤ θ)
    (a j : ℕ) : ‖PowerSeries.coeff j (divisionQuotient F u a)‖ ≤ θ := by
  rw [coeff_divisionQuotient]
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le hθ fun n => ?_
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (hqb n a j).1).trans (hu n)

lemma coeffTendstoZero_divisionQuotient {u : PowerSeries P} (hu : CoeffTendstoZero u) (a : ℕ) : CoeffTendstoZero (divisionQuotient F u a) := by
  rw [CoeffTendstoZero, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 (hu.eventually (ge_mem_nhds (half_pos hε)))
  refine ⟨N0, fun j hj => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), coeff_divisionQuotient]
  refine lt_of_le_of_lt (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (half_pos hε).le fun n => ?_) (half_lt_self hε)
  by_cases hn : n < j
  · rw [(hqb n a j).2 hn, mul_zero, norm_zero]
    exact (half_pos hε).le
  · rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hqb n a j).1).trans (hN0 n (by omega))

lemma evalPowerSeries_divisionQuotient {u : PowerSeries P} (hu : CoeffTendstoZero u) {b : P} (hb : ‖b‖ ≤ 1) (a : ℕ) :
    evalPowerSeries b (divisionQuotient F u a) = ∑' n, PowerSeries.coeff n u * (powModCoeff F n a).eval b := by
  set h : ℕ → ℕ → P := fun n j => PowerSeries.coeff n u * (powModCoeff F n a).coeff j * b ^ j with hh
  have e1 : evalPowerSeries b (divisionQuotient F u a) = ∑' j, ∑' n, h n j := by
    rw [evalPowerSeries]
    refine tsum_congr fun j => ?_
    rw [coeff_divisionQuotient, ← tsum_mul_right]
  have e2 : ∀ n, ∑' j, h n j = PowerSeries.coeff n u * (powModCoeff F n a).eval b := by
    intro n
    have hdeg : (powModCoeff F n a).natDegree < n + 1 := by
      rw [Nat.lt_succ_iff, natDegree_le_iff_coeff_eq_zero]
      intro j hj
      exact (hqb n a j).2 (by exact_mod_cast hj)
    rw [eval_eq_sum_range' hdeg, Finset.mul_sum, tsum_eq_sum (s := Finset.range (n + 1))]
    · exact Finset.sum_congr rfl fun j _ => by rw [hh]; ring
    · intro j hj
      rw [Finset.mem_range, not_lt] at hj
      rw [hh]
      simp only
      rw [(hqb n a j).2 (by omega), mul_zero, zero_mul]
  rw [e1, tsum_comm_of_finite_setOf_le_norm h, tsum_congr e2]
  intro ε hε
  refine Set.Finite.subset (Set.Finite.biUnion (finite_setOf_le_norm_coeff_of_coeffTendstoZero hu hε) fun n _ =>
    (Set.finite_singleton n).prod (Set.finite_Iic n)) ?_
  rintro ⟨n, j⟩ hx
  simp only [Set.mem_ofPred_eq] at hx
  have hq : (powModCoeff F n a).coeff j ≠ 0 := by
    intro h0
    rw [hh] at hx
    simp only [h0, mul_zero, zero_mul, norm_zero] at hx
    linarith
  have hjn : j ≤ n := by
    by_contra hc
    exact hq ((hqb n a j).2 (by omega))
  have hun : ε ≤ ‖PowerSeries.coeff n u‖ := by
    refine hx.trans ?_
    rw [hh]
    simp only [norm_mul, norm_pow]
    calc ‖PowerSeries.coeff n u‖ * ‖(powModCoeff F n a).coeff j‖ * ‖b‖ ^ j
        ≤ ‖PowerSeries.coeff n u‖ * 1 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left (hqb n a j).1
          (norm_nonneg _)) (pow_le_one₀ (norm_nonneg _) hb) (by positivity) (by positivity)
      _ = ‖PowerSeries.coeff n u‖ := by ring
  exact Set.mem_biUnion (x := n) hun ⟨rfl, hjn⟩

lemma evalPowerSeries_eq_sum_divisionQuotient {e' : ℕ} (he : F.natDegree = e' + 1) {u : PowerSeries P} (hu : CoeffTendstoZero u) {t : P}
    (ht : ‖t‖ ≤ 1) (hFt : ‖F.eval t‖ ≤ 1) :
    evalPowerSeries t u = ∑ a ∈ Finset.range (e' + 1), evalPowerSeries (F.eval t) (divisionQuotient F u a) * t ^ a := by
  have e1 : evalPowerSeries t u = ∑' n, ∑ a ∈ Finset.range (e' + 1),
      PowerSeries.coeff n u * (powModCoeff F n a).eval (F.eval t) * t ^ a := by
    rw [evalPowerSeries]
    refine tsum_congr fun n => ?_
    rw [pow_eq_sum_eval_powModCoeff_mul_pow F he n t, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [e1, Summable.tsum_finsetSum]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [evalPowerSeries_divisionQuotient hqb hu hFt, tsum_mul_right]
  · intro a _
    refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_of_finite_setOf_le_norm fun ε hε => (finite_setOf_le_norm_coeff_of_coeffTendstoZero hu hε).subset fun n hn => ?_
    simp only [Set.mem_ofPred_eq, norm_mul, norm_pow] at hn ⊢
    refine hn.trans ?_
    calc ‖PowerSeries.coeff n u‖ * ‖(powModCoeff F n a).eval (F.eval t)‖ * ‖t‖ ^ a
        ≤ ‖PowerSeries.coeff n u‖ * 1 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left
          (norm_eval_le_one_of_coeffNormLeOneDegreeLe (hqb n a) hFt) (norm_nonneg _)) (pow_le_one₀ (norm_nonneg _) ht)
          (by positivity) (by positivity)
      _ = ‖PowerSeries.coeff n u‖ := by ring

end

end Desingularization.LogResolution.ArtinSchreierFlows.LineSubstitution

end SeriesDivision

section LineSeries

open MvPowerSeries Filter
open scoped Topology

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.LineSubstitution
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {P : Type u} [NormedField P] [IsUltrametricDist P]

noncomputable def lineSubst : Option σ → PowerSeries P := fun o => o.elim PowerSeries.X fun _ => 0

lemma constantCoeffsZero_lineSubst : ConstantCoeffsZero (lineSubst (σ := σ) (P := P)) := fun o => by cases o <;> simp [lineSubst]

noncomputable def lineSeries (φ : σ → MvPowerSeries (Option σ) P) (m : σ) : PowerSeries P :=
  PowerSeries.mk fun e => coeff (Finsupp.single none e) (φ m)

lemma coeff_lineSeries (φ : σ → MvPowerSeries (Option σ) P) (m : σ) (e : ℕ) :
    PowerSeries.coeff e (lineSeries φ m) = coeff (Finsupp.single none e) (φ m) := PowerSeries.coeff_mk _ _

lemma coeff_subst_lineSubst (G : MvPowerSeries (Option σ) P) (e : ℕ) :
    PowerSeries.coeff e (subst (lineSubst (σ := σ)) G) = coeff (Finsupp.single none e) G := by
  classical
  rw [coeff_subst_eq_sum_of_subset constantCoeffsZero_lineSubst G e (insert (Finsupp.single none e) (multiIndicesDegreeLe (Option σ) e))
    (Finset.subset_insert _ _), Finset.sum_eq_single (Finsupp.single none e)]
  · rw [monomialOfFamily_single]; simp [lineSubst]
  · intro J _ hJ
    by_cases hs : ∃ s, J (some s) ≠ 0
    · obtain ⟨s, hs⟩ := hs
      have : monomialOfFamily (lineSubst (σ := σ) (P := P)) J = 0 := by
        rw [monomialOfFamily_eq_prod_pow]
        exact Finset.prod_eq_zero (i := some s) (Finsupp.mem_support_iff.2 hs) (by
          simp [lineSubst, zero_pow hs])
      rw [this, map_zero, mul_zero]
    · push Not at hs
      have hJ' : J = Finsupp.single none (J none) := by
        ext o; cases o with
        | none => simp
        | some s => simp [hs s]
      have hne : J none ≠ e := fun h => hJ (by rw [hJ', h])
      rw [hJ', monomialOfFamily_single]; simp [lineSubst, PowerSeries.coeff_X_pow, hne.symm]
  · intro h; exact absurd (Finset.mem_insert_self _ _) h

lemma subst_lineSubst_eq_lineSeries (φ : σ → MvPowerSeries (Option σ) P) (m : σ) :
    subst (lineSubst (σ := σ)) (φ m) = lineSeries φ m := by
  ext e; rw [coeff_subst_lineSubst, coeff_lineSeries]

lemma subst_zero_eq_C_constantCoeff (G : MvPowerSeries σ P) :
    subst (fun _ : σ => (0 : PowerSeries P)) G = PowerSeries.C (constantCoeff G) := by
  classical
  have hz : ConstantCoeffsZero (fun _ : σ => (0 : PowerSeries P)) := fun _ => by simp
  ext e
  rw [coeff_subst_eq_sum_of_subset hz G e (insert 0 (multiIndicesDegreeLe σ e)) (Finset.subset_insert _ _), Finset.sum_eq_single 0]
  · rw [monomialOfFamily_zero, PowerSeries.coeff_C, PowerSeries.coeff_one]
    split_ifs <;> simp
  · intro J _ hJ
    obtain ⟨s, hs⟩ : J.support.Nonempty := Finsupp.support_nonempty_iff.2 hJ
    have : monomialOfFamily (fun _ : σ => (0 : PowerSeries P)) J = 0 := by
      rw [monomialOfFamily_eq_prod_pow]; exact Finset.prod_eq_zero hs (by simp [zero_pow (Finsupp.mem_support_iff.1 hs)])
    rw [this, map_zero, mul_zero]
  · intro h; exact absurd (Finset.mem_insert_self _ _) h

lemma subst_lineSeries_of_isFlow {β : σ → MvPowerSeries σ P} {i : σ} {lam : P} {φ : σ → MvPowerSeries (Option σ) P}
    (hF : IsFlow β i lam φ) (m : σ) :
    subst (lineSeries φ) (β m) = PowerSeries.C (constantCoeff (β m)) +
      if m = i then PowerSeries.C lam * PowerSeries.X else 0 := by
  have hφ : HasSubst φ := hasSubst_of_constantCoeff_zero fun m => (hF.1 m).2
  have ha : HasSubst (lineSubst (σ := σ) (P := P)) := constantCoeffsZero_lineSubst.hasSubst
  have hsome : HasSubst (fun m' : σ => (X (some m') : MvPowerSeries (Option σ) P)) :=
    hasSubst_of_constantCoeff_zero fun m' => by simp
  have e1 : subst (lineSubst (σ := σ)) (subst φ (β m)) = subst (lineSeries φ) (β m) := by
    rw [subst_comp_subst_apply hφ ha]
    congr 1; funext m'; exact subst_lineSubst_eq_lineSeries φ m'
  rw [← e1, hF.2.2 m, subst_add ha, subst_comp_subst_apply hsome ha]
  have e2 : (fun m' : σ => subst (lineSubst (σ := σ) (P := P)) (X (some m') : MvPowerSeries (Option σ) P)) =
      fun _ => 0 := by
    funext m'; rw [subst_X ha]; rfl
  rw [e2, subst_zero_eq_C_constantCoeff]
  congr 1
  split_ifs
  · rw [subst_mul ha, subst_X ha]
    congr 1
    · rw [subst_C]; rfl
  · rw [← coe_substAlgHom ha, map_zero]

end

end Desingularization.LogResolution.ArtinSchreierFlows.LineSubstitution

end LineSeries

section PolynomialSubstitutionDivision

open MvPowerSeries Filter Polynomial
open scoped Topology

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.LineSubstitution
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {P : Type u} [NormedField P] [IsUltrametricDist P]
  [CompleteSpace P]

lemma coeffNormLeOneDegreeLe_natDegree_of_norm_coeff_le_one {F : Polynomial P} (hc : ∀ j, ‖F.coeff j‖ ≤ 1) : CoeffNormLeOneDegreeLe F.natDegree F := fun j =>
  ⟨hc j, fun h => coeff_eq_zero_of_natDegree_lt h⟩

lemma natDegree_sub_C_and_norm_coeff_le_one {F : Polynomial P} {e' : ℕ} (he : F.natDegree = e' + 1) (hlead : ‖F.leadingCoeff‖ = 1)
    (hc : ∀ j, ‖F.coeff j‖ ≤ 1) (hF0 : F.coeff 0 = 0) {s : P} (hs : ‖s‖ ≤ 1) :
    (F - Polynomial.C s).natDegree = e' + 1 ∧ ‖(F - Polynomial.C s).leadingCoeff‖ = 1 ∧
      ∀ j, ‖(F - Polynomial.C s).coeff j‖ ≤ 1 := by
  refine ⟨by rw [natDegree_sub_C, he], ?_, fun j => ?_⟩
  · rw [leadingCoeff, natDegree_sub_C, coeff_sub, Polynomial.coeff_C, if_neg (by omega), sub_zero]
    exact hlead
  · rw [coeff_sub, Polynomial.coeff_C]
    split_ifs with h
    · subst h
      rw [hF0, zero_sub, norm_neg]
      exact hs
    · rw [sub_zero]
      exact hc j

lemma evalPowerSeries_subst_of_subst_eq {β : σ → MvPowerSeries σ P} {i : σ} {lam : P} {F : Polynomial P} {u' : σ → PowerSeries P}
    (hsol : ∀ m, subst u' (β m) = PowerSeries.C (constantCoeff (β m)) +
      if m = i then PowerSeries.C lam * (F : PowerSeries P) else 0) (m : σ) {t : P} (ht : ‖t‖ ≤ 1) :
    evalPowerSeries t (subst u' (β m)) = constantCoeff (β m) + if m = i then lam * F.eval t else 0 := by
  rw [hsol m]
  split_ifs
  · rw [evalPowerSeries_add (coeffTendstoZero_C _) (coeffTendstoZero_mul (coeffTendstoZero_C _) (coeffTendstoZero_coe F)) ht, evalPowerSeries_mul (coeffTendstoZero_C _) (coeffTendstoZero_coe F) ht, evalPowerSeries_C, evalPowerSeries_C,
      evalPowerSeries_coe]
  · rw [add_zero, add_zero, evalPowerSeries_C]

theorem divisionQuotient_eq_zero_of_subst_eq [IsAlgClosed P] [DecidableEq P] {S : Set P} (hS : S.Infinite) (hS1 : ∀ s ∈ S, ‖s‖ ≤ 1)
    (hSd : ∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → 1 ≤ ‖s - s'‖)
    {β : σ → MvPowerSeries σ P} {i : σ} {lam : P} {C : ℝ} (hC : 0 ≤ C) (hβ : ∀ m I, ‖coeff I (β m)‖ ≤ C)
    (hinj : ∀ a a' : σ → P, (∀ m, ‖a m‖ < 1) → (∀ m, ‖a' m‖ < 1) →
        (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (β m) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (β m)) → a = a')
    {u' : σ → PowerSeries P} (hu0 : ConstantCoeffsZero u') (hur : ∀ m, CoeffTendstoZero (u' m)) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hub : ∀ m n, ‖PowerSeries.coeff n (u' m)‖ ≤ θ)
    {F : Polynomial P} {e' : ℕ} (he : F.natDegree = e' + 1) (hlead : ‖F.leadingCoeff‖ = 1)
    (hc : ∀ j, ‖F.coeff j‖ ≤ 1) (hF0 : F.coeff 0 = 0) (hF' : derivative F ≠ 0)
    (hsol : ∀ m, subst u' (β m) = PowerSeries.C (constantCoeff (β m)) +
      if m = i then PowerSeries.C lam * (F : PowerSeries P) else 0) :
    ∀ m a, 1 ≤ a → a ≤ e' → divisionQuotient F (u' m) a = 0 := by
  have hqb := coeffNormLeOneDegreeLe_powModCoeff F hlead hc
  have hFt : ∀ t : P, ‖t‖ ≤ 1 → ‖F.eval t‖ ≤ 1 := fun t ht => norm_eval_le_one_of_coeffNormLeOneDegreeLe (coeffNormLeOneDegreeLe_natDegree_of_norm_coeff_le_one hc) ht
  have hub1 : ∀ m, WeightedCoeffBounded 1 (u' m) θ := fun m n => by rw [one_pow, mul_one]; exact hub m n
  set Bad : Set P := (((derivative F).roots.map F.eval).toFinset : Set P) with hBad
  have hA : ∀ s ∈ S, s ∉ Bad → ∀ m a, 1 ≤ a → a ≤ e' → evalPowerSeries s (divisionQuotient F (u' m) a) = 0 := by
    intro s hsS hsB m a ha1 ha2
    have hb' : s ∉ (derivative F).roots.map F.eval := fun h => hsB (by simpa [hBad] using h)
    obtain ⟨hQd, hQl, hQc⟩ := natDegree_sub_C_and_norm_coeff_le_one he hlead hc hF0 (hS1 s hsS)
    set T := (F - Polynomial.C s).roots.toFinset with hT
    have hcard : T.card = e' + 1 := by rw [hT, card_roots_toFinset_sub_C_eq_natDegree (by omega) hF' hb', he]
    have hroot : ∀ t ∈ T, F.eval t = s ∧ ‖t‖ ≤ 1 := fun t htT => by
      have hne : F - Polynomial.C s ≠ 0 := fun h => by rw [h, natDegree_zero] at hQd; omega
      have h0 : (F - Polynomial.C s).eval t = 0 := by
        rw [hT, Multiset.mem_toFinset, mem_roots hne] at htT; exact htT
      refine ⟨?_, norm_le_one_of_eval_eq_zero hQl hQc h0⟩
      rw [eval_sub, eval_C, sub_eq_zero] at h0; exact h0
    have hx : ∀ t ∈ T, ∀ t' ∈ T, (fun m => evalPowerSeries t (u' m)) = fun m => evalPowerSeries t' (u' m) := by
      intro t ht t' ht'
      have hv : ∀ t ∈ T, ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => evalPowerSeries t (u' m)) (β m) =
          constantCoeff (β m) + if m = i then lam * s else 0 := fun t ht m => by
        rw [evalTsum_evalPowerSeries_eq_evalPowerSeries_subst hu0 hur hθ0 hθ1 hub1 hC (hβ m) (hroot t ht).2, evalPowerSeries_subst_of_subst_eq hsol m (hroot t ht).2,
          (hroot t ht).1]
      refine hinj _ _ (fun m => lt_of_le_of_lt (norm_evalPowerSeries_le hθ0 (hub m) (hroot t ht).2) hθ1)
        (fun m => lt_of_le_of_lt (norm_evalPowerSeries_le hθ0 (hub m) (hroot t' ht').2) hθ1) fun m => ?_
      rw [hv t ht m, hv t' ht' m]
    obtain ⟨t0, ht0⟩ : T.Nonempty := Finset.card_pos.1 (by omega)
    set R : Polynomial P := ∑ b ∈ Finset.range (e' + 1),
      Polynomial.C (evalPowerSeries s (divisionQuotient F (u' m) b)) * Polynomial.X ^ b - Polynomial.C (evalPowerSeries t0 (u' m)) with hR
    have hRc : ∀ j, R.coeff j = (if j < e' + 1 then evalPowerSeries s (divisionQuotient F (u' m) j) else 0) -
        if j = 0 then evalPowerSeries t0 (u' m) else 0 := fun j => by
      rw [hR, coeff_sub, finsetSum_coeff, Polynomial.coeff_C]
      simp only [coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
    have hRdeg : R.natDegree < T.card := by
      rw [hcard, Nat.lt_succ_iff, natDegree_le_iff_coeff_eq_zero]
      intro j hj
      have hj' : e' < j := by exact_mod_cast hj
      rw [hRc, if_neg (by omega), if_neg (by omega), sub_zero]
    have hR0 : R = 0 := by
      refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero' R T (fun t ht => ?_) hRdeg
      have h1 := evalPowerSeries_eq_sum_divisionQuotient hqb he (hur m) (hroot t ht).2 (hFt t (hroot t ht).2)
      rw [(hroot t ht).1] at h1
      rw [hR, eval_sub, eval_finsetSum, eval_C, ← congrFun (hx t ht t0 ht0) m]
      simp only [eval_mul, eval_C, eval_pow, eval_X]
      rw [h1, sub_self]
    have := hRc a
    rw [hR0, Polynomial.coeff_zero, if_pos (by omega), if_neg (by omega), sub_zero] at this
    exact this.symm
  intro m a ha1 ha2
  exact eq_zero_of_evalPowerSeries_eq_zero_of_infinite hS hS1 hSd (coeffTendstoZero_divisionQuotient hqb (hur m) a) (by rw [hBad]; exact Finset.finite_toSet _)
    fun s hsS hsB => hA s hsS hsB m a ha1 ha2

end

end Desingularization.LogResolution.ArtinSchreierFlows.LineSubstitution

end PolynomialSubstitutionDivision

section PolynomialSubstitutionRadius

open MvPowerSeries Filter Polynomial
open scoped Topology

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.LineSubstitution
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {σ : Type} [Fintype σ] [DecidableEq σ] {P : Type u} [NormedField P] [IsUltrametricDist P]
  [CompleteSpace P]

lemma det_linearCoeff_ne_zero_of_constantCoeffDominates {β : σ → MvPowerSeries σ P} (hD : ConstantCoeffDominates (Matrix.det (Matrix.of fun a b => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (β a)))) :
    (Matrix.of fun m l => coeff (Finsupp.single l 1) (β m)).det ≠ 0 := by
  have h := RingHom.map_det (constantCoeff (σ := σ) (R := P)) (Matrix.of fun a b => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (β a))
  have e : (constantCoeff (σ := σ) (R := P)).mapMatrix (Matrix.of fun a b => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (β a)) =
      Matrix.of fun m l => coeff (Finsupp.single l 1) (β m) := by
    ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_formalPartialDeriv]
    simp
  rw [← e, ← h]
  exact hD.1

theorem exists_one_lt_radius_of_subst_eq_polynomial [IsAlgClosed P] [DecidableEq P] {S : Set P} (hS : S.Infinite) (hS1 : ∀ s ∈ S, ‖s‖ ≤ 1)
    (hSd : ∀ s ∈ S, ∀ s' ∈ S, s ≠ s' → 1 ≤ ‖s - s'‖)
    {β : σ → MvPowerSeries σ P} {i : σ} {lam : P} {φ : σ → MvPowerSeries (Option σ) P} {C : ℝ}
    (hC : 1 ≤ C) (hβ : ∀ m I, ‖coeff I (β m)‖ ≤ C)
    (hD : ConstantCoeffDominates (Matrix.det (Matrix.of fun a b => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (β a))))
    (hinj : ∀ a a' : σ → P, (∀ m, ‖a m‖ < 1) → (∀ m, ‖a' m‖ < 1) →
        (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (β m) = Desingularization.NonarchimedeanAnalysis.evalTsum a' (β m)) → a = a') (hF : IsFlow β i lam φ)
    {u' : σ → PowerSeries P} (hu0 : ConstantCoeffsZero u') (hur : ∀ m, CoeffTendstoZero (u' m)) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hub : ∀ m n, ‖PowerSeries.coeff n (u' m)‖ ≤ θ)
    {F : Polynomial P} {e' : ℕ} (he : F.natDegree = e' + 1) (hlead : ‖F.leadingCoeff‖ = 1)
    (hc : ∀ j, ‖F.coeff j‖ ≤ 1) (hF0 : F.coeff 0 = 0) (hF' : derivative F ≠ 0)
    (hsol : ∀ m, subst u' (β m) = PowerSeries.C (constantCoeff (β m)) +
      if m = i then PowerSeries.C lam * (F : PowerSeries P) else 0) :
    ∃ r ρ' : ℝ, 1 < r ∧ ρ' < 1 ∧ ∀ m (e : ℕ), ‖coeff (Finsupp.single none e) (φ m)‖ * r ^ e ≤ ρ' := by
  have hC0 : 0 ≤ C := by linarith
  have hqb := coeffNormLeOneDegreeLe_powModCoeff F hlead hc
  have hFt : ∀ t : P, ‖t‖ ≤ 1 → ‖F.eval t‖ ≤ 1 := fun t ht => norm_eval_le_one_of_coeffNormLeOneDegreeLe (coeffNormLeOneDegreeLe_natDegree_of_norm_coeff_le_one hc) ht
  have hub1 : ∀ m, WeightedCoeffBounded 1 (u' m) θ := fun m n => by rw [one_pow, mul_one]; exact hub m n
  have hvan := divisionQuotient_eq_zero_of_subst_eq hS hS1 hSd hC0 hβ hinj hu0 hur hθ0 hθ1 hub he hlead hc hF0 hF' hsol
  set U0 : σ → PowerSeries P := fun m => divisionQuotient F (u' m) 0 with hU0def
  have hC' : ∀ m t, ‖t‖ ≤ 1 → evalPowerSeries t (u' m) = evalPowerSeries (F.eval t) (U0 m) := by
    intro m t ht
    rw [evalPowerSeries_eq_sum_divisionQuotient hqb he (hur m) ht (hFt t ht), Finset.sum_range_succ', Finset.sum_eq_zero, zero_add,
      pow_zero, mul_one]
    intro a ha
    rw [hvan m (a + 1) (by omega) (by simpa using ha)]
    simp [evalPowerSeries]
  have hU0z : ConstantCoeffsZero U0 := fun m => by
    have h0 : F.eval 0 = 0 := by rw [← coeff_zero_eq_eval_zero, hF0]
    have := hC' m 0 (by simp)
    rw [h0, evalPowerSeries_zero_eq_coeff_zero, evalPowerSeries_zero_eq_coeff_zero] at this
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← this,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact hu0 m
  have hU0b : ∀ m n, ‖PowerSeries.coeff n (U0 m)‖ ≤ θ := fun m n => norm_coeff_divisionQuotient_le hqb hθ0 (hub m) 0 n
  have hU0r : ∀ m, CoeffTendstoZero (U0 m) := fun m => coeffTendstoZero_divisionQuotient hqb (hur m) 0
  have hU0b1 : ∀ m, WeightedCoeffBounded 1 (U0 m) θ := fun m n => by rw [one_pow, mul_one]; exact hU0b m n
  have hE : ∀ m, subst U0 (β m) = PowerSeries.C (constantCoeff (β m)) +
      if m = i then PowerSeries.C lam * PowerSeries.X else 0 := by
    intro m
    have hrsR : CoeffTendstoZero (PowerSeries.C (constantCoeff (β m)) +
        if m = i then PowerSeries.C lam * PowerSeries.X else 0) := by
      split_ifs
      · exact coeffTendstoZero_add (coeffTendstoZero_C _) (coeffTendstoZero_mul (coeffTendstoZero_C _) coeffTendstoZero_X)
      · simpa using coeffTendstoZero_C (constantCoeff (β m))
    have hG := eq_zero_of_evalPowerSeries_eq_zero_of_infinite (Bad := ∅) hS hS1 hSd
      (coeffTendstoZero_sub (coeffTendstoZero_subst hθ0 hθ1 hC0 hU0z hU0r hU0b1 (hβ m)) hrsR) Set.finite_empty
      (fun s hsS _ => by
        obtain ⟨hQd, hQl, hQc⟩ := natDegree_sub_C_and_norm_coeff_le_one he hlead hc hF0 (hS1 s hsS)
        obtain ⟨t, htr⟩ := IsAlgClosed.exists_root (F - Polynomial.C s) (by
          rw [degree_eq_natDegree (fun h => by rw [h, natDegree_zero] at hQd; omega), hQd]
          exact_mod_cast Nat.succ_ne_zero e')
        have ht1 : ‖t‖ ≤ 1 := norm_le_one_of_eval_eq_zero hQl hQc htr
        have hFts : F.eval t = s := by
          have := htr
          rw [IsRoot, eval_sub, eval_C, sub_eq_zero] at this
          exact this
        rw [evalPowerSeries_sub (coeffTendstoZero_subst hθ0 hθ1 hC0 hU0z hU0r hU0b1 (hβ m)) hrsR (hS1 s hsS),
          ← evalTsum_evalPowerSeries_eq_evalPowerSeries_subst hU0z hU0r hθ0 hθ1 hU0b1 hC0 (hβ m) (hS1 s hsS)]
        have e1 : (fun m' => evalPowerSeries s (U0 m')) = fun m' => evalPowerSeries t (u' m') := by
          funext m'
          rw [hC' m' t ht1, hFts]
        rw [e1, evalTsum_evalPowerSeries_eq_evalPowerSeries_subst hu0 hur hθ0 hθ1 hub1 hC0 (hβ m) ht1, evalPowerSeries_subst_of_subst_eq hsol m ht1, hFts]
        split_ifs
        · rw [evalPowerSeries_add (coeffTendstoZero_C _) (coeffTendstoZero_mul (coeffTendstoZero_C _) coeffTendstoZero_X) (hS1 s hsS), evalPowerSeries_mul (coeffTendstoZero_C _) coeffTendstoZero_X (hS1 s hsS),
            evalPowerSeries_C, evalPowerSeries_C, evalPowerSeries_X, sub_self]
        · rw [add_zero, add_zero, evalPowerSeries_C, sub_self])
    exact sub_eq_zero.1 hG
  have hLz : ConstantCoeffsZero (lineSeries φ) := fun m => by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_lineSeries, Finsupp.single_zero,
      coeff_zero_eq_constantCoeff_apply]
    exact (hF.1 m).2
  have hUL : U0 = lineSeries φ := eq_of_subst_eq_of_det_ne_zero (det_linearCoeff_ne_zero_of_constantCoeffDominates hD) hU0z hLz fun m => by rw [hE m, subst_lineSeries_of_isFlow hF m]
  obtain ⟨r, ρ', hr, hρ', hb⟩ := exists_overconvergence_of_coeff_subst_eq_zero hC hβ hD hLz hθ0 hθ1
    (fun m n => by rw [← hUL]; exact hU0b m n) (fun m => by rw [← hUL]; exact hU0r m)
    (fun m d hd => by
      rw [subst_lineSeries_of_isFlow hF m, map_add, PowerSeries.coeff_C, if_neg (by omega), zero_add]
      split_ifs
      · rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X, if_neg (by omega), mul_zero]
      · simp)
  exact ⟨r, ρ', hr, hρ', fun m e => by rw [← coeff_lineSeries]; exact hb m e⟩

end

end Desingularization.LogResolution.ArtinSchreierFlows.LineSubstitution

end PolynomialSubstitutionRadius
