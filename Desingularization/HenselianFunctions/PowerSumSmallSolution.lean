module

public import Desingularization.HenselianFunctions.MonicPowersQuotientFree
public import Desingularization.HenselianFunctions.DeterminantNormBound
public import Mathlib.RingTheory.Nullstellensatz

@[expose] public section

section PowerSumLinearSystem

open MvPolynomial
universe u
namespace Desingularization.HenselianFunctions.PowerSubstitution.NormBounds.PowerSumSolutions
open Desingularization.HenselianFunctions

theorem exists_pow_add_eval_eq_zero {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {e q : ℕ} (hq : 0 < q)
    (P : Fin e → MvPolynomial (Fin e) Ω) (hP : ∀ i, (P i).totalDegree < q) :
    ∃ x : Fin e → Ω, ∀ i, x i ^ q + eval x (P i) = 0 := by
  classical
  set f : Fin e → MvPolynomial (Fin e) Ω := fun i => X i ^ q + P i with hfdef
  have hf : ∀ i, TriangularBasis.HasLeadingMonomial (Finsupp.single i q) (f i) := by
    intro i d hd
    rw [Finsupp.degree_single] at hd
    have hm : (X i : MvPolynomial (Fin e) Ω) ^ q = monomial (Finsupp.single i q) 1 := X_pow_eq_monomial
    have : (f i - monomial (Finsupp.single i q) (1 : Ω)) = P i := by rw [hfdef]; simp only; rw [hm]; ring
    rw [this]
    by_contra hc
    have h1 := le_totalDegree (mem_support_iff.mpr hc)
    have h2 : (d.sum fun _ e => e) = d.degree := by
      rw [Finsupp.degree_apply]; rfl
    have := hP i
    omega
  have hl := TriangularBasis.hasLeadingMonomial_triangularBasis q f hf
  let B : Module.Basis (Fin e →₀ ℕ) Ω (MvPolynomial (Fin e) Ω) :=
    Module.Basis.mk (TriangularBasis.linearIndependent_of_hasLeadingMonomial _ hl) (TriangularBasis.top_le_span_of_hasLeadingMonomial _ hl)
  have hB : ∀ K, B K = TriangularBasis.triangularBasis q f K := fun K => by simp [B]
  have h1 : (1 : MvPolynomial (Fin e) Ω) ∉ Ideal.span (Set.range f) := by
    intro h
    have := TriangularBasis.repr_boxExponent_eq_zero_of_mem_span q f hq B hB h (fun _ => ⟨0, hq⟩)
    have h0 : TriangularBasis.boxExponent q (fun _ : Fin e => (⟨0, hq⟩ : Fin q)) = 0 := by
      ext i; simp [TriangularBasis.boxExponent_apply]
    have hb0 : TriangularBasis.triangularBasis q f 0 = 1 := by simp [TriangularBasis.triangularBasis]
    rw [h0, ← hb0, ← hB, Module.Basis.repr_self, Finsupp.single_eq_same] at this
    exact one_ne_zero this
  obtain ⟨J, hJ, hLe⟩ := Ideal.exists_le_maximal _ ((Ideal.ne_top_iff_one _).2 h1)
  obtain ⟨x, hx⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal Ω hJ
  refine ⟨x, fun i => ?_⟩
  have hm : f i ∈ J := hLe (Ideal.subset_span ⟨i, rfl⟩)
  rw [hx, MvPolynomial.mem_vanishingIdeal_singleton_iff] at hm
  simpa [f] using hm

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]

theorem norm_inv_apply_le_one {e : ℕ} (A : Matrix (Fin e) (Fin e) Ω) (hA : ∀ i j, ‖A i j‖ ≤ 1) (hd : ‖A.det‖ = 1)
    (i j : Fin e) : ‖A⁻¹ i j‖ ≤ 1 := by
  classical
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, norm_mul, norm_inv, hd, inv_one,
    one_mul, Matrix.adjugate_apply]
  have h := DeterminantNorm.nnnorm_det_le (A.updateRow j (Pi.single i 1)) 1 (fun a b => by
    rw [Matrix.updateRow_apply]
    split_ifs
    · by_cases hb : b = i
      · subst hb; simp
      · simp [hb]
    · have := hA a b
      exact_mod_cast this)
  rw [one_pow] at h
  exact_mod_cast h

theorem norm_sum_mul_le {e : ℕ} (b y : Fin e → Ω) (c : ℝ) (hc : 0 ≤ c) (hb : ∀ l, ‖b l‖ ≤ 1) (hy : ∀ l, ‖y l‖ ≤ c) :
    ‖∑ l, b l * y l‖ ≤ c :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hc fun l _ => by
    rw [norm_mul]
    calc ‖b l‖ * ‖y l‖ ≤ 1 * c := mul_le_mul (hb l) (hy l) (norm_nonneg _) zero_le_one
      _ = c := one_mul c

theorem mulVec_sum_mul_pow_pow_add_apply {e D p : ℕ} (α : Fin e → Fin e → ℕ → Ω) (β : Fin e → Ω) (B : Matrix (Fin e) (Fin e) Ω)
    (hBA : B * Matrix.of (fun l j => α l j D) = 1) (x : Fin e → Ω) (m : Fin e) :
    B.mulVec (fun l => ∑ j, ∑ i ∈ Finset.range (D + 1), α l j i * x j ^ p ^ i + β l) m =
      x m ^ p ^ D + (∑ j, ∑ i ∈ Finset.range D, (∑ l, B m l * α l j i) * x j ^ p ^ i + ∑ l, B m l * β l) := by
  classical
  have h1 : ∀ j, (∑ l, B m l * α l j D) = if m = j then 1 else 0 := by
    intro j
    have := congrFun (congrFun hBA m) j
    rw [Matrix.mul_apply] at this
    simpa [Matrix.one_apply] using this
  simp only [Matrix.mulVec, dotProduct, Finset.sum_range_succ, Finset.sum_add_distrib, mul_add, Finset.mul_sum]
  have h2 : ∑ x_1, ∑ i, B m x_1 * (α x_1 i D * x i ^ p ^ D) = x m ^ p ^ D := by
    rw [Finset.sum_comm]
    simp_rw [← mul_assoc, ← Finset.sum_mul, h1]
    simp
  rw [h2]
  have h3 : ∑ x_1, ∑ i, ∑ x_2 ∈ Finset.range D, B m x_1 * (α x_1 i x_2 * x i ^ p ^ x_2) =
      ∑ j, ∑ i ∈ Finset.range D, ∑ l, B m l * α l j i * x j ^ p ^ i := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [mul_assoc]
  rw [h3]
  simp_rw [Finset.sum_mul]
  ring

end
end Desingularization.HenselianFunctions.PowerSubstitution.NormBounds.PowerSumSolutions

end PowerSumLinearSystem

section PowerSumSmallSolution

open MvPolynomial
universe u
namespace Desingularization.HenselianFunctions.PowerSubstitution.NormBounds.PowerSumSolutions
open Desingularization.HenselianFunctions

theorem exists_sum_mul_pow_pow_add_eq_zero_norm_le {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [IsAlgClosed Ω] {e D p : ℕ} (hp : 2 ≤ p)
    (α : Fin e → Fin e → ℕ → Ω) (β : Fin e → Ω) (R : ℝ) (hR : 1 ≤ R) (hα : ∀ l j i, ‖α l j i‖ ≤ 1)
    (hA : ‖(Matrix.of fun l j => α l j D).det‖ = 1) (hβ : ∀ l, ‖β l‖ ≤ R ^ p ^ D) :
    ∃ s : Fin e → Ω, (∀ l, ∑ j, ∑ i ∈ Finset.range (D + 1), α l j i * s j ^ p ^ i + β l = 0) ∧
      ∀ j, ‖s j‖ ≤ R := by
  classical
  set A : Matrix (Fin e) (Fin e) Ω := Matrix.of fun l j => α l j D with hAdef
  have hdet : IsUnit A.det := isUnit_iff_ne_zero.2 fun h => by
    rw [h, norm_zero] at hA; exact zero_ne_one hA
  set B := A⁻¹ with hBdef
  have hBA : B * A = 1 := Matrix.nonsing_inv_mul A hdet
  have hAB : A * B = 1 := Matrix.mul_nonsing_inv A hdet
  have hB : ∀ i j, ‖B i j‖ ≤ 1 := norm_inv_apply_le_one A (fun i j => hα i j D) hA
  set q := p ^ D with hqdef
  have hq : 0 < q := pow_pos (by omega) D
  have hlt : ∀ i < D, p ^ i ≤ q - 1 := fun i hi => by
    have := Nat.pow_lt_pow_right (show 1 < p by omega) hi; omega
  let α' : Fin e → Fin e → ℕ → Ω := fun m j i => ∑ l, B m l * α l j i
  let β' : Fin e → Ω := fun m => ∑ l, B m l * β l
  let P : Fin e → MvPolynomial (Fin e) Ω := fun m =>
    ∑ j, ∑ i ∈ Finset.range D, C (α' m j i) * X j ^ p ^ i + C (β' m)
  have hPe : ∀ x m, eval x (P m) = ∑ j, ∑ i ∈ Finset.range D, α' m j i * x j ^ p ^ i + β' m := by
    intro x m; simp [P]
  have hPd : ∀ m, (P m).totalDegree < q := by
    intro m
    refine lt_of_le_of_lt ?_ (Nat.sub_lt hq one_pos)
    refine (totalDegree_add _ _).trans (max_le ?_ (by rw [totalDegree_C]; exact Nat.zero_le _))
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, totalDegree_X_pow, zero_add]
    exact hlt i (Finset.mem_range.1 hi)
  obtain ⟨x, hx⟩ := exists_pow_add_eval_eq_zero hq P hPd
  have hkey := mulVec_sum_mul_pow_pow_add_apply (p := p) α β B hBA x
  set v : Fin e → Ω := fun l => ∑ j, ∑ i ∈ Finset.range (D + 1), α l j i * x j ^ p ^ i + β l with hv
  have hBv : B.mulVec v = 0 := by
    funext m
    rw [hkey m]
    have := hx m
    rw [hPe] at this
    simpa using this
  have hv0 : v = 0 := by
    have : (A * B).mulVec v = A.mulVec (B.mulVec v) := (Matrix.mulVec_mulVec _ _ _).symm
    rw [hAB, Matrix.one_mulVec, hBv, Matrix.mulVec_zero] at this
    exact this
  refine ⟨x, fun l => congrFun hv0 l, ?_⟩
  by_contra hc
  push Not at hc
  obtain ⟨j₀, hj₀⟩ := hc
  have : Nonempty (Fin e) := ⟨j₀⟩
  obtain ⟨m, hm⟩ := Finite.exists_max (fun i => ‖x i‖)
  set M := ‖x m‖ with hMdef
  have hM1 : R < M := hj₀.trans_le (hm j₀)
  have hM1' : 1 < M := lt_of_le_of_lt hR hM1
  set T := max (M ^ (q - 1)) (R ^ q) with hTdef
  have hR0 : 0 ≤ R := le_trans zero_le_one hR
  have hT0 : 0 ≤ T := le_max_of_le_right (pow_nonneg hR0 _)
  have hTlt : T < M ^ q := max_lt (pow_lt_pow_right₀ hM1' (Nat.sub_lt hq one_pos))
    (pow_lt_pow_left₀ hM1 hR0 hq.ne')
  have hα' : ∀ j i, ‖α' m j i‖ ≤ 1 := fun j i => norm_sum_mul_le _ _ 1 zero_le_one (hB m) (fun l => hα l j i)
  have hβ' : ‖β' m‖ ≤ R ^ q := norm_sum_mul_le _ _ _ (pow_nonneg hR0 _) (hB m) hβ
  have hE : ‖eval x (P m)‖ ≤ T := by
    rw [hPe]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (hβ'.trans (le_max_right _ _)))
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hT0 fun j _ => ?_
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hT0 fun i hi => ?_
    rw [norm_mul, norm_pow]
    calc ‖α' m j i‖ * ‖x j‖ ^ p ^ i ≤ 1 * M ^ p ^ i :=
          mul_le_mul (hα' j i) (pow_le_pow_left₀ (norm_nonneg _) (hm j) _) (by positivity) zero_le_one
      _ ≤ T := by
          rw [one_mul]
          exact (pow_le_pow_right₀ hM1'.le (hlt i (Finset.mem_range.1 hi))).trans (le_max_left _ _)
  have h1 : ‖x m ^ q‖ = M ^ q := norm_pow _ _
  have hxm := hx m
  rw [add_eq_zero_iff_eq_neg] at hxm
  rw [hxm, norm_neg] at h1
  linarith

end Desingularization.HenselianFunctions.PowerSubstitution.NormBounds.PowerSumSolutions

end PowerSumSmallSolution
