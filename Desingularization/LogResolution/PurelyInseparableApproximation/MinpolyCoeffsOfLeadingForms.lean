module

public import Desingularization.LogResolution.PurelyInseparableApproximation.TateFractionRelations
public import Mathlib.RingTheory.Polynomial.IsIntegral

@[expose] public section

section MinpolyTateFractionField

open scoped NNReal Topology
open MvPowerSeries Filter Polynomial

universe u
namespace Desingularization.LogResolution.DeckTransformations.TateFractionField
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

variable {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H] {m : ℕ}
  {P : Subfield H} {w : Fin m → H}

lemma exists_retraction_tateFractionFieldInClosure (P : Subfield H) (w : Fin m → H) (Pc : Subfield H) :
    ∃ l : Pc →ₗ[tateFractionFieldInClosure P w Pc] tateFractionFieldInClosure P w Pc, ∀ x : tateFractionFieldInClosure P w Pc, l (x : Pc) = x := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap (tateFractionFieldInClosure P w Pc) Pc)
    (LinearMap.ker_eq_bot.2 (algebraMap (tateFractionFieldInClosure P w Pc) Pc).injective)
  refine ⟨g, fun x => ?_⟩
  have hx := LinearMap.congr_fun hg x
  exact hx

theorem minpoly_coeff_mem_tateFractionField {s : ℕ} (hP : IsClosed (P : Set H)) (hG : IsGaussVariables P w)
    (hnorm : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ P, ‖x‖ = r)
    {Pc : Subfield H} (hPc : (Pc : Set H) = closure (adjoinVariables P w : Set H)) {A : Subring H}
    {b : Fin s → H} (hb : ∀ i, b i ∈ A ∧ ‖b i‖ ≤ 1) (hTA : ∀ y ρ, MemTateAlgebra P w ρ y → y ∈ A)
    (hctl : ∀ y ∈ A, ∃ c : Fin s → H, (∀ i, MemTateAlgebra P w ‖y‖ (c i)) ∧ y = ∑ i, c i * b i)
    {y : H} (hyA : y ∈ A) (hy1 : ‖y‖ ≤ 1) (hint : IsIntegral Pc y) (i : ℕ) :
    (((minpoly Pc y).coeff i : Pc) : H) ∈ tateFractionField P w := by
  classical
  set ν := minpoly Pc y with hν
  set n := ν.natDegree with hn
  have hmon : ν.Monic := minpoly.monic hint
  let t : Fin (n + 1) → H := fun j => y ^ (j : ℕ)
  have ht : ∀ j, t j ∈ A ∧ ‖t j‖ ≤ 1 := fun j =>
    ⟨A.pow_mem hyA _, by simp only [t, norm_pow]; exact pow_le_one₀ (norm_nonneg _) hy1⟩
  let γ : Fin s ⊕ Fin (n + 1) → Pc := Sum.elim (fun _ => 0) (fun j => ν.coeff j)
  have hsum : ∀ c : ℕ → Pc, ∑ j : Fin (n + 1), ((c j : Pc) : H) * t j
      = aeval y (∑ j ∈ Finset.range (n + 1), monomial j (c j)) := by
    intro c
    rw [map_sum, ← Finset.sum_range (fun j => ((c j : Pc) : H) * y ^ j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [aeval_monomial]; rfl
  have hνsum : ∑ j ∈ Finset.range (n + 1), monomial j (ν.coeff j) = ν := by
    conv_rhs => rw [ν.as_sum_range' (n + 1) (Nat.lt_succ_self _)]
  have hγ : ∑ j, ((γ j : Pc) : H) * Sum.elim b t j = 0 := by
    rw [Fintype.sum_sum_type]
    simp only [γ, Sum.elim_inl, Sum.elim_inr, ZeroMemClass.coe_zero, zero_mul,
      Finset.sum_const_zero, zero_add]
    rw [hsum (fun j => ν.coeff j), hνsum, hν, minpoly.aeval]
  obtain ⟨l, hl⟩ := exists_retraction_tateFractionFieldInClosure P w Pc
  have hlam := sum_retraction_mul_eq_zero_of_mem_span_fractionRelations (Sum.elim b t) l γ (mem_span_fractionRelations_of_sum_mul_eq_zero hP hG hnorm hPc hb hTA hctl t ht γ hγ)
  set μ : Pc[X] := ∑ j ∈ Finset.range (n + 1), monomial j ((l (ν.coeff j) : Pc)) with hμ
  have hμ0 : aeval y μ = 0 := by
    rw [hμ, ← hsum (fun j => (l (ν.coeff j) : Pc)), ← hlam, Fintype.sum_sum_type]
    simp only [γ, Sum.elim_inl, Sum.elim_inr, map_zero, ZeroMemClass.coe_zero, zero_mul,
      Finset.sum_const_zero, zero_add]
  have hcoeff : ∀ k, μ.coeff k = if k < n + 1 then (l (ν.coeff k) : Pc) else 0 := by
    intro k
    rw [hμ, finsetSum_coeff]
    simp only [Polynomial.coeff_monomial_apply]
    rw [Finset.sum_ite_eq' (Finset.range (n + 1)) k]
    simp only [Finset.mem_range]
  have hdeg : μ.natDegree ≤ n := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [hcoeff, if_neg (by push_cast at hk ⊢; omega)]
  have hlead : μ.coeff n = 1 := by
    rw [hcoeff, if_pos (Nat.lt_succ_self _)]
    have h1 : ν.coeff n = 1 := hmon
    rw [h1]
    have h2 := hl 1
    rw [OneMemClass.coe_one] at h2
    rw [h2, OneMemClass.coe_one]
  have hμm : μ.Monic := monic_of_natDegree_le_of_coeff_eq_one n hdeg hlead
  have hdvd : ν ∣ μ := minpoly.dvd Pc y hμ0
  have heq : μ = ν := eq_of_monic_of_dvd_of_natDegree_le hmon hμm hdvd hdeg
  by_cases hi : i < n + 1
  · have h1 : μ.coeff i = ν.coeff i := by rw [heq]
    rw [hcoeff, if_pos hi] at h1
    rw [← h1]
    exact (l (ν.coeff i)).2
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    exact (tateFractionField P w).zero_mem

end Desingularization.LogResolution.DeckTransformations.TateFractionField

end MinpolyTateFractionField

section TateUnitBall

open scoped NNReal Topology
open Filter Polynomial

universe u
namespace Desingularization.LogResolution.DeckTransformations.TateFractionField
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

variable {H : Type u} [NormedField H] [IsUltrametricDist H] {m : ℕ}
  {P : Subfield H} {w : Fin m → H}

noncomputable def tateUnitBallInClosure (P : Subfield H) (w : Fin m → H) (Pc : Subfield H) : Subring Pc where
  carrier := {x | ((x : Pc) : H) ∈ tateAlgebra P w ∧ ‖((x : Pc) : H)‖ ≤ 1}
  zero_mem' := ⟨(tateAlgebra P w).zero_mem, by simp⟩
  one_mem' := ⟨(tateAlgebra P w).one_mem, by simp⟩
  add_mem' := fun ha hb => ⟨by push_cast; exact (tateAlgebra P w).add_mem ha.1 hb.1, by
    push_cast; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha.2 hb.2)⟩
  neg_mem' := fun ha => ⟨by push_cast; exact (tateAlgebra P w).neg_mem ha.1, by
    push_cast; rw [norm_neg]; exact ha.2⟩
  mul_mem' := fun ha hb => ⟨by push_cast; exact (tateAlgebra P w).mul_mem ha.1 hb.1, by
    push_cast; rw [norm_mul]; exact mul_le_one₀ ha.2 (norm_nonneg _) hb.2⟩

noncomputable abbrev algebraTateUnitBall (P : Subfield H) (w : Fin m → H) (Pc : Subfield H) : Algebra (tateUnitBallInClosure P w Pc) H :=
  ((algebraMap Pc H).comp (tateUnitBallInClosure P w Pc).subtype).toAlgebra

lemma isScalarTower_tateUnitBallInClosure (P : Subfield H) (w : Fin m → H) (Pc : Subfield H) :
    @IsScalarTower (tateUnitBallInClosure P w Pc) Pc H _ _ (algebraTateUnitBall P w Pc).toSMul := by
  letI := algebraTateUnitBall P w Pc
  exact IsScalarTower.of_algebraMap_eq (fun _ => rfl)

lemma norm_le_one_of_monic_root {Pc : Subfield H} (p : (tateUnitBallInClosure P w Pc)[X]) (hp : p.Monic) {x : H}
    (hx : @aeval (tateUnitBallInClosure P w Pc) H _ _ (algebraTateUnitBall P w Pc) x p = 0) : ‖x‖ ≤ 1 := by
  letI := algebraTateUnitBall P w Pc
  by_contra hlt
  push Not at hlt
  set D := p.natDegree
  have hD : D ≠ 0 := by
    intro h0
    have h1 : p = 1 := Polynomial.eq_one_of_monic_natDegree_zero hp h0
    rw [h1, map_one] at hx
    exact one_ne_zero hx
  have e := congrArg (aeval x) hp.as_sum
  rw [hx, map_add, map_pow, aeval_X, map_sum] at e
  have hS : ‖∑ i ∈ Finset.range D, aeval x (C (p.coeff i) * X ^ i)‖ ≤ ‖x‖ ^ (D - 1) := by
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi => ?_
    rw [map_mul, aeval_C, map_pow, aeval_X, norm_mul, norm_pow]
    have hc : ‖algebraMap (tateUnitBallInClosure P w Pc) H (p.coeff i)‖ ≤ 1 := (p.coeff i).2.2
    rw [Finset.mem_range] at hi
    calc ‖algebraMap (tateUnitBallInClosure P w Pc) H (p.coeff i)‖ * ‖x‖ ^ i ≤ 1 * ‖x‖ ^ (D - 1) :=
          mul_le_mul hc (pow_le_pow_right₀ hlt.le (by omega)) (by positivity) zero_le_one
      _ = ‖x‖ ^ (D - 1) := one_mul _
  have h1 : ‖x ^ D‖ = ‖∑ i ∈ Finset.range D, aeval x (C (p.coeff i) * X ^ i)‖ := by
    rw [← norm_neg, eq_neg_of_add_eq_zero_left e.symm, neg_neg]
  rw [norm_pow] at h1
  have h2 : ‖x‖ ^ (D - 1) < ‖x‖ ^ D := pow_lt_pow_right₀ hlt (by omega)
  linarith

lemma exists_mul_pow_mem_tateAlgebra_of_monic_root {Pc : Subfield H} {x : H} (hxF : x ∈ tateFractionField P w) (p : (tateUnitBallInClosure P w Pc)[X])
    (hp : p.Monic) (hx : @aeval (tateUnitBallInClosure P w Pc) H _ _ (algebraTateUnitBall P w Pc) x p = 0) :
    ∃ c ∈ tateAlgebra P w, c ≠ 0 ∧ ∀ N : ℕ, c * x ^ N ∈ tateAlgebra P w := by
  letI := algebraTateUnitBall P w Pc
  obtain ⟨a, ha, d, hd, rfl⟩ := Subfield.mem_closure_iff.1 hxF
  rw [Subring.closure_eq] at ha hd
  by_cases hd0 : d = 0
  · refine ⟨1, (tateAlgebra P w).one_mem, one_ne_zero, fun N => ?_⟩
    rw [hd0, div_zero, one_mul]
    rcases N with _ | N
    · rw [pow_zero]; exact (tateAlgebra P w).one_mem
    · rw [zero_pow (Nat.succ_ne_zero _)]; exact (tateAlgebra P w).zero_mem
  set D := p.natDegree
  have hp1 : p ≠ 1 := by
    rintro rfl
    rw [map_one] at hx
    exact one_ne_zero hx
  refine ⟨d ^ D, (tateAlgebra P w).pow_mem hd _, pow_ne_zero _ hd0, fun N => ?_⟩
  set q := (X ^ N : (tateUnitBallInClosure P w Pc)[X]) %ₘ p
  have hq : aeval (a / d) q = (a / d) ^ N := by
    rw [aeval_modByMonic_eq_self_of_root hx, map_pow, aeval_X]
  have hqdeg : q.natDegree < D := natDegree_modByMonic_lt _ hp hp1
  rw [← hq, aeval_eq_sum_range, Finset.mul_sum]
  refine (tateAlgebra P w).sum_mem fun j hj => ?_
  rw [Finset.mem_range] at hj
  have hjD : j ≤ D := by omega
  have e : d ^ D * (q.coeff j • (a / d) ^ j) =
      algebraMap (tateUnitBallInClosure P w Pc) H (q.coeff j) * (d ^ (D - j) * a ^ j) := by
    rw [Algebra.smul_def]
    have hsplit : d ^ D = d ^ (D - j) * d ^ j := by rw [← pow_add, Nat.sub_add_cancel hjD]
    rw [hsplit, div_pow]
    field_simp
  rw [e]
  exact (tateAlgebra P w).mul_mem (q.coeff j).2.1
    ((tateAlgebra P w).mul_mem ((tateAlgebra P w).pow_mem hd _) ((tateAlgebra P w).pow_mem ha _))

end Desingularization.LogResolution.DeckTransformations.TateFractionField

end TateUnitBall

section MinpolyCoeffTateAlgebra

open scoped NNReal Topology
open Filter Polynomial

universe u
namespace Desingularization.LogResolution.DeckTransformations.TateFractionField
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

variable {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H] {m : ℕ}
  {P : Subfield H} {w : Fin m → H}

theorem memTateAlgebra_one_minpoly_coeff (hP3 : FiberSystems.ApproxByPolynomialsOfLeadingForms.{u}) {s : ℕ} (hP : IsClosed (P : Set H))
    (hnorm : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ P, ‖x‖ = r) (hG : IsGaussVariables P w)
    {Pc : Subfield H} (hPc : (Pc : Set H) = closure (adjoinVariables P w : Set H)) {A : Subring H}
    {b : Fin s → H} (hb : ∀ i, b i ∈ A ∧ ‖b i‖ ≤ 1) (hTA : ∀ y ρ, MemTateAlgebra P w ρ y → y ∈ A)
    (hctl : ∀ y ∈ A, ∃ c : Fin s → H, (∀ i, MemTateAlgebra P w ‖y‖ (c i)) ∧ y = ∑ i, c i * b i)
    {y : H} (hyA : y ∈ A) (hy1 : ‖y‖ ≤ 1) (i : ℕ) :
    MemTateAlgebra P w 1 (((minpoly Pc y).coeff i : Pc) : H) := by
  letI := algebraTateUnitBall P w Pc
  haveI := isScalarTower_tateUnitBallInClosure P w Pc
  let Ao : Subalgebra (tateUnitBallInClosure P w Pc) H :=
    { carrier := {x | x ∈ A ∧ ‖x‖ ≤ 1}
      mul_mem' := fun ha hb => ⟨A.mul_mem ha.1 hb.1, by
        rw [norm_mul]; exact mul_le_one₀ ha.2 (norm_nonneg _) hb.2⟩
      add_mem' := fun ha hb => ⟨A.add_mem ha.1 hb.1,
        (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha.2 hb.2)⟩
      algebraMap_mem' := fun r => ⟨mem_subring_of_mem_tateAlgebra hP hG hTA r.2.1, r.2.2⟩ }
  have hspan : Subalgebra.toSubmodule Ao = Submodule.span (tateUnitBallInClosure P w Pc) (Set.range b) := by
    refine le_antisymm (fun x hx => ?_) (Submodule.span_le.2 ?_)
    · obtain ⟨c, hc, hcx⟩ := hctl x hx.1
      have hcT : ∀ j, c j ∈ tateAlgebra P w := fun j => mem_tateAlgebra_of_memTateAlgebra hG.1 (hc j)
      have hc1 : ∀ j, ‖c j‖ ≤ 1 := fun j => (norm_le_of_memTateAlgebra hG.1 (hc j)).trans hx.2
      let r : Fin s → tateUnitBallInClosure P w Pc := fun j => ⟨⟨c j, tateAlgebra_subset_closure_adjoinVariables hPc (hcT j)⟩, hcT j, hc1 j⟩
      have e : x = ∑ j, r j • b j := by
        rw [hcx]; exact Finset.sum_congr rfl fun j _ => by rw [Algebra.smul_def]; rfl
      rw [e]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    · rintro _ ⟨j, rfl⟩; exact hb j
  have hFG : (Subalgebra.toSubmodule Ao).FG := by
    rw [hspan]; exact Submodule.fg_span (Set.finite_range b)
  have hintRO : IsIntegral (tateUnitBallInClosure P w Pc) y := IsIntegral.of_mem_of_fg Ao hFG y ⟨hyA, hy1⟩
  have hint : IsIntegral Pc y := hintRO.tower_top
  obtain ⟨p, hp, hpy⟩ := hintRO
  have hdvd : minpoly Pc y ∣ p.map (algebraMap (tateUnitBallInClosure P w Pc) Pc) := by
    apply minpoly.dvd Pc y
    rw [aeval_map_algebraMap, aeval_def]; exact hpy
  have hcI : IsIntegral (tateUnitBallInClosure P w Pc) ((minpoly Pc y).coeff i) :=
    Polynomial.isIntegral_coeff_of_dvd p _ hp (minpoly.monic hint) hdvd i
  have hcH : IsIntegral (tateUnitBallInClosure P w Pc) (((minpoly Pc y).coeff i : Pc) : H) :=
    hcI.map (IsScalarTower.toAlgHom (tateUnitBallInClosure P w Pc) Pc H)
  obtain ⟨q, hq, hqa⟩ := hcH
  have hqa' : aeval (((minpoly Pc y).coeff i : Pc) : H) q = 0 := by rw [aeval_def]; exact hqa
  have hF := minpoly_coeff_mem_tateFractionField hP hG hnorm hPc hb hTA hctl hyA hy1 hint i
  obtain ⟨c, hc, hc0, hcN⟩ := exists_mul_pow_mem_tateAlgebra_of_monic_root hF q hq hqa'
  have haT := mem_tateAlgebra_of_mul_pow_mem hP3 hG hnorm hPc ((minpoly Pc y).coeff i).2 hc hc0 hcN
  exact memTateAlgebra_mono (memTateAlgebra_norm_of_mem_tateAlgebra hP hG haT) (norm_le_one_of_monic_root q hq hqa')

end Desingularization.LogResolution.DeckTransformations.TateFractionField

end MinpolyCoeffTateAlgebra

section MinpolyCoeffsOfLeadingForms

universe u
namespace Desingularization.LogResolution.DeckTransformations

theorem minpolyCoeffMemTate_of_approxByPolynomialsOfLeadingForms (hP3 : FiberSystems.ApproxByPolynomialsOfLeadingForms.{u}) : MinpolyCoeffMemTate.{u} := by
  intro H _ _ _ P Pc A m s w b hP hnorm hG hPc hb hTA hctl y hyA hy1 i
  exact TateFractionField.memTateAlgebra_one_minpoly_coeff hP3 hP hnorm hG hPc hb hTA hctl hyA hy1 i

end Desingularization.LogResolution.DeckTransformations

end MinpolyCoeffsOfLeadingForms
