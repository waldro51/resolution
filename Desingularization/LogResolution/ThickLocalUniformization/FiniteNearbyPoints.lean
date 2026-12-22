module

public import Desingularization.LogResolution.ThickLocalUniformization.CountableNearbyFiberDefs
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Tactic.Positivity
public import Mathlib.RingTheory.Unramified.Finite
public import Mathlib.Topology.MetricSpace.Contracting
public import Desingularization.LogResolution.ThickLocalUniformization.FrobeniusPresentation

@[expose] public section

section ApproximatingPolynomials

open Finset

namespace Desingularization.LogResolution.ThickLocalUniformization.FrobeniusPresentationApprox

variable {Ω : Type*} [NormedField Ω] [IsUltrametricDist Ω] {ι : Type*} [Fintype ι] {κ : Type*} [CommRing κ]

theorem norm_sub_le_max_norm_sub (a b c : Ω) : ‖a - c‖ ≤ max ‖a - b‖ ‖b - c‖ := by
  have : a - c = (a - b) + (b - c) := by ring
  rw [this]; exact IsUltrametricDist.norm_add_le_max _ _

theorem norm_mul_sub_mul_le {a b a' b' : Ω} {A B θ : ℝ} (hθ : 0 ≤ θ) (hA : 1 ≤ A) (hB : 1 ≤ B) (ha : ‖a‖ ≤ A)
    (hb : ‖b'‖ ≤ B) (h1 : ‖a - a'‖ ≤ A * θ) (h2 : ‖b - b'‖ ≤ B * θ) : ‖a * b - a' * b'‖ ≤ A * B * θ := by
  refine (norm_sub_le_max_norm_sub _ (a * b') _).trans (max_le ?_ ?_)
  · rw [← mul_sub, norm_mul, mul_assoc]
    exact mul_le_mul ha h2 (norm_nonneg _) (by linarith)
  · rw [← sub_mul, norm_mul, mul_right_comm]
    exact mul_le_mul h1 hb (norm_nonneg _) (by positivity)

theorem norm_pow_sub_pow_le {a a' : Ω} {R θ : ℝ} (hθ : 0 ≤ θ) (hR : 1 ≤ R) (ha : ‖a‖ ≤ R) (ha' : ‖a'‖ ≤ R)
    (h : ‖a - a'‖ ≤ θ) (n : ℕ) : ‖a ^ n - a' ^ n‖ ≤ R ^ n * θ := by
  induction n with
  | zero => simpa using hθ
  | succ n ih =>
    rw [pow_succ, pow_succ, pow_succ]
    refine norm_mul_sub_mul_le hθ (one_le_pow₀ hR) hR ?_ ha' ih (h.trans (le_mul_of_one_le_left hθ hR))
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) ha n

theorem norm_prod_pow_le_and_norm_prod_pow_sub_le {y y' : ι → Ω} {R θ : ℝ} (hθ : 0 ≤ θ) (hR : 1 ≤ R) (hy : ∀ i, ‖y i‖ ≤ R) (hy' : ∀ i, ‖y' i‖ ≤ R)
    (h : ∀ i, ‖y i - y' i‖ ≤ θ) (d : ι → ℕ) (S : Finset ι) :
    ‖∏ i ∈ S, y' i ^ d i‖ ≤ R ^ (∑ i ∈ S, d i) ∧
      ‖∏ i ∈ S, y i ^ d i - ∏ i ∈ S, y' i ^ d i‖ ≤ R ^ (∑ i ∈ S, d i) * θ := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using hθ
  | insert a S ha ih =>
    rw [prod_insert ha, prod_insert ha, sum_insert ha, pow_add]
    have e : ∀ z : Ω, ‖z‖ ≤ R → ‖z ^ d a‖ ≤ R ^ d a := fun z hz => by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hz _
    refine ⟨?_, norm_mul_sub_mul_le hθ (one_le_pow₀ hR) (one_le_pow₀ hR) (e _ (hy a)) ih.1
      (norm_pow_sub_pow_le hθ hR (hy a) (hy' a) (h a) _) ih.2⟩
    rw [norm_mul]
    exact mul_le_mul (e _ (hy' a)) ih.1 (norm_nonneg _) (by positivity)

noncomputable def evalVia (χ : κ → Ω) (y : ι → Ω) (P : MvPolynomial ι κ) : Ω :=
  ∑ d ∈ P.support, χ (P.coeff d) * ∏ i, y i ^ d i

omit [IsUltrametricDist Ω] in
theorem evalVia_eq_eval₂ (χ : κ →+* Ω) (y : ι → Ω) (P : MvPolynomial ι κ) : evalVia χ y P = MvPolynomial.eval₂ χ y P := by
  rw [evalVia, MvPolynomial.eval₂_eq']

theorem exists_norm_evalVia_sub_le_mul (P : MvPolynomial ι κ) {R : ℝ} (hR : 1 ≤ R) : ∃ L : ℝ, 1 ≤ L ∧
    ∀ (χ χ' : κ → Ω) (y y' : ι → Ω) (θ : ℝ), 0 ≤ θ → (∀ c, ‖χ c‖ ≤ 1) → (∀ c, ‖χ c - χ' c‖ ≤ θ) →
      (∀ i, ‖y i‖ ≤ R) → (∀ i, ‖y' i‖ ≤ R) → (∀ i, ‖y i - y' i‖ ≤ θ) → ‖evalVia χ y P - evalVia χ' y' P‖ ≤ L * θ := by
  refine ⟨R ^ (∑ d ∈ P.support, ∑ i, d i), one_le_pow₀ hR, fun χ χ' y y' θ hθ h1 h2 hy hy' h => ?_⟩
  rw [evalVia, evalVia, ← sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun d hd => ?_
  obtain ⟨m1, m2⟩ := norm_prod_pow_le_and_norm_prod_pow_sub_le hθ hR hy hy' h (fun i => d i) univ
  have := norm_mul_sub_mul_le hθ le_rfl (one_le_pow₀ hR) (h1 (P.coeff d)) m1 (by simpa using h2 (P.coeff d)) m2
  refine this.trans (mul_le_mul_of_nonneg_right ?_ hθ)
  rw [one_mul]
  exact pow_le_pow_right₀ hR (single_le_sum (f := fun d : ι →₀ ℕ => ∑ i, d i) (fun _ _ => Nat.zero_le _) hd)

section
variable (p : ℕ) (s : Finset κ) (σ : κ → ι) (f : κ → κ → κ) (Q : κ → Ω)

noncomputable def approxPoly : ℕ → κ → MvPolynomial ι Ω
  | 0, c => MvPolynomial.C (Q c)
  | n + 1, c => ∑ u ∈ s, approxPoly n (f c u) ^ p * MvPolynomial.X (σ u)

variable {p s σ f Q}

theorem norm_eval_approxPoly_le_one (hQ : ∀ c, ‖Q c‖ ≤ 1) (y : ι → Ω) (hy : ∀ u ∈ s, ‖y (σ u)‖ ≤ 1) (n : ℕ) (c : κ) :
    ‖MvPolynomial.eval y (approxPoly p s σ f Q n c)‖ ≤ 1 := by
  induction n generalizing c with
  | zero => simpa [approxPoly] using hQ c
  | succ n ih =>
    rw [approxPoly, map_sum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun u hu => ?_
    rw [map_mul, map_pow, MvPolynomial.eval_X, norm_mul, norm_pow]
    exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) (ih _)) (norm_nonneg _) (hy u hu)

theorem norm_eval_approxPoly_sub_eval_le (hQ : ∀ c, ‖Q c‖ ≤ 1) (y y' : ι → Ω) (hy : ∀ u ∈ s, ‖y (σ u)‖ ≤ 1) (hy' : ∀ u ∈ s, ‖y' (σ u)‖ ≤ 1)
    {θ : ℝ} (hθ : 0 ≤ θ) (h : ∀ i, ‖y i - y' i‖ ≤ θ) (n : ℕ) (c : κ) :
    ‖MvPolynomial.eval y (approxPoly p s σ f Q n c) - MvPolynomial.eval y' (approxPoly p s σ f Q n c)‖ ≤ θ := by
  induction n generalizing c with
  | zero => simpa [approxPoly] using hθ
  | succ n ih =>
    rw [approxPoly, map_sum, map_sum, ← sum_sub_distrib]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hθ fun u hu => ?_
    simp only [map_mul, map_pow, MvPolynomial.eval_X]
    have h1 := norm_pow_sub_pow_le hθ le_rfl (norm_eval_approxPoly_le_one (p := p) (f := f) hQ y hy n (f c u)) (norm_eval_approxPoly_le_one (p := p) (f := f) hQ y' hy' n (f c u))
      (ih (f c u)) p
    have h0 : ‖MvPolynomial.eval y (approxPoly p s σ f Q n (f c u)) ^ p‖ ≤ 1 := by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (norm_eval_approxPoly_le_one hQ y hy n _)
    simpa using norm_mul_sub_mul_le hθ le_rfl le_rfl h0 (hy' u hu) (by simpa using h1) (by simpa using h (σ u))

theorem norm_sub_eval_approxPoly_le_pow [Fact p.Prime] [CharP Ω p] (hf : ∀ c, c = ∑ u ∈ s, f c u ^ p * u) (χ : κ →+* Ω) {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1) (hχ : ∀ c, ‖χ c - Q c‖ ≤ ρ) (y : ι → Ω) (hy : ∀ u ∈ s, y (σ u) = χ u)
    (hy1 : ∀ u ∈ s, ‖y (σ u)‖ ≤ 1) (n : ℕ) (c : κ) :
    ‖χ c - MvPolynomial.eval y (approxPoly p s σ f Q n c)‖ ≤ ρ ^ (n + 1) := by
  induction n generalizing c with
  | zero => simpa [approxPoly] using hχ c
  | succ n ih =>
    have e : χ c = ∑ u ∈ s, χ (f c u) ^ p * y (σ u) := by
      conv_lhs => rw [hf c]
      rw [map_sum]
      exact sum_congr rfl fun u hu => by rw [map_mul, map_pow, hy u hu]
    rw [e, approxPoly, map_sum, ← sum_sub_distrib]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun u hu => ?_
    simp only [map_mul, map_pow, MvPolynomial.eval_X]
    rw [← sub_mul, ← sub_pow_char, norm_mul, norm_pow]
    have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
    calc _ ≤ (ρ ^ (n + 1)) ^ p * 1 :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (ih _) p) (hy1 u hu) (norm_nonneg _) (by positivity)
      _ = ρ ^ ((n + 1) * p) := by rw [mul_one, pow_mul]
      _ ≤ ρ ^ (n + 1 + 1) := pow_le_pow_of_le_one hρ0 hρ (by nlinarith)
end

end Desingularization.LogResolution.ThickLocalUniformization.FrobeniusPresentationApprox

end ApproximatingPolynomials

section ContractionInvariantPoints

namespace Desingularization.LogResolution.ThickLocalUniformization.FrobeniusPresentationApprox

open MvPolynomial

theorem finite_setOf_eq_eval_sum_C_mul_pow_char {Ω : Type*} [Field Ω] (p : ℕ) [Fact p.Prime] [CharP Ω p] {ι : Type} [Finite ι] {J : Type*} [Fintype J]
    (τ : J → Ω) (G : ι → J → MvPolynomial ι Ω) :
    {y : ι → Ω | ∀ i, y i = eval y (∑ I, C (τ I) * G i I ^ p)}.Finite := by
  classical
  let 𝔞 : Ideal (MvPolynomial ι Ω) := Ideal.span (Set.range fun i => X i - ∑ I, C (τ I) * G i I ^ p)
  let B := MvPolynomial ι Ω ⧸ 𝔞
  let π : MvPolynomial ι Ω →ₐ[Ω] B := Ideal.Quotient.mkₐ Ω 𝔞
  have hπ : Function.Surjective π := Ideal.Quotient.mkₐ_surjective Ω 𝔞
  have hp0 : (p : B) = 0 := by
    rw [← map_natCast (algebraMap Ω B), CharP.cast_eq_zero, map_zero]
  have hX : ∀ i, KaehlerDifferential.D Ω B (π (X i)) = 0 := by
    intro i
    have : π (X i) = π (∑ I, C (τ I) * G i I ^ p) :=
      Ideal.Quotient.eq.2 (Ideal.subset_span ⟨i, rfl⟩)
    rw [this, map_sum, map_sum]
    refine Finset.sum_eq_zero fun I _ => ?_
    rw [map_mul, map_pow, algHom_C, Derivation.leibniz, Derivation.leibniz_pow, Derivation.map_algebraMap, smul_zero,
      add_zero, ← Nat.cast_smul_eq_nsmul B, hp0, zero_smul, smul_zero]
  have hD : ∀ b : B, KaehlerDifferential.D Ω B b = 0 := by
    intro b
    obtain ⟨F, rfl⟩ := hπ b
    induction F using MvPolynomial.induction_on with
    | C a => rw [algHom_C, Derivation.map_algebraMap]
    | add F G hF hG => rw [map_add, map_add, hF, hG, add_zero]
    | mul_X F i hF => rw [map_mul, Derivation.leibniz, hF, hX, smul_zero, smul_zero, add_zero]
  have hsub : Subsingleton (KaehlerDifferential Ω B) := by
    refine subsingleton_of_forall_eq 0 fun ω => ?_
    have hω : ω ∈ Submodule.span B (Set.range (KaehlerDifferential.D Ω B)) := by
      rw [KaehlerDifferential.span_range_derivation]; trivial
    have : Submodule.span B (Set.range (KaehlerDifferential.D Ω B)) ≤ ⊥ := by
      rw [Submodule.span_le]; rintro _ ⟨b, rfl⟩; exact hD b
    exact this hω
  haveI : Algebra.FormallyUnramified Ω B := ⟨hsub⟩
  haveI : Algebra.FiniteType Ω B := Algebra.FiniteType.of_surjective π hπ
  haveI : Module.Finite Ω B := Algebra.FormallyUnramified.finite_of_free Ω B
  haveI : Finite (B →ₐ[Ω] Ω) := Finite.of_fintype _
  refine (Set.finite_range fun φ : B →ₐ[Ω] Ω => fun i => φ (π (X i))).subset fun y hy => ?_
  have hk : ∀ a ∈ 𝔞, aeval y a = 0 := by
    intro a ha
    have : 𝔞 ≤ RingHom.ker (aeval y : MvPolynomial ι Ω →ₐ[Ω] Ω).toRingHom := by
      refine Ideal.span_le.2 ?_
      rintro _ ⟨i, rfl⟩
      change aeval y (X i - ∑ I, C (τ I) * G i I ^ p) = 0
      rw [map_sub, aeval_X, sub_eq_zero, aeval_eq_eval]
      exact hy i
    exact this ha
  refine ⟨Ideal.Quotient.liftₐ 𝔞 (aeval y) hk, funext fun i => ?_⟩
  change Ideal.Quotient.liftₐ 𝔞 (aeval y) hk (Ideal.Quotient.mk 𝔞 (X i)) = y i
  simp

theorem exists_mem_closedBall_apply_eq_self_of_half_contraction {E : Type*} [MetricSpace E] [CompleteSpace E] (f : E → E) (x : E) {r : ℝ} (hr : 0 ≤ r)
    (h1 : ∀ y ∈ Metric.closedBall x r, ∀ y' ∈ Metric.closedBall x r, dist (f y) (f y') ≤ dist y y' / 2)
    (h2 : dist (f x) x ≤ r / 2) : ∃ y ∈ Metric.closedBall x r, f y = y := by
  have hx : x ∈ Metric.closedBall x r := Metric.mem_closedBall_self hr
  have hm : Set.MapsTo f (Metric.closedBall x r) (Metric.closedBall x r) := fun y hy => by
    have := h1 y hy x hx
    have h3 : dist y x ≤ r := hy
    have := dist_triangle (f y) (f x) x
    exact Metric.mem_closedBall.2 (by linarith)
  have hc : ContractingWith (1 / 2 : NNReal) (hm.restrict f _ _) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun y y' => ?_⟩
    have := h1 y y.2 y' y'.2
    change dist (f y) (f y') ≤ _ * dist (y : E) y'
    push_cast
    linarith
  obtain ⟨y, hy, hfix, -⟩ :=
    ContractingWith.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hm hc hx (edist_ne_top _ _)
  exact ⟨y, hy, hfix⟩

end Desingularization.LogResolution.ThickLocalUniformization.FrobeniusPresentationApprox

end ContractionInvariantPoints

open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness Finset

universe u v w

namespace Desingularization.LogResolution.ThickLocalUniformization
open Desingularization.LogResolution.ThickLocalUniformization.FrobeniusPresentationApprox Desingularization.AbsorbingWords

theorem finiteNearbyPointsAgreeingOnPBasis : FiniteNearbyPointsAgreeingOnPBasis.{u, v} := by
  intro p hp κ K Ω _ _ _ _ _ _ _ _ hκ D t ht Q ρ hρ hQ
  classical
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap κ K).injective p
  haveI : CharP Ω p := charP_of_injective_ringHom Q.injective p
  have hp2 : 2 ≤ p := hp.out.two_le
  set S := {Q' : K →+* Ω | (∀ f, ‖Q' f‖ = ‖Q f‖) ∧ (∀ c : κ, ‖Q' (algebraMap κ K c) - Q (algebraMap κ K c)‖ ≤ ρ) ∧
      ∀ i, Q' (t i) = Q (t i)} with hS
  rcases S.eq_empty_or_nonempty with h0 | ⟨Q₁, hQ₁⟩
  · rw [h0]; exact Set.finite_empty
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans (hQ₁.2.1 0)
  obtain ⟨s, f, M, h, σ, P, hf, hσ, hP, hfr⟩ := exists_generators_frobenius_presentation p κ K hκ t ht
  obtain ⟨R, hR1, hR⟩ : ∃ R : ℝ, 1 ≤ R ∧ ∀ i, ‖Q (h i)‖ ≤ R :=
    ⟨1 + ∑ i, ‖Q (h i)‖, le_add_of_nonneg_right (by positivity), fun i =>
      (single_le_sum (f := fun i => ‖Q (h i)‖) (fun _ _ => norm_nonneg _) (mem_univ i)).trans (by linarith)⟩
  let τ : (Fin D → Fin p) → Ω := fun I => Q (pMonomial p t I)
  obtain ⟨T, hT1, hT⟩ : ∃ T : ℝ, 1 ≤ T ∧ ∀ I, ‖τ I‖ ≤ T :=
    ⟨1 + ∑ I, ‖τ I‖, le_add_of_nonneg_right (by positivity), fun I =>
      (single_le_sum (f := fun I => ‖τ I‖) (fun _ _ => norm_nonneg _) (mem_univ I)).trans (by linarith)⟩
  choose L0 hL01 hL0 using fun z : Fin M × (Fin D → Fin p) => exists_norm_evalVia_sub_le_mul (Ω := Ω) (P z.1 z.2) hR1
  obtain ⟨L, hL1, hL⟩ : ∃ L : ℝ, 1 ≤ L ∧ ∀ z, L0 z ≤ L :=
    ⟨1 + ∑ z, L0 z, le_add_of_nonneg_right (sum_nonneg fun z _ => by linarith [hL01 z]), fun z =>
      (single_le_sum (f := L0) (fun z _ => by linarith [hL01 z]) (mem_univ z)).trans (by linarith)⟩
  have hTL : 1 ≤ T * L ^ p := one_le_mul_of_one_le_of_one_le hT1 (one_le_pow₀ hL1)
  set r : ℝ := 1 / (2 * (T * L ^ p)) with hr
  have hr0 : 0 < r := by positivity
  have hr1 : r ≤ 1 := by rw [hr, div_le_one (by positivity)]; linarith
  let Φ : (κ → Ω) → (Fin M → Ω) → Fin M → Ω := fun χ y i => ∑ I, τ I * evalVia χ y (P i I) ^ p
  have key : ∀ (χ χ' : κ → Ω) (y y' : Fin M → Ω) (θ : ℝ), 0 ≤ θ → θ ≤ r → (∀ c, ‖χ c‖ ≤ 1) → (∀ c, ‖χ c - χ' c‖ ≤ θ) →
      (∀ i, ‖y i‖ ≤ R) → (∀ i, ‖y' i‖ ≤ R) → (∀ i, ‖y i - y' i‖ ≤ θ) → ∀ i, ‖Φ χ y i - Φ χ' y' i‖ ≤ θ / 2 := by
    intro χ χ' y y' θ h0 h1 h2 h3 h4 h5 h6 i
    simp only [Φ]
    rw [← sum_sub_distrib]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun I _ => ?_
    rw [← mul_sub, ← sub_pow_char, norm_mul, norm_pow]
    have e1 : ‖evalVia χ y (P i I) - evalVia χ' y' (P i I)‖ ≤ L * θ :=
      (hL0 (i, I) χ χ' y y' θ h0 h2 h3 h4 h5 h6).trans (mul_le_mul_of_nonneg_right (hL _) h0)
    have e2 : θ ^ p ≤ θ * r :=
      (pow_le_pow_of_le_one h0 (h1.trans hr1) hp2).trans (by rw [sq]; exact mul_le_mul_of_nonneg_left h1 h0)
    calc _ ≤ T * (L * θ) ^ p := mul_le_mul (hT I) (pow_le_pow_left₀ (norm_nonneg _) e1 p) (by positivity) (by linarith)
      _ = T * L ^ p * θ ^ p := by rw [mul_pow, mul_assoc]
      _ ≤ T * L ^ p * (θ * r) := mul_le_mul_of_nonneg_left e2 (by linarith)
      _ = θ / 2 := by rw [hr]; field_simp
  let q : κ → Ω := fun c => Q (algebraMap κ K c)
  have hy : ∀ Q' ∈ S, ∀ i, ‖Q' (h i)‖ ≤ R := fun Q' hQ' i => (hQ'.1 _).trans_le (hR i)
  have hc1 : ∀ Q' ∈ S, ∀ c, ‖Q' (algebraMap κ K c)‖ ≤ 1 := fun Q' hQ' c => (hQ'.1 _).trans_le (hQ c)
  have hs1 : ∀ Q' ∈ S, ∀ u ∈ s, ‖Q' (h (σ u))‖ ≤ 1 := fun Q' hQ' u hu => by rw [hσ u hu]; exact hc1 Q' hQ' u
  have hfix : ∀ Q' ∈ S, ∀ i, Q' (h i) = Φ (fun c => Q' (algebraMap κ K c)) (fun i => Q' (h i)) i := by
    intro Q' hQ' i
    conv_lhs => rw [hP i]
    simp only [Φ, map_sum, map_mul, map_pow]
    refine sum_congr rfl fun I _ => ?_
    have e1 : Q' (pMonomial p t I) = τ I := by simp only [τ, pMonomial, map_prod, map_pow, hQ'.2.2]
    have e2 := evalVia_eq_eval₂ (Q'.comp (algebraMap κ K)) (fun i => Q' (h i)) (P i I)
    rw [e1, MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left]
    exact congrArg (fun z => τ I * z ^ p) e2.symm
  have happ : ∀ Q' ∈ S, ∀ n c, ‖Q' (algebraMap κ K c) - MvPolynomial.eval (fun i => Q' (h i)) (approxPoly p s σ f q n c)‖ ≤ ρ ^ (n + 1) :=
    fun Q' hQ' n c => norm_sub_eval_approxPoly_le_pow hf (Q'.comp (algebraMap κ K)) hρ0 hρ.le hQ'.2.1 (fun i => Q' (h i)) (fun u hu => by simp [hσ u hu])
      (hs1 Q' hQ') n c
  have hsep : ∀ Q' ∈ S, ∀ Q'' ∈ S, (∀ i, ‖Q' (h i) - Q'' (h i)‖ ≤ r) → Q' = Q'' := by
    intro Q' hQ' Q'' hQ'' hd
    let δ : Fin M → Ω := fun i => Q' (h i) - Q'' (h i)
    have hδ : ∀ i, ‖Q' (h i) - Q'' (h i)‖ ≤ ‖δ‖ := fun i => norm_le_pi_norm δ i
    have hδr : ‖δ‖ ≤ r := (pi_norm_le_iff_of_nonneg hr0.le).2 hd
    have hk : ∀ c, ‖Q' (algebraMap κ K c) - Q'' (algebraMap κ K c)‖ ≤ ‖δ‖ := by
      intro c
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hρ
      have hn' : ρ ^ (n + 1) ≤ ‖δ‖ + ε :=
        (pow_le_pow_of_le_one hρ0 hρ.le (Nat.le_succ n)).trans (by linarith [norm_nonneg δ])
      have a1 := happ Q' hQ' n c
      have a2 := happ Q'' hQ'' n c
      have a3 := norm_eval_approxPoly_sub_eval_le (p := p) (f := f) (Q := q) (σ := σ) hQ (fun i => Q' (h i)) (fun i => Q'' (h i))
        (hs1 Q' hQ') (hs1 Q'' hQ'') (norm_nonneg δ) hδ n c
      rw [norm_sub_rev] at a2
      exact (norm_sub_le_max_norm_sub _ _ _).trans (max_le (a1.trans hn')
        ((norm_sub_le_max_norm_sub _ _ _).trans (max_le (a3.trans (by linarith)) (a2.trans hn'))))
    have h2 : ‖δ‖ ≤ ‖δ‖ / 2 := (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => by
      simp only [δ]
      rw [hfix Q' hQ' i, hfix Q'' hQ'' i]
      exact key _ _ _ _ _ (norm_nonneg δ) hδr (hc1 Q' hQ') hk (hy Q' hQ') (hy Q'' hQ'') hδ i
    have h0 : ‖δ‖ ≤ 0 := by linarith
    have hA : ∀ a ∈ Algebra.adjoin κ (Set.range h), Q' a = Q'' a := by
      intro a ha
      induction ha using Algebra.adjoin_induction with
      | mem x hx => obtain ⟨i, rfl⟩ := hx; exact sub_eq_zero.1 (norm_le_zero_iff.1 ((hδ i).trans h0))
      | algebraMap c => exact sub_eq_zero.1 (norm_le_zero_iff.1 ((hk c).trans h0))
      | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
      | mul x y _ _ hx hy => rw [map_mul, map_mul, hx, hy]
    ext x
    obtain ⟨a, ha, b, hb, hb0, e⟩ := hfr x
    have : Q' x * Q' b = Q'' x * Q' b := by rw [← map_mul, e, hA a ha, hA b hb, ← map_mul, e]
    exact mul_right_cancel₀ ((map_ne_zero Q').2 hb0) this
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hr0 hρ
  have hn' : ρ ^ (n + 1) ≤ r := (pow_le_pow_of_le_one hρ0 hρ.le (Nat.le_succ n)).trans hn.le
  let G : Fin M → (Fin D → Fin p) → MvPolynomial (Fin M) Ω := fun i I =>
    ∑ d ∈ (P i I).support, approxPoly p s σ f q n ((P i I).coeff d) * ∏ l, MvPolynomial.X l ^ d l
  let Ψ : (Fin M → Ω) → Fin M → Ω := fun y => Φ (fun c => MvPolynomial.eval y (approxPoly p s σ f q n c)) y
  have hΨ : ∀ y i, Ψ y i = MvPolynomial.eval y (∑ I, MvPolynomial.C (τ I) * G i I ^ p) := by
    intro y i
    simp only [Ψ, Φ, G, evalVia, map_sum, map_mul, map_pow, map_prod, MvPolynomial.eval_C, MvPolynomial.eval_X]
  have hex : ∀ Q' ∈ S, ∃ z, Ψ z = z ∧ ∀ i, ‖z i - Q' (h i)‖ ≤ r := by
    intro Q' hQ'
    have hb : ∀ y ∈ Metric.closedBall (fun i => Q' (h i)) r, ∀ i, ‖y i - Q' (h i)‖ ≤ r := fun y hy i => by
      rw [Metric.mem_closedBall, dist_pi_le_iff hr0.le] at hy
      simpa only [dist_eq_norm] using hy i
    have hle : ∀ (a b : Ω) (C : ℝ), 1 ≤ C → ‖a - b‖ ≤ r → ‖b‖ ≤ C → ‖a‖ ≤ C := fun a b C hC h1 h2 => by
      have := norm_sub_le_max_norm_sub a b 0
      rw [sub_zero, sub_zero] at this
      exact this.trans (max_le (h1.trans (hr1.trans hC)) h2)
    obtain ⟨z, hz, hz'⟩ := exists_mem_closedBall_apply_eq_self_of_half_contraction Ψ (fun i => Q' (h i)) hr0.le (fun y hy₁ y' hy₂ => by
      have b1 : ∀ u ∈ s, ‖y (σ u)‖ ≤ 1 := fun u hu => hle _ _ 1 le_rfl (hb y hy₁ _) (hs1 Q' hQ' u hu)
      have b2 : ∀ u ∈ s, ‖y' (σ u)‖ ≤ 1 := fun u hu => hle _ _ 1 le_rfl (hb y' hy₂ _) (hs1 Q' hQ' u hu)
      have b3 : ∀ i, ‖y i - y' i‖ ≤ dist y y' := fun i => by rw [← dist_eq_norm]; exact dist_le_pi_dist y y' i
      have b4 : dist y y' ≤ r := (dist_pi_le_iff hr0.le).2 fun i => by
        rw [dist_eq_norm]
        exact (norm_sub_le_max_norm_sub _ (Q' (h i)) _).trans (max_le (hb y hy₁ i) (by rw [norm_sub_rev]; exact hb y' hy₂ i))
      refine (dist_pi_le_iff (by positivity)).2 fun i => ?_
      rw [dist_eq_norm]
      exact key _ _ _ _ _ dist_nonneg b4 (norm_eval_approxPoly_le_one hQ y b1 n) (norm_eval_approxPoly_sub_eval_le hQ y y' b1 b2 dist_nonneg b3 n)
        (fun i => hle _ _ R hR1 (hb y hy₁ i) (hy Q' hQ' i)) (fun i => hle _ _ R hR1 (hb y' hy₂ i) (hy Q' hQ' i)) b3 i)
      ((dist_pi_le_iff (by positivity)).2 fun i => by
        rw [dist_eq_norm, norm_sub_rev]
        conv_lhs => rw [hfix Q' hQ' i]
        exact key _ _ _ _ r hr0.le le_rfl (hc1 Q' hQ') (fun c => (happ Q' hQ' n c).trans hn') (hy Q' hQ') (hy Q' hQ')
          (fun i => by simpa using hr0.le) i)
    exact ⟨z, hz', hb z hz⟩
  choose! z hz1 hz2 using hex
  refine Set.Finite.of_finite_image (f := z) ((finite_setOf_eq_eval_sum_C_mul_pow_char p τ G).subset ?_) fun Q' hQ' Q'' hQ'' e => ?_
  · rintro _ ⟨Q', hQ', rfl⟩ i
    rw [← hΨ, hz1 Q' hQ']
  · refine hsep Q' hQ' Q'' hQ'' fun i => (norm_sub_le_max_norm_sub _ (z Q' i) _).trans (max_le ?_ ?_)
    · rw [norm_sub_rev]; exact hz2 Q' hQ' i
    · rw [e]; exact hz2 Q'' hQ'' i

theorem countableNearbyFiberOfFinite : CountableNearbyFiberOfEssFiniteType.{u, v, w} := by
  intro p _ k g K Ω _ _ _ _ _ _ _ _ _ _ _ hg D t ht Q hQ
  have hfin : ∀ m : ℕ, {Q' : K →ₐ[k] Ω | (∀ f, ‖Q' f‖ = ‖Q f‖) ∧
      (∀ c : g, ‖Q' (algebraMap g K c) - Q (algebraMap g K c)‖ ≤ 1 - 1 / ((m : ℝ) + 1)) ∧ ∀ i, Q' (t i) = Q (t i)}.Finite := by
    intro m
    have := finiteNearbyPointsAgreeingOnPBasis p g K Ω hg D t ht (Q : K →+* Ω) (1 - 1 / ((m : ℝ) + 1)) (sub_lt_self _ (by positivity)) hQ
    exact Set.Finite.of_finite_image (f := fun Q' : K →ₐ[k] Ω => (Q' : K →+* Ω))
      (this.subset (by rintro _ ⟨Q', hQ', rfl⟩; exact hQ')) (AlgHom.coe_ringHom_injective.injOn)
  refine (Set.countable_iUnion fun m => (hfin m).countable).mono ?_
  rintro Q' ⟨hN, hQt⟩
  obtain ⟨θ, hθ, hb⟩ := id hN
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (K := ℝ) (sub_pos.2 (max_lt hθ zero_lt_one))
  refine Set.mem_iUnion.2 ⟨m, hN.norm_eq, fun c => (hb _).trans ?_, hQt⟩
  calc θ * ‖Q (algebraMap g K c)‖ ≤ max θ 0 * 1 :=
        mul_le_mul (le_max_left _ _) (hQ c) (norm_nonneg _) (le_max_right _ _)
    _ ≤ _ := by linarith

end Desingularization.LogResolution.ThickLocalUniformization
