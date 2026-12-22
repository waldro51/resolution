module

public import Desingularization.LogResolution.StableChartRefinement.ScaledParameterNorms
public import Desingularization.LogResolution.StableChartRefinement.UniformNormBound

@[expose] public section

section NearOneNorms

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace Specialization
namespace BallPoints
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem norm_add_le_max (x y : Ω) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ := by
  have := IsUltrametricDist.isNonarchimedean_norm (R := Ω) x y; simp only at this; exact this

theorem norm_eq_one_of_norm_sub_one_lt_one {b : Ω} (h : ‖b - 1‖ < 1) : ‖b‖ = 1 := by
  have h' : normValuation Ω (b - 1) < normValuation Ω 1 := by change ‖b - 1‖₊ < ‖(1 : Ω)‖₊; rw [nnnorm_one]; exact_mod_cast h
  have := Valuation.map_eq_of_sub_lt (normValuation Ω) h'
  change ‖b‖₊ = ‖(1 : Ω)‖₊ at this; rw [nnnorm_one] at this
  have h2 := congrArg (fun x : ℝ≥0 => (x : ℝ)) this; simpa using h2

theorem norm_mul_sub_one_lt_one {a b : Ω} (ha : ‖a - 1‖ < 1) (hb : ‖b - 1‖ < 1) : ‖a * b - 1‖ < 1 := by
  have e : a * b - 1 = (a - 1) * b + (b - 1) := by ring
  rw [e]
  refine lt_of_le_of_lt (norm_add_le_max _ _) (max_lt ?_ hb)
  rw [norm_mul, norm_eq_one_of_norm_sub_one_lt_one hb, mul_one]; exact ha

theorem norm_inv_sub_one_lt_one {a : Ω} (ha : ‖a - 1‖ < 1) : ‖a⁻¹ - 1‖ < 1 := by
  have hn := norm_eq_one_of_norm_sub_one_lt_one ha
  have a0 : a ≠ 0 := by intro h; rw [h, norm_zero] at hn; exact zero_ne_one hn
  have e : a⁻¹ - 1 = (1 - a) / a := by field_simp
  rw [e, norm_div, hn, div_one, norm_sub_rev]; exact ha

theorem norm_prod_sub_one_lt_one {ι : Type*} (s : Finset ι) (f : ι → Ω) (h : ∀ i ∈ s, ‖f i - 1‖ < 1) : ‖(∏ i ∈ s, f i) - 1‖ < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj]
    exact norm_mul_sub_one_lt_one (h j (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem norm_pow_sub_one_lt_one {a : Ω} (ha : ‖a - 1‖ < 1) (n : ℕ) : ‖a ^ n - 1‖ < 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; exact norm_mul_sub_one_lt_one ih ha

theorem norm_sub_lt_norm_of_isMonomial {K' : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) K') (B : Subalgebra k Ω) (hR : C.R ≤ B)
    (π π' : B →ₐ[k] Ω) (hc : ∀ f : B, (f : Ω) ∈ C.R → ‖(f : Ω)‖ = 1 → ‖π' f - π f‖ < ‖π f‖)
    (hx : ∀ i (f : B), (f : Ω) = C.x i → ‖π' f - π f‖ < ‖π f‖) (μ : B) (hμ : C.IsMonomial (μ : Ω)) :
    ‖π' μ - π μ‖ < ‖π μ‖ := by
  have U1 : ∀ f : B, ‖π' f - π f‖ < ‖π f‖ → π f ≠ 0 ∧ ‖π' f / π f - 1‖ < 1 := by
    intro f hf
    have h0 : π f ≠ 0 := by intro h; rw [h, norm_zero] at hf; exact (not_lt.mpr (norm_nonneg _)) hf
    refine ⟨h0, ?_⟩
    have e : π' f / π f - 1 = (π' f - π f) / π f := by field_simp
    rw [e, norm_div, div_lt_one (norm_pos_iff.mpr h0)]; exact hf
  obtain ⟨e, he, we, c, hc'⟩ := hμ
  have hx0 : ∀ i, C.x i ≠ 0 := C.valIndep.1
  let xs : Fin C.r → B := fun i => ⟨C.x i, hR (C.x_mem i).1⟩
  let es : B := ⟨e, hR he⟩
  let pos : B := ∏ i, xs i ^ (c i).toNat
  let neg : B := ∏ i, xs i ^ (-c i).toNat
  have key : ∀ i, C.x i ^ c i * C.x i ^ (-c i).toNat = C.x i ^ (c i).toNat := by
    intro i
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (hx0 i)]
    congr 1; omega
  have iden : μ * neg = es * pos := by
    apply Subtype.ext
    simp only [Subalgebra.coe_mul]
    have hpos : (pos : Ω) = ∏ i, C.x i ^ (c i).toNat := by simp [pos, xs]
    have hneg : (neg : Ω) = ∏ i, C.x i ^ (-c i).toNat := by simp [neg, xs]
    rw [hc', hneg, hpos, mul_assoc, ← Finset.prod_mul_distrib]
    simp only [key]; rfl
  have wes : ‖(es : Ω)‖ = 1 := by
    change ‖e‖₊ = 1 at we; have h2 := congrArg (fun x : ℝ≥0 => (x : ℝ)) we; simpa [es] using h2
  obtain ⟨e0, ue⟩ := U1 es (hc es he wes)
  have ux : ∀ i, π (xs i) ≠ 0 ∧ ‖π' (xs i) / π (xs i) - 1‖ < 1 := fun i => U1 (xs i) (hx i (xs i) rfl)
  have rpos : π' pos / π pos = ∏ i, (π' (xs i) / π (xs i)) ^ (c i).toNat := by
    simp only [pos, map_prod, map_pow, ← Finset.prod_div_distrib, div_pow]
  have rneg : π' neg / π neg = ∏ i, (π' (xs i) / π (xs i)) ^ (-c i).toNat := by
    simp only [neg, map_prod, map_pow, ← Finset.prod_div_distrib, div_pow]
  have upos : ‖π' pos / π pos - 1‖ < 1 := by
    rw [rpos]; exact norm_prod_sub_one_lt_one _ _ fun i _ => norm_pow_sub_one_lt_one (ux i).2 _
  have uneg : ‖π' neg / π neg - 1‖ < 1 := by
    rw [rneg]; exact norm_prod_sub_one_lt_one _ _ fun i _ => norm_pow_sub_one_lt_one (ux i).2 _
  have pneg0 : π neg ≠ 0 := by
    simp only [neg, map_prod, map_pow]; exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (ux i).1
  have ppos0 : π pos ≠ 0 := by
    simp only [pos, map_prod, map_pow]; exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (ux i).1
  have i1 : π μ * π neg = π es * π pos := by rw [← map_mul, ← map_mul, iden]
  have i2 : π' μ * π' neg = π' es * π' pos := by rw [← map_mul, ← map_mul, iden]
  have pμ0 : π μ ≠ 0 := by
    intro h; rw [h, zero_mul] at i1; exact mul_ne_zero e0 ppos0 i1.symm
  have ratio : π' μ / π μ = (π' es / π es) * (π' pos / π pos) * (π' neg / π neg)⁻¹ := by
    have hn' : π' neg ≠ 0 := by
      intro h; rw [h, zero_div, zero_sub, norm_neg, norm_one] at uneg
      exact lt_irrefl _ uneg
    field_simp
    linear_combination (π es * π pos) * i2 - (π' es * π' pos) * i1
  have ur : ‖π' μ / π μ - 1‖ < 1 := by rw [ratio]; exact norm_mul_sub_one_lt_one (norm_mul_sub_one_lt_one ue upos) (norm_inv_sub_one_lt_one uneg)
  have e3 : π' μ - π μ = (π' μ / π μ - 1) * π μ := by field_simp
  rw [e3, norm_mul]
  have := norm_pos_iff.mpr pμ0
  nlinarith [norm_nonneg (π' μ / π μ - 1)]

end BallPoints
end Specialization
end ChartDynamics
end Desingularization.LogResolution.PushedBall

end NearOneNorms

section UnitMovesOnBalls

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace Specialization
namespace BallPoints
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

theorem inv_mem_centerRing_of_norm_eq_one {K' : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) K') (f : Ω) (hf : f ∈ C.R) (h1 : ‖f‖ = 1) :
    f⁻¹ ∈ C.R := by
  obtain ⟨_, B, hB, hRB⟩ := C.aff
  have hf' : f ∈ centerLocalization (normValuation Ω) B := by rw [← hRB]; exact hf
  obtain ⟨g, hg, h, hh, w1, rfl⟩ := hf'
  have wh : ‖h‖ = 1 := by
    change ‖h‖₊ = 1 at w1
    have := congrArg (fun x : ℝ≥0 => (x : ℝ)) w1
    simpa using this
  have wg : ‖g‖ = 1 := by rw [norm_div, wh, div_one] at h1; exact h1
  have w1' : normValuation Ω g = 1 := by change ‖g‖₊ = 1; exact NNReal.eq (by simpa using wg)
  have : (g / h)⁻¹ ∈ centerLocalization (normValuation Ω) B := ⟨h, hh, g, hg, w1', by rw [inv_div]⟩
  rw [← hRB] at this; exact this

theorem norm_apply_eq_one_of_isCentredPoint {K' : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) K') (B : Subalgebra k Ω) (hR : C.R ≤ B) {r : ℕ}
    {x : Fin r → Ω} (π : B →ₐ[k] Ω) (hπ : IsCentredPoint B x π) (f : B) (hf : (f : Ω) ∈ C.R) (h1 : ‖(f : Ω)‖ = 1) :
    ‖π f‖ = 1 := by
  have hi := inv_mem_centerRing_of_norm_eq_one C _ hf h1
  let fi : B := ⟨(f : Ω)⁻¹, hR hi⟩
  have f0 : (f : Ω) ≠ 0 := by intro e; rw [e, norm_zero] at h1; exact zero_ne_one h1
  have hm : f * fi = 1 := Subtype.ext (by simp [fi, f0])
  have e := congrArg π hm
  rw [map_mul, map_one] at e
  have a1 := (hπ.1 f).1
  have a2 := (hπ.1 fi).1
  have : ‖π f‖ * ‖π fi‖ = 1 := by rw [← norm_mul, e, norm_one]
  nlinarith [norm_nonneg (π f), norm_nonneg (π fi)]

variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem mem_centerRing_of_isMultipleOfFullMonomial {K' : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) K') (f : Ω) (h : C.IsMultipleOfFullMonomial f) : f ∈ C.R := by
  have hx0 : (∏ i, C.x i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => C.valIndep.1 i
  have : f = (f / ∏ i, C.x i) * ∏ i, C.x i := by rw [div_mul_cancel₀ _ hx0]
  rw [this]; exact mul_mem h (prod_mem fun i _ => (C.x_mem i).1)

theorem variables_ne_zero (Z : GaussExtension Y) (i : Fin (Z.m + 1)) : allGaussVars Z i ≠ 0 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [allGaussVars, Fin.cons_zero]; exact gaussVariable_ne_zero Y
  · simp only [allGaussVars, Fin.cons_succ]
    intro h
    have h1 := Z.gauss.1 j
    rw [h, map_zero] at h1
    exact (ne_of_gt (Z.r_mem j).1) h1.symm

theorem isMonomial_variables (Z : GaussExtension Y) (i : Fin (Z.m + 1)) : Z.R₁.IsMonomial (allGaussVars Z i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [allGaussVars, Fin.cons_zero]; exact Z.mono.1
  · simp only [allGaussVars, Fin.cons_succ]; exact Z.mono.2 j

theorem unitMovesLessOnBalls : UnitMovesLessOnBalls (X := X) (Y := Y) := by
  intro Z D H₀ hc s Q _ hb
  obtain ⟨-, h2, -, -, -, -, -, h8, -, -, -, -, -, -, hIF, -, -, -, -⟩ := hc
  rw [h8, h2] at hb
  rcases hb with heq | ⟨π, π', hpt, ho, ho', hsb⟩
  · rw [← heq]; intro i; show ‖allGaussVars Z i - allGaussVars Z i‖ < ‖allGaussVars Z i‖
    rw [sub_self, norm_zero]; exact norm_pos_iff.mpr (variables_ne_zero Z i)
  · have hR : Z.R₁.R ≤ centerSubalgebraSupAdjoin Z.R₁ a := fun f hf => le_centerSubalgebra _ ((le_sup_left : Z.R₁.R ≤ _) hf)
    intro i
    have hvR : allGaussVars Z i ∈ Z.R₁.R := mem_centerRing_of_isMultipleOfFullMonomial Z.R₁ _ (hIF i)
    let f₀ : centerSubalgebraSupAdjoin Z.R₁ a := ⟨allGaussVars Z i, hR hvR⟩
    have e1 : π f₀ = allGaussVars Z i := ho.2 i f₀ rfl
    have e2 : π' f₀ = Q.2 i := ho'.2 i f₀ rfl
    rw [← e1, ← e2]
    refine norm_sub_lt_norm_of_isMonomial Z.R₁ (centerSubalgebraSupAdjoin Z.R₁ a) hR π π' (fun f hf h1 => ?_) (fun i f hf => hsb.2 i f hf) f₀ (isMonomial_variables Z i)
    rw [norm_apply_eq_one_of_isCentredPoint Z.R₁ _ hR π hpt f hf h1]; exact LocalHenselizationNorms.norm_sub_lt_one_of_isInUnitBallOf hsb f

end BallPoints
end Specialization
end ChartDynamics
end Desingularization.LogResolution.PushedBall

end UnitMovesOnBalls

section VariableMovesOnBallPoints

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace Specialization
namespace BallPoints
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem exists_preimage_mem_centerLocalization_image (Z : GaussExtension Y) (H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b))
    (hH₀ : (Z.R₁.R : Set Ω) = centerLocalization (normValuation Ω) (Algebra.adjoin k ((fun f => Z.Qb f) '' (Desingularization.LogResolution.PushedBall.groundUnion κg H₀))))
    (y : Ω) (hy : y ∈ Z.R₁.R) : ∃ g B' : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, Z.Qb g = y ∧ ‖Z.Qb B'‖ = 1 ∧
      ∀ ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω, ‖ϑ B'‖ = 1 →
        ϑ g ∈ centerLocalization (normValuation Ω) (Algebra.adjoin k ((fun f => ϑ f) '' (Desingularization.LogResolution.PushedBall.groundUnion κg H₀))) := by
  have hy' : y ∈ centerLocalization (normValuation Ω) (Algebra.adjoin k ((fun f => Z.Qb f) '' (Desingularization.LogResolution.PushedBall.groundUnion κg H₀))) := by
    rw [← hH₀]; exact hy
  obtain ⟨A, hA, B, hB, wB, rfl⟩ := hy'
  have hmap : ∀ φ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω,
      Algebra.adjoin k ((fun f => φ f) '' (Desingularization.LogResolution.PushedBall.groundUnion κg H₀)) = (Algebra.adjoin k (Desingularization.LogResolution.PushedBall.groundUnion κg H₀)).map φ :=
    fun φ => (AlgHom.map_adjoin φ _).symm
  rw [hmap] at hA hB
  obtain ⟨A', hA', rfl⟩ := Subalgebra.mem_map.mp hA
  obtain ⟨B', hB', rfl⟩ := Subalgebra.mem_map.mp hB
  have nB : ‖Z.Qb B'‖ = 1 := by
    change ‖Z.Qb B'‖₊ = 1 at wB; have := congrArg (fun x : ℝ≥0 => (x : ℝ)) wB; simpa using this
  refine ⟨A' / B', B', by rw [map_div₀], nB, fun ϑ hϑ => ?_⟩
  rw [map_div₀]
  refine ⟨ϑ A', ?_, ϑ B', ?_, ?_, rfl⟩
  · rw [hmap]; exact Subalgebra.mem_map.mpr ⟨A', hA', rfl⟩
  · rw [hmap]; exact Subalgebra.mem_map.mpr ⟨B', hB', rfl⟩
  · change ‖ϑ B'‖₊ = 1; exact NNReal.eq (by simpa using hϑ)

theorem variables_mem_adjoinTuple (Z : GaussExtension Y) (l : Fin (Z.m + 1)) : allGaussVars Z l ∈ adjoinTuple (adjoinTuple K ![Y.u]) Z.b := by
  refine Fin.cases ?_ (fun j => ?_) l
  · exact (le_sup_left : adjoinTuple K ![Y.u] ≤ adjoinTuple (adjoinTuple K ![Y.u]) Z.b)
      ((le_sup_right : IntermediateField.adjoin k _ ≤ adjoinTuple K ![Y.u]) (IntermediateField.subset_adjoin k _ ⟨0, rfl⟩))
  · exact (le_sup_right : IntermediateField.adjoin k _ ≤ adjoinTuple (adjoinTuple K ![Y.u]) Z.b)
      (IntermediateField.subset_adjoin k _ ⟨j, rfl⟩)

theorem extendedPoint_variables (Z : GaussExtension Y) (l : Fin (Z.m + 1)) : Z.Qb ⟨allGaussVars Z l, variables_mem_adjoinTuple Z l⟩ = allGaussVars Z l := by
  refine Fin.cases ?_ (fun j => ?_) l
  · have hu : Y.u ∈ adjoinTuple K ![Y.u] :=
      (le_sup_right : IntermediateField.adjoin k _ ≤ adjoinTuple K ![Y.u]) (IntermediateField.subset_adjoin k _ ⟨0, rfl⟩)
    rw [Z.Qb_Q ⟨Y.u, hu⟩ _ rfl, Y.Q_u _ rfl]; rfl
  · exact Z.Qb_b j _ rfl

theorem norm_sub_variables_lt_on_ballPoints [CompleteSpace Ω] [IsAlgClosed Ω] (Z : GaussExtension Y) (j : Fin Z.m) (H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b))
    (hH₀ : (Z.R₁.R : Set Ω) = centerLocalization (normValuation Ω) (Algebra.adjoin k ((fun f => Z.Qb f) '' (Desingularization.LogResolution.PushedBall.groundUnion κg H₀))))
    (l : Fin (Z.m + 1)) (hIF : Z.R₁.IsMultipleOfFullMonomial (allGaussVars Z l)) :
    EventuallyAtGoodSpecializations Z j H₀ fun _ _ C' S => ∀ Q ∈ ballPoints Z C' S, ‖Q.2 l - allGaussVars Z l‖ < ‖allGaussVars Z l‖ := by
  have huR : allGaussVars Z l ∈ Z.R₁.R := mem_centerRing_of_isMultipleOfFullMonomial Z.R₁ _ hIF
  obtain ⟨e, he, we, cc, hcu⟩ := isMonomial_variables Z l
  obtain ⟨gu, Bu, hgu, nBu, tu⟩ := exists_preimage_mem_centerLocalization_image Z H₀ hH₀ _ huR
  obtain ⟨ge, Be, hge, nBe, te⟩ := exists_preimage_mem_centerLocalization_image Z H₀ hH₀ _ he
  classical
  refine ⟨{Bu, Be, ge}, fun c ϑ C' S hG hn Q hQ => ?_⟩
  obtain ⟨hTh, ⟨hCR, hOK⟩, ⟨hr, hx⟩, -, -, -, -, hS⟩ := hG
  have nB : ∀ h ∈ ({Bu, Be, ge} : Finset _), ‖ϑ h‖ = ‖Z.Qb h‖ := hn
  have inj : Function.Injective Z.Qb := Z.Qb.toRingHom.injective
  have gu_eq : gu = ⟨allGaussVars Z l, variables_mem_adjoinTuple Z l⟩ := inj (by rw [hgu, extendedPoint_variables])
  have ϑu : ϑ ⟨allGaussVars Z l, variables_mem_adjoinTuple Z l⟩ = allGaussVars Z l := hTh.2 l _ rfl
  have hCRs : ∀ f, f ∈ centerLocalization (normValuation Ω) (Algebra.adjoin k ((fun f => ϑ f) '' (Desingularization.LogResolution.PushedBall.groundUnion κg H₀))) → f ∈ C'.R := by
    intro f hf; rw [← SetLike.mem_coe, hCR]; exact hf
  have uC : allGaussVars Z l ∈ C'.R := by
    have := tu ϑ (by rw [nB Bu (by simp), nBu]); rw [gu_eq, ϑu] at this; exact hCRs _ this
  have eC : ϑ ge ∈ C'.R := hCRs _ (te ϑ (by rw [nB Be (by simp), nBe]))
  have eN : ‖ϑ ge‖ = 1 := by
    rw [nB ge (by simp), hge]; change ‖e‖₊ = 1 at we; have := congrArg (fun x : ℝ≥0 => (x : ℝ)) we; simpa using this
  choose fx hfx using hx
  have hprod : ∀ φ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω, φ (ge * ∏ i, fx i ^ cc (Fin.cast hr i)) =
      φ ge * ∏ i, φ (fx i) ^ cc (Fin.cast hr i) := by
    intro φ; rw [map_mul, map_prod]; simp only [map_zpow₀]
  have hrel : ⟨allGaussVars Z l, variables_mem_adjoinTuple Z l⟩ = ge * ∏ i, fx i ^ cc (Fin.cast hr i) := by
    apply inj
    rw [extendedPoint_variables, hprod, hge]
    refine hcu.trans ?_
    congr 1
    rw [← (finCongr hr).prod_comp fun j => Z.R₁.x j ^ cc j]
    exact Finset.prod_congr rfl fun i _ => by rw [(hfx i).1]; rfl
  have umono : C'.IsMonomial (allGaussVars Z l) := by
    refine ⟨ϑ ge, eC, by change ‖ϑ ge‖₊ = 1; exact NNReal.eq (by simpa using eN), fun i => cc (Fin.cast hr i), ?_⟩
    calc allGaussVars Z l = ϑ ⟨allGaussVars Z l, variables_mem_adjoinTuple Z l⟩ := ϑu.symm
      _ = ϑ (ge * ∏ i, fx i ^ cc (Fin.cast hr i)) := by rw [hrel]
      _ = ϑ ge * ∏ i, C'.x i ^ cc (Fin.cast hr i) := by
        rw [hprod]; congr 1; exact Finset.prod_congr rfl fun i _ => by rw [(hfx i).2]
  obtain ⟨π, hπ, -, -, hv⟩ := hQ
  have hRS : C'.R ≤ S := LocalHenselizationNorms.centerRing_le_localHenselization hOK.2.2 hS
  let z : S := ⟨allGaussVars Z l, hRS uC⟩
  rw [hv l z rfl]
  have := norm_sub_lt_norm_of_isMonomial C' S hRS S.val π (fun f _ h1 => by
      have := IsInUnitBall.normValuation_sub_lt_one hπ f; simp only [Subalgebra.coe_val]; rw [h1]
      change ‖π f - f‖₊ < 1 at this; exact_mod_cast this)
    (fun i f hf => by
      have := hπ.2 i f hf; simp only [Subalgebra.coe_val]; rw [← hf] at this
      change ‖π f - f‖₊ < ‖(f : Ω)‖₊ at this; exact_mod_cast this) z umono
  simpa [z] using this

theorem varsMoveLessOnBallPoints : VarsMoveLessOnBallPoints (X := X) (Y := Y) := by
  intro Z j _ D H₀ hc
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, _, _, -, hIF, -, -, -, hH₀⟩ := hc
  classical
  choose H hH using fun l => norm_sub_variables_lt_on_ballPoints Z j H₀ hH₀ l (hIF l)
  refine ⟨Finset.univ.biUnion H, fun c ϑ C' S hG hn Q hQ l => ?_⟩
  exact hH l c ϑ C' S hG (fun h hh => hn h (Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ _, hh⟩)) Q hQ

end BallPoints
end Specialization
end ChartDynamics
end Desingularization.LogResolution.PushedBall

end VariableMovesOnBallPoints
