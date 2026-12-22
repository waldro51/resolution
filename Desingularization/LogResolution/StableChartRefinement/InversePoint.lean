module

public import Desingularization.LogResolution.StableChartRefinement.ConstantParameterPoint
public import Desingularization.LogResolution.StableChartRefinement.HenselizationInProductCharts

@[expose] public section

section ThirdChartCenterRing

section ParameterPoint

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace Specialization
namespace PushedChart
namespace PushedChartHenselizationContains
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem firstChart_centerRing_le_thirdChart : X.C₁.R ≤ X.C₃.R := fun _ h => (X.h₃ true).le.1.1 ((X.h₂ true).le.1.1 h)

theorem ofBaseField_ne_zero (Z : GaussExtension Y) {z : K} (hz : z ≠ 0) : ofBaseField Z z ≠ 0 := by
  intro h; apply hz
  have : ((ofBaseField Z z : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) : Ω) = 0 := by rw [h]; rfl
  exact Subtype.ext this

noncomputable def parameterDivUnit (Y : PushedValuationWithFamilies X) (w : Fin X.e → Ω) : Fin X.e → Ω := fun i => w i / Y.u

noncomputable def pointAtParameter (Y : PushedValuationWithFamilies X) (w : Fin X.e → Ω) : MvPolynomial (Fin X.e) (centerSubring X.C₄) →+* Ω :=
  Desingularization.HenselianFunctions.evalPoint (identityPoint X) fun i => identityPoint X X.ν₄ * parameterDivUnit Y w i

theorem norm_parameterDivUnit_le_inv_gaussRadius {w : Fin X.e → Ω} (hw : ∀ i, ‖w i‖ ≤ 1) (i : Fin X.e) : ‖parameterDivUnit Y w i‖ ≤ (Y.ru : ℝ)⁻¹ := by
  simp only [parameterDivUnit, norm_div, norm_gaussVariable]
  exact div_le_of_le_mul₀ (NNReal.coe_nonneg _) (by positivity)
    (by rw [inv_mul_cancel₀ (by exact_mod_cast (ne_of_gt Y.ru_pos))]; exact hw i)

theorem norm_mul_parameterDivUnit_le_one {w : Fin X.e → Ω} (hw : ∀ i, ‖w i‖ ≤ 1) (i : Fin X.e) {ν : Ω} (hν : X.ρ * ‖ν‖₊ ≤ 1) :
    ‖ν * parameterDivUnit Y w i‖ ≤ 1 := by
  rw [norm_mul]
  have h1 : ‖parameterDivUnit Y w i‖ ≤ X.ρ := (norm_parameterDivUnit_le_inv_gaussRadius hw i).trans (inv_gaussRadius_le_radius Y)
  have h2 : (X.ρ : ℝ) * ‖ν‖ ≤ 1 := by exact_mod_cast hν
  calc ‖ν‖ * ‖parameterDivUnit Y w i‖ ≤ ‖ν‖ * X.ρ := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ = X.ρ * ‖ν‖ := mul_comm _ _
    _ ≤ 1 := h2

theorem isAdmissible_pointAtParameter {w : Fin X.e → Ω} (hw : ∀ i, ‖w i‖ ≤ 1) :
    Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (centerSubring X.C₄) X.e) (pointAtParameter Y w) := by
  refine PointExtension.isAdmissible_evalPoint_of_norm_le_one (centerSubring X.C₄) (identityPoint X) (fun r => ⟨norm_identityPoint_le_one r, fun h => ?_⟩) _ (fun i => ?_)
  · have : normValuation Ω (((r : K) : Ω)) < 1 := h
    rw [normValuation_eq_nnnorm] at this
    exact_mod_cast this
  · exact norm_mul_parameterDivUnit_le_one hw i X.ν_le.2.2

theorem norm_aeval_le_one (hB : IsLargeHahnField k Ω) {ω : Ω} (hω : ‖ω‖ ≤ 1) (g : Polynomial k) :
    ‖Polynomial.aeval ω g‖ ≤ 1 := by
  rw [Polynomial.aeval_eq_sum_range]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => ?_
  rw [Algebra.smul_def, norm_mul, norm_pow]
  exact mul_le_one₀ (norm_algebraMap_le_one hB _) (by positivity) (pow_le_one₀ (norm_nonneg _) hω)

theorem norm_constantsAtRatio_le_one (hB : IsLargeHahnField k Ω) (Z : GaussExtension Y) {j : Fin Z.m} (hj : Z.r j = Y.ru) (c : Fin X.e → Polynomial k)
    (i : Fin X.e) : ‖constantsAtRatio Z j c i‖ ≤ 1 := by
  refine norm_aeval_le_one hB ?_ (c i)
  have hb : ‖Z.b j‖₊ = Z.r j := Z.gauss.1 j
  have hu : ‖Y.u‖ = Y.ru := norm_gaussVariable Y
  have hr : (0 : ℝ) < Y.ru := by exact_mod_cast Y.ru_pos
  rw [norm_div, hu, ← coe_nnnorm, hb, hj, div_self hr.ne']

theorem apply_ofBaseField_eq_fourthPointMap (hB : IsLargeHahnField k Ω) (hc : CompleteSpace Ω) (hΩ : IsAlgClosed Ω) (hk : Desingularization.LogResolution.IsPerfectPrimeField k)
    {Z : GaussExtension Y} {j : Fin Z.m} (hj : Z.r j = Y.ru) {c : Fin X.e → Polynomial k}
    {ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω} (hϑ : IsSpecialisationAt Z j c ϑ)
    (b : centerSubring X.C₁) (b₃ : centerSubring X.C₃) (hbb : (b : K) = b₃) : ϑ (ofBaseField Z (b : K)) = X.T₄ (pointAtParameter Y (constantsAtRatio Z j c)) b₃ := by
  let π₂ : centerSubring X.C₂ →+* Ω := K.val.toRingHom.comp (centerSubring X.C₂).subtype
  have hw := norm_constantsAtRatio_le_one hB Z hj c
  have h1 := hϑ.1 π₂ (fun _ => rfl) b (ofBaseField Z (b : K)) rfl
  have := hc; have := hΩ
  have h2 := AdditiveWords.ScaledPointMaps.secondPointMapAtScaled_eq_fourthPointMapAtScaled Z b b₃ hbb _ hw
  rw [AdditiveWords.ScaledPointMaps.secondPointMapAtScaled, AdditiveWords.ScaledPointMaps.fourthPointMapAtScaled, AdditiveWords.ScaledPointMaps.evalPoint_comp_scaleVarsHom, AdditiveWords.ScaledPointMaps.evalPoint_comp_scaleVarsHom, AdditiveWords.ScaledPointMaps.integerInclusion_comp_centerSubringToInteger,
    AdditiveWords.ScaledPointMaps.integerInclusion_comp_centerSubringToInteger] at h2
  have e2 : (fun i => AdditiveWords.ScaledPointMaps.integerInclusion Z (AdditiveWords.ScaledPointMaps.secondScaleDivGaussVariable Z) * constantsAtRatio Z j c i) = fun i => π₂ X.ν₂ * (constantsAtRatio Z j c i / Y.u) :=
    funext fun i => by
      show ((X.ν₂ : K) : Ω) / Y.u * constantsAtRatio Z j c i = ((X.ν₂ : K) : Ω) * (constantsAtRatio Z j c i / Y.u); ring
  have e4 : (fun i => AdditiveWords.ScaledPointMaps.integerInclusion Z (AdditiveWords.ScaledPointMaps.fourthScaleDivGaussVariable Z) * constantsAtRatio Z j c i) = fun i => identityPoint X X.ν₄ * parameterDivUnit Y (constantsAtRatio Z j c) i :=
    funext fun i => by
      show ((X.ν₄ : K) : Ω) / Y.u * constantsAtRatio Z j c i = ((X.ν₄ : K) : Ω) * (constantsAtRatio Z j c i / Y.u); ring
  rw [e2, e4] at h2
  rw [h1]; exact h2

theorem apply_eq_fourthPointMap_of_isSpecialisationAt (hB : IsLargeHahnField k Ω) (hc : CompleteSpace Ω) (hΩ : IsAlgClosed Ω) (hk : Desingularization.LogResolution.IsPerfectPrimeField k)
    {Z : GaussExtension Y} {j : Fin Z.m} (hj : Z.r j = Y.ru) {c : Fin X.e → Polynomial k}
    {ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω} (hϑ : IsSpecialisationAt Z j c ϑ)
    (b : centerSubring X.C₃) (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (hf : (f : Ω) = ((b : K) : Ω)) :
    ϑ f = X.T₄ (pointAtParameter Y (constantsAtRatio Z j c)) b := by
  obtain ⟨κ, B, hB1, hRB⟩ := X.C₁.aff
  have hBR : ∀ g ∈ B, g ∈ X.C₁.R := fun g hg => by
    rw [← SetLike.mem_coe, hRB]; exact ⟨g, hg, 1, one_mem _, map_one _, (div_one g).symm⟩
  have hBK : ∀ g ∈ B, g ∈ K := fun g hg => (hB1.2.2 g).2 ⟨g, hg, 1, one_mem _, (div_one g).symm⟩
  obtain ⟨g, hg, h, hh, hgh⟩ := (hB1.2.2 ((b : K) : Ω)).1 (b : K).2
  have hfb : f = ofBaseField Z (b : K) := Subtype.ext hf
  subst hfb
  by_cases h0 : h = 0
  · have hb0 : (b : K) = 0 := by
      apply Subtype.ext; show ((b : K) : Ω) = 0; rw [hgh, h0, div_zero]
    have hb0' : b = 0 := Subtype.ext hb0
    subst hb0'
    have : ofBaseField Z ((0 : centerSubring X.C₃) : K) = 0 := Subtype.ext (by rfl)
    rw [this, map_zero, map_zero]
  let gK : K := ⟨g, hBK g hg⟩
  let hK : K := ⟨h, hBK h hh⟩
  let g₁ : centerSubring X.C₁ := ⟨gK, hBR g hg⟩
  let h₁ : centerSubring X.C₁ := ⟨hK, hBR h hh⟩
  let g₃ : centerSubring X.C₃ := ⟨gK, firstChart_centerRing_le_thirdChart (hBR g hg)⟩
  let h₃ : centerSubring X.C₃ := ⟨hK, firstChart_centerRing_le_thirdChart (hBR h hh)⟩
  have eg := apply_ofBaseField_eq_fourthPointMap hB hc hΩ hk hj hϑ g₁ g₃ rfl
  have eh := apply_ofBaseField_eq_fourthPointMap hB hc hΩ hk hj hϑ h₁ h₃ rfl
  have hK0 : hK ≠ 0 := fun e => h0 (congrArg Subtype.val e)
  have ehne : ϑ (ofBaseField Z hK) ≠ 0 := by
    intro e; exact ofBaseField_ne_zero Z hK0 ((map_eq_zero_iff ϑ ϑ.toRingHom.injective).1 e)
  have hmul3 : b * h₃ = g₃ := by
    apply Subtype.ext; apply Subtype.ext
    show ((b : K) : Ω) * h = g
    rw [hgh]; field_simp
  have hmulL : ofBaseField Z (b : K) * ofBaseField Z hK = ofBaseField Z gK := by
    apply Subtype.ext; show ((b : K) : Ω) * h = g
    rw [hgh]; field_simp
  have e1 : X.T₄ (pointAtParameter Y (constantsAtRatio Z j c)) b * X.T₄ (pointAtParameter Y (constantsAtRatio Z j c)) h₃ = X.T₄ (pointAtParameter Y (constantsAtRatio Z j c)) g₃ := by
    rw [← map_mul, hmul3]
  have e2 : ϑ (ofBaseField Z (b : K)) * ϑ (ofBaseField Z hK) = ϑ (ofBaseField Z gK) := by rw [← map_mul, hmulL]
  have eh' : ϑ (ofBaseField Z hK) = X.T₄ (pointAtParameter Y (constantsAtRatio Z j c)) h₃ := eh
  have eg' : ϑ (ofBaseField Z gK) = X.T₄ (pointAtParameter Y (constantsAtRatio Z j c)) g₃ := eg
  rw [← eh', ← eg', ← e2] at e1
  exact (mul_right_cancel₀ ehne e1).symm

theorem norm_fourthPointMap_pointAtParameter_sub_lt_one (hc : CompleteSpace Ω) (hΩ : IsAlgClosed Ω) {w : Fin X.e → Ω} (hw : ∀ i, ‖w i‖ ≤ 1)
    (b : centerSubring X.C₃) : ‖X.T₄ (pointAtParameter Y w) b - ((b : K) : Ω)‖ < 1 ∧ ‖X.T₄ (pointAtParameter Y w) b‖ ≤ 1 := by
  have := hc; have := hΩ
  let b' : centerSubring X.C₄ := ⟨b, X.h₄.le.1.1 b.2⟩
  have hf := X.h₄.hf b b' rfl
  have h := IsPresentedFunction.norm_sub_lt_one_and_norm_le_one hf (pointAtParameter Y w) (isAdmissible_pointAtParameter hw)
  have e : pointAtParameter Y w (MvPolynomial.C b') = ((b : K) : Ω) := by
    simp only [pointAtParameter, Desingularization.HenselianFunctions.evalPoint, MvPolynomial.eval₂Hom_C]; rfl
  rw [e] at h
  exact h

theorem norm_fourthPointMap_constantsAtRatio_sub_lt_one (hB : IsLargeHahnField k Ω) (hc : CompleteSpace Ω) (hΩ : IsAlgClosed Ω) {Z : GaussExtension Y} {j : Fin Z.m}
    (hj : Z.r j = Y.ru) (c : Fin X.e → Polynomial k) (b : centerSubring X.C₃) :
    ‖X.T₄ (pointAtParameter Y (constantsAtRatio Z j c)) b - ((b : K) : Ω)‖ < 1 ∧ ‖X.T₄ (pointAtParameter Y (constantsAtRatio Z j c)) b‖ ≤ 1 :=
  norm_fourthPointMap_pointAtParameter_sub_lt_one hc hΩ (norm_constantsAtRatio_le_one hB Z hj c) b

end PushedChartHenselizationContains
end PushedChart
end Specialization
end ChartDynamics
end Desingularization.LogResolution.PushedBall

end ParameterPoint

section ChartCoordPreimage

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace Specialization
namespace PushedChart
namespace PushedChartHenselizationContains
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem mem_of_mem_centerRing {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) {f : Ω} (hf : f ∈ C.R) : f ∈ L := by
  obtain ⟨κ, B, hB, hR⟩ := C.aff
  rw [← SetLike.mem_coe, hR] at hf
  obtain ⟨g, hg, h, hh, -, rfl⟩ := hf
  exact div_mem ((hB.2.2 g).2 ⟨g, hg, 1, one_mem _, (div_one g).symm⟩)
    ((hB.2.2 h).2 ⟨h, hh, 1, one_mem _, (div_one h).symm⟩)

theorem inv_mem_centerRing_of_norm_eq_one {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L) {f : Ω} (hf : f ∈ C.R) (h1 : ‖f‖ = 1) :
    f⁻¹ ∈ C.R := by
  obtain ⟨κ, B, -, hR⟩ := C.aff
  rw [← SetLike.mem_coe, hR] at hf ⊢
  obtain ⟨g, hg, h, hh, hh1, rfl⟩ := hf
  have hhn : ‖h‖ = 1 := by rw [← coe_nnnorm, ← normValuation_eq_nnnorm, hh1]; rfl
  have hgn : ‖g‖ = 1 := by rw [norm_div, hhn, div_one] at h1; exact h1
  refine ⟨h, hh, g, hg, ?_, by rw [inv_div]⟩
  rw [normValuation_eq_nnnorm]; exact NNReal.eq (by rw [coe_nnnorm]; exact hgn)

theorem norm_eq_one_of_norm_sub_lt_one {x y : Ω} (hx : ‖x‖ = 1) (h : ‖y - x‖ < 1) : ‖y‖ = 1 := by
  have h1 : ‖y - x‖ < ‖x‖ := by rw [hx]; exact h
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_lt h1)
  rw [sub_add_cancel, max_eq_right h1.le] at this
  rw [this, hx]

noncomputable def chartCoordPreimage (Z : GaussExtension Y) (i : Fin Z.R₁.r) : adjoinTuple (adjoinTuple K ![Y.u]) Z.b :=
  Classical.choose (AlgHom.mem_fieldRange.1 (mem_of_mem_centerRing Z.R₁ (Z.R₁.x_mem i).1))

theorem extendedPoint_chartCoordPreimage (Z : GaussExtension Y) (i : Fin Z.R₁.r) : Z.Qb (chartCoordPreimage Z i) = Z.R₁.x i :=
  Classical.choose_spec (AlgHom.mem_fieldRange.1 (mem_of_mem_centerRing Z.R₁ (Z.R₁.x_mem i).1))

theorem monomialCoords_eq_apply_chartCoordPreimage {Z : GaussExtension Y} {ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω} {C' : ValuationChart (normValuation Ω) ϑ.fieldRange}
    (hr : C'.r = Z.R₁.r) (hX : ∀ i, IsTransportOf Z ϑ (Z.R₁.x (Fin.cast hr i)) (C'.x i)) (i : Fin C'.r) :
    C'.x i = ϑ (chartCoordPreimage Z (Fin.cast hr i)) := by
  obtain ⟨f, hf1, hf2⟩ := hX i
  have : f = chartCoordPreimage Z (Fin.cast hr i) := Z.Qb.toRingHom.injective (by
    show Z.Qb f = Z.Qb (chartCoordPreimage Z (Fin.cast hr i)); rw [hf1, extendedPoint_chartCoordPreimage])
  rw [← hf2, this]

theorem prod_monomialCoords_zpow_eq_apply {Z : GaussExtension Y} {ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω} {C' : ValuationChart (normValuation Ω) ϑ.fieldRange}
    (hr : C'.r = Z.R₁.r) (hX : ∀ i, IsTransportOf Z ϑ (Z.R₁.x (Fin.cast hr i)) (C'.x i)) (a : Fin Z.R₁.r → ℤ) :
    ∏ i, C'.x i ^ a (Fin.cast hr i) = ϑ (∏ l, chartCoordPreimage Z l ^ a l) := by
  rw [map_prod]
  simp_rw [map_zpow₀, monomialCoords_eq_apply_chartCoordPreimage hr hX]
  exact Fintype.prod_equiv (finCongr hr) _ _ (fun i => rfl)

theorem prod_monomialCoords_eq_apply {Z : GaussExtension Y} {ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω} {C' : ValuationChart (normValuation Ω) ϑ.fieldRange}
    (hr : C'.r = Z.R₁.r) (hX : ∀ i, IsTransportOf Z ϑ (Z.R₁.x (Fin.cast hr i)) (C'.x i)) :
    ∏ i, C'.x i = ϑ (∏ l, chartCoordPreimage Z l) := by
  rw [map_prod]
  simp_rw [monomialCoords_eq_apply_chartCoordPreimage hr hX]
  exact Fintype.prod_equiv (finCongr hr) _ _ (fun i => rfl)

theorem extendedPoint_prod_chartCoordPreimage_zpow (Z : GaussExtension Y) (a : Fin Z.R₁.r → ℤ) : Z.Qb (∏ l, chartCoordPreimage Z l ^ a l) = ∏ l, Z.R₁.x l ^ a l := by
  rw [map_prod]; simp_rw [map_zpow₀, extendedPoint_chartCoordPreimage]

theorem extendedPoint_prod_chartCoordPreimage (Z : GaussExtension Y) : Z.Qb (∏ l, chartCoordPreimage Z l) = ∏ l, Z.R₁.x l := by
  rw [map_prod]; simp_rw [extendedPoint_chartCoordPreimage]

theorem chartCoordPreimage_ne_zero (Z : GaussExtension Y) (l : Fin Z.R₁.r) : chartCoordPreimage Z l ≠ 0 := by
  intro h
  have := extendedPoint_chartCoordPreimage Z l
  rw [h, map_zero] at this
  exact Z.R₁.valIndep.1 l this.symm

theorem exists_preservesNormsOn_isMultipleOfFullMonomial {Z : GaussExtension Y} {H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)} (hG : IsChartRingGenerator Z H₀) {ι : Type*} [Fintype ι]
    (F : ι → adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (hF : ∀ i, Z.R₁.IsMultipleOfFullMonomial (Z.Qb (F i))) :
    ∃ H : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b), ∀ ϑ, PreservesNormsOn Z H ϑ → ∀ C' : ValuationChart (normValuation Ω) ϑ.fieldRange,
      IsImageCenterChart Z H₀ ϑ C' → HasTransportedParams Z ϑ C' → ∀ i, ϑ (F i) / ∏ l, C'.x l ∈ C'.R := by
  obtain ⟨H, hH⟩ := exists_preservesNormsOn_family_mem_centerRing hG (fun i => F i / ∏ l, chartCoordPreimage Z l) (fun i => by
    rw [map_div₀, extendedPoint_prod_chartCoordPreimage]; exact hF i)
  refine ⟨H, fun ϑ hK C' hR ⟨hr, hX⟩ i => ?_⟩
  have := (hH ϑ hK C' hR i).1
  rw [map_div₀] at this
  rw [prod_monomialCoords_eq_apply hr hX]; exact this

theorem exists_preservesNormsOn_isMonomial {Z : GaussExtension Y} {H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)} (hG : IsChartRingGenerator Z H₀) {ι : Type*} [Fintype ι]
    (F : ι → adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (hF : ∀ i, Z.R₁.IsMonomial (Z.Qb (F i))) :
    ∃ H : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b), ∀ ϑ, PreservesNormsOn Z H ϑ → ∀ C' : ValuationChart (normValuation Ω) ϑ.fieldRange,
      IsImageCenterChart Z H₀ ϑ C' → HasTransportedParams Z ϑ C' → ∀ i, ∃ (ε : Ω) (e : Fin C'.r → ℤ), ε ∈ C'.R ∧ ‖ε‖ = 1 ∧
        ϑ (F i) = ε * ∏ l, C'.x l ^ e l := by
  choose e he h1 a ha using hF
  obtain ⟨H, hH⟩ := exists_preservesNormsOn_family_mem_centerRing hG (fun i => F i / ∏ l, chartCoordPreimage Z l ^ a i l) (fun i => by
    rw [map_div₀, extendedPoint_prod_chartCoordPreimage_zpow, ha i]
    have hne : ∏ l, Z.R₁.x l ^ a i l ≠ 0 :=
      Finset.prod_ne_zero_iff.2 (fun l _ => zpow_ne_zero _ (Z.R₁.valIndep.1 l))
    rw [mul_div_cancel_right₀ _ hne]; exact he i)
  refine ⟨H, fun ϑ hK C' hR ⟨hr, hX⟩ i => ?_⟩
  obtain ⟨hm, hn⟩ := hH ϑ hK C' hR i
  refine ⟨ϑ (F i / ∏ l, chartCoordPreimage Z l ^ a i l), fun l => a i (Fin.cast hr l), hm, ?_, ?_⟩
  · rw [hn, map_div₀, extendedPoint_prod_chartCoordPreimage_zpow, ha i]
    have hne : ∏ l, Z.R₁.x l ^ a i l ≠ 0 :=
      Finset.prod_ne_zero_iff.2 (fun l _ => zpow_ne_zero _ (Z.R₁.valIndep.1 l))
    rw [mul_div_cancel_right₀ _ hne]
    have := h1 i; rw [normValuation_eq_nnnorm] at this
    rw [← coe_nnnorm, this]; rfl
  · rw [prod_monomialCoords_zpow_eq_apply hr hX, ← map_mul, div_mul_cancel₀]
    exact Finset.prod_ne_zero_iff.2 (fun l _ => zpow_ne_zero _ (chartCoordPreimage_ne_zero Z l))

end PushedChartHenselizationContains
end PushedChart
end Specialization
end ChartDynamics
end Desingularization.LogResolution.PushedBall

end ChartCoordPreimage

section ThirdChartCenterRing

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace Specialization
namespace PushedChart
namespace PushedChartHenselizationContains
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem exists_preservesNormsOn_thirdChart_mem_centerRing (hB : IsLargeHahnField k Ω) (hc : CompleteSpace Ω) (hΩ : IsAlgClosed Ω) (hk : Desingularization.LogResolution.IsPerfectPrimeField k)
    {Z : GaussExtension Y} {j : Fin Z.m} (hj : Z.r j = Y.ru) {H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)} (hG : IsChartRingGenerator Z H₀) :
    ∃ H : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b), ∀ c ϑ, IsSpecialisationAt Z j c ϑ → PreservesNormsOn Z H ϑ → ∀ C' : ValuationChart (normValuation Ω) ϑ.fieldRange,
      IsImageCenterChart Z H₀ ϑ C' → ∀ (b : centerSubring X.C₃) (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b), (f : Ω) = ((b : K) : Ω) → ϑ f ∈ C'.R := by
  classical
  haveI := hk
  obtain ⟨B, hB1, hRB⟩ := X.thirdChart_isCenterOfFiniteType
  obtain ⟨s, hs⟩ := hB1.1.2.2
  have hBR : ∀ g ∈ B, g ∈ X.C₃.R := fun g hg => by
    rw [← SetLike.mem_coe, hRB]; exact ⟨g, hg, 1, one_mem _, map_one _, (div_one g).symm⟩
  have hBK : ∀ g ∈ B, g ∈ K := fun g hg => (hB1.2.2 g).2 ⟨g, hg, 1, one_mem _, (div_one g).symm⟩
  have hsB : ∀ g ∈ s, g ∈ B := fun g hg => hs ▸ Algebra.subset_adjoin (Or.inr hg)
  let F : s → adjoinTuple (adjoinTuple K ![Y.u]) Z.b := fun g => ofBaseField Z ⟨g, hBK g (hsB g g.2)⟩
  obtain ⟨H, hH⟩ := exists_preservesNormsOn_family_mem_centerRing hG F (fun g => (Z.above (F g) (hBR g (hsB g g.2))).1)
  refine ⟨H, fun c ϑ hϑ hK C' hR b f hf => ?_⟩
  let T : Subalgebra k Ω := (C'.R.comap ϑ).map (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val
  have hsT : (s : Set Ω) ⊆ T := fun g hg => ⟨F ⟨g, hg⟩, (hH ϑ hK C' hR ⟨g, hg⟩).1, rfl⟩
  have hBT : B ≤ T := by
    rw [hs]; refine Algebra.adjoin_le ?_
    rintro g (hg | hg)
    · exact ⟨ofBaseField Z ⟨g, X.mem_of_mem_ground g hg⟩, mem_centerRing_of_isCenterOfFiniteType hR.2.2.2 _ ⟨ofBaseField Z ⟨g, X.mem_of_mem_ground g hg⟩, hg, rfl⟩, rfl⟩
    · exact hsT hg
  have hb : ((b : K) : Ω) ∈ (X.C₃.R : Set Ω) := b.2
  rw [hRB] at hb
  obtain ⟨g, hg, h, hh, hh1, hgh⟩ := hb
  obtain ⟨fg, hfg, hfg'⟩ := hBT hg
  obtain ⟨fh, hfh, hfh0⟩ := hBT hh
  have hfh' : (fh : Ω) = h := hfh0
  have hfg2 : (fg : Ω) = g := hfg'
  have hhn : ‖h‖ = 1 := by rw [← coe_nnnorm, ← normValuation_eq_nnnorm, hh1]; rfl
  let bh : centerSubring X.C₃ := ⟨⟨h, hBK h hh⟩, hBR h hh⟩
  have eth := apply_eq_fourthPointMap_of_isSpecialisationAt hB hc hΩ hk hj hϑ bh fh hfh'
  have hcl := (norm_fourthPointMap_constantsAtRatio_sub_lt_one (Y := Y) hB hc hΩ hj c bh).1
  rw [← eth] at hcl
  have hn1 : ‖ϑ fh‖ = 1 := norm_eq_one_of_norm_sub_lt_one hhn hcl
  have hne : ϑ fh ≠ 0 := by intro e; rw [e, norm_zero] at hn1; exact zero_ne_one hn1
  have hmul : f * fh = fg := by
    apply Subtype.ext
    show (f : Ω) * fh = fg
    rw [hf, hgh, hfh', hfg2]
    have : h ≠ 0 := by intro e; rw [e, norm_zero] at hhn; exact zero_ne_one hhn
    field_simp
  have e1 : ϑ f = ϑ fg * (ϑ fh)⁻¹ := by rw [← hmul, map_mul, mul_inv_cancel_right₀ hne]
  rw [e1]
  exact mul_mem hfg (inv_mem_centerRing_of_norm_eq_one C' hfh hn1)

end PushedChartHenselizationContains
end PushedChart
end Specialization
end ChartDynamics
end Desingularization.LogResolution.PushedBall

end ThirdChartCenterRing

end ThirdChartCenterRing

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace Specialization
namespace PushedChart
namespace PushedChartHenselizationContains
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem normValuation_algebraMap_eq_one (hB : IsLargeHahnField k Ω) : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1 := fun c hc0 => by
  ext; simpa using hB.triv c hc0

theorem exists_subalgebra_eq_localHenselization (hB : IsLargeHahnField k Ω) (hc : CompleteSpace Ω) (hΩ : IsAlgClosed Ω) (hk : Desingularization.LogResolution.IsPerfectPrimeField k) {L : IntermediateField k Ω} {κ : Subfield Ω} (C : ValuationChart (normValuation Ω) L)
    (hG : C.IsCenterOfFiniteType κ) :
    ∃ S : Subalgebra k Ω, (S : Set Ω) = localHenselization κ (normValuation Ω) C.R ∧ C.R ≤ S ∧ (∀ f ∈ S, ‖f‖ ≤ 1) ∧
      ∀ f ∈ S, ‖f‖ = 1 → f⁻¹ ∈ S := by
  have := hc; have := hΩ; have := hk
  obtain ⟨S, hS, hRS, h1, hinv⟩ := (HahnFieldRefinements.chartHenselizationClosed (normValuation_algebraMap_eq_one hB) κ L C hG).1
  refine ⟨S, hS, hRS, fun f hf => ?_, fun f hf hn => hinv f hf ?_⟩
  · have := h1 f hf; rw [normValuation_eq_nnnorm] at this; exact_mod_cast this
  · rw [normValuation_eq_nnnorm]; exact NNReal.eq (by rw [coe_nnnorm]; exact hn)

noncomputable def inversePoint (Y : PushedValuationWithFamilies X) (w : Fin X.e → Ω) : MvPolynomial (Fin X.e) (centerSubring X.C₃) →+* Ω :=
  Desingularization.HenselianFunctions.evalPoint (X.T₄ (pointAtParameter Y w)) fun i => X.T₄ (pointAtParameter Y w) X.ν₃ * parameterDivUnit Y w i

theorem secondChart_mem_localHenselization_of_isSpecializationAt (hB : IsLargeHahnField k Ω) (hc : CompleteSpace Ω) (hΩ : IsAlgClosed Ω) (hk : Desingularization.LogResolution.IsPerfectPrimeField k)
    (hTowerExtensionInverse : ThetaInverseExtensionComp (X := X)) (hV : IsValuedFunctionFieldOverGround κg K) (hGa : IsGaussTuple (normValuation Ω) K.val a 1) {Z : GaussExtension Y} {j : Fin Z.m} (hj : Z.r j = Y.ru) {c : Fin X.e → Polynomial k}
    {ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω} (hϑ : IsSpecialisationAt Z j c ϑ) {C' : ValuationChart (normValuation Ω) ϑ.fieldRange}
    (hGC : C'.IsCenterOfFiniteType (movedGround κg ϑ)) (hChartImageMem : ∀ (b : centerSubring X.C₃) (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b), (f : Ω) = ((b : K) : Ω) → ϑ f ∈ C'.R)
    (hNu : ∀ i, ϑ (ofBaseField Z (X.ν₃ : K)) * parameterDivUnit Y (constantsAtRatio Z j c) i ∈ C'.R) :
    (∀ b : centerSubring X.C₂, ((b : K) : Ω) ∈ localHenselization (movedGround κg ϑ) (normValuation Ω) C'.R) ∧
    (∀ b : centerSubring X.C₂, X.C₂.IsMonomial ((b : K) : Ω) → ∃ y, y ∈ localHenselization (movedGround κg ϑ) (normValuation Ω) C'.R ∧ ‖y‖ = 1 ∧
      ((b : K) : Ω) = ϑ (ofBaseField Z (b : K)) * y) ∧
    ((∀ b : centerSubring X.C₃, ‖((b : K) : Ω)‖ < 1 → ϑ (ofBaseField Z (b : K)) / ∏ i, C'.x i ∈ C'.R) →
      ∀ b : centerSubring X.C₂, (((b : K) : Ω) - ϑ (ofBaseField Z (b : K))) / ∏ i, C'.x i ∈ localHenselization (movedGround κg ϑ) (normValuation Ω) C'.R) := by
  have := hc; have := hΩ; have := hk
  obtain ⟨S, hS, hRS, hS1, hSinv⟩ := exists_subalgebra_eq_localHenselization hB hc hΩ hk C' hGC
  have hSl : ∀ x, x ∈ S → x ∈ localHenselization (movedGround κg ϑ) (normValuation Ω) C'.R := fun x hx => by rw [← hS]; exact hx
  have hHenselValues := henselianFunctionValuesMemHenselization (k := k) (Ω := Ω) (normValuation_algebraMap_eq_one hB)
  have hth : ∀ r : centerSubring X.C₃, X.T₄ (pointAtParameter Y (constantsAtRatio Z j c)) r = ϑ (ofBaseField Z (r : K)) := fun r =>
    (apply_eq_fourthPointMap_of_isSpecialisationAt hB hc hΩ hk hj hϑ r (ofBaseField Z (r : K)) rfl).symm
  have hcoef : ∀ r : centerSubring X.C₃, X.T₄ (pointAtParameter Y (constantsAtRatio Z j c)) r ∈ S := fun r => by
    rw [hth]; exact hRS (hChartImageMem r _ rfl)
  have hpar : ∀ i, X.T₄ (pointAtParameter Y (constantsAtRatio Z j c)) X.ν₃ * parameterDivUnit Y (constantsAtRatio Z j c) i ∈ S := fun i => by
    rw [hth]; exact hRS (hNu i)
  have hπS : ∀ z, inversePoint Y (constantsAtRatio Z j c) z ∈ S := fun z => MvPolynomial.eval₂_mem (fun d _ => hcoef _) hpar
  have hπI : ∀ z ∈ Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (centerSubring X.C₃) X.e, ‖inversePoint Y (constantsAtRatio Z j c) z‖ < 1 := by
    intro z hz
    refine Submodule.span_induction (fun q hq => ?_) ?_ (fun x y _ _ hx hy => ?_) (fun q x _ hx => ?_) hz
    · obtain ⟨r, hr, rfl⟩ := hq
      simp only [inversePoint, Desingularization.HenselianFunctions.evalPoint, MvPolynomial.eval₂Hom_C]
      have hr' : ‖((r : K) : Ω)‖ < 1 := by
        have : normValuation Ω ((r : K) : Ω) < 1 := hr
        rw [normValuation_eq_nnnorm] at this; exact_mod_cast this
      have hcl := (norm_fourthPointMap_constantsAtRatio_sub_lt_one (Y := Y) hB hc hΩ hj c r).1
      have := IsUltrametricDist.norm_add_le_max (X.T₄ (pointAtParameter Y (constantsAtRatio Z j c)) r - ((r : K) : Ω)) ((r : K) : Ω)
      rw [sub_add_cancel] at this
      exact lt_of_le_of_lt this (max_lt hcl hr')
    · simp
    · rw [map_add]; exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hx hy)
    · rw [smul_eq_mul, map_mul, norm_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hS1 _ (hπS q))) hx
  have hlk := GroundSubfield.exists_surjective_near_evalPoint (GroundSubfield.groundComapSubfield_le_centerSubring_thirdChart X) (X.T₄ (pointAtParameter Y (constantsAtRatio Z j c))) (fun i => X.T₄ (pointAtParameter Y (constantsAtRatio Z j c)) X.ν₃ * parameterDivUnit Y (constantsAtRatio Z j c) i)
    (movedGround κg ϑ) (fun r hr => by rw [hth]; exact ⟨ofBaseField Z (r : K), hr, rfl⟩) (by
      rintro _ ⟨r, hr, rfl⟩
      refine ⟨⟨⟨r, X.mem_of_mem_ground _ hr⟩, GroundSubfield.groundComapSubfield_le_centerSubring_thirdChart X hr⟩, hr, ?_⟩
      rw [hth]; rfl)
  have hadm : Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (centerSubring X.C₃) X.e) (inversePoint Y (constantsAtRatio Z j c)) := ⟨fun a => hS1 _ (hπS a), hπI⟩
  have hinv : ∀ b : centerSubring X.C₂, X.T₃ false (inversePoint Y (constantsAtRatio Z j c)) b = ((b : K) : Ω) := fun b =>
    hTowerExtensionInverse hB hc hΩ hk hV hGa (identityPoint X) isAdmissible_span_norm_lt_one_identityPoint (parameterDivUnit Y (constantsAtRatio Z j c)) (fun i => norm_mul_parameterDivUnit_le_one (norm_constantsAtRatio_le_one hB Z hj c) i X.ν_le.2.2) b
      ⟨b, (X.h₃ true).le.1.1.trans X.h₄.le.1.1 b.2⟩ rfl
  let b3 : centerSubring X.C₂ → centerSubring X.C₃ := fun b => ⟨b, (X.h₃ false).le.1.1 b.2⟩
  have hval : ∀ b : centerSubring X.C₂, inversePoint Y (constantsAtRatio Z j c) (MvPolynomial.C (b3 b)) = ϑ (ofBaseField Z (b : K)) := fun b => by
    simp only [inversePoint, Desingularization.HenselianFunctions.evalPoint, MvPolynomial.eval₂Hom_C]; exact hth (b3 b)
  refine ⟨fun b => ?_, fun b hb => ?_, fun hM b => ?_⟩
  · have := (hHenselValues _ ϑ.fieldRange C' hGC _ _ _ (fun π => X.T₃ false π b) (MvPolynomial.C (b3 b)) (inversePoint Y (constantsAtRatio Z j c))
      (GroundSubfield.isPresentedFunctionWithResidue_thirdChart X false b (b3 b) rfl) (fun z => hSl _ (hπS z)) hπI hlk).1
    rw [hinv] at this; exact this
  · obtain ⟨y, hy, hyT⟩ := GroundSubfield.exists_unit_factorization_thirdChart X false b (b3 b) rfl hb
    have h1 := hHenselValues _ ϑ.fieldRange C' hGC _ _ _ y 1 (inversePoint Y (constantsAtRatio Z j c)) hy (fun z => hSl _ (hπS z)) hπI hlk
    have h2 := IsPresentedFunction.norm_sub_lt_one_and_norm_le_one hy (inversePoint Y (constantsAtRatio Z j c)) hadm
    rw [map_one] at h2
    refine ⟨y (inversePoint Y (constantsAtRatio Z j c)), h1.1, norm_eq_one_of_norm_sub_lt_one norm_one h2.1, ?_⟩
    rw [← hinv b, hyT _ hadm, hval]
  · have hne : ∏ i, C'.x i ≠ 0 := Finset.prod_ne_zero_iff.2 (fun i _ => C'.valIndep.1 i)
    have hIμ : ∀ z ∈ Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (centerSubring X.C₃) X.e, inversePoint Y (constantsAtRatio Z j c) z / ∏ i, C'.x i ∈ S := by
      intro z hz
      refine Submodule.span_induction (fun q hq => ?_) ?_ (fun x y _ _ hx hy => ?_) (fun q x _ hx => ?_) hz
      · obtain ⟨r, hr, rfl⟩ := hq
        simp only [inversePoint, Desingularization.HenselianFunctions.evalPoint, MvPolynomial.eval₂Hom_C]
        have hr' : ‖((r : K) : Ω)‖ < 1 := by
          have : normValuation Ω ((r : K) : Ω) < 1 := hr
          rw [normValuation_eq_nnnorm] at this; exact_mod_cast this
        rw [hth]; exact hRS (hM r hr')
      · simp
      · rw [map_add, add_div]; exact add_mem hx hy
      · rw [smul_eq_mul, map_mul, mul_div_assoc]; exact mul_mem (hπS q) hx
    have := (hHenselValues _ ϑ.fieldRange C' hGC _ _ _ (fun π => X.T₃ false π b) (MvPolynomial.C (b3 b)) (inversePoint Y (constantsAtRatio Z j c))
      (GroundSubfield.isPresentedFunctionWithResidue_thirdChart X false b (b3 b) rfl) (fun z => hSl _ (hπS z)) hπI hlk).2 _ hne (fun z hz => hSl _ (hIμ z hz))
    rw [hinv, hval] at this; exact this

end PushedChartHenselizationContains
end PushedChart
end Specialization
end ChartDynamics
end Desingularization.LogResolution.PushedBall
