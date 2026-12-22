module

public import Desingularization.LogResolution.StableChartRefinement.AdjoinImageGenerators
public import Desingularization.LogResolution.StableChartRefinement.ChartAtlasPoints
public import Desingularization.LogResolution.StableChartRefinement.GaussTupleOfVariables
public import Desingularization.LogResolution.StableChartRefinement.AutomorphismFamily
public import Desingularization.LogResolution.ThickLocalUniformization.ThickComap
public import Desingularization.LogResolution.ThickLocalUniformization.FrobeniusEvaluation
public import Desingularization.LogResolution.ThickLocalUniformization.CompleteAlgClosedAmbient
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

section PointEvaluation

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace Specialization
namespace PushedChart
namespace PointEvaluation
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

def centerRingEmbedding (X : ChartTower p K a FF ℓA) : centerSubring X.C₄ →+* Ω := K.val.toRingHom.comp (centerSubring X.C₄).subtype

def toAdjoinParamAndTuple (Z : GaussExtension Y) (z : K) : adjoinTuple (adjoinTuple K ![Y.u]) Z.b :=
  ⟨(z : Ω), (le_sup_left : adjoinTuple K ![Y.u] ≤ adjoinTuple (adjoinTuple K ![Y.u]) Z.b) ((le_sup_left : K ≤ adjoinTuple K ![Y.u]) z.2)⟩

theorem norm_algebraMap_le_one (hB : IsLargeHahnField k Ω) (c : k) : ‖algebraMap k Ω c‖ ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (hB.triv c hc).le

theorem norm_gaussVariable (Y : PushedValuationWithFamilies X) : ‖Y.u‖ = Y.ru := by
  have h := normValuation_gaussVariable Y
  rw [normValuation_apply] at h
  rw [← coe_nnnorm, h]

theorem inv_gaussRadius_le_radius (Y : PushedValuationWithFamilies X) : (Y.ru : ℝ)⁻¹ ≤ X.ρ := by
  have h := Y.ru_gt
  have hr : (0 : ℝ) < Y.ru := by exact_mod_cast Y.ru_pos
  rw [inv_le_iff_one_le_mul₀ hr]
  exact_mod_cast h.le

theorem norm_centerRingEmbedding_le_one (r : centerSubring X.C₄) : ‖centerRingEmbedding X r‖ ≤ 1 := by
  have h1 : ‖((r : K) : Ω)‖₊ ≤ 1 := X.C₄.valuation_le_one r.2
  show ‖((r : K) : Ω)‖ ≤ 1
  exact_mod_cast h1

theorem isAdmissible_span_norm_lt_one_centerRingEmbedding : Desingularization.HenselianFunctions.IsAdmissible (Ideal.span {f : centerSubring X.C₄ | ‖((f : K) : Ω)‖ < 1}) (centerRingEmbedding X) := by
  refine ⟨norm_centerRingEmbedding_le_one, fun z hz => ?_⟩
  refine Submodule.span_induction (fun q hq => hq) ?_ (fun x y _ _ hx hy => ?_) (fun q x _ hx => ?_) hz
  · simp
  · rw [map_add]; exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hx hy)
  · rw [smul_eq_mul, map_mul, norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (norm_centerRingEmbedding_le_one q)) hx

theorem firstChart_centerRing_le_thirdChart : X.C₁.R ≤ X.C₃.R := fun _ h => (X.h₃ true).le.1.1 ((X.h₂ true).le.1.1 h)

theorem toAdjoinParamAndTuple_ne_zero (Z : GaussExtension Y) {z : K} (hz : z ≠ 0) : toAdjoinParamAndTuple Z z ≠ 0 := by
  intro h; apply hz
  have : ((toAdjoinParamAndTuple Z z : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) : Ω) = 0 := by rw [h]; rfl
  exact Subtype.ext this

noncomputable def paramDivOfElements (Y : PushedValuationWithFamilies X) (w : Fin X.e → Ω) : Fin X.e → Ω := fun i => w i / Y.u

noncomputable def pointEvalOfElements (Y : PushedValuationWithFamilies X) (w : Fin X.e → Ω) : MvPolynomial (Fin X.e) (centerSubring X.C₄) →+* Ω :=
  Desingularization.HenselianFunctions.evalPoint (centerRingEmbedding X) fun i => centerRingEmbedding X X.ν₄ * paramDivOfElements Y w i

theorem norm_paramDivOfElements_le_inv_gaussRadius {w : Fin X.e → Ω} (hw : ∀ i, ‖w i‖ ≤ 1) (i : Fin X.e) : ‖paramDivOfElements Y w i‖ ≤ (Y.ru : ℝ)⁻¹ := by
  simp only [paramDivOfElements, norm_div, norm_gaussVariable]
  exact div_le_of_le_mul₀ (NNReal.coe_nonneg _) (by positivity)
    (by rw [inv_mul_cancel₀ (by exact_mod_cast (ne_of_gt Y.ru_pos))]; exact hw i)

theorem nnnorm_paramDivOfElements_le_radius {w : Fin X.e → Ω} (hw : ∀ i, ‖w i‖ ≤ 1) (i : Fin X.e) : ‖paramDivOfElements Y w i‖₊ ≤ X.ρ := by
  have := (norm_paramDivOfElements_le_inv_gaussRadius (Y := Y) hw i).trans (inv_gaussRadius_le_radius Y)
  exact_mod_cast this

theorem norm_mul_paramDivOfElements_le_one {w : Fin X.e → Ω} (hw : ∀ i, ‖w i‖ ≤ 1) (i : Fin X.e) {ν : Ω} (hν : X.ρ * ‖ν‖₊ ≤ 1) :
    ‖ν * paramDivOfElements Y w i‖ ≤ 1 := by
  rw [norm_mul]
  have h1 : ‖paramDivOfElements Y w i‖ ≤ X.ρ := (norm_paramDivOfElements_le_inv_gaussRadius hw i).trans (inv_gaussRadius_le_radius Y)
  have h2 : (X.ρ : ℝ) * ‖ν‖ ≤ 1 := by exact_mod_cast hν
  calc ‖ν‖ * ‖paramDivOfElements Y w i‖ ≤ ‖ν‖ * X.ρ := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ = X.ρ * ‖ν‖ := mul_comm _ _
    _ ≤ 1 := h2

theorem isAdmissible_pointEvalOfElements {w : Fin X.e → Ω} (hw : ∀ i, ‖w i‖ ≤ 1) :
    Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (centerSubring X.C₄) X.e) (pointEvalOfElements Y w) := by
  refine PointExtension.isAdmissible_evalPoint_of_norm_le_one (centerSubring X.C₄) (centerRingEmbedding X) (fun r => ⟨norm_centerRingEmbedding_le_one r, fun h => ?_⟩) _ (fun i => ?_)
  · have : normValuation Ω (((r : K) : Ω)) < 1 := h
    rw [normValuation_apply] at this
    exact_mod_cast this
  · exact norm_mul_paramDivOfElements_le_one hw i X.ν_le.2.2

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

theorem apply_toAdjoinParamAndTuple_eq_fourthPointMap (hB : IsLargeHahnField k Ω) (hc : CompleteSpace Ω) (hΩ : IsAlgClosed Ω) (hk : Desingularization.LogResolution.IsPerfectPrimeField k) (hTC : ThetaExtensionsCompatible (X := X))
    {Z : GaussExtension Y} {j : Fin Z.m} (hj : Z.r j = Y.ru) {c : Fin X.e → Polynomial k}
    {ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω} (hϑ : IsSpecialisationAt Z j c ϑ)
    (b : centerSubring X.C₁) (b₃ : centerSubring X.C₃) (hbb : (b : K) = b₃) : ϑ (toAdjoinParamAndTuple Z (b : K)) = X.T₄ (pointEvalOfElements Y (constantsAtRatio Z j c)) b₃ := by
  let π₂ : centerSubring X.C₂ →+* Ω := K.val.toRingHom.comp (centerSubring X.C₂).subtype
  have hw := norm_constantsAtRatio_le_one hB Z hj c
  have h1 := hϑ.1 π₂ (fun _ => rfl) b (toAdjoinParamAndTuple Z (b : K)) rfl
  have h2 := hTC hB hc hΩ hk (centerRingEmbedding X) isAdmissible_span_norm_lt_one_centerRingEmbedding π₂
    (fun b b' h => by show ((b : K) : Ω) = ((b' : K) : Ω); rw [h]) (paramDivOfElements Y (constantsAtRatio Z j c)) (nnnorm_paramDivOfElements_le_radius hw)
    (fun i => norm_mul_paramDivOfElements_le_one hw i X.ν_le.2.2) b b₃ hbb
  rw [h1]; exact h2

theorem apply_eq_fourthPointMap_of_isSpecializationAt (hB : IsLargeHahnField k Ω) (hc : CompleteSpace Ω) (hΩ : IsAlgClosed Ω) (hk : Desingularization.LogResolution.IsPerfectPrimeField k) (hTC : ThetaExtensionsCompatible (X := X))
    {Z : GaussExtension Y} {j : Fin Z.m} (hj : Z.r j = Y.ru) {c : Fin X.e → Polynomial k}
    {ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω} (hϑ : IsSpecialisationAt Z j c ϑ)
    (b : centerSubring X.C₃) (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (hf : (f : Ω) = ((b : K) : Ω)) :
    ϑ f = X.T₄ (pointEvalOfElements Y (constantsAtRatio Z j c)) b := by
  obtain ⟨κ, B, hB1, hRB⟩ := X.C₁.aff
  have hBR : ∀ g ∈ B, g ∈ X.C₁.R := fun g hg => by
    rw [← SetLike.mem_coe, hRB]; exact ⟨g, hg, 1, one_mem _, map_one _, (div_one g).symm⟩
  have hBK : ∀ g ∈ B, g ∈ K := fun g hg => (hB1.2.2 g).2 ⟨g, hg, 1, one_mem _, (div_one g).symm⟩
  obtain ⟨g, hg, h, hh, hgh⟩ := (hB1.2.2 ((b : K) : Ω)).1 (b : K).2
  have hfb : f = toAdjoinParamAndTuple Z (b : K) := Subtype.ext hf
  subst hfb
  by_cases h0 : h = 0
  · have hb0 : (b : K) = 0 := by
      apply Subtype.ext; show ((b : K) : Ω) = 0; rw [hgh, h0, div_zero]
    have hb0' : b = 0 := Subtype.ext hb0
    subst hb0'
    have : toAdjoinParamAndTuple Z ((0 : centerSubring X.C₃) : K) = 0 := Subtype.ext (by rfl)
    rw [this, map_zero, map_zero]
  let gK : K := ⟨g, hBK g hg⟩
  let hK : K := ⟨h, hBK h hh⟩
  let g₁ : centerSubring X.C₁ := ⟨gK, hBR g hg⟩
  let h₁ : centerSubring X.C₁ := ⟨hK, hBR h hh⟩
  let g₃ : centerSubring X.C₃ := ⟨gK, firstChart_centerRing_le_thirdChart (hBR g hg)⟩
  let h₃ : centerSubring X.C₃ := ⟨hK, firstChart_centerRing_le_thirdChart (hBR h hh)⟩
  have eg := apply_toAdjoinParamAndTuple_eq_fourthPointMap hB hc hΩ hk hTC hj hϑ g₁ g₃ rfl
  have eh := apply_toAdjoinParamAndTuple_eq_fourthPointMap hB hc hΩ hk hTC hj hϑ h₁ h₃ rfl
  have hK0 : hK ≠ 0 := fun e => h0 (congrArg Subtype.val e)
  have ehne : ϑ (toAdjoinParamAndTuple Z hK) ≠ 0 := by
    intro e; exact toAdjoinParamAndTuple_ne_zero Z hK0 ((map_eq_zero_iff ϑ ϑ.toRingHom.injective).1 e)
  have hmul3 : b * h₃ = g₃ := by
    apply Subtype.ext; apply Subtype.ext
    show ((b : K) : Ω) * h = g
    rw [hgh]; field_simp
  have hmulL : toAdjoinParamAndTuple Z (b : K) * toAdjoinParamAndTuple Z hK = toAdjoinParamAndTuple Z gK := by
    apply Subtype.ext; show ((b : K) : Ω) * h = g
    rw [hgh]; field_simp
  have e1 : X.T₄ (pointEvalOfElements Y (constantsAtRatio Z j c)) b * X.T₄ (pointEvalOfElements Y (constantsAtRatio Z j c)) h₃ = X.T₄ (pointEvalOfElements Y (constantsAtRatio Z j c)) g₃ := by
    rw [← map_mul, hmul3]
  have e2 : ϑ (toAdjoinParamAndTuple Z (b : K)) * ϑ (toAdjoinParamAndTuple Z hK) = ϑ (toAdjoinParamAndTuple Z gK) := by rw [← map_mul, hmulL]
  have eh' : ϑ (toAdjoinParamAndTuple Z hK) = X.T₄ (pointEvalOfElements Y (constantsAtRatio Z j c)) h₃ := eh
  have eg' : ϑ (toAdjoinParamAndTuple Z gK) = X.T₄ (pointEvalOfElements Y (constantsAtRatio Z j c)) g₃ := eg
  rw [← eh', ← eg', ← e2] at e1
  exact (mul_right_cancel₀ ehne e1).symm

theorem norm_fourthPointMap_pointEvalOfElements_sub_lt_one (hc : CompleteSpace Ω) (hΩ : IsAlgClosed Ω) {w : Fin X.e → Ω} (hw : ∀ i, ‖w i‖ ≤ 1)
    (b : centerSubring X.C₃) : ‖X.T₄ (pointEvalOfElements Y w) b - ((b : K) : Ω)‖ < 1 ∧ ‖X.T₄ (pointEvalOfElements Y w) b‖ ≤ 1 := by
  have := hc; have := hΩ
  let b' : centerSubring X.C₄ := ⟨b, X.h₄.le.1.1 b.2⟩
  have hf := X.h₄.hf b b' rfl
  have h := IsPresentedFunction.norm_sub_lt_one_and_norm_le_one hf (pointEvalOfElements Y w) (isAdmissible_pointEvalOfElements hw)
  have e : pointEvalOfElements Y w (MvPolynomial.C b') = ((b : K) : Ω) := by
    simp only [pointEvalOfElements, Desingularization.HenselianFunctions.evalPoint, MvPolynomial.eval₂Hom_C]; rfl
  rw [e] at h
  exact h

theorem norm_fourthPointMap_constantsAtRatio_sub_lt_one (hB : IsLargeHahnField k Ω) (hc : CompleteSpace Ω) (hΩ : IsAlgClosed Ω) {Z : GaussExtension Y} {j : Fin Z.m}
    (hj : Z.r j = Y.ru) (c : Fin X.e → Polynomial k) (b : centerSubring X.C₃) :
    ‖X.T₄ (pointEvalOfElements Y (constantsAtRatio Z j c)) b - ((b : K) : Ω)‖ < 1 ∧ ‖X.T₄ (pointEvalOfElements Y (constantsAtRatio Z j c)) b‖ ≤ 1 :=
  norm_fourthPointMap_pointEvalOfElements_sub_lt_one hc hΩ (norm_constantsAtRatio_le_one hB Z hj c) b

end PointEvaluation
end PushedChart
end Specialization
end ChartDynamics
end Desingularization.LogResolution.PushedBall

end PointEvaluation

section DerivationClosure

open IntermediateField Filter Topology
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.DerivationClosure
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.ThickLocalUniformization
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def topologicalClosure (L : IntermediateField k Ω) : IntermediateField k Ω :=
  { carrier := closure (L : Set Ω)
    mul_mem' := fun ha hb => L.toSubfield.topologicalClosure.mul_mem ha hb
    one_mem' := L.toSubfield.topologicalClosure.one_mem
    add_mem' := fun ha hb => L.toSubfield.topologicalClosure.add_mem ha hb
    zero_mem' := L.toSubfield.topologicalClosure.zero_mem
    algebraMap_mem' := fun c => subset_closure (L.algebraMap_mem c)
    inv_mem' := fun _ hx => L.toSubfield.topologicalClosure.inv_mem hx }

theorem le_topologicalClosure (L : IntermediateField k Ω) : L ≤ topologicalClosure L := fun _ hx => subset_closure hx

theorem exists_derivation_topologicalClosure_extends [CompleteSpace Ω] (L : IntermediateField k Ω) (D : Derivation k L Ω) (M : ℝ≥0)
    (hD : ∀ f : L, ‖D f‖₊ ≤ M * ‖(f : Ω)‖₊) :
    ∃ D' : Derivation k (topologicalClosure L) Ω, (∀ (f : L) (g : topologicalClosure L), (g : Ω) = f → D' g = D f) ∧
      ∀ g : topologicalClosure L, ‖D' g‖₊ ≤ M * ‖(g : Ω)‖₊ := by
  set ι : L → topologicalClosure L := fun f => ⟨f, le_topologicalClosure L f.2⟩ with hι
  have hval : ∀ f : L, ((ι f : topologicalClosure L) : Ω) = f := fun _ => rfl
  have hui : IsUniformInducing ι := by
    refine IsUniformInducing.of_comp (g := ((↑) : topologicalClosure L → Ω)) ?_ uniformContinuous_subtype_val ?_
    · exact uniformContinuous_subtype_val.subtype_mk _
    · exact isUniformInducing_val (L : Set Ω)
  have hdr : DenseRange ι := by
    intro g
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
    have h1 : ((↑) : topologicalClosure L → Ω) '' Set.range ι = (L : Set Ω) := by
      ext z; constructor
      · rintro ⟨_, ⟨f, rfl⟩, rfl⟩; exact f.2
      · intro hz; exact ⟨ι ⟨z, hz⟩, ⟨_, rfl⟩, rfl⟩
    show (g : Ω) ∈ closure _
    have hg := g.2
    change (g : Ω) ∈ closure (L : Set Ω) at hg
    convert hg using 2
    exact h1
  have hlip : ∀ a b : L, ‖D a - D b‖₊ ≤ M * ‖(a : Ω) - b‖₊ := by
    intro a b; rw [← map_sub]; exact hD (a - b)
  have huc : UniformContinuous fun f : L => D f := by
    refine (LipschitzWith.of_dist_le_mul (K := M) fun a b => ?_).uniformContinuous
    rw [dist_eq_norm, Subtype.dist_eq, dist_eq_norm]
    have := hlip a b
    exact_mod_cast this
  set E := (hui.isDenseInducing hdr).extend (fun f : L => D f) with hEdef
  have hEι : ∀ f, E (ι f) = D f := uniformly_extend_of_ind hui hdr huc
  have hEc : Continuous E := (uniformContinuous_uniformly_extend hui hdr huc).continuous
  have hcv : Continuous ((↑) : topologicalClosure L → Ω) := continuous_subtype_val
  have hadd : ∀ a b, E (a + b) = E a + E b := by
    intro a b
    refine DenseRange.induction_on₂ hdr (p := fun a b => E (a + b) = E a + E b)
      (isClosed_eq (hEc.comp continuous_add) ((hEc.comp continuous_fst).add (hEc.comp continuous_snd)))
      (fun f g => ?_) a b
    rw [show ι f + ι g = ι (f + g) from Subtype.ext rfl, hEι, hEι, hEι, map_add]
  have hmul : ∀ a b : topologicalClosure L, E (a * b) = (a : Ω) * E b + (b : Ω) * E a := by
    intro a b
    refine DenseRange.induction_on₂ hdr (p := fun a b : topologicalClosure L => E (a * b) = (a : Ω) * E b + (b : Ω) * E a)
      (isClosed_eq (hEc.comp continuous_mul) (((hcv.comp continuous_fst).mul (hEc.comp continuous_snd)).add
        ((hcv.comp continuous_snd).mul (hEc.comp continuous_fst)))) (fun f g => ?_) a b
    rw [show ι f * ι g = ι (f * g) from Subtype.ext rfl, hEι, hEι, hEι, D.leibniz, Algebra.smul_def,
      Algebra.smul_def]
    rfl
  have hk : ∀ c : k, E (algebraMap k (topologicalClosure L) c) = 0 := by
    intro c
    rw [show algebraMap k (topologicalClosure L) c = ι (algebraMap k L c) from Subtype.ext rfl, hEι, D.map_algebraMap]
  let lin : topologicalClosure L →ₗ[k] Ω :=
    { toFun := E
      map_add' := hadd
      map_smul' := fun c a => by
        simp only [RingHom.id_apply]
        rw [Algebra.smul_def, hmul, hk, mul_zero, add_zero, Algebra.smul_def]
        rfl }
  let D' : Derivation k (topologicalClosure L) Ω := Derivation.mk' lin fun a b => by
    show E (a * b) = a • E b + b • E a
    rw [hmul, Algebra.smul_def, Algebra.smul_def]
    rfl
  refine ⟨D', fun f g hg => ?_, fun g => ?_⟩
  · have : g = ι f := Subtype.ext hg
    rw [this]; exact hEι f
  · show ‖E g‖₊ ≤ M * ‖(g : Ω)‖₊
    refine DenseRange.induction_on hdr (p := fun a : topologicalClosure L => ‖E a‖₊ ≤ M * ‖(a : Ω)‖₊) g
      (isClosed_le (continuous_nnnorm.comp hEc) (continuous_const.mul (continuous_nnnorm.comp hcv))) ?_
    intro f
    rw [hEι]; exact hD f

noncomputable def derivationOverGround (p : ℕ) [Fact p.Prime] [CharP Ω p] (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω))
    {L : IntermediateField k Ω} (d : Derivation ℤ L L) : Derivation k L Ω where
  toFun f := (d f : Ω)
  map_add' f g := by simp
  map_smul' c f := by
    haveI : CharP L p := (RingHom.charP_iff_charP L.val.toRingHom p).2 inferInstance
    have h1 : (algebraMap k L c) ^ p = algebraMap k L c :=
      Subtype.ext (by simpa using (Subfield.mem_bot_iff_pow_eq_self Ω p).1 (hk c))
    have h2 : d (algebraMap k L c) = 0 := by rw [← h1, d.leibniz_pow]; simp
    rw [Algebra.smul_def, d.leibniz, h2]; simp [Algebra.smul_def]
  map_one_eq_zero' := by simp
  leibniz' f g := by
    show ((d (f * g) : L) : Ω) = f • ((d g : L) : Ω) + g • ((d f : L) : Ω)
    rw [d.leibniz]; simp [Algebra.smul_def]

theorem isThick_fieldRange_of_dense [CompleteSpace Ω] (p : ℕ) [Fact p.Prime] [CharP Ω p] (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω))
    {L : IntermediateField k Ω} {D : ℕ} (t : Fin D → L) (ht : IsPBasis p t) (hT : IsThick p (Desingularization.restrict (normValuation Ω) L)) (ϑ : L →ₐ[k] Ω)
    (h1 : ∀ f, ϑ f ∈ closure (L : Set Ω)) (h2 : ∀ f ∈ L, f ∈ closure (Set.range ϑ)) :
    IsThick p (Desingularization.restrict (normValuation Ω) ϑ.fieldRange) := by
  classical
  haveI : CharP L p := (RingHom.charP_iff_charP L.val.toRingHom p).2 inferInstance
  haveI : CharP (topologicalClosure L) p := (RingHom.charP_iff_charP (topologicalClosure L).val.toRingHom p).2 inferInstance
  obtain ⟨d, C, hd, hC⟩ := existsBoundedDualDerivationsOfThick p L _ D t ht hT
  choose D' hD' hb using fun j => exists_derivation_topologicalClosure_extends L (derivationOverGround p hk (d j)) C fun f => hC j f
  let δ : Fin D → Ω → Ω := fun j x => if h : x ∈ topologicalClosure L then D' j ⟨x, h⟩ else 0
  have hδ : ∀ j (x : topologicalClosure L), δ j x = D' j x := fun j x => dif_pos x.2
  have key : IsThick p ((normValuation Ω).comap (ϑ : L →+* Ω)) := by
    refine thickComapOfBoundedDerivations p L Ω (normValuation Ω) D t ht ⊤ (fun f => ⟨f, trivial, 1, trivial, one_ne_zero, by simp⟩) (fun _ => trivial)
      (ϑ : L →+* Ω) (topologicalClosure L).toSubring (fun f _ => h1 f) δ C (fun j => ⟨fun x hx y hy => ?_, fun x hx y hy => ?_⟩)
      (fun j x hx => ?_) fun hdet => ?_
    · rw [hδ j ⟨x, hx⟩, hδ j ⟨y, hy⟩, ← map_add]; exact hδ j (⟨x, hx⟩ + ⟨y, hy⟩)
    · rw [hδ j ⟨x, hx⟩, hδ j ⟨y, hy⟩]
      exact (hδ j (⟨x, hx⟩ * ⟨y, hy⟩)).trans ((D' j).leibniz _ _)
    · rw [hδ j ⟨x, hx⟩]; exact hb j ⟨x, hx⟩
    obtain ⟨l, hl0, hl⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hdet
    let Δ : topologicalClosure L → Ω := fun g => ∑ j, l j * D' j g
    have hcont : Continuous Δ := continuous_finset_sum _ fun j _ => continuous_const.mul
      (AddMonoidHomClass.continuous_of_bound (D' j) C fun g => by exact_mod_cast hb j g)
    let Zs : Subring (topologicalClosure L) :=
      { carrier := {g | Δ g = 0}
        mul_mem' := fun {x y} hx hy => by
          have e : Δ (x * y) = (x : Ω) * Δ y + (y : Ω) * Δ x := by
            simp only [Δ, Derivation.leibniz, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j _ => by
              show l j * ((x : Ω) * D' j y + (y : Ω) * D' j x) = _
              ring
          show Δ (x * y) = 0
          rw [e, show Δ y = 0 from hy, show Δ x = 0 from hx]; simp
        one_mem' := by simp [Δ]
        add_mem' := fun {x y} hx hy => by
          show Δ (x + y) = 0
          have e : Δ (x + y) = Δ x + Δ y := by simp only [Δ, map_add, mul_add, Finset.sum_add_distrib]
          rw [e, show Δ y = 0 from hy, show Δ x = 0 from hx, add_zero]
        zero_mem' := by simp [Δ]
        neg_mem' := fun {x} hx => by
          show Δ (-x) = 0
          have e : Δ (-x) = -Δ x := by simp only [Δ, map_neg, mul_neg, Finset.sum_neg_distrib]
          rw [e, show Δ x = 0 from hx, neg_zero] }
    let θ : L →+* topologicalClosure L := (ϑ : L →+* Ω).codRestrict (topologicalClosure L).toSubring h1
    have hp : ∀ g : topologicalClosure L, g ^ p ∈ Zs := fun g => by
      show ∑ j, l j * D' j (g ^ p) = 0
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul, mul_zero]
    have hti : ∀ i, θ (t i) ∈ Zs := fun i => by
      have := congrFun hl i
      simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply] at this
      show ∑ j, l j * D' j (θ (t i)) = 0
      rw [← this]; exact Finset.sum_congr rfl fun j _ => by rw [← hδ]; rfl
    have hall : ∀ f, θ f ∈ Zs := fun f => by
      obtain ⟨a, ha, -⟩ := ht f
      rw [ha, map_sum]
      refine sum_mem fun I _ => ?_
      rw [map_mul, map_pow, map_prod]
      exact mul_mem (prod_mem fun i _ => by rw [map_pow]; exact pow_mem (hti i) _) (hp _)
    apply hl0; funext i
    have hcl : (⟨t i, le_topologicalClosure L (t i).2⟩ : topologicalClosure L) ∈ closure (Set.range θ) := by
      rw [closure_subtype]
      have : Subtype.val '' Set.range θ = Set.range ϑ := by rw [← Set.range_comp]; rfl
      rw [this]; exact h2 _ (t i).2
    have h0 : Δ ⟨t i, le_topologicalClosure L (t i).2⟩ = 0 :=
      (isClosed_eq hcont continuous_const).closure_subset_iff.2 (by rintro _ ⟨f, rfl⟩; exact hall f) hcl
    simp only [Δ] at h0
    rw [Finset.sum_eq_single i (fun j _ hj => by
      rw [hD' j (t i) _ rfl]; show l j * ((d j (t i) : L) : Ω) = 0; rw [hd, if_neg hj]; simp) (by simp),
      hD' i (t i) _ rfl] at h0
    have : (derivationOverGround p hk (d i) (t i)) = 1 := by show ((d i (t i) : L) : Ω) = 1; rw [hd, if_pos rfl]; simp
    rw [this, mul_one] at h0; exact h0
  exact ValuationTransport.isThick_map p (AlgEquiv.ofInjectiveField ϑ).toRingEquiv (fun _ => rfl) key

end Desingularization.LogResolution.PushedBall.DerivationClosure

end DerivationClosure

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace Specialization
namespace PushedChart
open Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization.PushedChart.PointEvaluation
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

namespace ThetaClosure
theorem adjoinTuple_eq_sup_adjoin_variables (Z : GaussExtension Y) : adjoinTuple (adjoinTuple K ![Y.u]) Z.b = K ⊔ adjoin k (Set.range (allGaussVars Z)) := by
  classical
  rw [adjoinTuple_adjoinTuple_eq_sup_adjoin_variables, Finset.coe_image, Finset.coe_univ, Set.image_univ]

theorem variables_mem_adjoinTuple (Z : GaussExtension Y) (i) : allGaussVars Z i ∈ adjoinTuple (adjoinTuple K ![Y.u]) Z.b := by
  rw [adjoinTuple_eq_sup_adjoin_variables]
  exact (le_sup_right : adjoin k _ ≤ _) (subset_adjoin k _ ⟨i, rfl⟩)

theorem paramDivOfElements_constantsAtRatio_mem (Z : GaussExtension Y) (j : Fin Z.m) (c : Fin X.e → Polynomial k) (E : IntermediateField k Ω) (hE : ∀ i, allGaussVars Z i ∈ E)
    (i : Fin X.e) : paramDivOfElements Y (constantsAtRatio Z j c) i ∈ E :=
  div_mem (Polynomial.aeval_mem_adjoin_singleton k _ |> (Algebra.adjoin_le (S := E.toSubalgebra)
    (Set.singleton_subset_iff.2 (E.div_mem (hE j.succ) (hE 0))))) (hE 0)

variable [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω]

theorem apply_mem_closure_of_isHenselianLetterExtension {e : ℕ} {ℓ : ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e} {C C' : ValuationChart (normValuation Ω) K} {ν : centerSubring C'}
    {T : (MvPolynomial (Fin e) (centerSubring C') →+* Ω) → (centerSubring C →+* Ω)} (h : IsHenselianLetterExtension ℓ C C' ν T) (π : MvPolynomial (Fin e) (centerSubring C') →+* Ω)
    (hπ : Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (centerSubring C') e) π) (E : Set Ω) (hE : ∀ x, π x ∈ E) (b : centerSubring C) : T π b ∈ closure E := by
  obtain ⟨q, _, _, hk⟩ := LocalUniformizationCharts.exists_prime_charP_and_algebraMap_mem_bot k Ω
  haveI : IsNoetherianRing C'.R := C'.isNoetherianRing_centerRing hk
  let ε : centerSubring C' ≃+* C'.R :=
    { toFun := fun x => ⟨x, x.2⟩, invFun := fun x => ⟨⟨x, C'.mem_of_mem_centerRing x.2⟩, x.2⟩, left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl }
  haveI : IsNoetherianRing (centerSubring C') := isNoetherianRing_of_ringEquiv _ ε.symm
  exact GroundAdjunction.apply_mem_closure_of_isPresentedFunctionWithResidue ((IsPresentedFunction.isGround_groundPolynomial_iff (fun c hc => h.le.1.1 (h.gr_le c hc)) e).2 ℓ.gr_ok.1)
    (h.hf b ⟨b, h.le.1.1 b.2⟩ rfl) π hπ E hE

theorem apply_mem_of_mem_firstChart_of_mem_variables (Z : GaussExtension Y) (φ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω) (E : IntermediateField k Ω)
    (h1 : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ X.C₁.R → φ f ∈ E)
    (h2 : ∀ i (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b), (f : Ω) = allGaussVars Z i → φ f ∈ E) (f) : φ f ∈ E := by
  have hle : adjoinTuple (adjoinTuple K ![Y.u]) Z.b ≤ (E.comap φ).map (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val := by
    refine (adjoinTuple_eq_sup_adjoin_variables Z).le.trans (sup_le (fun x hx => ?_) (adjoin_le_iff.2 ?_))
    · obtain ⟨g, hg, h, hh, -, rfl⟩ := X.C₁.exists_eq_div hx
      exact div_mem ⟨toAdjoinParamAndTuple Z ⟨g, X.C₁.mem_of_mem_centerRing hg⟩, h1 _ hg, rfl⟩ ⟨toAdjoinParamAndTuple Z ⟨h, X.C₁.mem_of_mem_centerRing hh⟩, h1 _ hh, rfl⟩
    · rintro _ ⟨i, rfl⟩
      exact ⟨⟨_, variables_mem_adjoinTuple Z i⟩, h2 i _ rfl, rfl⟩
  obtain ⟨y, hy, e⟩ := hle f.2
  rw [← show y = f from Subtype.ext e]
  exact hy

variable (hB : IsLargeHahnField k Ω) (hTC : ThetaExtensionsCompatible (X := X)) {Z : GaussExtension Y} {j : Fin Z.m} (hj : Z.r j = Y.ru) {c : Fin X.e → Polynomial k}
  {ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω} (hϑ : IsSpecialisationAt Z j c ϑ)
include hB hTC hj hϑ

theorem apply_eq_fourthPointMap_of_mem_thirdChart (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (hf : (f : Ω) ∈ X.C₃.R) :
    ϑ f = X.T₄ (pointEvalOfElements Y (constantsAtRatio Z j c)) ⟨⟨f, X.C₃.mem_of_mem_centerRing hf⟩, hf⟩ :=
  apply_eq_fourthPointMap_of_isSpecializationAt hB inferInstance inferInstance inferInstance hTC hj hϑ _ f rfl

theorem theta_mem_closure_adjoinTuple (f) : ϑ f ∈ closure ((adjoinTuple (adjoinTuple K ![Y.u]) Z.b : IntermediateField k Ω) : Set Ω) := by
  refine apply_mem_of_mem_firstChart_of_mem_variables Z ϑ (DerivationClosure.topologicalClosure _) (fun f hf => ?_) (fun i f hf => ?_) f
  · rw [apply_eq_fourthPointMap_of_mem_thirdChart hB hTC hj hϑ f (firstChart_centerRing_le_thirdChart hf)]
    refine apply_mem_closure_of_isHenselianLetterExtension X.h₄ _ (isAdmissible_pointEvalOfElements (norm_constantsAtRatio_le_one hB Z hj c)) _ (fun x => ?_) _
    exact MvPolynomial.eval₂_mem (s := (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).toSubfield.toSubring.toSubsemiring) (fun d _ => (toAdjoinParamAndTuple Z _).2)
      fun i => mul_mem (toAdjoinParamAndTuple Z _).2 (paramDivOfElements_constantsAtRatio_mem Z j c _ (variables_mem_adjoinTuple Z) i)
  · rw [hϑ.2 i f hf]
    exact subset_closure (variables_mem_adjoinTuple Z i)

theorem norm_theta_sub_lt_one_of_mem_centerRing (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (hf : (f : Ω) ∈ X.C₃.R) : ‖ϑ f - f‖ < 1 := by
  rw [apply_eq_fourthPointMap_of_mem_thirdChart hB hTC hj hϑ f hf]
  exact (norm_fourthPointMap_constantsAtRatio_sub_lt_one (Y := Y) hB inferInstance inferInstance hj c _).1

theorem norm_theta_div_sub_one_lt_one_of_isMonomial (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (hf : (f : Ω) ∈ X.C₃.R) (hm : X.C₃.IsMonomial (f : Ω)) (h0 : (f : Ω) ≠ 0) :
    ‖ϑ f / f - 1‖ < 1 := by
  obtain ⟨y, hy, hT⟩ := X.h₄.unit ⟨⟨f, X.C₃.mem_of_mem_centerRing hf⟩, hf⟩ ⟨⟨f, X.C₃.mem_of_mem_centerRing hf⟩, X.h₄.le.1.1 hf⟩ rfl hm
  have hadm := isAdmissible_pointEvalOfElements (Y := Y) (norm_constantsAtRatio_le_one hB Z hj c)
  have h1 := (IsPresentedFunction.norm_sub_lt_one_and_norm_le_one hy _ hadm).1
  rw [map_one] at h1
  rw [apply_eq_fourthPointMap_of_mem_thirdChart hB hTC hj hϑ f hf, hT _ hadm]
  have e : pointEvalOfElements Y (constantsAtRatio Z j c) (MvPolynomial.C ⟨⟨f, X.C₃.mem_of_mem_centerRing hf⟩, X.h₄.le.1.1 hf⟩) = f := by
    simp only [pointEvalOfElements, Desingularization.HenselianFunctions.evalPoint, MvPolynomial.eval₂Hom_C]; rfl
  rw [e, mul_div_cancel_left₀ _ h0]
  exact h1

theorem exists_lt_one_norm_theta_sub_le_on_ground : ∃ ρ : ℝ, ρ < 1 ∧ ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ κg → ‖ϑ f - f‖ ≤ ρ := by
  obtain ⟨θ, h1, h2⟩ := X.h₄.lnk _ (isAdmissible_pointEvalOfElements (Y := Y) (norm_constantsAtRatio_le_one hB Z hj c))
  refine ⟨θ, h1, fun f hf => ?_⟩
  have hf3 := mem_centerRing_of_isCenterOfFiniteType X.thirdChart_isCenterOfFiniteType _ hf
  have := h2 ⟨⟨f, X.C₃.mem_of_mem_centerRing hf3⟩, hf3⟩ ⟨⟨f, X.C₃.mem_of_mem_centerRing hf3⟩, X.h₄.le.1.1 hf3⟩ (by rw [X.grΘ.1]; exact hf) rfl
  rw [apply_eq_fourthPointMap_of_mem_thirdChart hB hTC hj hϑ f hf3]
  simp only [pointEvalOfElements, Desingularization.HenselianFunctions.evalPoint, MvPolynomial.eval₂Hom_C] at this ⊢
  exact this

theorem mem_closure_range_theta (hThetaInvExt : ThetaInverseExtensionComp (X := X)) (hGa : IsGaussTuple (normValuation Ω) K.val a 1) :
    ∀ f ∈ adjoinTuple (adjoinTuple K ![Y.u]) Z.b, f ∈ closure (Set.range ϑ) := by
  have hw := norm_constantsAtRatio_le_one hB Z hj c
  have hth : ∀ r : centerSubring X.C₃, X.T₄ (pointEvalOfElements Y (constantsAtRatio Z j c)) r = ϑ (toAdjoinParamAndTuple Z (r : K)) := fun r =>
    (apply_eq_fourthPointMap_of_isSpecializationAt hB inferInstance inferInstance inferInstance hTC hj hϑ r (toAdjoinParamAndTuple Z (r : K)) rfl).symm
  have hv : ∀ i, allGaussVars Z i ∈ ϑ.fieldRange := fun i => ⟨⟨_, variables_mem_adjoinTuple Z i⟩, hϑ.2 i _ rfl⟩
  have hn : ‖X.T₄ (pointEvalOfElements Y (constantsAtRatio Z j c)) X.ν₃‖ = ‖((X.ν₃ : K) : Ω)‖ := by
    have h0 : ((X.ν₃ : K) : Ω) ≠ 0 := (X.h₃ true).mono.ne_zero
    have := norm_theta_div_sub_one_lt_one_of_isMonomial hB hTC hj hϑ (toAdjoinParamAndTuple Z X.ν₃) X.ν₃.2 (X.h₃ true).mono h0
    have h1 := GroundAdjunction.norm_eq_one_of_norm_sub_lt_one norm_one this
    rw [norm_div] at h1
    rw [hth]
    exact (div_eq_one_iff_eq (norm_ne_zero_iff.2 h0)).1 h1
  have hadm : Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (centerSubring X.C₃) X.e)
      (Desingularization.HenselianFunctions.evalPoint (X.T₄ (pointEvalOfElements Y (constantsAtRatio Z j c))) fun i => X.T₄ (pointEvalOfElements Y (constantsAtRatio Z j c)) X.ν₃ * paramDivOfElements Y (constantsAtRatio Z j c) i) := by
    refine PointExtension.isAdmissible_evalPoint_of_norm_le_one (centerSubring X.C₃) _ (fun r => ⟨(norm_fourthPointMap_pointEvalOfElements_sub_lt_one inferInstance inferInstance hw r).2, fun h => ?_⟩) _ fun i => ?_
    · have h' : ‖((r : K) : Ω)‖ < 1 := (h : ‖((r : K) : Ω)‖₊ < 1)
      rw [← sub_add_cancel (X.T₄ _ r) ((r : K) : Ω)]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (norm_fourthPointMap_pointEvalOfElements_sub_lt_one inferInstance inferInstance hw r).1 h')
    · rw [norm_mul, hn, ← norm_mul]
      exact norm_mul_paramDivOfElements_le_one hw i X.ν_le.2.1
  intro f hf
  refine apply_mem_of_mem_firstChart_of_mem_variables Z (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val (DerivationClosure.topologicalClosure ϑ.fieldRange) (fun f hf => ?_) (fun i f hf => ?_) ⟨f, hf⟩
  · have hf2 : (f : Ω) ∈ X.C₂.R := (X.h₂ true).le.1.1 hf
    have e := hThetaInvExt hB inferInstance inferInstance inferInstance X.vff hGa (centerRingEmbedding X) isAdmissible_span_norm_lt_one_centerRingEmbedding (paramDivOfElements Y (constantsAtRatio Z j c))
      (fun i => norm_mul_paramDivOfElements_le_one hw i X.ν_le.2.2) ⟨⟨f, X.C₂.mem_of_mem_centerRing hf2⟩, hf2⟩
      ⟨⟨f, X.C₂.mem_of_mem_centerRing hf2⟩, (X.h₃ true).le.1.1.trans X.h₄.le.1.1 hf2⟩ rfl
    have := apply_mem_closure_of_isHenselianLetterExtension (X.h₃ false) _ hadm (ϑ.fieldRange : Set Ω) (fun x =>
      MvPolynomial.eval₂_mem (s := ϑ.fieldRange.toSubfield.toSubring.toSubsemiring) (fun d _ => by rw [hth]; exact ⟨_, rfl⟩)
        fun i => mul_mem (by rw [hth]; exact ⟨_, rfl⟩) (paramDivOfElements_constantsAtRatio_mem Z j c _ hv i)) ⟨⟨f, X.C₂.mem_of_mem_centerRing hf2⟩, hf2⟩
    exact (congrArg (· ∈ closure (ϑ.fieldRange : Set Ω)) e).mp this
  · exact subset_closure (show (f : Ω) ∈ ϑ.fieldRange from hf ▸ hv i)
end ThetaClosure

open Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization.PushedChart.ThetaClosure in
theorem exists_chart_of_ratRank_eq_of_isGaussTuple (hR : PushedRatRankEq (X := X) (Y := Y)) (hTC : ThetaExtensionsCompatible (X := X)) (hThetaInvExt : ThetaInverseExtensionComp (X := X)) (hGa : IsGaussTuple (normValuation Ω) K.val a 1) :
    ExistsPushedChart (X := X) (Y := Y) := by
  classical
  intro Z j hj hZ A₂ C₂' A₂' hC2 H₀ hG
  obtain ⟨hB, hc, hΩ, hP, -⟩ := id hZ
  obtain ⟨q, _, _, hk⟩ := LocalUniformizationCharts.exists_prime_charP_and_algebraMap_mem_bot k Ω
  have hr : ∀ i, 0 < (Fin.cons Y.ru Z.r : Fin (Z.m + 1) → ℝ≥0) i := Fin.cases Y.ru_pos fun i => (Z.r_mem i).1
  obtain ⟨H1, -, h1⟩ := GroundAdjunction.exists_finset_valuationChart_of_norm_eq Z.Qb Z.R₁ H₀ hG q hk X.isFFiniteSubfield (ground_mem_adjoinTuple Z)
  obtain ⟨H2, h2⟩ := GroundAdjunction.exists_finset_residueIntegral Z.Qb Z.R₁ H₀ hG hk (allGaussVars Z) (isGaussTuple_of_isGaussTuple_of_pos hr (isGaussTuple_variables Z)) (adjoinTuple_eq_sup_adjoin_variables Z) X.C₃ X.thirdChart_isCenterOfFiniteType
    (fun f hf => (Z.above f hf).1) (fun i f hf => (Z.above f (hf ▸ (X.C₃.x_mem i).1)).2.2 (hf ▸ X.C₃.isMonomial_monomialCoords i))
    (fun i f hf => by
      revert hf
      refine Fin.cases (fun hf => ?_) (fun i hf => ?_) i
      · have hu : Y.u ∈ adjoinTuple K ![Y.u] := (le_sup_right : adjoin k _ ≤ _) (subset_adjoin k _ ⟨0, rfl⟩)
        rw [Z.Qb_Q ⟨Y.u, hu⟩ f hf.symm, Y.Q_u _ rfl]; exact Z.mono.1
      · rw [Z.Qb_b i f hf]; exact Z.mono.2 i)
  obtain ⟨H3, h3⟩ := hR Z j hj hZ A₂ C₂' A₂' hC2 H₀ hG
  refine ⟨H1 ∪ H2 ∪ H3, fun c ϑ hϑ hK => ?_⟩
  obtain ⟨ρ, hρ, hl⟩ := exists_lt_one_norm_theta_sub_le_on_ground hB hTC hj hϑ
  obtain ⟨C', e1, e2, e3⟩ := h1 ϑ (fun f hf => hK f (by simp [hf])) (fun f hf => by
      rw [← sub_add_cancel (ϑ f) f]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((hl f hf).trans hρ.le) (X.vff.1.norm_le_one _ hf)))
    (h3 c ϑ hϑ fun f hf => hK f (by simp [hf])).symm
    (h2 ϑ (fun f hf => hK f (by simp [hf])) (norm_theta_sub_lt_one_of_mem_centerRing hB hTC hj hϑ)
      (fun i f hf => norm_theta_div_sub_one_lt_one_of_isMonomial hB hTC hj hϑ f (hf ▸ (X.C₃.x_mem i).1) (hf ▸ X.C₃.isMonomial_monomialCoords i) (hf ▸ X.C₃.monomialCoords_ne_zero i))
      (fun i f hf => (hϑ.2 i f hf).trans hf.symm) (theta_mem_closure_adjoinTuple hB hTC hj hϑ))
  refine ⟨C', ⟨e1, ⟨ρ, hρ, hl⟩, ?_, e2⟩, e3⟩
  have hF : IsFull (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b) := by
    rw [adjoinTuple_eq_sup_adjoin_variables]
    exact X.isFull_adjoinTuple hr (isGaussTuple_variables Z)
  have hq := LocalUniformizationCharts.LocalUniformizationCharts.ringExpChar_eq (Ω := Ω) (p := q)
  subst hq
  haveI : CharP (adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (ringExpChar Ω) :=
    (RingHom.charP_iff_charP (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val.toRingHom _).2 inferInstance
  exact DerivationClosure.isThick_fieldRange_of_dense _ hk _ (LocalUniformizationCharts.LocalUniformizationCharts.isPBasis_comp_equiv (LocalUniformizationCharts.LocalUniformizationCharts.finIdxEquiv C₂') (LocalUniformizationCharts.LocalUniformizationCharts.isPBasis_coordInField C₂')) hF ϑ (theta_mem_closure_adjoinTuple hB hTC hj hϑ)
    (mem_closure_range_theta hB hTC hj hϑ hThetaInvExt hGa)

end PushedChart
end Specialization
end ChartDynamics
end Desingularization.LogResolution.PushedBall
