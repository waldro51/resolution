module

public import Desingularization.LogResolution.StableChartRefinement.ScaledVariables
public import Desingularization.LogResolution.StableChartRefinement.ChartDynamics
public import Desingularization.LogResolution.StableChartRefinement.ChartAtlasPoints
public import Desingularization.LogResolution.StableChartRefinement.GaussTupleIsometryExtension
public import Desingularization.LogResolution.StableChartRefinement.CoordinateTuple
public import Desingularization.LogResolution.StableChartRefinement.AdmissiblePoints
public import Desingularization.LogResolution.StableChartRefinement.CenterSubalgebraAdjoinNorms

@[expose] public section

section LeftInverseOnUnitPolydisc

open IntermediateField MvPolynomial
open scoped NNReal
universe u

namespace Desingularization.LogResolution.TowerInvariants.PolydiscInverseAction
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1}

def LeftInverseActOnUnitPolydisc (X : ChartTower p K a FF ℓA) : Prop := ∀ P : K →ₐ[k] Ω, IsIsometricPoint (Desingularization.restrict (normValuation Ω) K) P →
  ∀ s : Fin X.e → Ω, (∀ i, ‖s i‖ ≤ 1) → X.Θi.act (X.Θ.act P s) s = P

theorem isGaussTuple_of_fieldRange_le (Q : K →ₐ[k] Ω) (M : IntermediateField k Ω) (hQM : Q.fieldRange ≤ M) {x : Fin N → Ω}
    {r : Fin N → ℝ≥0} (hG : IsGaussTuple (normValuation Ω) M.val x r) : IsGaussTuple (normValuation Ω) Q x r := by
  let f : K →+* M :=
    { toFun := fun z => ⟨Q z, hQM ⟨z, rfl⟩⟩
      map_one' := by ext; simp
      map_mul' := by intros; ext; simp
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp }
  refine ⟨hG.1, fun q d => ?_⟩
  have h1 := hG.2 (MvPolynomial.map f q) d
  rw [coeff_map, eval₂_map] at h1
  exact h1

theorem norm_apply_eq_of_isIsometricPoint {P : K →ₐ[k] Ω} (hP : IsIsometricPoint (Desingularization.restrict (normValuation Ω) K) P) (z : K) : ‖P z‖ = ‖(z : Ω)‖ := by
  have := hP z; rw [LeadingTermTrivialLetterExtends.restrict_normValuation_apply] at this; exact congrArg (fun r : ℝ≥0 => (r : ℝ)) this

theorem isCentredPoint_algEquiv_comp_of_norm_eq (B : Subalgebra k Ω) {r : ℕ} (x : Fin r → Ω) (hB : IsCentredPoint B x B.val) (ι : Ω ≃ₐ[k] Ω)
    (hι : ∀ z, ‖ι z‖ = ‖z‖) : IsCentredPoint B x ((ι : Ω →ₐ[k] Ω).comp B.val) := by
  refine ⟨fun f => ?_, fun i f hf => ?_⟩
  · have h := hB.1 f
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Subalgebra.coe_val, hι] at h ⊢
    exact h
  · have h := hB.2 i f hf
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Subalgebra.coe_val, hι] at h ⊢
    exact h

variable {X : ChartTower p K a FF ℓA}

theorem leftInverseActOnUnitPolydisc_of_isGaussTuple (hB : IsLargeHahnField k Ω) (hK : IsValuedFunctionFieldOverGround κg K) (hga : IsGaussTuple (normValuation Ω) K.val a 1)
    [CompleteSpace Ω] [IsAlgClosed Ω] : LeftInverseActOnUnitPolydisc X := by
  intro P hP s hs
  set P' := X.Θ.act P s with hP'def
  have hP' : IsIsometricPoint (Desingularization.restrict (normValuation Ω) K) P' := PointExtension.isIsometricPoint_act X.Θ hP hs
  have htrK : IsSmall K := hK.1.2
  have hL : IsSmall (P.fieldRange ⊔ P'.fieldRange) := (htrK.fieldRange P).sup (htrK.fieldRange P')
  obtain ⟨α, hα⟩ := hB.gauss _ hL N 1 (fun _ => one_pos)
  have hα1 : IsGaussTuple (normValuation Ω) P α 1 := isGaussTuple_of_fieldRange_le P _ le_sup_left hα
  have hα2 : IsGaussTuple (normValuation Ω) P' α 1 := isGaussTuple_of_fieldRange_le P' _ le_sup_right hα
  obtain ⟨ι₁, hι₁, hι₁K, hι₁a⟩ := ChartDynamics.GaussStableDynamics.exists_isometry_extending_of_isGaussTuple hB htrK P (norm_apply_eq_of_isIsometricPoint hP) a α hga hα1
  obtain ⟨ι₂, hι₂, hι₂K, hι₂a⟩ := ChartDynamics.GaussStableDynamics.exists_isometry_extending_of_isGaussTuple hB htrK P' (norm_apply_eq_of_isIsometricPoint hP') a α hga hα2
  have hid := PushedFamilies.UniformNearness.isCentredPoint_val_secondChart (X := X) hga
  obtain ⟨π, hπv, hπ⟩ : ∃ π : centerSubalgebraSupAdjoin X.C₂ a →ₐ[k] Ω, (∀ z, π z = ι₁ (z : Ω)) ∧ IsCentredPoint (centerSubalgebraSupAdjoin X.C₂ a) X.C₂.x π :=
    ⟨_, fun _ => rfl, isCentredPoint_algEquiv_comp_of_norm_eq _ _ hid ι₁ hι₁⟩
  obtain ⟨π', hπ'v, hπ'⟩ : ∃ π : centerSubalgebraSupAdjoin X.C₂ a →ₐ[k] Ω, (∀ z, π z = ι₂ (z : Ω)) ∧ IsCentredPoint (centerSubalgebraSupAdjoin X.C₂ a) X.C₂.x π :=
    ⟨_, fun _ => rfl, isCentredPoint_algEquiv_comp_of_norm_eq _ _ hid ι₂ hι₂⟩
  have hRa : centerSubalgebraSupAdjoin X.C₁ a ≤ centerSubalgebraSupAdjoin X.C₂ a := PushedFamilies.UniformNearness.centerSubalgebraAdjoin_mono (X.h₂ true).le.1.1
  have h₁ : X.C₁.R ≤ centerSubalgebraSupAdjoin X.C₁ a := PushedFamilies.UniformNearness.centerRing_le_centerSubalgebraAdjoin X.C₁
  have h₂ : X.C₂.R ≤ centerSubalgebraSupAdjoin X.C₂ a := PushedFamilies.UniformNearness.centerRing_le_centerSubalgebraAdjoin X.C₂
  obtain ⟨Q, hQdef⟩ : ∃ Q, Q = π.comp (Subalgebra.inclusion hRa) := ⟨_, rfl⟩
  have hQv : ∀ f, Q f = ι₁ (f : Ω) := fun f => by
    rw [hQdef, AlgHom.comp_apply, hπv, Subalgebra.coe_inclusion]
  have hπ'i : ∀ f, (π'.comp (Subalgebra.inclusion hRa)) f = ι₂ (f : Ω) := fun f => by
    rw [AlgHom.comp_apply, hπ'v, Subalgebra.coe_inclusion]
  have hQ6 : Q ∈ X.Lev 6 := hQdef ▸ X.lev_top hRa π hπ
  have hQ2 : Q ∈ X.Lev 2 := PushedFamilies.UniformNearness.pointLevel_antitone X (by norm_num) hQ6
  have hQ1 : Q ∈ X.Lev 1 := PushedFamilies.UniformNearness.pointLevel_antitone X (by norm_num) hQ6
  have hsρ : ∀ i, ‖s i‖₊ ≤ X.ρ := fun i => (by exact_mod_cast hs i : ‖s i‖₊ ≤ 1).trans X.ρ_gt.le
  have hto : restrictToCenterSubring X.C₂ h₂ π = restrictPoint P (centerSubring X.C₂) := RingHom.ext fun b => (hπv _).trans (hι₁K (b : K))
  have hto' : restrictToCenterSubring X.C₂ h₂ π' = restrictPoint P' (centerSubring X.C₂) := RingHom.ext fun b => (hπ'v _).trans (hι₂K (b : K))
  have e1 := (X.mΘ_eq hRa h₁ h₂ π hπ).1 true s hsρ
  rw [hto, ← hQdef] at e1
  have e1' : restrictToCenterSubring X.C₁ h₁ (X.mΘ true s Q) = restrictPoint P' (centerSubring X.C₁) := by
    rw [e1]; exact (X.h₂ true).act P s hP hs
  have hQ1' : X.mΘ true s Q = π'.comp (Subalgebra.inclusion hRa) := by
    refine ChartDynamics.Specialization.BallPoints.SecondChartExtension.centerSubalgebraAdjoin_algHom_ext X.C₁ _ _ (fun f hf => ?_) (fun i f hf => ?_) (fun f hf => ?_)
    · have := congrArg (fun g => g ⟨⟨(f : Ω), X.C₁.mem_of_mem_centerRing hf⟩, hf⟩) e1'
      exact this.trans ((hπ'i f).trans (hι₂K ⟨(f : Ω), X.C₁.mem_of_mem_centerRing hf⟩)).symm
    · rw [(X.moves_apply_eq_of_mem_pointLevel_one Q hQ1 i f hf).1 true s hsρ, hQv, hπ'i, hf, hι₁a, hι₂a]
    · rw [hπ'i]
      intro h0
      have := hι₂ (f : Ω)
      rw [h0, norm_zero, hf] at this
      exact zero_ne_one this
  have hinv : X.mΘ false s (X.mΘ true s Q) = Q := (X.m_inv Q hQ2 true).1 s hsρ
  rw [hQ1'] at hinv
  have e2 := (X.mΘ_eq hRa h₁ h₂ π' hπ').1 false s hsρ
  rw [hto', hinv] at e2
  replace e2 : restrictToCenterSubring X.C₁ h₁ Q = restrictPoint ((if false = true then X.Θ else X.Θi).act P' s) (centerSubring X.C₁) :=
    e2.trans ((X.h₂ false).act P' s hP' hs)
  have hC1 : ∀ b : centerSubring X.C₁, (if false = true then X.Θ else X.Θi).act P' s (b : K) = P (b : K) := by
    intro b
    have h3 := congrArg (fun g => g b) e2
    exact h3.symm.trans ((hQv _).trans (hι₁K (b : K)))
  simp only [if_neg Bool.false_ne_true] at hC1
  ext f
  obtain ⟨g, h, rfl⟩ := PushedFamilies.ThetaPush.exists_eq_div_centerSubring X.C₁ f
  rw [map_div₀, map_div₀, hC1, hC1]

end Desingularization.LogResolution.TowerInvariants.PolydiscInverseAction

end LeftInverseOnUnitPolydisc

open IntermediateField MvPolynomial
open scoped NNReal
universe u


namespace Desingularization.LogResolution.PushedBall.ChartDynamics
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts Desingularization.LogResolution.PushedBall.ChartDynamics.ChartCompatibility Desingularization.LogResolution.TowerInvariants.PolydiscInverseAction

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem thirdPointMap_evalPoint_fourthPointMap_apply_eq (hInv : Desingularization.LogResolution.TowerInvariants.PolydiscInverseAction.LeftInverseActOnUnitPolydisc X) (hB : IsLargeHahnField k Ω) [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.LogResolution.IsPerfectPrimeField k]
    (π : centerSubring X.C₄ →+* Ω) (hπ : Desingularization.HenselianFunctions.IsAdmissible (Ideal.span {f : centerSubring X.C₄ | ‖((f : K) : Ω)‖ < 1}) π)
    (s : Fin X.e → Ω) (hs : ∀ i, ‖π X.ν₄ * s i‖ ≤ 1) (b : centerSubring X.C₂) (b' : centerSubring X.C₄) (hbb : (b : K) = b') :
    X.T₃ false (Desingularization.HenselianFunctions.evalPoint (X.T₄ (Desingularization.HenselianFunctions.evalPoint π fun i => π X.ν₄ * s i)) fun i => X.T₄ (Desingularization.HenselianFunctions.evalPoint π fun i => π X.ν₄ * s i) X.ν₃ * s i) b =
      π b' := by
  have h23 : centerSubring X.C₂ ≤ centerSubring X.C₃ := centerSubring_mono (X.h₃ false).le.1.1
  have h34 : centerSubring X.C₃ ≤ centerSubring X.C₄ := centerSubring_mono X.h₄.le.1.1
  have hν4 : ((X.ν₄ : K) : Ω) ≠ 0 := X.h₄.mono.ne_zero
  have hν4K : (X.ν₄ : K) ≠ 0 := fun h => hν4 (by rw [h]; rfl)
  set v := Desingularization.restrict (normValuation Ω) K with hv
  let r : centerSubring X.C₄ := ⟨(X.ν₃ : K) / (X.ν₄ : K), by
    show (((X.ν₃ : K) / (X.ν₄ : K) : K) : Ω) ∈ X.C₄.R
    rw [IntermediateField.coe_div]; exact X.ratio.2⟩
  have hrν : r * X.ν₄ = Subring.inclusion h34 X.ν₃ := by
    apply Subtype.ext
    show (X.ν₃ : K) / (X.ν₄ : K) * (X.ν₄ : K) = (X.ν₃ : K)
    field_simp
  obtain ⟨y, hy, hyT⟩ := X.h₄.unit X.ν₃ (Subring.inclusion h34 X.ν₃) rfl (X.h₃ false).mono
  let I : Ideal (MvPolynomial (Fin X.e) (centerSubring X.C₄)) := Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (centerSubring X.C₄) X.e
  let z : (MvPolynomial (Fin X.e) (centerSubring X.C₄) →+* Ω) → Fin X.e → Ω :=
    fun π' i => π' (C r) * y π' * π' (MvPolynomial.X i)
  let Tm : (MvPolynomial (Fin X.e) (centerSubring X.C₄) →+* Ω) → (MvPolynomial (Fin X.e) (centerSubring X.C₃) →+* Ω) :=
    fun π' => Desingularization.HenselianFunctions.evalPoint (X.T₄ π') (z π')
  let τ₀ : centerSubring X.C₃ →+* MvPolynomial (Fin X.e) (centerSubring X.C₄) ⧸ I :=
    (Ideal.Quotient.mk I).comp ((C : centerSubring X.C₄ →+* MvPolynomial (Fin X.e) (centerSubring X.C₄)).comp (Subring.inclusion h34))
  let τ : MvPolynomial (Fin X.e) (centerSubring X.C₃) →+* MvPolynomial (Fin X.e) (centerSubring X.C₄) ⧸ I :=
    eval₂Hom τ₀ (fun i => Ideal.Quotient.mk I (C r * MvPolynomial.X i))
  have hT₀ : ∀ b₀ a₀, Ideal.Quotient.mk I a₀ = τ₀ b₀ → IsPresentedFunctionWithResidue (groundPolynomial X.Θ.gr (centerSubring X.C₄) X.e) I (fun π' => X.T₄ π' b₀) a₀ := by
    intro b₀ a₀ h
    exact IsPresentedFunction.of_sub_mem (X.h₄.hf b₀ (Subring.inclusion h34 b₀) rfl) (Ideal.Quotient.eq.1 h.symm)
  have hz : ∀ l, IsPresentedFunctionWithResidue (groundPolynomial X.Θ.gr (centerSubring X.C₄) X.e) I (fun π' => z π' l) (C r * MvPolynomial.X l) := by
    intro l
    have := IsPresentedFunction.mul (IsPresentedFunction.mul (IsPresentedFunction.const (I := I) (F := Ω) (C r)) hy) (IsPresentedFunction.const (MvPolynomial.X l))
    exact IsPresentedFunction.of_sub_mem this (by simp)
  have hTm : ∀ P a₀, Ideal.Quotient.mk I a₀ = τ P → IsPresentedFunctionWithResidue (groundPolynomial X.Θ.gr (centerSubring X.C₄) X.e) I (fun π' => Tm π' P) a₀ := fun P a₀ h =>
    IsPresentedFunction.eval₂ X.T₄ τ₀ hT₀ z (fun l => C r * MvPolynomial.X l) hz P a₀ h
  have hJ : ∀ P ∈ Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (centerSubring X.C₃) X.e, τ P = 0 := by
    intro P hP
    induction hP using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨c, hc, rfl⟩ := hx
      rw [show τ (C c) = τ₀ c from eval₂_C _ _ _]
      exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨Subring.inclusion h34 c, hc, rfl⟩)
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul c x _ hx => rw [smul_eq_mul, map_mul, hx, mul_zero]
  have hγ3 : X.Θ.gr.toSubring ≤ centerSubring X.C₃ := fun c hc => X.h₄.gr_le c hc
  have hγ4 : X.Θ.gr.toSubring ≤ centerSubring X.C₄ := hγ3.trans h34
  have hL : IsGroundLinked _ Ω (groundPolynomial X.Θ.gr (centerSubring X.C₄) X.e) I (groundPolynomial X.Θ.gr (centerSubring X.C₃) X.e) Tm τ := by
    refine IsPresentedFunction.isGroundLinked_of_ringEquiv
      ((IsPresentedFunction.subfieldEquivInSubring hγ4).trans ((groundIn X.Θ.gr (centerSubring X.C₄)).equivMapOfInjective C (C_injective _ _)))
      ((IsPresentedFunction.subfieldEquivInSubring hγ3).trans ((groundIn X.Θ.gr (centerSubring X.C₃)).equivMapOfInjective C (C_injective _ _))) (fun c => ?_)
      fun χ hχ => ?_
    · exact eval₂_C τ₀ _ (⟨c, hγ3 c.2⟩ : centerSubring X.C₃)
    · obtain ⟨θ, hθ, h⟩ := X.h₄.lnk χ hχ
      refine ⟨θ, hθ, fun c => ?_⟩
      have e : Tm χ (C (⟨c, hγ3 c.2⟩ : centerSubring X.C₃)) = X.T₄ χ ⟨c, hγ3 c.2⟩ := eval₂Hom_C _ _ _
      exact e ▸ h ⟨c, hγ3 c.2⟩ ⟨c, hγ4 c.2⟩ c.2 rfl
  have hComp := IsPresentedFunction.presentedFunctionComp _ _ (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (centerSubring X.C₃) X.e) Tm τ hL hTm hJ
  have hf3 : IsPresentedFunctionWithResidue (groundPolynomial X.Θ.gr (centerSubring X.C₃) X.e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (centerSubring X.C₃) X.e) (fun χ => X.T₃ false χ b)
      (C (Subring.inclusion h23 b)) := by
    rw [X.grΘ.1, ← X.grΘ.2.1]; exact (X.h₃ false).hf b _ rfl
  have hG := hComp.2 (fun χ => X.T₃ false χ b) (C (Subring.inclusion h23 b)) (C b') hf3 (by
    rw [show τ (C (Subring.inclusion h23 b)) = τ₀ (Subring.inclusion h23 b) from eval₂_C _ _ _]
    show _ = Ideal.Quotient.mk I (C (Subring.inclusion h34 (Subring.inclusion h23 b)))
    congr 2
    exact Subtype.ext hbb.symm)
  have hF : IsPresentedFunctionWithResidue (groundPolynomial X.Θ.gr (centerSubring X.C₄) X.e) I (fun π' : MvPolynomial (Fin X.e) (centerSubring X.C₄) →+* Ω => π' (C b')) (C b') := IsPresentedFunction.const _
  obtain ⟨⟨P, hP⟩, hGs⟩ := LeadingTermTrivialLetterExtends.hasIsometricGaussPoints_of_isLargeHahnField hB K X.isSmall
  obtain ⟨s₀, hs₀⟩ := hGs P hP X.e
  let π₀ := Desingularization.HenselianFunctions.evalPoint (restrictPoint P (centerSubring X.C₄)) fun l => P (X.ν₄ : K) * s₀ l
  have hadm0 : Desingularization.HenselianFunctions.IsAdmissible I π₀ := by
    refine PointExtension.isAdmissible_evalPoint_of_norm_le_one (centerSubring X.C₄) _ (fun r => ⟨?_, fun h => ?_⟩) _ (fun l => ?_)
    · have : ‖P (r : K)‖₊ ≤ 1 := (hP r).trans_le (centerSubring_le_integer X.C₄ r.2)
      exact_mod_cast this
    · have : ‖P (r : K)‖₊ < 1 := (hP r).trans_lt h
      exact_mod_cast this
    · rw [norm_mul]
      have : ‖P (X.ν₄ : K)‖₊ ≤ 1 := (hP _).trans_le (centerSubring_le_integer X.C₄ X.ν₄.2)
      exact mul_le_one₀ (by exact_mod_cast this) (norm_nonneg _) (hs₀.1 l)
  have hzT : ∀ (ρ₀ : centerSubring X.C₄ →+* Ω) (σ : Fin X.e → Ω), Desingularization.HenselianFunctions.IsAdmissible I (Desingularization.HenselianFunctions.evalPoint ρ₀ fun i => ρ₀ X.ν₄ * σ i) →
      z (Desingularization.HenselianFunctions.evalPoint ρ₀ fun i => ρ₀ X.ν₄ * σ i) = fun i => X.T₄ (Desingularization.HenselianFunctions.evalPoint ρ₀ fun i => ρ₀ X.ν₄ * σ i) X.ν₃ * σ i := by
    intro ρ₀ σ hadm
    funext i
    rw [hyT _ hadm]
    simp only [z, Desingularization.HenselianFunctions.evalPoint, eval₂Hom_C, eval₂Hom_X']
    rw [← hrν, map_mul]
    ring
  set P' := X.Θ.act P s₀ with hP'
  have hP'iso : IsIsometricPoint v P' := PointExtension.isIsometricPoint_act X.Θ hP hs₀.1
  have h0 : (fun π' => X.T₃ false (Tm π') b) π₀ = (fun π' : MvPolynomial (Fin X.e) (centerSubring X.C₄) →+* Ω => π' (C b')) π₀ := by
    have e4 : X.T₄ π₀ = restrictPoint P' (centerSubring X.C₃) := X.h₄.act P s₀ hP hs₀.1
    have ez : z π₀ = fun l => P' (X.ν₃ : K) * s₀ l := by
      have h1 := hzT (restrictPoint P (centerSubring X.C₄)) s₀ hadm0
      change z π₀ = fun i => X.T₄ π₀ X.ν₃ * s₀ i at h1
      rw [h1, e4]
      rfl
    have e3 := (X.h₃ false).act P' s₀ hP'iso hs₀.1
    simp only [Tm]
    rw [ez, e4, e3]
    rw [show π₀ (C b') = P (b' : K) from eval₂Hom_C _ _ _]
    show ((if false = true then X.Θ else X.Θi).act P' s₀) (b : K) = P (b' : K)
    rw [if_neg Bool.false_ne_true, hP', hInv P hP s₀ hs₀.1, hbb]
  have key := eq_of_isPresentedFunction_of_eq_at_gaussPoint X.C₄ X.full hP hs₀ X.ν₄ hν4K ⟨_, hG⟩ ⟨_, hF⟩ h0
  let π' := Desingularization.HenselianFunctions.evalPoint π fun i => π X.ν₄ * s i
  have hadm : Desingularization.HenselianFunctions.IsAdmissible I π' := by
    refine PointExtension.isAdmissible_evalPoint_of_norm_le_one (centerSubring X.C₄) π (fun f => ⟨hπ.1 f, fun h => hπ.2 f (Ideal.subset_span ?_)⟩) _ hs
    show ‖((f : K) : Ω)‖ < 1
    have : ‖((f : K) : Ω)‖₊ < 1 := h
    exact_mod_cast this
  have := key π' hadm
  simp only [Tm] at this
  rw [hzT π s hadm] at this
  simpa [π', Desingularization.HenselianFunctions.evalPoint] using this

theorem thetaInverseExtensionComp : ThetaInverseExtensionComp (X := X) := by
  intro hB hCS hAC hk hK hga π hπ s hs b b' hbb
  have := hCS
  have := hAC
  have := hk
  exact thirdPointMap_evalPoint_fourthPointMap_apply_eq (Desingularization.LogResolution.TowerInvariants.PolydiscInverseAction.leftInverseActOnUnitPolydisc_of_isGaussTuple hB hK hga) hB π hπ s hs b b' hbb

end Desingularization.LogResolution.PushedBall.ChartDynamics
