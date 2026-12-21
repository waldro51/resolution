module

public import Desingularization.LogResolution.StableChartRefinement.GaussTupleOfScaledParameters
public import Desingularization.LogResolution.StableChartRefinement.ThetaPushHenselization

@[expose] public section

section ThetaPushAtAdmissiblePoint

open IntermediateField MvPolynomial Set
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies.UniformNearness
open Desingularization.LogResolution.LocalMonomialization

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem isAdmissiblePoint_of_thetaPush (hB : IsLargeHahnField k Ω) [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.LogResolution.IsPerfectPrimeField k] (Y : PushedValuation X) (hF : PushedHasSmallerCorank Y)
    (hM : PushedTransportsPoints Y) (hga : IsGaussTuple (normValuation Ω) K.val a 1) (hC : UniformlyNearOfClose Y) {ϑ : K →ₐ[k] Ω}
    (hϑR : ∀ b : centerSubring X.C₁, ϑ b = thetaPush X true (pushedPoint Y) Y.u Y.c b) : IsAdmissiblePoint Y ϑ := by
  obtain ⟨Y2, ϑ', θ, hθ, -, -, -, -, hϑ'R, hϑ'n, hϑ'i⟩ :=
    ThetaPush.exists_thetaPush_near_pushedPoint Y hF hM (thetaPushNearPoint_of_uniformlyNearOfClose hB Y hF hga hC)
  have e : ϑ = ϑ' := ThetaPush.algHom_ext_of_eq_on_centerSubring X.C₁ ϑ ϑ' (fun b => by rw [hϑR, hϑ'R])
  subst e
  exact ⟨hϑ'i, ThetaPush.isGaussTuple_of_near (ThetaPush.isGaussTuple_pushedPoint Y2 hga) hθ hϑ'n⟩

theorem exists_algHom_thetaPush_of_isAdmissiblePoint (Y : PushedValuation X) (hF : PushedHasSmallerCorank Y) (hga : IsGaussTuple (normValuation Ω) K.val a 1) {P : K →ₐ[k] Ω} (hP : IsAdmissiblePoint Y P)
    (x : Fin X.e → Ω) (hx : ∀ i, ‖x i‖ ≤ 1) : ∃ π : X.C₁.R →ₐ[k] Ω, ∀ b : centerSubring X.C₁,
      π ⟨((b : K) : Ω), b.2⟩ = thetaPush X true P Y.u x b := by
  obtain ⟨πP, hπP, hπP1, -⟩ := exists_isCentredPoint_secondChart_extending Y hF hga hP
  have hxs : ∀ i, ‖x i / Y.u‖₊ ≤ X.ρ := nnnorm_div_gaussVariable_le_radius Y hx
  have htoP : restrictToCenterSubring X.C₂ (centerRing_le_centerSubalgebraAdjoin X.C₂) πP = restrictPoint P (centerSubring X.C₂) := RingHom.ext fun r => hπP1 _ _ rfl
  refine ⟨(X.mΘ true (fun i => x i / Y.u) (πP.comp (Subalgebra.inclusion (centerSubalgebraAdjoin_first_le_second X)))).comp
    (Subalgebra.inclusion (centerRing_le_centerSubalgebraAdjoin X.C₁)), fun b => ?_⟩
  have e := letterMove_apply_eq_secondPointMap πP hπP _ hxs ⟨((b : K) : Ω), centerRing_le_centerSubalgebraAdjoin X.C₁ b.2⟩ b rfl
  rw [htoP] at e
  rw [AlgHom.comp_apply]
  exact e

theorem div_gaussVariable_add_div (Y : PushedValuation X) (c d : Fin X.e → Ω) :
    ((fun i => c i / Y.u) + fun i => d i / Y.u) = fun i => (c + d) i / Y.u := by
  funext i; simp [add_div]

set_option maxHeartbeats 1600000 in
theorem thetaPush_sub_small_of_isAdmissiblePoint [CompleteSpace Ω] (Y : PushedValuation X) (hF : PushedHasSmallerCorank Y) (hga : IsGaussTuple (normValuation Ω) K.val a 1)
    {ϑ : K →ₐ[k] Ω} (hϑ : IsAdmissiblePoint Y ϑ) (hϑR : ∀ b : centerSubring X.C₁, ϑ b = thetaPush X true (pushedPoint Y) Y.u Y.c b)
    (d : Fin X.e → Ω) (hd : ∀ i, ‖d i‖ ≤ 1) :
    (∃ θu : ℝ, θu < 1 ∧ ∀ b : centerSubring X.C₁, ‖thetaPush X true ϑ Y.u d b - thetaPush X true (pushedPoint Y) Y.u (Y.c + d) b‖ ≤ θu) ∧
    (∀ i (b : centerSubring X.C₁), ((b : K) : Ω) = X.C₁.coords i →
      ‖thetaPush X true ϑ Y.u d b - thetaPush X true (pushedPoint Y) Y.u (Y.c + d) b‖₊ ≤ X.θ * ‖X.C₁.logNormalizer i‖₊) := by
  obtain ⟨πQ, hπQ, hπQ1, hπQ2⟩ := exists_isCentredPoint_secondChart_extending Y hF hga (P := pushedPoint Y) ⟨fun _ => rfl, ThetaPush.isGaussTuple_pushedPoint Y hga⟩
  obtain ⟨πϑ, hπϑ, hπϑ1, hπϑ2⟩ := exists_isCentredPoint_secondChart_extending Y hF hga hϑ
  have hcn : ∀ i, ‖Y.c i‖ ≤ 1 := fun i => (ThetaPush.norm_familyParams Y i).le
  have hc : ∀ i, ‖Y.c i / Y.u‖₊ ≤ X.ρ := nnnorm_div_gaussVariable_le_radius Y hcn
  have hdd : ∀ i, ‖d i / Y.u‖₊ ≤ X.ρ := nnnorm_div_gaussVariable_le_radius Y hd
  have hcd : ∀ i, ‖(Y.c + d) i / Y.u‖₊ ≤ X.ρ := nnnorm_div_gaussVariable_le_radius Y fun i =>
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hcn i) (hd i))
  have hQ6 : πQ.comp (Subalgebra.inclusion (centerSubalgebraAdjoin_first_le_second X)) ∈ X.Lev 6 := X.lev_top (centerSubalgebraAdjoin_first_le_second X) πQ hπQ
  have htoQ : restrictToCenterSubring X.C₂ (centerRing_le_centerSubalgebraAdjoin X.C₂) πQ = restrictPoint (pushedPoint Y) (centerSubring X.C₂) := RingHom.ext fun r => hπQ1 _ _ rfl
  have htoϑ : restrictToCenterSubring X.C₂ (centerRing_le_centerSubalgebraAdjoin X.C₂) πϑ = restrictPoint ϑ (centerSubring X.C₂) := RingHom.ext fun r => hπϑ1 _ _ rfl
  have hR : ∀ b : centerSubring X.C₁, restrictToCenterSubring X.C₁ (centerRing_le_centerSubalgebraAdjoin X.C₁)
      (X.mΘ true (fun i => Y.c i / Y.u) (πQ.comp (Subalgebra.inclusion (centerSubalgebraAdjoin_first_le_second X)))) b =
      πϑ (Subalgebra.inclusion (centerSubalgebraAdjoin_first_le_second X) ⟨((b : K) : Ω), centerRing_le_centerSubalgebraAdjoin X.C₁ b.2⟩) := fun b => by
    rw [restrictToCenterSubring_apply]
    have e := letterMove_apply_eq_secondPointMap πQ hπQ _ hc ⟨((b : K) : Ω), centerRing_le_centerSubalgebraAdjoin X.C₁ b.2⟩ b rfl
    rw [htoQ] at e
    have e' : X.mΘ true (fun i => Y.c i / Y.u) (πQ.comp (Subalgebra.inclusion (centerSubalgebraAdjoin_first_le_second X)))
        ⟨((b : K) : Ω), centerRing_le_centerSubalgebraAdjoin X.C₁ b.2⟩ = thetaPush X true (pushedPoint Y) Y.u Y.c b := e
    rw [e', ← hϑR b]
    exact (hπϑ1 (Subalgebra.inclusion (centerSubalgebraAdjoin_first_le_second X) ⟨((b : K) : Ω), centerRing_le_centerSubalgebraAdjoin X.C₁ b.2⟩) (b : K)
      (by rw [Subalgebra.coe_inclusion])).symm
  have ha : ∀ i (f : centerSubalgebraSupAdjoin X.C₁ a), (f : Ω) = a i →
      πQ (Subalgebra.inclusion (centerSubalgebraAdjoin_first_le_second X) f) = πϑ (Subalgebra.inclusion (centerSubalgebraAdjoin_first_le_second X) f) := fun i f hf => by
    rw [hπQ2 i _ (by rw [Subalgebra.coe_inclusion]; exact hf),
      hπϑ2 i _ (by rw [Subalgebra.coe_inclusion]; exact hf)]
  have hmove := ThetaPush.letterMove_eq_of_agree (h₁ := centerRing_le_centerSubalgebraAdjoin X.C₁) πQ πϑ (fun i => Y.c i / Y.u) hc
    (pointLevel_antitone X (by norm_num) hQ6) hR ha
  have hcl := X.close_add _ (pointLevel_antitone X (by norm_num) hQ6) (fun i => Y.c i / Y.u) (fun i => d i / Y.u) hc hdd
  rw [hmove, X.close_def, div_gaussVariable_add_div] at hcl
  obtain ⟨⟨θu, hθu, h1⟩, h2, -⟩ := hcl
  have hVA : ∀ b : centerSubring X.C₁, X.mΘ true (fun i => d i / Y.u) (πϑ.comp (Subalgebra.inclusion (centerSubalgebraAdjoin_first_le_second X)))
      ⟨((b : K) : Ω), centerRing_le_centerSubalgebraAdjoin X.C₁ b.2⟩ = thetaPush X true ϑ Y.u d b := fun b => by
    have e := letterMove_apply_eq_secondPointMap πϑ hπϑ _ hdd ⟨((b : K) : Ω), centerRing_le_centerSubalgebraAdjoin X.C₁ b.2⟩ b rfl
    rw [htoϑ] at e
    exact e
  have hVB : ∀ b : centerSubring X.C₁, X.mΘ true (fun i => (Y.c + d) i / Y.u) (πQ.comp (Subalgebra.inclusion (centerSubalgebraAdjoin_first_le_second X)))
      ⟨((b : K) : Ω), centerRing_le_centerSubalgebraAdjoin X.C₁ b.2⟩ = thetaPush X true (pushedPoint Y) Y.u (Y.c + d) b := fun b => by
    have e := letterMove_apply_eq_secondPointMap πQ hπQ _ hcd ⟨((b : K) : Ω), centerRing_le_centerSubalgebraAdjoin X.C₁ b.2⟩ b rfl
    rw [htoQ] at e
    exact e
  refine ⟨⟨θu, hθu, fun b => ?_⟩, fun i b hb => ?_⟩
  · have h := h1 ⟨((b : K) : Ω), centerRing_le_centerSubalgebraAdjoin X.C₁ b.2⟩
    rw [hVA, hVB, norm_sub_rev] at h
    exact h
  · have h := h2 i ⟨((b : K) : Ω), centerRing_le_centerSubalgebraAdjoin X.C₁ b.2⟩ hb
    rw [hVA, hVB, ← nnnorm_neg, neg_sub] at h
    exact h

end
end Desingularization.LogResolution.PushedBall.PushedFamilies.UniformNearness

end ThetaPushAtAdmissiblePoint

section GaussCloseTransitionOfUniformNearness

open IntermediateField MvPolynomial Set
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies.UniformNearness
open Desingularization.LogResolution.LocalMonomialization

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem norm_sub_le_max_of_le {x y z : Ω} {r s : ℝ} (h1 : ‖x - y‖ ≤ r) (h2 : ‖y - z‖ ≤ s) : ‖x - z‖ ≤ max r s := by
  have e : x - z = (x - y) + (y - z) := by ring
  rw [e]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max h1 h2)

theorem nnnorm_sub_le_of_le {x y z : Ω} {r : ℝ≥0} (h1 : ‖x - y‖₊ ≤ r) (h2 : ‖y - z‖₊ ≤ r) : ‖x - z‖₊ ≤ r := by
  have e : x - z = (x - y) + (y - z) := by ring
  rw [e, ← NNReal.coe_le_coe, coe_nnnorm]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [← coe_nnnorm]; exact_mod_cast h1
  · rw [← coe_nnnorm]; exact_mod_cast h2

theorem norm_eq_of_norm_sub_le_mul {x y : Ω} {θ : ℝ} (hθ : θ < 1) (h : ‖x - y‖ ≤ θ * ‖y‖) : ‖x‖ = ‖y‖ := by
  by_cases h0 : y = 0
  · rw [h0, norm_zero, mul_zero, sub_zero, norm_le_zero_iff] at h
    rw [h, h0]
  · refine Desingularization.LogResolution.AdditiveWords.GaussTupleAppend.norm_eq_of_norm_sub_lt (h.trans_lt ?_)
    have : 0 < ‖y‖ := norm_pos_iff.2 h0
    nlinarith

set_option maxHeartbeats 1600000 in
theorem transitionAddGaussClose_of_uniformlyNearOfClose (hB : IsLargeHahnField k Ω) [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.LogResolution.IsPerfectPrimeField k] (Y : PushedValuation X) (hF : PushedHasSmallerCorank Y)
    (hM : PushedTransportsPoints Y) (hga : IsGaussTuple (normValuation Ω) K.val a 1) (hC : UniformlyNearOfClose Y) : TransitionAddGaussClose Y := by
  intro d hd ϑ hϑR
  have hϑ := isAdmissiblePoint_of_thetaPush hB Y hF hM hga hC hϑR
  have hdn : ∀ i, ‖d i‖ ≤ 1 := fun i => by
    rw [(Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation.norm_eq_and_le_of_isGaussTuple hd).1 i]; simp
  have hcn : ∀ i, ‖Y.c i‖ ≤ 1 := fun i => (ThetaPush.norm_familyParams Y i).le
  have hcd : ∀ i, ‖(Y.c + d) i‖ ≤ 1 := fun i =>
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hcn i) (hdn i))
  obtain ⟨⟨θA, hθA, hA1⟩, hA2⟩ := thetaPush_sub_small_of_isAdmissiblePoint Y hF hga hϑ hϑR d hdn
  have hP : PreservesValuation (normValuation Ω) (((adjoinTuple K ![Y.u]).val).comp (IntermediateField.inclusion le_sup_left) : K →ₐ[k] Ω) :=
    fun _ => rfl
  have hG : IsGaussTuple (normValuation Ω) ((((adjoinTuple K ![Y.u]).val).comp (IntermediateField.inclusion le_sup_left) :
      K →ₐ[k] Ω).fieldRange).val (Fin.append ![Y.u] (Y.s' + (Y.c + d))) (Fin.append ![Y.ru] 1) := by
    rw [ThetaPush.fieldRange_val_comp_inclusion Y]; exact isGaussTuple_gaussVariable_append_scaledParams_add Y hd
  obtain ⟨Q₃, hQn, -, hQe, -⟩ := hM ((adjoinTuple K ![Y.u]).val) hP rfl (Y.s' + (Y.c + d)) hG
  obtain ⟨⟨θB, hθB, hB1⟩, hB2⟩ := thetaPush_sub_small_at_basePoint hB Y hF hga (Y.c + d) hcd Q₃ hQe
  obtain ⟨πB, hπB⟩ := exists_algHom_thetaPush Y hF hga (Y.c + d) hcd
  obtain ⟨πA, hπA⟩ := exists_algHom_thetaPush_of_isAdmissiblePoint Y hF hga hϑ d hdn
  have hbB : ∀ f : X.C₁.R, πB f = thetaPush X true (pushedPoint Y) Y.u (Y.c + d) ⟨⟨(f : Ω), X.C₁.mem_of_mem_centerRing f.2⟩, f.2⟩ :=
    fun f => by rw [← hπB ⟨⟨(f : Ω), X.C₁.mem_of_mem_centerRing f.2⟩, f.2⟩]
  have hbA : ∀ f : X.C₁.R, πA f = thetaPush X true ϑ Y.u d ⟨⟨(f : Ω), X.C₁.mem_of_mem_centerRing f.2⟩, f.2⟩ :=
    fun f => by rw [← hπA ⟨⟨(f : Ω), X.C₁.mem_of_mem_centerRing f.2⟩, f.2⟩]
  obtain ⟨θ₁, hθ₁, h₁⟩ := hC Q₃ hQn πB ⟨θB, hθB, fun f g hg => by rw [hbB]; exact hB1 _ g hg⟩
    (fun i f g hf hg => by rw [hbB]; exact hB2 i _ g hf hg)
  obtain ⟨θ₂, hθ₂, h₂⟩ := hC Q₃ hQn πA
    ⟨max θA θB, max_lt hθA hθB, fun f g hg => by rw [hbA]; exact norm_sub_le_max_of_le (hA1 _) (hB1 _ g hg)⟩
    (fun i f g hf hg => by rw [hbA]; exact nnnorm_sub_le_of_le (hA2 i _ hf) (hB2 i _ g hf hg))
  refine ⟨max (max θ₁ θ₂) 0, max_lt (max_lt hθ₁ hθ₂) one_pos, fun b => ?_⟩
  set g : adjoinTuple K ![Y.u] := IntermediateField.inclusion le_sup_left (b : K) with hg
  have e₁ := h₁ ⟨((b : K) : Ω), b.2⟩ g rfl
  have e₂ := h₂ ⟨((b : K) : Ω), b.2⟩ g rfl
  rw [hπB] at e₁
  rw [hπA] at e₂
  have hq : ‖Q₃ g‖ = ‖thetaPush X true (pushedPoint Y) Y.u (Y.c + d) b‖ := (norm_eq_of_norm_sub_le_mul hθ₁ e₁).symm
  have hq0 : 0 ≤ ‖Q₃ g‖ := norm_nonneg _
  have e : thetaPush X true ϑ Y.u d b - thetaPush X true (pushedPoint Y) Y.u (Y.c + d) b =
      (thetaPush X true ϑ Y.u d b - Q₃ g) + -(thetaPush X true (pushedPoint Y) Y.u (Y.c + d) b - Q₃ g) := by ring
  rw [e, ← hq]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · exact e₂.trans (mul_le_mul_of_nonneg_right ((le_max_right θ₁ θ₂).trans (le_max_left _ _)) hq0)
  · rw [norm_neg]
    exact e₁.trans (mul_le_mul_of_nonneg_right ((le_max_left θ₁ θ₂).trans (le_max_left _ _)) hq0)

end
end Desingularization.LogResolution.PushedBall.PushedFamilies.UniformNearness

end GaussCloseTransitionOfUniformNearness
