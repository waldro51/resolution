module

public import Desingularization.LogResolution.StableChartRefinement.TorusActionNearIdentity
public import Desingularization.LogResolution.StableChartRefinement.IsometricAutomorphismOfVariables
public import Desingularization.LogResolution.StableChartRefinement.ChartDynamics
public import Desingularization.LogResolution.StableChartRefinement.ChartTowerGround
public import Desingularization.LogResolution.StableChartRefinement.StabilityCongruence
public import Desingularization.LogResolution.StableChartRefinement.ExtendedPointFieldRange
public import Desingularization.LogResolution.StableChartRefinement.BaseFieldImage
public import Desingularization.LogResolution.StableChartRefinement.FlowFamilyConstruction
public import Desingularization.LogResolution.StableChartRefinement.LocalHenselization
public import Desingularization.LogResolution.StableChartRefinement.GenericAtIdentity
public import Desingularization.LogResolution.StableChartRefinement.NormLtOneIdeal

@[expose] public section

section IsometricTorusAction

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace StableToricRefinement
namespace AutomorphismAction
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

namespace IsTorusAction

theorem map_mem_of_mem_adjoinTuple {F L : IntermediateField k Ω} {m : ℕ} {t : Fin m → Ω} (h : Ω ≃ₐ[k] Ω)
    (hF : ∀ x ∈ F, h x ∈ L) (ht : ∀ i, h (t i) ∈ L) : ∀ x ∈ adjoinTuple F t, h x ∈ L := by
  have key : adjoinTuple F t ≤ L.map (h.symm : Ω →ₐ[k] Ω) := by
    refine sup_le (fun x hx => ?_) ((IntermediateField.adjoin_le_iff).2 ?_)
    · exact ⟨h x, hF x hx, by simp⟩
    · rintro _ ⟨i, rfl⟩; exact ⟨h (t i), ht i, by simp⟩
  intro x hx
  obtain ⟨y, hy, rfl⟩ := key hx
  simpa using hy

theorem norm_symm_apply {σ : Ω ≃ₐ[k] Ω} (hσ : ∀ z, ‖σ z‖ = ‖z‖) (z : Ω) : ‖σ.symm z‖ = ‖z‖ := by
  rw [← hσ (σ.symm z), AlgEquiv.apply_symm_apply]

end IsTorusAction

variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}
variable [Desingularization.LogResolution.IsPerfectPrimeField k]

namespace IsTorusAction

theorem exists_isometric_automorphism_apply_gaussVariable (hB : IsLargeHahnField k Ω) (g : Ω ≃ₐ[k] Ω) (hgu : g Y.u = Y.u ∨ ∃ l, g Y.u = Y.u * (1 + a l)) :
    ∃ h : Ω ≃ₐ[k] Ω, (∀ z, ‖h z‖ = ‖z‖) ∧ (∀ i, h (a i) = a i) ∧
      (∀ f : K, h (Y.Q (inclusion le_sup_left f)) = Y.Q (inclusion le_sup_left f)) ∧ h Y.u = g Y.u := by
  rcases hgu with h0 | ⟨l₀, hl₀⟩
  · exact ⟨AlgEquiv.refl, fun z => rfl, fun i => rfl, fun f => rfl, h0.symm⟩
  · obtain ⟨l, hl⟩ := Y.τ_eq.2
    obtain ⟨σ, hσi, hσF, hσa⟩ := StabilityUnderIsometries.exists_isometry_permuting_isGaussTuple hB Y.Q.fieldRange Y.vff.1.2 Y.gauss₁
      (Equiv.swap l (Fin.castAdd X.e l₀))
    have hu : Y.u ∈ Y.Q.fieldRange :=
      AlgHom.mem_fieldRange.2 ⟨⟨Y.u, StabilityUnderIsometries.mem_adjoinTuple K ![Y.u] 0⟩, Y.Q_u _ rfl⟩
    have hs : ∀ x ∈ Y.Q.fieldRange, σ.symm x = x := fun x hx => by
      rw [AlgEquiv.symm_apply_eq]; exact (hσF x hx).symm
    have hsa : ∀ i, σ.symm (Fin.append a Y.c i) =
        Fin.append a Y.c ((Equiv.swap l (Fin.castAdd X.e l₀)).symm i) := fun i => by
      rw [AlgEquiv.symm_apply_eq, hσa, Equiv.apply_symm_apply]
    have hfix : ∀ i, ((σ.symm.trans Y.τ.g).trans σ) (Fin.append a Y.c i) = Fin.append a Y.c i := fun i => by
      simp only [AlgEquiv.trans_apply]; rw [hsa, Y.τ.apply_param_eq, hσa, Equiv.apply_symm_apply]
    refine ⟨(σ.symm.trans Y.τ.g).trans σ, fun z => ?_, fun i => ?_, fun f => ?_, ?_⟩
    · simp only [AlgEquiv.trans_apply]; rw [hσi, Y.τ.iso, norm_symm_apply hσi]
    · have := hfix (Fin.castAdd X.e i); rwa [Fin.append_left] at this
    · have hm : Y.Q (inclusion le_sup_left f) ∈ Y.Q.fieldRange := AlgHom.mem_fieldRange.2 ⟨_, rfl⟩
      simp only [AlgEquiv.trans_apply]
      rw [hs _ hm, Y.τ_eq.1 _ f.2, hσF _ hm]
    · simp only [AlgEquiv.trans_apply]
      rw [hs _ hu, hl, map_mul, map_add, map_one, hσF _ hu, hσa, Equiv.swap_apply_left, Fin.append_left, hl₀]

end IsTorusAction

theorem exists_isTorusAction_over_embedding (hB : IsLargeHahnField k Ω) (Z : GaussExtension Y) (hGa : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1)
    (g : Ω ≃ₐ[k] Ω) (hg : Desingularization.LogResolution.PushedBall.IsTorusAction (K : Set Ω) (insert Y.u (Set.range Z.b)) a g) :
    ∃ g₁ : Ω ≃ₐ[k] Ω, Desingularization.LogResolution.PushedBall.IsTorusAction (Set.range fun f : K => Y.Q (inclusion le_sup_left f)) (insert Y.u (Set.range Z.b)) a g₁ ∧
      ∀ i, g₁ (ChartDynamics.allGaussVars Z i) = g (ChartDynamics.allGaussVars Z i) := by
  classical
  obtain ⟨-, -, -, hgz⟩ := hg
  obtain ⟨h, hhi, hha, hhK, hhu⟩ := IsTorusAction.exists_isometric_automorphism_apply_gaussVariable hB g (hgz Y.u (Set.mem_insert _ _))
  set L : IntermediateField k Ω := adjoinTuple Y.Q.fieldRange a with hLdef
  have hQL : Y.Q.fieldRange ≤ L := le_sup_left
  have hu : Y.u ∈ Y.Q.fieldRange :=
    AlgHom.mem_fieldRange.2 ⟨⟨Y.u, StabilityUnderIsometries.mem_adjoinTuple K ![Y.u] 0⟩, Y.Q_u _ rfl⟩
  have hF0 : ∀ x ∈ adjoinTuple (Y.Q.comp (inclusion (le_sup_left : K ≤ adjoinTuple K ![Y.u]))).fieldRange ![Y.u], h x ∈ L := by
    refine IsTorusAction.map_mem_of_mem_adjoinTuple h (fun x hx => ?_) (fun i => ?_)
    · obtain ⟨f, rfl⟩ := AlgHom.mem_fieldRange.1 hx
      change h (Y.Q (inclusion le_sup_left f)) ∈ L
      rw [hhK f]; exact hQL (AlgHom.mem_fieldRange.2 ⟨_, rfl⟩)
    · rw [Fin.fin_one_eq_zero i]; change h Y.u ∈ L; rw [hhu]
      rcases hgz Y.u (Set.mem_insert _ _) with h0 | ⟨l, hl⟩
      · rw [h0]; exact hQL hu
      · rw [hl]; exact mul_mem (hQL hu) (add_mem (one_mem _) (StabilityUnderIsometries.mem_adjoinTuple _ a l))
  have hQr := MonomialElements.fieldRange_le_adjoinTuple Y.Q (Y.Q.comp (inclusion (le_sup_left : K ≤ adjoinTuple K ![Y.u])))
    (fun f f' hff' => by
      rw [AlgHom.comp_apply]; exact congrArg Y.Q (Subtype.ext hff'.symm : f' = inclusion le_sup_left f))
    (fun i f' hf' => by rw [Fin.fin_one_eq_zero i] at hf' ⊢; exact Y.Q_u f' hf')
  have hhL : ∀ x ∈ L, h x ∈ L := IsTorusAction.map_mem_of_mem_adjoinTuple h (fun x hx => hF0 x (hQr hx))
    (fun i => by rw [hha]; exact StabilityUnderIsometries.mem_adjoinTuple _ a i)
  have hunit : ∀ l, ‖1 + a l‖ = 1 := fun l => by
    have h1 : ‖1 + a l‖₊ = 1 := normValuation_one_add_eq_one_of_isGaussTuple hGa l
    simpa using congrArg NNReal.toReal h1
  have hw : ∀ j, ∃ w : Ω, w ∈ L ∧ ‖w‖ = 1 ∧ g (Z.b j) = Z.b j * w := by
    intro j
    rcases hgz (Z.b j) (Set.mem_insert_of_mem _ ⟨j, rfl⟩) with h0 | ⟨l, hl⟩
    · exact ⟨1, one_mem _, norm_one, by rw [h0, mul_one]⟩
    · exact ⟨1 + a l, add_mem (one_mem _) (StabilityUnderIsometries.mem_adjoinTuple _ a l), hunit l, hl⟩
  choose w hwL hw1 hwb using hw
  have hle : L ≤ adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange :=
    sup_le le_sup_right (le_sup_right.trans (le_sup_left.trans le_sup_left))
  have hGb : IsGaussTuple (normValuation Ω) L.val Z.b Z.r := MonomialElements.isGaussTuple_of_le hle Z.gauss
  have hGbw := PushedFamilies.ThetaPush.isGaussTuple_mul hGb (fun j => (⟨w j, hwL j⟩ : L))
  have hr : (fun i => Z.r i * ‖((⟨w i, hwL i⟩ : L) : Ω)‖₊) = Z.r := by
    funext i; have : ‖w i‖₊ = 1 := NNReal.eq (by simpa using hw1 i)
    simp [this]
  rw [hr] at hGbw
  let φ : L →ₐ[k] Ω := (h : Ω →ₐ[k] Ω).comp L.val
  have hGφ : IsGaussTuple (normValuation Ω) φ (fun j => Z.b j * w j) Z.r :=
    AdditiveWords.GaussTupleAppend.isGaussTuple_of_forall_mem (fun x => hhL x x.2) hGbw
  obtain ⟨ψ, hψ1, hψ2, hψ3⟩ := AdditiveWords.GaussTupleEvaluation.exists_isometric_extension_of_isGaussTuple (L := L) (M := adjoinTuple L Z.b) le_sup_left
    (StabilityUnderIsometries.mem_adjoinTuple L Z.b) le_rfl (fun i => (Z.r_mem i).1) hGb (φ := φ) (fun x => hhi x) hGφ
  have htr : IsSmall (adjoinTuple L Z.b) :=
    (Y.vff.1.2.adjoinTuple a).adjoinTuple Z.b
  obtain ⟨j, hji, hjψ⟩ := hB.ext (adjoinTuple L Z.b) htr ψ hψ3
  have hjL : ∀ x ∈ L, j x = h x := fun x hx => by
    have := hjψ (inclusion le_sup_left ⟨x, hx⟩); rw [hψ1] at this; exact this
  have hjb : ∀ i, j (Z.b i) = g (Z.b i) := fun i => by
    have := hjψ ⟨Z.b i, StabilityUnderIsometries.mem_adjoinTuple L Z.b i⟩; rw [hψ2] at this; rw [hwb]; exact this
  have hju : j Y.u = g Y.u := by rw [hjL _ (hQL hu), hhu]
  have hag : ∀ y ∈ insert Y.u (Set.range Z.b), j y = g y := by
    rintro y (rfl | ⟨i, rfl⟩)
    · exact hju
    · exact hjb i
  refine ⟨j, ⟨hji, fun i => ?_, ?_, fun y hy => ?_⟩, fun i => ?_⟩
  · rw [hjL _ (StabilityUnderIsometries.mem_adjoinTuple _ a i), hha]
  · rintro _ ⟨f, rfl⟩
    rw [hjL _ (hQL (AlgHom.mem_fieldRange.2 ⟨_, rfl⟩)), hhK f]
  · rw [hag y hy]; exact hgz y hy
  · refine Fin.cases ?_ (fun i => ?_) i
    · simpa [ChartDynamics.allGaussVars] using hju
    · simpa [ChartDynamics.allGaussVars] using hjb i

end
end AutomorphismAction
end StableToricRefinement
end Desingularization.LogResolution.PushedBall

end IsometricTorusAction

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace StableToricRefinement
namespace AutomorphismAction
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}
variable [Desingularization.LogResolution.IsPerfectPrimeField k]

theorem preservesBallNorms_congr {K' : IntermediateField k Ω} (R₀ : ValuationChart (normValuation Ω) K') (A₀ S S₀ : Subalgebra k Ω)
    (h h' : Ω ≃ₐ[k] Ω) (hA : ∀ f ∈ A₀, h f = h' f) (H : PreservesBallNorms R₀ A₀ S S₀ h') : PreservesBallNorms R₀ A₀ S S₀ h := by
  intro π hπ
  obtain ⟨π'', hb, hn⟩ := H π hπ
  exact ⟨π'', hb, fun f hf f' f₀ e' e₀ => hn f hf f' f₀ (e'.trans (hA f hf)) e₀⟩

end
end AutomorphismAction

open Desingularization.LogResolution.PushedBall.StableToricRefinement.AutomorphismAction in
theorem preservesBallNormsTori_of_isGenericAtIdentity {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] {κg : Subfield Ω} [IsUltrametricDist Ω] [Algebra k Ω]
    {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
    {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}
    (hG : IsGenericAtIdentity (X := X) (Y := Y)) : PreservesBallNormsTori (X := X) (Y := Y) := by
  intro Z D J R₀ A₀ hH S S₀ hS hS₀ g hg
  obtain ⟨hL, hT, hTi, -, hE0, hE, hGn, hb, hsm, -, hBig, hC, hAC, hAk, hGa, -, -, -, htor, hBI, -, hA₀, hMono, hC2⟩ :=
    id hH
  haveI := hC; haveI := hAC; haveI := hAk
  have hw : ∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1 := hBig.triv
  have hw' : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1 := fun c hc => NNReal.eq (hBig.triv c hc)
  have hP1 : ExistsProductChart k Ω := existsProductChart hw'
  have hLF : ChartHenselizationClosed k Ω (normValuation Ω) := chartHenselizationClosed_of_chartIsIntegrallyClosed hw' (LocalUniformizationCharts.TrivialOnGroundField.chartIsIntegrallyClosed_of_isTrivialOn hw')
  have hPointsExtend : PointsExtendToHenselization k Ω := pointsExtendToHenselization hw'
  have hStabilityCriteriaHold : StabilityProperties k Ω := stabilityProperties hw'
  have hV : ∀ i, ChartDynamics.allGaussVars Z i ∈ S₀ := fun i => by
    rw [← SetLike.mem_coe, hS₀]; exact varsMemHenselization_of_isGenericAtIdentity hLF hG Z D J R₀ A₀ hH i
  have hmul : ∀ i, ∃ c ∈ Algebra.adjoin k (Set.range a), ‖c‖ = 1 ∧ g (ChartDynamics.allGaussVars Z i) = ChartDynamics.allGaussVars Z i * c := by
    intro i
    have hz : ChartDynamics.allGaussVars Z i ∈ insert Y.u (Set.range Z.b) := by
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [ChartDynamics.allGaussVars]
      · exact Set.mem_insert_of_mem _ ⟨j, by simp [ChartDynamics.allGaussVars]⟩
    rcases hg.2.2.2 _ hz with h1 | ⟨l, hl⟩
    · exact ⟨1, one_mem _, norm_one, by rw [h1, mul_one]⟩
    · refine ⟨1 + a l, add_mem (one_mem _) (Algebra.subset_adjoin ⟨l, rfl⟩), ?_, hl⟩
      have := normValuation_one_add_eq_one_of_isGaussTuple hGa l
      exact congrArg NNReal.toReal this
  choose c hcA hcn hcv using hmul
  have hc0 : ∀ i, c i ≠ 0 := fun i h0 => by
    have := hcn i; rw [h0, norm_zero] at this; exact zero_ne_one this
  have hcT : ∀ i, c i ∈ centerSubalgebraAdjoin k a := fun i => Desingularization.LogResolution.PushedBall.StableToricRefinement.AutomorphismAction.le_centerSubalgebra _ (hcA i)
  have hciT : ∀ i, (c i)⁻¹ ∈ centerSubalgebraAdjoin k a := fun i =>
    ⟨1, one_mem _, c i, hcA i, NNReal.eq (hcn i), by rw [one_div]⟩
  let w : Fin (Z.m + 1) → centerSubalgebraSupAdjoin X.C₁ a := fun i => ⟨c i, centerOfAdjoin_le_centerSubalgebraAdjoin a X.C₁ (hcT i)⟩
  let w' : Fin (Z.m + 1) → centerSubalgebraSupAdjoin X.C₁ a := fun i => ⟨(c i)⁻¹, centerOfAdjoin_le_centerSubalgebraAdjoin a X.C₁ (hciT i)⟩
  obtain ⟨g', hg'i, hg'K, hg'a, hg'v, hg's⟩ := exists_isometric_automorphism_eq_on_variables hBig Z hGa g hg
  obtain ⟨g₁, hg₁T, hg₁v⟩ := exists_isTorusAction_over_embedding hBig Z hGa g hg
  have hst := htor g₁ hg₁T
  have hT1 : Desingularization.LogResolution.PushedBall.StableToricRefinement.AutomorphismAction.IsTorusAction Z w g₁ := ⟨hg₁T.1, hg₁T.2.1, fun f => hg₁T.2.2.1 _ ⟨f, rfl⟩,
    fun i => by rw [hg₁v]; exact hcv i, hcT, ⟨fun f hf => (hst.1 f hf).1, hst.2⟩⟩
  have hT1' := isTorusAction_symm hStabilityCriteriaHold hP1 hLF Z w w' g₁ hT1 hst (fun i => inv_mul_cancel₀ (hc0 i)) hciT
  have hsv : ∀ j : Ω ≃ₐ[k] Ω, (∀ i, j (a i) = a i) → (∀ i, j (ChartDynamics.allGaussVars Z i) = ChartDynamics.allGaussVars Z i * c i) →
      ∀ i, j.symm (ChartDynamics.allGaussVars Z i) = ChartDynamics.allGaussVars Z i * (c i)⁻¹ := fun j ha hv i => by
    rw [AlgEquiv.symm_apply_eq, map_mul, hv, apply_eq_self_of_mem_centerOfAdjoin j ha _ (hciT i), mul_assoc, mul_inv_cancel₀ (hc0 i), mul_one]
  have hg'v' : ∀ i, g' (ChartDynamics.allGaussVars Z i) = ChartDynamics.allGaussVars Z i * c i := fun i => (hg'v i).trans (hcv i)
  have agree : ∀ j j' : Ω ≃ₐ[k] Ω, (∀ f ∈ K, j f = f) → (∀ f ∈ K, j' f = f) →
      (∀ i, j (ChartDynamics.allGaussVars Z i) = j' (ChartDynamics.allGaussVars Z i)) → ∀ f ∈ A₀, j f = j' f := by
    intro j j' hj hj' hv f hf
    have : X.C₁.R ⊔ Algebra.adjoin k (Set.range (ChartDynamics.allGaussVars Z)) ≤
        AlgHom.equalizer (j : Ω →ₐ[k] Ω) (j' : Ω →ₐ[k] Ω) := by
      refine sup_le (fun x hx => ?_) (Algebra.adjoin_le ?_)
      · show j x = j' x; rw [hj x (mem_field_of_mem_centerRing X.C₁ x hx), hj' x (mem_field_of_mem_centerRing X.C₁ x hx)]
      · rintro _ ⟨i, rfl⟩; exact hv i
    exact this (hA₀ hf)
  have symK : ∀ j : Ω ≃ₐ[k] Ω, (∀ f ∈ K, j f = f) → ∀ f ∈ K, j.symm f = f := fun j hj f hf => by
    rw [AlgEquiv.symm_apply_eq]; exact (hj f hf).symm
  have symA : ∀ j : Ω ≃ₐ[k] Ω, (∀ i, j (a i) = a i) → ∀ i, j.symm (a i) = a i := fun j hj i => by
    rw [AlgEquiv.symm_apply_eq]; exact (hj i).symm
  have symI : ∀ j : Ω ≃ₐ[k] Ω, (∀ z, ‖j z‖ = ‖z‖) → ∀ z, ‖j.symm z‖ = ‖z‖ := fun j hj z => by
    rw [← hj (j.symm z), AlgEquiv.apply_symm_apply]
  have hgK : ∀ f ∈ K, g f = f := hg.2.2.1
  refine ⟨preservesBallNorms_congr R₀ A₀ S S₀ g g' (agree g g' hgK hg'K fun i => (hg'v i).symm)
    (preservesHenselizedChart_of_torusAction hw hP1 hLF hPointsExtend Z D hL hT hTi hE0 hE hGn hb hsm hGa R₀ A₀ hBI hA₀ hMono hC2 S S₀ hS hS₀ hV
      (hG Z) g' hg'i hg'K hg'a hg's w hg'v' g₁ hT1), ?_⟩
  refine preservesBallNorms_congr R₀ A₀ S S₀ g.symm g'.symm (agree g.symm g'.symm (symK g hgK) (symK g' hg'K)
    fun i => by rw [hsv g hg.2.1 hcv i, hsv g' hg'a hg'v' i]) ?_
  exact preservesHenselizedChart_of_torusAction hw hP1 hLF hPointsExtend Z D hL hT hTi hE0 hE hGn hb hsm hGa R₀ A₀ hBI hA₀ hMono hC2 S S₀ hS hS₀ hV
    (hG Z) g'.symm (symI g' hg'i) (symK g' hg'K) (symA g' hg'a)
    (fun i => by rw [AlgEquiv.symm_apply_eq]; exact (hg's i).symm) w' (hsv g' hg'a hg'v') g₁.symm hT1'

end StableToricRefinement
end Desingularization.LogResolution.PushedBall
