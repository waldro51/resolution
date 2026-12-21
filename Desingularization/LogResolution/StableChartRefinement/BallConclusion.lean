module

public import Desingularization.LogResolution.StableChartRefinement.NormOnCenterRing
public import Desingularization.LogResolution.StableChartRefinement.FourthChartAdmissibility
public import Desingularization.LogResolution.StableChartRefinement.FourthChartPoint

@[expose] public section

section CoordinateMoveCenteredPoints

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall.LocalHenselization Desingularization.LogResolution.PushedBall.NormValuationBounds
namespace ChartDynamics
namespace UnitBallMoves
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem letterMove_apply_eq_secondPointMap (Ph : centerSubalgebraSupAdjoin X.C₂ a →ₐ[k] Ω) (hPh : IsCentredPoint (centerSubalgebraSupAdjoin X.C₂ a) X.C₂.x Ph) (s : Fin X.e → Ω)
    (hs : ∀ i, ‖s i‖₊ ≤ X.ρ) (b : centerSubring X.C₁) :
    X.mΘ true s (Ph.comp (Subalgebra.inclusion (centerSubalgebraAdjoin_firstChart_le_secondChart X))) ⟨((b : K) : Ω), firstChart_le_centerSubalgebraAdjoin X (coe_mem_centerRing b)⟩ =
      X.T₂ true (Desingularization.HenselianFunctions.evalPoint (restrictToCenterSubring X.C₂ (secondChart_le_centerSubalgebraAdjoin X) Ph) fun i => restrictToCenterSubring X.C₂ (secondChart_le_centerSubalgebraAdjoin X) Ph X.ν₂ * s i) b :=
  RingHom.congr_fun ((X.mΘ_eq (centerSubalgebraAdjoin_firstChart_le_secondChart X) (firstChart_le_centerSubalgebraAdjoin X) (secondChart_le_centerSubalgebraAdjoin X) Ph hPh).1 true s hs) b

theorem axisMove_apply_eq_axisPointMap (Ph : centerSubalgebraSupAdjoin X.C₂ a →ₐ[k] Ω) (hPh : IsCentredPoint (centerSubalgebraSupAdjoin X.C₂ a) X.C₂.x Ph) (l : Fin nA) (c : Ω)
    (hc : ‖c‖₊ ≤ X.ρA) (b : centerSubring X.C₁) :
    X.mA l c (Ph.comp (Subalgebra.inclusion (centerSubalgebraAdjoin_firstChart_le_secondChart X))) ⟨((b : K) : Ω), firstChart_le_centerSubalgebraAdjoin X (coe_mem_centerRing b)⟩ =
      X.TA l (Desingularization.HenselianFunctions.evalPoint (restrictToCenterSubring X.C₂ (secondChart_le_centerSubalgebraAdjoin X) Ph) fun _ => restrictToCenterSubring X.C₂ (secondChart_le_centerSubalgebraAdjoin X) Ph X.νA * c) b :=
  RingHom.congr_fun ((X.mΘ_eq (centerSubalgebraAdjoin_firstChart_le_secondChart X) (firstChart_le_centerSubalgebraAdjoin X) (secondChart_le_centerSubalgebraAdjoin X) Ph hPh).2 l c hc) b

theorem comp_inclusion_apply_eq_restrictToCenterSubring (Ph : centerSubalgebraSupAdjoin X.C₂ a →ₐ[k] Ω) (b : centerSubring X.C₁) :
    (Ph.comp (Subalgebra.inclusion (centerSubalgebraAdjoin_firstChart_le_secondChart X))) ⟨((b : K) : Ω), firstChart_le_centerSubalgebraAdjoin X (coe_mem_centerRing b)⟩ = restrictToCenterSubring X.C₂ (secondChart_le_centerSubalgebraAdjoin X) Ph (inclusionFirstToSecond b) :=
  rfl

theorem norm_eq_one_of_isGaussTuple_adjoinTuple (Z : GaussExtension Y) (hGa : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1) (i : Fin N) : ‖a i‖ = 1 :=
  norm_eq_one_of_isGaussTuple hGa i

theorem mem_adjoinTuple_of_mem_secondChart (Z : GaussExtension Y) : ∀ f ∈ X.C₂.R, f ∈ adjoinTuple (adjoinTuple K ![Y.u]) Z.b :=
  fun _ hf => mem_adjoinTuple_of_mem Z (mem_of_mem_centerRing X.C₂ hf)

theorem mem_adjoinTuple_of_mem_firstChart (Z : GaussExtension Y) : ∀ f ∈ X.C₁.R, f ∈ adjoinTuple (adjoinTuple K ![Y.u]) Z.b :=
  fun _ hf => mem_adjoinTuple_of_mem Z (mem_of_mem_centerRing X.C₁ hf)

theorem isCenteredPoint_of_norm_sub_lt_one {C : ValuationChart (normValuation Ω) K} (ha1 : ∀ i, ‖a i‖ = 1) (P : centerSubalgebraSupAdjoin C a →ₐ[k] Ω) (hP : ∀ f, ‖P f - f‖ < 1)
    (hx : ∀ i (f : centerSubalgebraSupAdjoin C a), (f : Ω) = C.x i → ‖P f‖ = ‖C.x i‖) : IsCentredPoint (centerSubalgebraSupAdjoin C a) C.x P :=
  ⟨fun f => ⟨norm_le_one_of_norm_sub_lt_one (norm_le_one_of_mem_centerSubalgebra_sup_adjoin ha1 (norm_le_one_of_mem_centerRing C) f.2) (hP f), fun h => norm_lt_one_of_norm_sub_lt_one h (hP f)⟩, hx⟩

theorem val_comp_inclusion_firstChart_secondChart (X : ChartTower p K a FF ℓA) :
    (centerSubalgebraSupAdjoin X.C₂ a).val.comp (Subalgebra.inclusion (centerSubalgebraAdjoin_firstChart_le_secondChart X)) = (centerSubalgebraSupAdjoin X.C₁ a).val :=
  AlgHom.ext fun x => by rw [AlgHom.comp_apply, Subalgebra.coe_val, Subalgebra.coe_val, Subalgebra.coe_inclusion]

theorem liesOver_val_thetaMap_identityPoint (Z : GaussExtension Y) (hB : IsLargeHahnField k Ω) [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.LogResolution.IsPerfectPrimeField k]
    (hGa : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1) :
    LiesOver Z (centerSubalgebraSupAdjoin Z.R₁ a).val (thetaMap Z true (scaledParameters Y) (identityPoint Z)) := by
  have ha1 := norm_eq_one_of_isGaussTuple_adjoinTuple Z hGa
  have hpt : IsCentredPoint (centerSubalgebraSupAdjoin X.C₂ a) X.C₂.x (centerSubalgebraSupAdjoin X.C₂ a).val := isCenteredPoint_of_norm_sub_lt_one ha1 _ (fun f => by simp) (fun i f hf => by
    rw [Subalgebra.coe_val, hf])
  have hL1 : (centerSubalgebraSupAdjoin X.C₁ a).val ∈ X.Lev 1 := by
    have := X.lev_top (centerSubalgebraAdjoin_firstChart_le_secondChart X) _ hpt
    rw [val_comp_inclusion_firstChart_secondChart] at this
    exact X.lev_anti _ (X.lev_anti _ (X.lev_anti _ (X.lev_anti _ (X.lev_anti _ this))))
  refine ⟨⟨fun f f₀ f₁ hf hf₀ hf₁ => ?_, fun i f₀ f₁ h₀ h₁ => ?_⟩, fun i f hf => hf⟩
  · obtain ⟨b, hb⟩ := exists_centerSubring_coe_eq hf
    have e0 : f₀ = ⟨((b : K) : Ω), firstChart_le_centerSubalgebraAdjoin X (coe_mem_centerRing b)⟩ := Subtype.ext (hf₀.symm.trans hb.symm)
    show X.mΘ true (scaledParameters Y) (centerSubalgebraSupAdjoin X.C₁ a).val f₀ = (f₁ : Ω)
    rw [e0, ← val_comp_inclusion_firstChart_secondChart X, letterMove_apply_eq_secondPointMap _ hpt (scaledParameters Y) nnnorm_scaledParameters_le_radius b]
    have e1 : restrictToCenterSubring X.C₂ (secondChart_le_centerSubalgebraAdjoin X) (centerSubalgebraSupAdjoin X.C₂ a).val = restrictPoint K.val (centerSubring X.C₂) := RingHom.ext fun _ => rfl
    rw [e1]
    refine (secondPointMap_evalPoint_eq_embedding (Y := Y) hB b).trans ?_
    rw [hf₁, Z.Qb_Q (inclusion le_sup_left (b : K)) f (by rw [← hb]; simp)]
  · show X.mΘ true (scaledParameters Y) (centerSubalgebraSupAdjoin X.C₁ a).val f₀ = (f₁ : Ω)
    rw [((X.moves_apply_eq_of_mem_pointLevel_one _ hL1 i f₀ h₀).1 true (scaledParameters Y) nnnorm_scaledParameters_le_radius), Subalgebra.coe_val, h₀, h₁]

theorem exists_point_of_isInUnitBall_localHenselization [CompleteSpace Ω] [IsAlgClosed Ω] (Z : GaussExtension Y) (hGa : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1)
    (R₀ : ValuationChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) (hG : R₀.IsCenterOfFiniteType κg) (hC₂ : (X.C₂.R : Set Ω) ⊆ R₀.R)
    (S : Subalgebra k Ω) (hS : (S : Set Ω) = localHenselization κg (normValuation Ω) R₀.R) (πS : S →ₐ[k] Ω) (hπ : IsInUnitBall (normValuation Ω) S R₀.x πS) :
    ∃ P : Point Z, (∀ (f : centerSubalgebraSupAdjoin X.C₁ a) (z : S), (f : Ω) = z → P.1 f = πS z) ∧
      (∀ i (f : centerSubalgebraSupAdjoin X.C₁ a), (f : Ω) = a i → P.1 f = a i) ∧ ∀ i (z : S), (z : Ω) = allGaussVars Z i → P.2 i = πS z := by
  classical
  have hRS : R₀.R ≤ S := fun f hf => by
    show f ∈ (S : Set Ω)
    rw [hS]
    exact mem_localHenselization (mem_centerRing_of_isCenterOfFiniteType hG) hf
  have h1S : X.C₁.R ≤ S := fun f hf => hRS (hC₂ (firstChart_subset_secondChart X hf))
  let φ : X.C₁.R →ₐ[k] Ω := πS.comp (Subalgebra.inclusion h1S)
  have hφ : ∀ f : X.C₁.R, ‖φ f - f‖ < 1 := fun f => by
    have := IsInUnitBall.normValuation_sub_lt_one hπ (Subalgebra.inclusion h1S f)
    rw [Subalgebra.coe_inclusion] at this
    exact normValuation_lt_one_iff.1 this
  obtain ⟨P1, hP, -⟩ := exists_extension_centerSubalgebra_sup_adjoin (mem_adjoinTuple_of_mem_firstChart Z) (norm_le_one_of_mem_centerRing X.C₁) hGa φ hφ
  refine ⟨(P1, fun i => if h : allGaussVars Z i ∈ S then πS ⟨_, h⟩ else allGaussVars Z i), fun f z hfz => ?_,
    fun i f hf => extension_apply_eq_tuple_of_coe_eq φ P1 hP f i hf, fun i z hz => ?_⟩
  · exact extension_apply_eq_of_mem_closure (mem_adjoinTuple_of_mem_firstChart Z) hGa φ hφ P1 hP S h1S πS (fun _ => rfl) f z
      (mem_closure_of_mem_localHenselization R₀ (by rw [← hS]; exact z.2)) hfz
  · have h : allGaussVars Z i ∈ S := by rw [← hz]; exact z.2
    show (if h : allGaussVars Z i ∈ S then πS ⟨_, h⟩ else allGaussVars Z i) = πS z
    rw [dif_pos h]
    exact congrArg πS (Subtype.ext hz.symm)

end
end UnitBallMoves
end ChartDynamics
end Desingularization.LogResolution.PushedBall

end CoordinateMoveCenteredPoints

section CenteredPointOnSecondChart

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall.LocalHenselization Desingularization.LogResolution.PushedBall.NormValuationBounds
namespace ChartDynamics
namespace UnitBallMoves
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem exists_isCenteredPoint_secondChart_of_point (Z : GaussExtension Y) (hGa : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1)
    (R₀ : ValuationChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) (hG : R₀.IsCenterOfFiniteType κg) (hC₂ : (X.C₂.R : Set Ω) ⊆ R₀.R) (hMono : ∀ i, R₀.IsMonomial (X.C₂.x i))
    (S : Subalgebra k Ω) (hS : (S : Set Ω) = localHenselization κg (normValuation Ω) R₀.R) (πS : S →ₐ[k] Ω) (hπ : IsInUnitBall (normValuation Ω) S R₀.x πS)
    (P : Point Z) (hP1 : ∀ (f : centerSubalgebraSupAdjoin X.C₁ a) (z : S), (f : Ω) = z → P.1 f = πS z)
    (hPa : ∀ i (f : centerSubalgebraSupAdjoin X.C₁ a), (f : Ω) = a i → P.1 f = a i) :
    ∃ Ph : centerSubalgebraSupAdjoin X.C₂ a →ₐ[k] Ω, IsCentredPoint (centerSubalgebraSupAdjoin X.C₂ a) X.C₂.x Ph ∧ P.1 = Ph.comp (Subalgebra.inclusion (centerSubalgebraAdjoin_firstChart_le_secondChart X)) ∧
      ∀ (b : centerSubring X.C₂) (z : S), (z : Ω) = ((b : K) : Ω) → restrictToCenterSubring X.C₂ (secondChart_le_centerSubalgebraAdjoin X) Ph b = πS z := by
  have hRS : R₀.R ≤ S := fun f hf => by show f ∈ (S : Set Ω); rw [hS]; exact mem_localHenselization (mem_centerRing_of_isCenterOfFiniteType hG) hf
  have h2S : X.C₂.R ≤ S := fun f hf => hRS (hC₂ hf)
  let φ : X.C₂.R →ₐ[k] Ω := πS.comp (Subalgebra.inclusion h2S)
  have hφ : ∀ f : X.C₂.R, ‖φ f - f‖ < 1 := fun f => by
    have := IsInUnitBall.normValuation_sub_lt_one hπ (Subalgebra.inclusion h2S f)
    rw [Subalgebra.coe_inclusion] at this
    exact normValuation_lt_one_iff.1 this
  obtain ⟨Ph, hP, hnear⟩ := exists_extension_centerSubalgebra_sup_adjoin (mem_adjoinTuple_of_mem_secondChart Z) (norm_le_one_of_mem_centerRing X.C₂) hGa φ hφ
  have hπn : ∀ f : S, ‖πS f - f‖ < 1 := fun f => normValuation_lt_one_iff.1 (IsInUnitBall.normValuation_sub_lt_one hπ f)
  have hπx : ∀ j, ‖πS ⟨R₀.x j, hRS (R₀.x_mem j).1⟩ - R₀.x j‖ < ‖R₀.x j‖ := fun j =>
    NNReal.coe_lt_coe.2 (hπ.2 j ⟨R₀.x j, hRS (R₀.x_mem j).1⟩ rfl)
  have hPhB : ∀ (f : centerSubalgebraSupAdjoin X.C₂ a) (g : Ω) (hg : g ∈ X.C₂.R), (f : Ω) = g → Ph f = πS ⟨g, h2S hg⟩ := by
    intro f g hg hf
    rw [extension_apply_eq_of_coe_eq φ Ph hP f ⟨g, hg⟩ hf, AlgHom.comp_apply]
    rfl
  refine ⟨Ph, isCenteredPoint_of_norm_sub_lt_one (norm_eq_one_of_isGaussTuple_adjoinTuple Z hGa) Ph hnear (fun i f hf => ?_), ?_, fun b z hz => ?_⟩
  · have hxR : X.C₂.x i ∈ X.C₂.R := (X.C₂.x_mem i).1
    rw [hPhB f _ hxR hf]
    exact norm_apply_eq_of_isMonomial R₀ S hRS πS hπn hπx (hMono i) (hC₂ hxR)
  · apply algHom_ext_centerSubalgebraAdjoin
    · intro b
      have hb2 : ((b : K) : Ω) ∈ X.C₂.R := firstChart_subset_secondChart X (coe_mem_centerRing b)
      rw [hP1 _ ⟨((b : K) : Ω), h2S hb2⟩ rfl, AlgHom.comp_apply,
        hPhB (Subalgebra.inclusion (centerSubalgebraAdjoin_firstChart_le_secondChart X) ⟨((b : K) : Ω), firstChart_le_centerSubalgebraAdjoin X (coe_mem_centerRing b)⟩) ((b : K) : Ω) hb2
          (Subalgebra.coe_inclusion _ _)]
    · intro i f hf
      rw [hPa i f hf, AlgHom.comp_apply, extension_apply_eq_tuple_of_coe_eq φ Ph hP _ i ((Subalgebra.coe_inclusion _ _).trans hf)]
  · show Ph ⟨((b : K) : Ω), secondChart_le_centerSubalgebraAdjoin X (coe_mem_centerRing b)⟩ = πS z
    rw [hPhB _ _ (coe_mem_centerRing b) rfl]
    exact congrArg πS (Subtype.ext hz.symm)

theorem exists_isInUnitBallOf_extension_chart (Z : GaussExtension Y) (hGb : IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val a 1) (π₁ : Z.R₁.R →ₐ[k] Ω)
    (hπ : IsInUnitBall (normValuation Ω) Z.R₁.R Z.R₁.x π₁) :
    ∃ ρ : centerSubalgebraSupAdjoin Z.R₁ a →ₐ[k] Ω, IsInUnitBallOf Z.R₁.x (centerSubalgebraSupAdjoin Z.R₁ a).val ρ ∧ ρ.comp (Subalgebra.inclusion (centerRing_le_centerSubalgebraAdjoin Z)) = π₁ ∧
      ∀ i (f : centerSubalgebraSupAdjoin Z.R₁ a), (f : Ω) = a i → ρ f = a i := by
  have hφ : ∀ f : Z.R₁.R, ‖π₁ f - f‖ < 1 := fun f => normValuation_lt_one_iff.1 (IsInUnitBall.normValuation_sub_lt_one hπ f)
  obtain ⟨θ, hθ, hθ'⟩ := hπ.1
  obtain ⟨ρ, hP, hnear⟩ := exists_extension_centerSubalgebra_sup_adjoin (fun f hf => mem_of_mem_centerRing Z.R₁ hf) (norm_le_one_of_mem_centerRing Z.R₁) hGb π₁ hφ
  refine ⟨ρ, ⟨⟨θ, NNReal.coe_lt_one.2 hθ, norm_extension_sub_le (norm_le_one_of_mem_centerRing Z.R₁) (norm_eq_one_of_isGaussTuple hGb) π₁ (NNReal.coe_lt_one.2 hθ)
      (fun f => NNReal.coe_le_coe.2 (hθ' f)) ρ hP⟩, fun i f hf => ?_⟩, AlgHom.ext fun f => ?_,
    fun i f hf => extension_apply_eq_tuple_of_coe_eq π₁ ρ hP f i hf⟩
  · rw [Subalgebra.coe_val, extension_apply_eq_of_coe_eq π₁ ρ hP f ⟨_, (Z.R₁.x_mem i).1⟩ hf, hf]
    exact NNReal.coe_lt_coe.2 (hπ.2 i ⟨_, (Z.R₁.x_mem i).1⟩ rfl)
  · rw [AlgHom.comp_apply]; exact extension_apply_eq_of_coe_eq π₁ ρ hP _ f (Subalgebra.coe_inclusion _ f)

end
end UnitBallMoves
end ChartDynamics
end Desingularization.LogResolution.PushedBall

end CenteredPointOnSecondChart

section SecondChartToField

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall.LocalHenselization Desingularization.LogResolution.PushedBall.NormValuationBounds
namespace ChartDynamics
namespace UnitBallMoves
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

def secondChartToField (X : ChartTower p K a FF ℓA) : X.C₂.R →ₐ[k] K where
  toFun f := ⟨f, mem_of_mem_centerRing X.C₂ f.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

def secondChartToAdjoinRing (Z : GaussExtension Y) : X.C₂.R →ₐ[k] centerSubalgebraSupAdjoin Z.R₁ a :=
  ((Y.Q.comp (IntermediateField.inclusion le_sup_left)).comp (secondChartToField X)).codRestrict (centerSubalgebraSupAdjoin Z.R₁ a)
    (fun f => centerRing_le_centerSubalgebraAdjoin Z (embedding_mem_centerRing_of_mem_thirdChart Z _ (secondChart_subset_thirdChart X f.2)))

theorem coe_secondChartToAdjoinRing (Z : GaussExtension Y) (f : X.C₂.R) :
    ((secondChartToAdjoinRing Z f : centerSubalgebraSupAdjoin Z.R₁ a) : Ω) = Y.Q (inclusion le_sup_left (⟨f, mem_of_mem_centerRing X.C₂ f.2⟩ : K)) := rfl

theorem exists_isCentredPoint_under_of_isInUnitBallOf (Z : GaussExtension Y) [CompleteSpace Ω] [IsAlgClosed Ω]
    (hGa : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1)
    (ρ : centerSubalgebraSupAdjoin Z.R₁ a →ₐ[k] Ω) (hρ : IsInUnitBallOf Z.R₁.x (centerSubalgebraSupAdjoin Z.R₁ a).val ρ) :
    ∃ ph : centerSubalgebraSupAdjoin X.C₂ a →ₐ[k] Ω, IsCentredPoint (centerSubalgebraSupAdjoin X.C₂ a) X.C₂.x ph ∧ (∀ i (f : centerSubalgebraSupAdjoin X.C₂ a), (f : Ω) = a i → ph f = a i) ∧
      ∀ (b : centerSubring X.C₂) (f₁ : centerSubalgebraSupAdjoin Z.R₁ a), (f₁ : Ω) = Y.Q (inclusion le_sup_left (b : K)) →
        restrictToCenterSubring X.C₂ (secondChart_le_centerSubalgebraAdjoin X) ph b = ρ f₁ := by
  let φ : X.C₂.R →ₐ[k] Ω := ρ.comp (secondChartToAdjoinRing Z)
  have hρ1 : ∀ f : centerSubalgebraSupAdjoin Z.R₁ a, ‖ρ f - f‖ < 1 := fun f => by
    obtain ⟨θ, h1, h2⟩ := hρ.1
    simpa using (h2 f).trans_lt h1
  have hφ : ∀ f : X.C₂.R, ‖φ f - f‖ < 1 := fun f => by
    have h1 := hρ1 (secondChartToAdjoinRing Z f)
    have h2 := norm_embedding_sub_lt_one (Y := Y) (⟨⟨f, mem_of_mem_centerRing X.C₂ f.2⟩, secondChart_subset_thirdChart X f.2⟩ : centerSubring X.C₃)
    rw [coe_secondChartToAdjoinRing] at h1
    have e : φ f - f = (ρ (secondChartToAdjoinRing Z f) - Y.Q (inclusion le_sup_left (⟨f, mem_of_mem_centerRing X.C₂ f.2⟩ : K))) +
        (Y.Q (inclusion le_sup_left (⟨f, mem_of_mem_centerRing X.C₂ f.2⟩ : K)) - f) := by
      rw [AlgHom.comp_apply]; ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h1 h2)
  obtain ⟨ph, hP, hnear⟩ := exists_extension_centerSubalgebra_sup_adjoin (mem_adjoinTuple_of_mem_secondChart Z) (norm_le_one_of_mem_centerRing X.C₂) hGa φ hφ
  have hphB : ∀ (f : centerSubalgebraSupAdjoin X.C₂ a) (g : X.C₂.R), (f : Ω) = g → ph f = ρ (secondChartToAdjoinRing Z g) := fun f g hf => by
    rw [extension_apply_eq_of_coe_eq φ ph hP f g hf, AlgHom.comp_apply]
  refine ⟨ph, isCenteredPoint_of_norm_sub_lt_one (norm_eq_one_of_isGaussTuple_adjoinTuple Z hGa) ph hnear (fun i f hf => ?_), fun i f hf => extension_apply_eq_tuple_of_coe_eq φ ph hP f i hf,
    fun b f₁ hf₁ => ?_⟩
  · have hxR : X.C₂.x i ∈ X.C₂.R := (X.C₂.x_mem i).1
    rw [hphB f ⟨_, hxR⟩ hf]
    let bK : K := ⟨X.C₂.x i, mem_of_mem_centerRing X.C₂ hxR⟩
    obtain ⟨f', hf', hq⟩ := exists_extendedPoint_eq_embedding Z bK
    have hab := Z.above f' (by rw [hf']; exact secondChart_subset_thirdChart X hxR)
    have hmono : Z.R₁.IsMonomial (Y.Q (inclusion le_sup_left bK)) := by
      rw [← hq]; exact hab.2.2 (by rw [hf']; exact (X.h₃ true).le.2 i)
    have hmem : Y.Q (inclusion le_sup_left bK) ∈ Z.R₁.R := by rw [← hq]; exact hab.1
    have hx : ∀ j, ‖ρ ⟨Z.R₁.x j, centerRing_le_centerSubalgebraAdjoin Z (Z.R₁.x_mem j).1⟩ - Z.R₁.x j‖ < ‖Z.R₁.x j‖ := fun j => by
      have := hρ.2 j ⟨Z.R₁.x j, centerRing_le_centerSubalgebraAdjoin Z (Z.R₁.x_mem j).1⟩ rfl
      simpa using this
    have hm := norm_apply_eq_of_isMonomial Z.R₁ (centerSubalgebraSupAdjoin Z.R₁ a) (centerRing_le_centerSubalgebraAdjoin Z) ρ hρ1 hx hmono hmem
    have hqm := norm_embedding_eq_of_isMonomial (Y := Y) (⟨bK, secondChart_subset_thirdChart X hxR⟩ : centerSubring X.C₃) ((X.h₃ true).le.2 i)
    exact hm.trans hqm
  · show ph ⟨((b : K) : Ω), secondChart_le_centerSubalgebraAdjoin X (coe_mem_centerRing b)⟩ = ρ f₁
    rw [hphB _ ⟨_, coe_mem_centerRing b⟩ rfl]
    exact congrArg ρ (Subtype.ext (by rw [coe_secondChartToAdjoinRing, hf₁]))

end
end UnitBallMoves
end ChartDynamics
end Desingularization.LogResolution.PushedBall

end SecondChartToField

section UnitBallMovesCorrespondence

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall.LocalHenselization Desingularization.LogResolution.PushedBall.NormValuationBounds
namespace ChartDynamics
namespace UnitBallMoves
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem exists_isInUnitBallOf_liesOver_of_sameChartBall (Z : GaussExtension Y) (hB : IsLargeHahnField k Ω) [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.LogResolution.IsPerfectPrimeField k]
    (hGa : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1) (Q : Point Z)
    (h : SameChartBall Z (thetaMap Z true (scaledParameters Y) (identityPoint Z)) Q) :
    ∃ ρ : centerSubalgebraSupAdjoin Z.R₁ a →ₐ[k] Ω, IsInUnitBallOf Z.R₁.x (centerSubalgebraSupAdjoin Z.R₁ a).val ρ ∧ LiesOver Z ρ Q := by
  rcases h with h | ⟨π0, π', -, ho, ho', hsb⟩
  · exact ⟨_, isInUnitBallOf_val_self Z, h ▸ liesOver_val_thetaMap_identityPoint Z hB hGa⟩
  · have := eq_val_of_liesOver Z π0 _ ho (liesOver_val_thetaMap_identityPoint Z hB hGa)
    subst this
    exact ⟨π', hsb, ho'⟩

theorem apply_firstChart_of_liesOver (Z : GaussExtension Y) (ρ : centerSubalgebraSupAdjoin Z.R₁ a →ₐ[k] Ω) (Q : Point Z) (h : LiesOver Z ρ Q) (b : centerSubring X.C₁)
    (f₁ : centerSubalgebraSupAdjoin Z.R₁ a) (hf : (f₁ : Ω) = Y.Q (inclusion le_sup_left (b : K))) :
    Q.1 ⟨((b : K) : Ω), firstChart_le_centerSubalgebraAdjoin X (coe_mem_centerRing b)⟩ = ρ f₁ := by
  obtain ⟨f, hf1, hf2⟩ := exists_extendedPoint_eq_embedding Z (b : K)
  exact h.1.1 f _ f₁ (by rw [hf1]; exact coe_mem_centerRing b) hf1 (by rw [hf, hf2])

theorem apply_variables_of_liesOver (Z : GaussExtension Y) (ρ : centerSubalgebraSupAdjoin Z.R₁ a →ₐ[k] Ω) (Q : Point Z) (h : LiesOver Z ρ Q) (i : Fin (Z.m + 1)) :
    ρ ⟨allGaussVars Z i, centerRing_le_centerSubalgebraAdjoin Z (variables_mem_centerRing Z i)⟩ = Q.2 i :=
  h.2 i _ rfl

theorem exists_point_of_isInUnitBall (Z : GaussExtension Y) (hB : IsLargeHahnField k Ω) [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.LogResolution.IsPerfectPrimeField k]
    (hPointsExtend : PointsExtendToHenselization k Ω) (hGa : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1)
    (R₀ : ValuationChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) (hG : R₀.IsCenterOfFiniteType κg) (hC₂ : (X.C₂.R : Set Ω) ⊆ R₀.R)
    (hMono : ∀ i, R₀.IsMonomial (X.C₂.x i)) (S : Subalgebra k Ω) (hS : (S : Set Ω) = localHenselization κg (normValuation Ω) R₀.R)
    (π : R₀.R →ₐ[k] Ω) (hπ : IsInUnitBall (normValuation Ω) R₀.R R₀.x π) :
    ∃ (hRS : R₀.R ≤ S) (πS : S →ₐ[k] Ω) (P : Point Z) (Ph : centerSubalgebraSupAdjoin X.C₂ a →ₐ[k] Ω),
      IsInUnitBall (normValuation Ω) S R₀.x πS ∧ (∀ f : R₀.R, πS ⟨f, hRS f.2⟩ = π f) ∧
      (∀ (f : centerSubalgebraSupAdjoin X.C₁ a) (z : S), (f : Ω) = z → P.1 f = πS z) ∧
      (∀ i (f : centerSubalgebraSupAdjoin X.C₁ a), (f : Ω) = a i → P.1 f = a i) ∧ (∀ i (z : S), (z : Ω) = allGaussVars Z i → P.2 i = πS z) ∧
      IsCentredPoint (centerSubalgebraSupAdjoin X.C₂ a) X.C₂.x Ph ∧ P.1 = Ph.comp (Subalgebra.inclusion (centerSubalgebraAdjoin_firstChart_le_secondChart X)) ∧
      (∀ (b : centerSubring X.C₂) (f : R₀.R), (f : Ω) = ((b : K) : Ω) → restrictToCenterSubring X.C₂ (secondChart_le_centerSubalgebraAdjoin X) Ph b = π f) ∧
      ∀ π₂ : centerSubring X.C₂ →+* Ω, (∀ (b : centerSubring X.C₂) (f : R₀.R), (f : Ω) = ((b : K) : Ω) → π₂ b = π f) →
        π₂ = restrictToCenterSubring X.C₂ (secondChart_le_centerSubalgebraAdjoin X) Ph := by
  obtain ⟨hRS, πS, hπS, hc⟩ := exists_extend_isInUnitBall_localHenselization hB hPointsExtend R₀ hG Z.full_adjoinTuple_gaussVars S hS π hπ
  have hv : ∀ f : R₀.R, πS ⟨f, hRS f.2⟩ = π f := fun f => by
    have := AlgHom.congr_fun hc f; rwa [AlgHom.comp_apply] at this
  obtain ⟨P, hP1, hPa, hP2⟩ := exists_point_of_isInUnitBall_localHenselization Z hGa R₀ hG hC₂ S hS πS hπS
  obtain ⟨Ph, hPh, hPPh, hPhv⟩ := exists_isCenteredPoint_secondChart_of_point Z hGa R₀ hG hC₂ hMono S hS πS hπS P hP1 hPa
  have hPc : ∀ (b : centerSubring X.C₂) (f : R₀.R), (f : Ω) = ((b : K) : Ω) → restrictToCenterSubring X.C₂ (secondChart_le_centerSubalgebraAdjoin X) Ph b = π f := by
    intro b f hf
    rw [hPhv b ⟨f, hRS f.2⟩ hf, hv f]
  refine ⟨hRS, πS, P, Ph, hπS, hv, hP1, hPa, hP2, hPh, hPPh, hPc, fun π₂ h₂ => ?_⟩
  ext b
  rw [h₂ b ⟨_, hC₂ (coe_mem_centerRing b)⟩ rfl, hPc b ⟨_, hC₂ (coe_mem_centerRing b)⟩ rfl]

theorem unitBallMovesCorrespond_of_isUnitBallOfDynamics (hPointsExtend : PointsExtendToHenselization k Ω) (hGI : ∀ Z : GaussExtension Y, IsGenericParam Z (identityPoint Z) (scaledParameters Y)) (Z : GaussExtension Y) (D : Desingularization.HenselianFunctions.TranslationDynamics (Point Z) (Fin X.e → Ω)) (hLev : D.Lev = levelSet Z)
    (hΘ : D.Θ = thetaMap Z true) (hCl : D.Close = IsClose Z) (hE0 : D.E0 = IsConjugateOfIdentity Z)
    (hGen : D.Gen = IsGenericParam Z) (hb1 : D.b1 = SameChartBall Z) (hB : IsLargeHahnField k Ω) [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.LogResolution.IsPerfectPrimeField k]
    (hGa : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1) (hGb : IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val a 1)
    (R₀ : ValuationChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) (hBall : IsUnitBallOfDynamics Z D R₀) (hC₂ : (X.C₂.R : Set Ω) ⊆ R₀.R)
    (hMono : ∀ i, R₀.IsMonomial (X.C₂.x i)) (hvR : ∀ i, allGaussVars Z i ∈ R₀.R) (π : R₀.R →ₐ[k] Ω)
    (hπ : IsInUnitBall (normValuation Ω) R₀.R R₀.x π) : ∃ π₁, IsInUnitBall (normValuation Ω) Z.R₁.R Z.R₁.x π₁ ∧
      (∀ (f : R₀.R) (f₁ : Z.R₁.R), (f : Ω) ∈ insert Y.u (Set.range Z.b) → (f : Ω) = f₁ → π₁ f₁ = π f) ∧
      (∃ s : Fin X.e → Ω, (∀ i, ‖s i‖₊ ≤ X.ρ) ∧ ∀ π₂ : centerSubring X.C₂ →+* Ω,
        (∀ (b : centerSubring X.C₂) (f : R₀.R), (f : Ω) = ((b : K) : Ω) → π₂ b = π f) → ∀ (b : centerSubring X.C₁) (f₁ : Z.R₁.R),
        (f₁ : Ω) = Y.Q (inclusion le_sup_left (b : K)) → π₁ f₁ = X.T₂ true (Desingularization.HenselianFunctions.evalPoint π₂ fun i => π₂ X.ν₂ * s i) b) ∧
      ∀ l c, ‖c‖₊ ≤ X.ρA →
        ((∃ π', IsInUnitBall (normValuation Ω) R₀.R R₀.x π' ∧ IsOneVariableTranslate X l c (fun f => (f : Ω)) (insert Y.u (Set.range Z.b)) π π') ↔
         ∃ π₁', IsInUnitBall (normValuation Ω) Z.R₁.R Z.R₁.x π₁' ∧
          IsOneVariableTranslate X l c (fun f => Y.Q (inclusion le_sup_left f)) (insert Y.u (Set.range Z.b))
            (π₁ : Z.R₁.R →ₐ[k] Ω) π₁') := by
  obtain ⟨S, hS, -, -⟩ := (HahnFieldRefinements.chartHenselizationClosed (normValuation_algebraMap_eq_one_of_isLargeHahnField hB) κg (adjoinTuple (adjoinTuple K ![Y.u]) Z.b) R₀ hBall.1).1
  obtain ⟨hRS, πS, P, Ph, hπS, hv, hP1, hPa, hP2, hPh, hPPh, hPc, hπ₂⟩ :=
    exists_point_of_isInUnitBall Z hB hPointsExtend hGa R₀ hBall.1 hC₂ hMono S hS π hπ
  have hBallP : ∀ Q : Point Z, (∃ πQ : S →ₐ[k] Ω, IsInUnitBall (normValuation Ω) S R₀.x πQ ∧
      (∀ (f : centerSubalgebraSupAdjoin X.C₁ a) (z : S), (f : Ω) = z → Q.1 f = πQ z) ∧
      (∀ i (f : centerSubalgebraSupAdjoin X.C₁ a), (f : Ω) = a i → Q.1 f = a i) ∧ ∀ i (z : S), (z : Ω) = allGaussVars Z i → Q.2 i = πQ z) →
      Q ∈ D.disc (identityPoint Z) (scaledParameters Y) := by
    rintro Q ⟨πQ, h1, h2, h3, h4⟩
    exact (hBall.2 S hS Q).2 ⟨πQ, h1, h2, fun i f hf => by rw [h3 i f hf, sub_self, norm_zero]; exact one_pos, h4⟩
  have hPMemDisc : P ∈ D.disc (identityPoint Z) (scaledParameters Y) := hBallP P ⟨πS, hπS, hP1, hPa, hP2⟩
  have hE : D.E0 (identityPoint Z) := hE0 ▸ isConjugateOfIdentity_identityPoint Z
  have hG : D.Gen (identityPoint Z) (scaledParameters Y) := hGen ▸ hGI Z
  have hsm : ∀ i, ‖scaledParameters Y i‖₊ ≤ X.ρ := nnnorm_scaledParameters_le_radius
  obtain ⟨hP5, hbP⟩ := Desingularization.HenselianFunctions.DiscDynamics.mem_level_and_sameBall_of_mem_disc D hE hG hPMemDisc
  rw [hb1, hΘ] at hbP
  rw [hLev] at hP5
  have hP5' : P.1 ∈ X.Lev 5 := hP5.1
  have hP1L : P.1 ∈ X.Lev 1 := X.lev_anti _ (X.lev_anti _ (X.lev_anti _ (X.lev_anti _ hP5')))
  have hP2L : P.1 ∈ X.Lev 2 := X.lev_anti _ (X.lev_anti _ (X.lev_anti _ hP5'))
  have hP3L : P.1 ∈ X.Lev 3 := X.lev_anti _ (X.lev_anti _ hP5')
  obtain ⟨ρ, hρ, hρo⟩ := exists_isInUnitBallOf_liesOver_of_sameChartBall Z hB hGa _ hbP
  obtain ⟨ph, hph, hpha, hphv⟩ := exists_isCentredPoint_under_of_isInUnitBallOf Z hGa ρ hρ
  have hθa : ∀ i (f : centerSubalgebraSupAdjoin X.C₁ a), (f : Ω) = a i → (thetaMap Z true (scaledParameters Y) P).1 f = a i := fun i f hf => by
    show X.mΘ true (scaledParameters Y) P.1 f = a i
    rw [((X.moves_apply_eq_of_mem_pointLevel_one P.1 hP1L i f hf).1 true (scaledParameters Y) hsm), hPa i f hf]
  have hΘP : (thetaMap Z true (scaledParameters Y) P).1 = ph.comp (Subalgebra.inclusion (centerSubalgebraAdjoin_firstChart_le_secondChart X)) := by
    apply algHom_ext_centerSubalgebraAdjoin
    · intro b
      rw [apply_firstChart_of_liesOver Z ρ _ hρo b ⟨_, centerRing_le_centerSubalgebraAdjoin Z (embedding_secondChart_mem_centerRing Z (inclusionFirstToSecond b))⟩ rfl, comp_inclusion_apply_eq_restrictToCenterSubring]
      exact (hphv (inclusionFirstToSecond b) _ rfl).symm
    · intro i f hf
      rw [hθa i f hf, AlgHom.comp_apply,
        hpha i (Subalgebra.inclusion (centerSubalgebraAdjoin_firstChart_le_secondChart X) f) ((Subalgebra.coe_inclusion _ f).trans hf)]
  have hθL : (thetaMap Z true (scaledParameters Y) P).1 ∈ X.Lev 1 := (X.m_lev 1 (by norm_num) P.1 hP2L).1 true (scaledParameters Y) hsm
  have hphc : ∀ π₂ : centerSubring X.C₂ →+* Ω, (∀ (b : centerSubring X.C₂) (f : Z.R₁.R), (f : Ω) = Y.Q (inclusion le_sup_left (b : K)) →
      π₂ b = (ρ.comp (Subalgebra.inclusion (centerRing_le_centerSubalgebraAdjoin Z))) f) → π₂ = restrictToCenterSubring X.C₂ (secondChart_le_centerSubalgebraAdjoin X) ph := by
    intro π₂ h₂
    ext b
    rw [h₂ b ⟨_, embedding_secondChart_mem_centerRing Z b⟩ rfl]
    exact (hphv b _ rfl).symm
  refine ⟨ρ.comp (Subalgebra.inclusion (centerRing_le_centerSubalgebraAdjoin Z)), isInUnitBall_of_isInUnitBallOf Z ρ hρ, ?_, ⟨scaledParameters Y, hsm, ?_⟩, ?_⟩
  · intro f f₁ hf hff
    obtain ⟨i, hi⟩ := exists_variables_eq_of_mem Z hf
    have e1 : ρ (Subalgebra.inclusion (centerRing_le_centerSubalgebraAdjoin Z) f₁) = ρ ⟨allGaussVars Z i, centerRing_le_centerSubalgebraAdjoin Z (variables_mem_centerRing Z i)⟩ :=
      congrArg ρ (Subtype.ext ((Subalgebra.coe_inclusion _ f₁).trans (hff.symm.trans hi.symm)))
    rw [AlgHom.comp_apply, e1, apply_variables_of_liesOver Z ρ _ hρo i]
    show P.2 i = π f
    rw [hP2 i ⟨f, hRS f.2⟩ hi.symm, hv f]
  · intro π₂ h₂ b f₁ hf₁
    rw [hπ₂ π₂ h₂, AlgHom.comp_apply, ← apply_firstChart_of_liesOver Z ρ _ hρo b _ ((Subalgebra.coe_inclusion _ f₁).trans hf₁)]
    show X.mΘ true (scaledParameters Y) P.1 _ = _
    rw [hPPh]
    exact letterMove_apply_eq_secondPointMap Ph hPh (scaledParameters Y) hsm b
  · intro l c hc
    set A : Point Z → Point Z := fun Q => (X.mA l c Q.1, Q.2) with hA
    have hA4 : A P ∈ D.Lev 4 := by
      rw [hLev]; exact ⟨(X.m_lev 4 (by norm_num) P.1 hP5').2.2 l c hc, hP5.2⟩
    have hCA : D.Close (D.Θ (scaledParameters Y) (A P)) (A (D.Θ (scaledParameters Y) P)) := by
      rw [hCl, hΘ]; exact ⟨X.close_A P.1 hP3L l (scaledParameters Y) c hsm hc, rfl⟩
    have hdesc := Desingularization.HenselianFunctions.disc_descent _ _ D A (identityPoint Z) (scaledParameters Y) P hE hG hPMemDisc hA4 hCA
    rw [hb1, hΘ] at hdesc
    have hAθ : ∀ b : centerSubring X.C₁, (A (thetaMap Z true (scaledParameters Y) P)).1 ⟨((b : K) : Ω), firstChart_le_centerSubalgebraAdjoin X (coe_mem_centerRing b)⟩ =
        X.TA l (Desingularization.HenselianFunctions.evalPoint (restrictToCenterSubring X.C₂ (secondChart_le_centerSubalgebraAdjoin X) ph) fun _ => restrictToCenterSubring X.C₂ (secondChart_le_centerSubalgebraAdjoin X) ph X.νA * c) b := by
      intro b
      show X.mA l c (thetaMap Z true (scaledParameters Y) P).1 _ = _
      rw [hΘP]; exact axisMove_apply_eq_axisPointMap ph hph l c hc b
    have hAa : ∀ i (f : centerSubalgebraSupAdjoin X.C₁ a), (f : Ω) = a i → (A (thetaMap Z true (scaledParameters Y) P)).1 f = a i := by
      intro i f hf
      show X.mA l c (thetaMap Z true (scaledParameters Y) P).1 f = a i
      rw [(X.moves_apply_eq_of_mem_pointLevel_one _ hθL i f hf).2.2 l c hc, hθa i f hf]
    constructor
    · rintro ⟨π', hπ', hmv1, hmv2⟩
      obtain ⟨hRS', πS', P', Ph', hπS', hv', hP1', hPa', hP2', hPh', hPPh', hPc', hπ₂'⟩ :=
        exists_point_of_isInUnitBall Z hB hPointsExtend hGa R₀ hBall.1 hC₂ hMono S hS π' hπ'
      have hP'D := hBallP P' ⟨πS', hπS', hP1', hPa', hP2'⟩
      have hAP : P' = A P := by
        refine Prod.ext ?_ ?_
        · apply algHom_ext_centerSubalgebraAdjoin
          · intro b
            rw [hP1' _ ⟨_, hRS (hC₂ (firstChart_subset_secondChart X (coe_mem_centerRing b)))⟩ rfl, hv' ⟨_, hC₂ (firstChart_subset_secondChart X (coe_mem_centerRing b))⟩,
              hmv2 (restrictToCenterSubring X.C₂ (secondChart_le_centerSubalgebraAdjoin X) Ph) hPc b ⟨_, hC₂ (firstChart_subset_secondChart X (coe_mem_centerRing b))⟩ rfl]
            show _ = X.mA l c P.1 _
            rw [hPPh]; exact (axisMove_apply_eq_axisPointMap Ph hPh l c hc b).symm
          · intro i f hf
            rw [hPa' i f hf]
            show a i = X.mA l c P.1 f
            rw [(X.moves_apply_eq_of_mem_pointLevel_one P.1 hP1L i f hf).2.2 l c hc, hPa i f hf]
        · funext i
          rw [hP2' i ⟨allGaussVars Z i, hRS (hvR i)⟩ rfl, hv' ⟨allGaussVars Z i, hvR i⟩,
            hmv1 ⟨allGaussVars Z i, hvR i⟩ (variables_mem_insert_range Z i), ← hv ⟨allGaussVars Z i, hvR i⟩, ← hP2 i _ rfl]
      obtain ⟨ρ', hρ', hρo'⟩ := exists_isInUnitBallOf_liesOver_of_sameChartBall Z hB hGa _ (hdesc.1 (hAP ▸ hP'D))
      refine ⟨ρ'.comp (Subalgebra.inclusion (centerRing_le_centerSubalgebraAdjoin Z)), isInUnitBall_of_isInUnitBallOf Z ρ' hρ', ?_, ?_⟩
      · intro f hf
        obtain ⟨i, hi⟩ := exists_variables_eq_of_mem Z hf
        have e1 : ∀ ρ'' : centerSubalgebraSupAdjoin Z.R₁ a →ₐ[k] Ω, ρ'' (Subalgebra.inclusion (centerRing_le_centerSubalgebraAdjoin Z) f) =
            ρ'' ⟨allGaussVars Z i, centerRing_le_centerSubalgebraAdjoin Z (variables_mem_centerRing Z i)⟩ := fun ρ'' => congrArg ρ'' (Subtype.ext ((Subalgebra.coe_inclusion _ f).trans hi.symm))
        rw [AlgHom.comp_apply, AlgHom.comp_apply, e1, e1, apply_variables_of_liesOver Z ρ' _ hρo' i, apply_variables_of_liesOver Z ρ _ hρo i]
      · intro π₂ h₂ b f hf
        rw [hphc π₂ h₂, AlgHom.comp_apply, ← apply_firstChart_of_liesOver Z ρ' _ hρo' b _ ((Subalgebra.coe_inclusion _ f).trans hf)]
        exact hAθ b
    · rintro ⟨π₁', hπ₁', hm1, hm2⟩
      obtain ⟨ρ', hρ', hρc, hρa⟩ := exists_isInUnitBallOf_extension_chart Z hGb π₁' hπ₁'
      obtain ⟨ph', hph', hpha', hphv'⟩ := exists_isCentredPoint_under_of_isInUnitBallOf Z hGa ρ' hρ'
      have hρv : ∀ f : Z.R₁.R, ρ' (Subalgebra.inclusion (centerRing_le_centerSubalgebraAdjoin Z) f) = π₁' f := fun f => by
        have := AlgHom.congr_fun hρc f; rwa [AlgHom.comp_apply] at this
      let P'' : Point Z := (ph'.comp (Subalgebra.inclusion (centerSubalgebraAdjoin_firstChart_le_secondChart X)), P.2)
      have ho'' : LiesOver Z ρ' P'' := by
        refine ⟨⟨fun f f₀ f₁ hf hf₀ hf₁ => ?_, fun i f₀ f₁ h₀ h₁ => ?_⟩, fun i f hf => ?_⟩
        · obtain ⟨b, hb⟩ := exists_centerSubring_coe_eq hf
          have e0 : f₀ = ⟨((b : K) : Ω), firstChart_le_centerSubalgebraAdjoin X (coe_mem_centerRing b)⟩ := Subtype.ext (hf₀.symm.trans hb.symm)
          rw [e0]
          show (ph'.comp (Subalgebra.inclusion (centerSubalgebraAdjoin_firstChart_le_secondChart X))) _ = _
          rw [comp_inclusion_apply_eq_restrictToCenterSubring]
          exact hphv' (inclusionFirstToSecond b) f₁ (hf₁.trans (Z.Qb_Q _ f (by rw [← hb]; rfl)))
        · show (ph'.comp (Subalgebra.inclusion (centerSubalgebraAdjoin_firstChart_le_secondChart X))) f₀ = ρ' f₁
          rw [AlgHom.comp_apply, hpha' i (Subalgebra.inclusion (centerSubalgebraAdjoin_firstChart_le_secondChart X) f₀) ((Subalgebra.coe_inclusion _ f₀).trans h₀),
            hρa i f₁ h₁]
        · have e1 : f = ⟨allGaussVars Z i, centerRing_le_centerSubalgebraAdjoin Z (variables_mem_centerRing Z i)⟩ := Subtype.ext hf
          rw [e1]
          have := hρv ⟨allGaussVars Z i, variables_mem_centerRing Z i⟩
          rw [Subalgebra.inclusion_mk] at this
          rw [this, hm1 ⟨allGaussVars Z i, variables_mem_centerRing Z i⟩ (variables_mem_insert_range Z i)]
          show ρ (Subalgebra.inclusion (centerRing_le_centerSubalgebraAdjoin Z) ⟨allGaussVars Z i, variables_mem_centerRing Z i⟩) = P.2 i
          rw [Subalgebra.inclusion_mk, apply_variables_of_liesOver Z ρ _ hρo i]
          rfl
      have hb1'' : SameChartBall Z (thetaMap Z true (scaledParameters Y) (identityPoint Z)) P'' := Or.inr ⟨_, ρ', isCenteredPoint_val_of_isGaussTuple Z hB hGb, liesOver_val_thetaMap_identityPoint Z hB hGa, ho'', hρ'⟩
      have hP''eq : P'' = A (thetaMap Z true (scaledParameters Y) P) := by
        refine Prod.ext ?_ rfl
        apply algHom_ext_centerSubalgebraAdjoin
        · intro b
          show (ph'.comp (Subalgebra.inclusion (centerSubalgebraAdjoin_firstChart_le_secondChart X))) _ = _
          rw [comp_inclusion_apply_eq_restrictToCenterSubring, hAθ b, hphv' (inclusionFirstToSecond b) ⟨_, centerRing_le_centerSubalgebraAdjoin Z (embedding_secondChart_mem_centerRing Z (inclusionFirstToSecond b))⟩ rfl]
          have := hρv ⟨_, embedding_secondChart_mem_centerRing Z (inclusionFirstToSecond b)⟩
          rw [Subalgebra.inclusion_mk] at this
          rw [this]
          exact (hm2 _ (fun b' f' hf' => hphv b' (Subalgebra.inclusion (centerRing_le_centerSubalgebraAdjoin Z) f') hf') b ⟨_, embedding_secondChart_mem_centerRing Z (inclusionFirstToSecond b)⟩ rfl)
        · intro i f hf
          rw [hAa i f hf]
          show (ph'.comp (Subalgebra.inclusion (centerSubalgebraAdjoin_firstChart_le_secondChart X))) f = a i
          rw [AlgHom.comp_apply, hpha' i (Subalgebra.inclusion (centerSubalgebraAdjoin_firstChart_le_secondChart X) f) ((Subalgebra.coe_inclusion _ f).trans hf)]
      have hAPD := hdesc.2 (hP''eq ▸ hb1'')
      obtain ⟨πQ, hπQ, hq1, -, hq4⟩ := (hBall.2 S hS (A P)).1 hAPD
      refine ⟨πQ.comp (Subalgebra.inclusion hRS), isInUnitBall_centerRing_comp_inclusion_of_le R₀ S hRS πQ hπQ, ?_, ?_⟩
      · intro f hf
        obtain ⟨i, hi⟩ := exists_variables_eq_of_mem Z hf
        rw [AlgHom.comp_apply, ← hq4 i _ ((Subalgebra.coe_inclusion _ f).trans hi.symm)]
        show P.2 i = π f
        rw [hP2 i ⟨f, hRS f.2⟩ hi.symm, hv f]
      · intro π₂ h₂ b f hf
        rw [hπ₂ π₂ h₂, AlgHom.comp_apply, ← hq1 ⟨_, firstChart_le_centerSubalgebraAdjoin X (coe_mem_centerRing b)⟩ _ (hf.symm.trans (Subalgebra.coe_inclusion _ f).symm)]
        show X.mA l c P.1 _ = _
        rw [hPPh]; exact axisMove_apply_eq_axisPointMap Ph hPh l c hc b

end
end UnitBallMoves
end ChartDynamics
end Desingularization.LogResolution.PushedBall

end UnitBallMovesCorrespondence

section BallConclusion

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall.LocalHenselization Desingularization.LogResolution.PushedBall.NormValuationBounds
namespace ChartDynamics
namespace UnitBallMoves
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

def BallConclusionOnChart (Z : GaussExtension Y) (R₁ : ValuationChart (normValuation Ω) Z.Qb.fieldRange) (R₀ : ValuationChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b))
    (π : R₀.R →ₐ[k] Ω) : Prop :=
  ∃ π₁, IsInUnitBall (normValuation Ω) R₁.R R₁.x π₁ ∧
      (∀ (f : R₀.R) (f₁ : R₁.R), (f : Ω) ∈ insert Y.u (Set.range Z.b) → (f : Ω) = f₁ → π₁ f₁ = π f) ∧
      (∃ s : Fin X.e → Ω, (∀ i, ‖s i‖₊ ≤ X.ρ) ∧ ∀ π₂ : centerSubring X.C₂ →+* Ω,
        (∀ (b : centerSubring X.C₂) (f : R₀.R), (f : Ω) = ((b : K) : Ω) → π₂ b = π f) → ∀ (b : centerSubring X.C₁) (f₁ : R₁.R),
        (f₁ : Ω) = Y.Q (inclusion le_sup_left (b : K)) → π₁ f₁ = X.T₂ true (Desingularization.HenselianFunctions.evalPoint π₂ fun i => π₂ X.ν₂ * s i) b) ∧
      ∀ l c, ‖c‖₊ ≤ X.ρA →
        ((∃ π', IsInUnitBall (normValuation Ω) R₀.R R₀.x π' ∧ IsOneVariableTranslate X l c (fun f => (f : Ω)) (insert Y.u (Set.range Z.b)) π π') ↔
         ∃ π₁', IsInUnitBall (normValuation Ω) R₁.R R₁.x π₁' ∧
          IsOneVariableTranslate X l c (fun f => Y.Q (inclusion le_sup_left f)) (insert Y.u (Set.range Z.b)) π₁ π₁')

abbrev BallConclusion (Z : GaussExtension Y) (R₀ : ValuationChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) (π : R₀.R →ₐ[k] Ω) : Prop :=
  BallConclusionOnChart Z Z.R₁ R₀ π

def withFirstChart (Z : GaussExtension Y) (R₁' : ValuationChart (normValuation Ω) Z.Qb.fieldRange)
    (hden : R₁'.HasMonomialDenominators (((Z.A₁ ⊔ Algebra.adjoin k (insert Y.u (Set.range Z.b))).comap
      (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val).map Z.Qb))
    (hmono : R₁'.IsMonomial Y.u ∧ ∀ i, R₁'.IsMonomial (Z.b i))
    (habove : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) ∈ X.C₃.R → Z.Qb f ∈ R₁'.R ∧
      (‖(f : Ω)‖ < 1 → R₁'.IsMultipleOfFullMonomial (Z.Qb f)) ∧ (X.C₃.IsMonomial f → R₁'.IsMonomial (Z.Qb f)))
    (hnu : ∀ f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b, (f : Ω) = ((X.ν₃ : K) : Ω) / Y.u → R₁'.IsMultipleOfFullMonomial (Z.Qb f)) : GaussExtension Y :=
  { Z with R₁ := R₁', den := hden, mono := hmono, above := habove, nu := hnu }

end
end UnitBallMoves
end ChartDynamics
end Desingularization.LogResolution.PushedBall

end BallConclusion
