module

public import Desingularization.LogResolution.StableChartRefinement.LocalHenselization
public import Desingularization.HenselianFunctions.TranslationDisc
public import Desingularization.LogResolution.StableChartRefinement.ChartTowerGround
public import Desingularization.LogResolution.StableChartRefinement.HenselizationInProductCharts

@[expose] public section

section ConjugationByAutomorphism

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace StableToricRefinement
namespace FamilyEquivariance
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

def mapByAut (Z : GaussExtension Y) (h : Ω ≃ₐ[k] Ω) (P : ChartDynamics.Point Z) : ChartDynamics.Point Z := ((h : Ω →ₐ[k] Ω).comp P.1, fun i => h (P.2 i))

def mapByFamily (Z : GaussExtension Y) (b : Bool) (t : Fin n) (P : ChartDynamics.Point Z) : ChartDynamics.Point Z := (X.mφ b t P.1, P.2)

def IsIsometricExtensionOfFamily (Z : GaussExtension Y) (t : Fin n) (g : Ω ≃ₐ[k] Ω) : Prop :=
  (∀ y, ‖g y‖ = ‖y‖) ∧ (∀ f ∈ adjoinTuple K a, g f = (FF t).g f) ∧ g Y.u = Y.u ∧ ∀ i, g (Z.b i) = Z.b i

theorem isUnitBallOfDynamics_and_of_stabilityHypotheses {Z : GaussExtension Y} {D : Desingularization.HenselianFunctions.TranslationDynamics (ChartDynamics.Point Z) (Fin X.e → Ω)} {J : Set (Fin n)}
    {R₀ : ValuationChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)} {A₀ : Subalgebra k Ω} (h : StabilityHypotheses Z D J R₀ A₀) :
    ChartDynamics.IsUnitBallOfDynamics Z D R₀ ∧ R₀.HasMonomialDenominators A₀ ∧ A₀ ≤ X.C₁.R ⊔ Algebra.adjoin k (Set.range (ChartDynamics.allGaussVars Z)) ∧
      (∀ i, R₀.IsMonomial (X.C₂.x i)) ∧ (X.C₂.R : Set Ω) ⊆ R₀.R := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h⟩ := h
  exact h

def ConjugatesDomainByAut : Prop := ∀ (Z : GaussExtension Y) (D : Desingularization.HenselianFunctions.TranslationDynamics (ChartDynamics.Point Z) (Fin X.e → Ω)) (J : Set (Fin n))
  (R₀ : ValuationChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) (A₀ : Subalgebra k Ω), StabilityHypotheses Z D J R₀ A₀ →
  ∀ t ∈ J, ∀ g, IsIsometricExtensionOfFamily Z t g → ∀ P ∈ D.disc (ChartDynamics.identityPoint Z) (Y.s' / fun _ => Y.u),
    (∃ P'' ∈ D.disc (ChartDynamics.identityPoint Z) (Y.s' / fun _ => Y.u), mapByFamily Z true t P = mapByAut Z g P'') ∧
    ∃ P'' ∈ D.disc (ChartDynamics.identityPoint Z) (Y.s' / fun _ => Y.u), mapByFamily Z false t P = mapByAut Z g.symm P''

end
end FamilyEquivariance
end StableToricRefinement
end Desingularization.LogResolution.PushedBall

end ConjugationByAutomorphism

section BallNormsOfFamilyMap

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace StableToricRefinement
namespace FamilyEquivariance
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem isGaussTuple_mono {F F' : IntermediateField k Ω} (h : F' ≤ F) {N : ℕ} {a : Fin N → Ω} {r : Fin N → ℝ≥0}
    (hG : IsGaussTuple (normValuation Ω) F.val a r) : IsGaussTuple (normValuation Ω) F'.val a r := by
  refine ⟨hG.1, fun p d => ?_⟩
  have h2 := hG.2 (MvPolynomial.map (inclusion h).toRingHom p) d
  rw [MvPolynomial.coeff_map, MvPolynomial.eval₂_map] at h2
  exact h2

theorem norm_lt_one_of_normValuation_lt_one {x : Ω} (h : normValuation Ω x < 1) : ‖x‖ < 1 := by
  have h' : ‖x‖₊ < 1 := h
  exact_mod_cast h'

theorem norm_eq_of_normValuation_eq {x y : Ω} (h : normValuation Ω x = normValuation Ω y) : ‖x‖ = ‖y‖ := by
  have h' : ‖x‖₊ = ‖y‖₊ := h
  exact congrArg NNReal.toReal h'

theorem norm_le_one_of_normValuation_le_one {x : Ω} (h : normValuation Ω x ≤ 1) : ‖x‖ ≤ 1 := by
  have h' : ‖x‖₊ ≤ 1 := h
  exact_mod_cast h'

theorem normValuation_apply_lt_one_of_isInUnitBall {S : Subalgebra k Ω} {r : ℕ} {x : Fin r → Ω} {π : S →ₐ[k] Ω}
    (hb : IsInUnitBall (normValuation Ω) S x π) (f : S) (hf : normValuation Ω (f : Ω) < 1) : normValuation Ω (π f) < 1 := by
  have h1 := hb.normValuation_sub_lt_one f
  have : π f = (π f - f) + f := by ring
  rw [this]
  exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt h1 hf)

theorem preservesBallNorms_of_mapByFamily_eq_mapByAut (hP1 : ExistsProductChart k Ω) (hLF : ChartHenselizationClosed k Ω (normValuation Ω)) (Z : GaussExtension Y) (D : Desingularization.HenselianFunctions.TranslationDynamics (ChartDynamics.Point Z) (Fin X.e → Ω))
    (J : Set (Fin n)) (R₀ : ValuationChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) (A₀ : Subalgebra k Ω) (hH : StabilityHypotheses Z D J R₀ A₀)
    (S S₀ : Subalgebra k Ω) (hS : (S : Set Ω) = localHenselization κg (normValuation Ω) (R₀.R ⊔ Algebra.adjoin k (Set.range a)))
    (hS₀ : (S₀ : Set Ω) = localHenselization κg (normValuation Ω) R₀.R) (hV : ∀ i, ChartDynamics.allGaussVars Z i ∈ S₀) (t : Fin n) (h : Ω ≃ₐ[k] Ω)
    (hi : ∀ y, ‖h y‖ = ‖y‖) (bb : Bool)
    (hh : ∀ f ∈ X.C₁.R, h f = (if bb then (FF t).g else (FF t).g.symm) f)
    (hfix : ∀ i, h (ChartDynamics.allGaussVars Z i) = ChartDynamics.allGaussVars Z i)
    (hconj : ∀ P ∈ D.disc (ChartDynamics.identityPoint Z) (Y.s' / fun _ => Y.u), ∃ P'' ∈ D.disc (ChartDynamics.identityPoint Z) (Y.s' / fun _ => Y.u),
      mapByFamily Z bb t P = mapByAut Z h P'') : PreservesBallNorms R₀ A₀ S S₀ h := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hPB, hGa, -⟩ := id hH
  haveI := hPB
  have hκ1 : ∀ c ∈ κg, c ∈ centerSubalgebraSupAdjoin X.C₁ a := fun c hc => le_centerSubalgebra _ _ ((le_sup_left : X.C₁.R ≤ _) (mem_centerRing_of_isCenterOfFiniteType X.G₁ c hc))
  obtain ⟨⟨hG₀, hBI⟩, -, hA₀, hMo, hC2⟩ := isUnitBallOfDynamics_and_of_stabilityHypotheses hH
  intro π hπ
  have hS₀S : S₀ ≤ S := fun f hf => by
    rw [← SetLike.mem_coe, hS]; rw [← SetLike.mem_coe, hS₀] at hf; exact localHenselization_mono _ le_sup_left hf
  have hC12 : ∀ f ∈ X.C₁.R, f ∈ X.C₂.R := fun f hf => (X.h₂ true).le.1.1 hf
  have hC1 : ∀ f ∈ X.C₁.R, f ∈ R₀.R := fun f hf => hC2 (hC12 f hf)
  have hRS₀ : R₀.R ≤ S₀ := fun f hf => by rw [← SetLike.mem_coe, hS₀]; exact mem_localHenselization_of_mem _ _ (mem_centerRing_of_isCenterOfFiniteType hG₀) f hf
  have hL2 : localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin X.C₂ a) ⊆ S := by
    rw [localHenselization_centerSubalgebra, hS]; exact localHenselization_mono _ (sup_le_sup_right (fun f hf => hC2 hf) _)
  have hRaS : centerSubalgebraSupAdjoin X.C₁ a ≤ S := fun f hf => by
    rw [← SetLike.mem_coe, hS]
    have : f ∈ localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin X.C₁ a) := mem_localHenselization_of_mem _ _ hκ1 f hf
    rw [localHenselization_centerSubalgebra] at this
    exact localHenselization_mono _ (sup_le_sup_right (fun f hf => hC1 f hf) _) this
  have hGK : IsGaussTuple (normValuation Ω) K.val a 1 := isGaussTuple_mono (le_sup_left.trans le_sup_left) hGa
  obtain ⟨S₂, hS₂⟩ := exists_subalgebra_eq_localHenselization hP1 hLF K X.C₂ a hGK X.secondChart_isCenterOfFiniteType
  have hS₂' : (S₂ : Set Ω) = localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin X.C₂ a) := by rw [hS₂, localHenselization_centerSubalgebra]
  have hS₂S : S₂ ≤ S := fun f hf => hL2 (by rw [← hS₂']; exact hf)
  have hRa2 : centerSubalgebraSupAdjoin X.C₁ a ≤ S₂ := fun f hf => by
    rw [← SetLike.mem_coe, hS₂']
    have : f ∈ localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin X.C₁ a) := mem_localHenselization_of_mem _ _ hκ1 f hf
    rw [localHenselization_centerSubalgebra] at this ⊢
    exact localHenselization_mono _ (sup_le_sup_right (fun f hf => hC12 f hf) _) this
  have hS1 : ∀ f ∈ S, normValuation Ω f ≤ 1 := by
    obtain ⟨C', hC', -, hG', -⟩ := hP1 _ R₀ N a hGa
    obtain ⟨⟨S', hS', -, h1, -⟩, -⟩ := hLF _ _ C' (hG' _ hG₀)
    intro f hf
    apply h1
    rw [← SetLike.mem_coe, hS', hC', localHenselization_centerSubalgebra, ← hS]; exact hf
  let π₀ : S₀ →ₐ[k] Ω := π.comp (Subalgebra.inclusion hS₀S)
  have hπ₀ : IsInUnitBall (normValuation Ω) S₀ R₀.x π₀ :=
    ⟨hπ.1.imp fun θ hθ => ⟨hθ.1, fun f => hθ.2 (Subalgebra.inclusion hS₀S f)⟩, fun i f hf => hπ.2 i (Subalgebra.inclusion hS₀S f) hf⟩
  have hVS : ∀ i, ChartDynamics.allGaussVars Z i ∈ S := fun i => hS₀S (hV i)
  let P : ChartDynamics.Point Z := (π.comp (Subalgebra.inclusion hRaS), fun i => π ⟨ChartDynamics.allGaussVars Z i, hVS i⟩)
  have hP : P ∈ D.disc (ChartDynamics.identityPoint Z) (Y.s' / fun _ => Y.u) := by
    refine (hBI S₀ hS₀ P).mpr ⟨π₀, hπ₀, fun f z hfz => ?_, fun i f hf => ?_, fun i z hz => ?_⟩
    · show π (Subalgebra.inclusion hRaS f) = π (Subalgebra.inclusion hS₀S z)
      congr 1; exact Subtype.ext hfz
    · have e : ((Subalgebra.inclusion hRaS f : S) : Ω) = a i := hf
      have : normValuation Ω (π (Subalgebra.inclusion hRaS f) - a i) < 1 := by rw [← e]; exact hπ.normValuation_sub_lt_one _
      exact norm_lt_one_of_normValuation_lt_one this
    · show π ⟨_, _⟩ = π (Subalgebra.inclusion hS₀S z)
      congr 1; exact Subtype.ext hz.symm
  obtain ⟨P'', hP'', e⟩ := hconj P hP
  obtain ⟨π'', hπ'', h1, -, h2⟩ := (hBI S₀ hS₀ P'').mp hP''
  refine ⟨π'', hπ'', ?_⟩
  have e1 : ∀ f, (mapByFamily Z bb t P).1 f = (mapByAut Z h P'').1 f := fun f => by rw [e]
  have e2 : ∀ i, (mapByFamily Z bb t P).2 i = (mapByAut Z h P'').2 i := fun i => by rw [e]
  let M : Subalgebra k Ω :=
    { carrier := {f | ∃ (hf₀ : f ∈ S₀) (hf' : h f ∈ S), π ⟨h f, hf'⟩ = h (π'' ⟨f, hf₀⟩)}
      mul_mem' := by
        rintro x y ⟨hx₀, hx', ex⟩ ⟨hy₀, hy', ey⟩
        have hxy' : h (x * y) ∈ S := by rw [map_mul]; exact mul_mem hx' hy'
        refine ⟨mul_mem hx₀ hy₀, hxy', ?_⟩
        calc π ⟨h (x * y), hxy'⟩ = π ⟨h x, hx'⟩ * π ⟨h y, hy'⟩ := by
              rw [← map_mul]; congr 1; exact Subtype.ext (map_mul h x y)
          _ = h (π'' ⟨x, hx₀⟩) * h (π'' ⟨y, hy₀⟩) := by rw [ex, ey]
          _ = h (π'' ⟨x * y, mul_mem hx₀ hy₀⟩) := by rw [← map_mul, ← map_mul]; rfl
      add_mem' := by
        rintro x y ⟨hx₀, hx', ex⟩ ⟨hy₀, hy', ey⟩
        have hxy' : h (x + y) ∈ S := by rw [map_add]; exact add_mem hx' hy'
        refine ⟨add_mem hx₀ hy₀, hxy', ?_⟩
        calc π ⟨h (x + y), hxy'⟩ = π ⟨h x, hx'⟩ + π ⟨h y, hy'⟩ := by
              rw [← map_add]; congr 1; exact Subtype.ext (map_add h x y)
          _ = h (π'' ⟨x, hx₀⟩) + h (π'' ⟨y, hy₀⟩) := by rw [ex, ey]
          _ = h (π'' ⟨x + y, add_mem hx₀ hy₀⟩) := by rw [← map_add, ← map_add]; rfl
      algebraMap_mem' := fun c => by
        have hc' : h (algebraMap k Ω c) ∈ S := by rw [AlgEquiv.commutes]; exact Subalgebra.algebraMap_mem _ c
        refine ⟨Subalgebra.algebraMap_mem _ c, hc', ?_⟩
        have l1 : (⟨h (algebraMap k Ω c), hc'⟩ : S) = algebraMap k S c := Subtype.ext (AlgEquiv.commutes h c)
        have l2 : (⟨algebraMap k Ω c, Subalgebra.algebraMap_mem _ c⟩ : S₀) = algebraMap k S₀ c := rfl
        rw [l1, l2, AlgHom.commutes, AlgHom.commutes, AlgEquiv.commutes] }
  have genC : ∀ f ∈ X.C₁.R, f ∈ M := by
    intro f hf
    have hf₀ : f ∈ S₀ := hRS₀ (hC1 f hf)
    have hgm : (if bb then (FF t).g else (FF t).g.symm) f ∈ localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin X.C₂ a) := by
      cases bb
      · exact (X.g_mem t f hf).2
      · exact (X.g_mem t f hf).1
    have hf2 : h f ∈ S₂ := by rw [← SetLike.mem_coe, hS₂', hh f hf]; exact hgm
    refine ⟨hf₀, hS₂S hf2, ?_⟩
    have hRa1 : f ∈ centerSubalgebraSupAdjoin X.C₁ a := le_centerSubalgebra _ _ ((le_sup_left : X.C₁.R ≤ _) hf)
    let π₂ : S₂ →ₐ[k] Ω := π.comp (Subalgebra.inclusion hS₂S)
    have hπ₂ : IsCentredPoint S₂ X.C₂.x π₂ := by
      refine ⟨fun z => ⟨?_, fun hz => ?_⟩, fun i z hz => ?_⟩
      · exact norm_le_one_of_normValuation_le_one (normValuation_map_le_one_of_isInUnitBall hπ (Subalgebra.inclusion hS₂S z) (hS1 _ (hS₂S z.2)))
      · exact norm_lt_one_of_normValuation_lt_one (normValuation_apply_lt_one_of_isInUnitBall hπ (Subalgebra.inclusion hS₂S z) (by
          have h' : ‖(z : Ω)‖₊ < 1 := by exact_mod_cast hz
          exact h'))
      · have hx0 : X.C₂.x i ∈ S₀ := hRS₀ (hC2 (X.C₂.x_mem i).1)
        have := normValuation_map_monomial_of_isInUnitBall R₀ S₀ hRS₀ π₀ hπ₀ ⟨X.C₂.x i, hx0⟩ (hMo i)
        refine (congrArg (fun y => ‖π y‖) (Subtype.ext hz : Subalgebra.inclusion hS₂S z = ⟨X.C₂.x i, hS₀S hx0⟩)).trans ?_
        exact norm_eq_of_normValuation_eq this
    have hP1eq : π₂.comp (Subalgebra.inclusion hRa2) = P.1 := AlgHom.ext fun x => rfl
    have key := X.mφ_eq S₂ hRa2 hS₂' π₂ hπ₂ bb t ⟨f, hRa1⟩ ⟨h f, hf2⟩ (hh f hf)
    rw [hP1eq] at key
    calc π ⟨h f, hS₂S hf2⟩ = π₂ ⟨h f, hf2⟩ := rfl
      _ = (mapByFamily Z bb t P).1 ⟨f, hRa1⟩ := key.symm
      _ = h (P''.1 ⟨f, hRa1⟩) := e1 _
      _ = h (π'' ⟨f, hf₀⟩) := by rw [h1 ⟨f, hRa1⟩ ⟨f, hf₀⟩ rfl]
  have genV : ∀ i, ChartDynamics.allGaussVars Z i ∈ M := by
    intro i
    have hf' : h (ChartDynamics.allGaussVars Z i) ∈ S := by rw [hfix]; exact hVS i
    refine ⟨hV i, hf', ?_⟩
    calc π ⟨h (ChartDynamics.allGaussVars Z i), hf'⟩ = π ⟨ChartDynamics.allGaussVars Z i, hVS i⟩ := by congr 1; exact Subtype.ext (hfix i)
      _ = (mapByFamily Z bb t P).2 i := rfl
      _ = h (P''.2 i) := e2 i
      _ = h (π'' ⟨ChartDynamics.allGaussVars Z i, hV i⟩) := by rw [h2 i ⟨ChartDynamics.allGaussVars Z i, hV i⟩ rfl]
  have hAM : A₀ ≤ M := hA₀.trans (sup_le (fun f hf => genC f hf)
    (Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact genV i)))
  intro f hf f' f₀ hf' hf₀
  obtain ⟨h0, h1', eq⟩ := hAM hf
  have q1 : f' = ⟨h f, h1'⟩ := Subtype.ext hf'
  have q2 : f₀ = ⟨f, h0⟩ := Subtype.ext hf₀
  rw [q1, q2, eq, hi]

end FamilyEquivariance
end StableToricRefinement
end Desingularization.LogResolution.PushedBall

end BallNormsOfFamilyMap

section AutomorphismEqualizerSubalgebra

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace StableToricRefinement
namespace FamilyEquivariance

section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

def equalizerSubalgebra {T : Subalgebra k Ω} (φ₁ φ₂ : T →ₐ[k] Ω) : Subalgebra k Ω where
  carrier := {b | ∃ hb : b ∈ T, φ₁ ⟨b, hb⟩ = φ₂ ⟨b, hb⟩}
  mul_mem' := by
    rintro x y ⟨hx, ex⟩ ⟨hy, ey⟩
    refine ⟨mul_mem hx hy, ?_⟩
    have : (⟨x * y, mul_mem hx hy⟩ : T) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
    rw [this, map_mul, map_mul, ex, ey]
  add_mem' := by
    rintro x y ⟨hx, ex⟩ ⟨hy, ey⟩
    refine ⟨add_mem hx hy, ?_⟩
    have : (⟨x + y, add_mem hx hy⟩ : T) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
    rw [this, map_add, map_add, ex, ey]
  algebraMap_mem' c := ⟨T.algebraMap_mem c, by
    have : (⟨algebraMap k Ω c, T.algebraMap_mem c⟩ : T) = algebraMap k T c := rfl
    rw [this, AlgHom.commutes, AlgHom.commutes]⟩

theorem centerSubalgebra_algHom_ext (w : Valuation Ω ℝ≥0) (B : Subalgebra k Ω) (φ₁ φ₂ : centerSubalgebra w B →ₐ[k] Ω)
    (h : ∀ b (hb : b ∈ B), φ₁ ⟨b, le_centerSubalgebra w B hb⟩ = φ₂ ⟨b, le_centerSubalgebra w B hb⟩) : φ₁ = φ₂ := by
  ext ⟨f, hf⟩
  obtain ⟨x, hx, y, hy, h1, rfl⟩ := hf
  have hyi : y⁻¹ ∈ centerSubalgebra w B := ⟨1, one_mem _, y, hy, h1, by simp⟩
  let Y' : centerSubalgebra w B := ⟨y, le_centerSubalgebra w B hy⟩
  let Yi : centerSubalgebra w B := ⟨y⁻¹, hyi⟩
  have y0 : y ≠ 0 := by rintro rfl; simp at h1
  have hYY : Y' * Yi = 1 := Subtype.ext (mul_inv_cancel₀ y0)
  have inv : ∀ φ : centerSubalgebra w B →ₐ[k] Ω, φ Yi = (φ Y')⁻¹ := fun φ =>
    (eq_inv_of_mul_eq_one_right (by rw [← map_mul, hYY, map_one]))
  have e1 : (⟨x / y, ⟨x, hx, y, hy, h1, rfl⟩⟩ : centerSubalgebra w B) = ⟨x, le_centerSubalgebra w B hx⟩ * Yi :=
    Subtype.ext (div_eq_mul_inv x y)
  rw [e1, map_mul, map_mul, inv, inv, h x hx, h y hy]

theorem sup_adjoin_range_le_equalizer (B₀ : Subalgebra k Ω) {ι : Type} (z : ι → Ω) (T : Subalgebra k Ω)
    (hT : B₀ ⊔ Algebra.adjoin k (Set.range z) ≤ T) (φ₁ φ₂ : T →ₐ[k] Ω)
    (h₀ : ∀ f : T, (f : Ω) ∈ B₀ → φ₁ f = φ₂ f) (hz : ∀ i (f : T), (f : Ω) = z i → φ₁ f = φ₂ f) :
    B₀ ⊔ Algebra.adjoin k (Set.range z) ≤ equalizerSubalgebra φ₁ φ₂ :=
  sup_le (fun f hf => ⟨hT (le_sup_left (a := B₀) hf), h₀ ⟨f, _⟩ hf⟩)
    (Algebra.adjoin_le (by
      rintro _ ⟨i, rfl⟩
      exact ⟨hT (le_sup_right (b := Algebra.adjoin k (Set.range z))
        (Algebra.subset_adjoin ⟨i, rfl⟩)), hz i _ rfl⟩))
end

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

theorem centerSubalgebraAdjoin_ext_of_apply_eq {K' : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) K') {N : ℕ} (a : Fin N → Ω) (φ₁ φ₂ : centerSubalgebraSupAdjoin C a →ₐ[k] Ω)
    (hC : ∀ f : centerSubalgebraSupAdjoin C a, (f : Ω) ∈ C.R → φ₁ f = φ₂ f) (ha : ∀ i (f : centerSubalgebraSupAdjoin C a), (f : Ω) = a i → φ₁ f = φ₂ f) :
    φ₁ = φ₂ := by
  have hle := sup_adjoin_range_le_equalizer C.R a (centerSubalgebraSupAdjoin C a) (le_centerSubalgebra _ _) φ₁ φ₂ hC ha
  refine centerSubalgebra_algHom_ext _ _ φ₁ φ₂ fun b hb => ?_
  obtain ⟨_, e⟩ := hle hb
  exact e

variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem isGenericParam_map_aut (Z : GaussExtension Y) (h : Ω ≃ₐ[k] Ω) (hi : ∀ y, ‖h y‖ = ‖y‖) (P : ChartDynamics.Point Z) (s : Fin X.e → Ω)
    (hg : ChartDynamics.IsGenericParam Z P s) : ChartDynamics.IsGenericParam Z (mapByAut Z h P) (fun i => h (s i)) := by
  obtain ⟨h1, h2, h3⟩ := hg
  refine ⟨?_, fun i => ?_, fun q d => ?_⟩
  · show ‖h (P.2 0)‖ = ‖Y.u‖
    rw [hi]
    exact h1
  · show ‖h (s i) * h (P.2 0)‖ ≤ 1
    rw [← map_mul, hi]
    exact h2 i
  · have eH : ((mapByAut Z h P).1 : centerSubalgebraSupAdjoin X.C₁ a →+* Ω) = (h : Ω →+* Ω).comp (P.1 : centerSubalgebraSupAdjoin X.C₁ a →+* Ω) := rfl
    have e2 : (mapByAut Z h P).2 = (h : Ω →+* Ω) ∘ P.2 := rfl
    have eR : eval₂Hom ((mapByAut Z h P).1 : centerSubalgebraSupAdjoin X.C₁ a →+* Ω) (mapByAut Z h P).2 =
        (h : Ω →+* Ω).comp (eval₂Hom (P.1 : centerSubalgebraSupAdjoin X.C₁ a →+* Ω) P.2) := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [eH]
      · intro i; simp [e2]
    have e1 : eval₂ ((mapByAut Z h P).1 : centerSubalgebraSupAdjoin X.C₁ a →+* Ω) (mapByAut Z h P).2 (q.coeff d) =
        (h : Ω →+* Ω) (eval₂ (P.1 : centerSubalgebraSupAdjoin X.C₁ a →+* Ω) P.2 (q.coeff d)) := by
      rw [MvPolynomial.eval₂_comp_left, eH, e2]
    have e3 : eval₂ (eval₂Hom ((mapByAut Z h P).1 : centerSubalgebraSupAdjoin X.C₁ a →+* Ω) (mapByAut Z h P).2)
        (fun i => h (s i) * (mapByAut Z h P).2 0) q =
        (h : Ω →+* Ω) (eval₂ (eval₂Hom (P.1 : centerSubalgebraSupAdjoin X.C₁ a →+* Ω) P.2) (fun i => s i * P.2 0) q) := by
      rw [MvPolynomial.eval₂_comp_left, eR]
      congr 1
      funext i; simp [e2]
    rw [e1, e3]
    exact (hi _).trans_le ((h3 q d).trans (hi _).symm.le)

end FamilyEquivariance
end StableToricRefinement
end Desingularization.LogResolution.PushedBall

end AutomorphismEqualizerSubalgebra
