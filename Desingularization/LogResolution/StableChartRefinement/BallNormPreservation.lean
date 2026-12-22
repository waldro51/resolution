module

public import Desingularization.LogResolution.StableChartRefinement.FamilyMapsUnitBalls
public import Desingularization.LogResolution.StableChartRefinement.FamilyPreservingPointsAndBalls
public import Desingularization.LogResolution.StableChartRefinement.GaussTupleExtensionBounds
public import Desingularization.LogResolution.StableChartRefinement.LogNormalizer
public import Desingularization.LogResolution.StableChartRefinement.NormLtOneIdeal
public import Desingularization.LogResolution.StableChartRefinement.FamilyMapsUnitBallsOfHenselization
public import Desingularization.LogResolution.StableChartRefinement.FamilySolvability
public import Desingularization.LogResolution.StableChartRefinement.GaussTupleGenericity
public import Desingularization.LogResolution.StableChartRefinement.MapPointByAutomorphism
public import Desingularization.LogResolution.StableChartRefinement.FamilyOfDynamics
public import Desingularization.LogResolution.StableChartRefinement.VariablesInHenselization

@[expose] public section

section FamilyOfDynamicsOfSolvable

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
variable [Desingularization.LogResolution.IsPerfectPrimeField k]

theorem isCentredPoint_comp_isometry {S : Subalgebra k Ω} {r : ℕ} {x : Fin r → Ω} {π : S →ₐ[k] Ω} (h : IsCentredPoint S x π)
    (j : Ω ≃ₐ[k] Ω) (hj : ∀ z, ‖j z‖ = ‖z‖) : IsCentredPoint S x ((j : Ω →ₐ[k] Ω).comp π) := by
  refine ⟨fun f => ?_, fun i f hf => ?_⟩
  · rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hj]
    exact h.1 f
  · rw [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hj]
    exact h.2 i f hf

theorem isConjugateOfIdentity_mapByFamily (hP1 : ExistsProductChart k Ω) (hLF : ChartHenselizationClosed k Ω (normValuation Ω)) (Z : GaussExtension Y)
    (hGa : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1) (t : Fin n) (g : Ω ≃ₐ[k] Ω) (hG : IsIsometricExtensionOfFamily Z t g)
    (P : ChartDynamics.Point Z) (hP : ChartDynamics.IsConjugateOfIdentity Z P) (hl : P.1 ∈ X.Lev 6) :
    ChartDynamics.IsConjugateOfIdentity Z (mapByFamily Z true t P) ∧ ChartDynamics.IsConjugateOfIdentity Z (mapByFamily Z false t P) := by
  obtain ⟨hi, hg, hu, hb⟩ := hG
  have fixv := apply_variables_eq_of_fixes_gaussVars Z g hu hb
  have hK : ∀ f ∈ X.C₁.R, f ∈ K := mem_of_mem_centerRing X.C₁
  have hGK : IsGaussTuple (normValuation Ω) K.val a 1 := isGaussTuple_mono (le_sup_left.trans le_sup_left) hGa
  obtain ⟨S₂, hS₂', hRa2, hpt, -, -⟩ := exists_localHenselization_subalgebra_identityPoint (X := X) hP1 hLF hGK
  obtain ⟨j, hj, hja, hj1, hj2⟩ := hP
  have hl1 := mem_pointLevel_one_of_mem_pointLevel_six hl
  have ga : ∀ i, g (a i) = a i := fun i => by
    rw [hg _ ((le_sup_right : adjoin k (Set.range a) ≤ adjoinTuple K a) (subset_adjoin k _ ⟨i, rfl⟩)), (FF t).apply_param_eq]
  have hπ := isCentredPoint_comp_isometry hpt j hj
  have hPe : ((j : Ω →ₐ[k] Ω).comp S₂.val).comp (Subalgebra.inclusion hRa2) = P.1 := AlgHom.ext fun f => by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, Subalgebra.val_apply, Subalgebra.coe_inclusion, hj1 f,
      AlgEquiv.coe_toAlgHom]
  have key : ∀ bb : Bool, ∀ h : Ω ≃ₐ[k] Ω, (∀ z, ‖h z‖ = ‖z‖) →
      (∀ f ∈ X.C₁.R, h f = (if bb then (FF t).g else (FF t).g.symm) f) →
      (∀ i, h (a i) = a i) → (∀ i, h (ChartDynamics.allGaussVars Z i) = ChartDynamics.allGaussVars Z i) → ChartDynamics.IsConjugateOfIdentity Z (mapByFamily Z bb t P) := by
    intro bb h hhi hh ha hv
    have eq : X.mφ bb t P.1 = ((h.trans j : Ω ≃ₐ[k] Ω) : Ω →ₐ[k] Ω).comp (centerSubalgebraSupAdjoin X.C₁ a).val := by
      refine centerSubalgebraAdjoin_ext_of_apply_eq X.C₁ a _ _ (fun f hf => ?_) (fun i f hf => ?_)
      · have hm : (if bb then (FF t).g else (FF t).g.symm) f ∈ S₂ := by
          rw [← SetLike.mem_coe, hS₂']
          cases bb
          · exact (X.g_mem t f hf).2
          · exact (X.g_mem t f hf).1
        have := X.mφ_eq S₂ hRa2 hS₂' _ hπ bb t f ⟨_, hm⟩ rfl
        rw [hPe] at this
        rw [this, AlgHom.comp_apply, AlgHom.comp_apply, Subalgebra.val_apply, Subalgebra.val_apply,
          AlgEquiv.coe_toAlgHom, AlgEquiv.coe_toAlgHom, AlgEquiv.trans_apply, hh f hf]
      · rw [(X.moves_apply_eq_of_mem_pointLevel_one _ hl1 i f hf).2.1 bb t, AlgHom.comp_apply, Subalgebra.val_apply, AlgEquiv.coe_toAlgHom,
          AlgEquiv.trans_apply, hj1 f, hf, ha]
    refine ⟨h.trans j, fun z => by rw [AlgEquiv.trans_apply, hj, hhi], fun i => by
      rw [AlgEquiv.trans_apply, ha, hja], fun f => ?_, fun i => ?_⟩
    · show X.mφ bb t P.1 f = _
      rw [eq, AlgHom.comp_apply, Subalgebra.val_apply, AlgEquiv.coe_toAlgHom]
    · show P.2 i = _
      rw [hj2 i, AlgEquiv.trans_apply, hv i]
  have hi' : ∀ y, ‖g.symm y‖ = ‖y‖ := fun y => by
    have := hi (g.symm y)
    rw [AlgEquiv.apply_symm_apply] at this
    exact this.symm
  exact ⟨key true g hi (fun f hf => hg f ((le_sup_left : K ≤ adjoinTuple K a) (hK f hf))) ga fixv,
    key false g.symm hi' (fun f hf => symm_eq_automorphismFamily_symm (FF t) g hi hg f (hK f hf))
      (fun i => (AlgEquiv.symm_apply_eq _).mpr (ga i).symm)
      (fun i => (AlgEquiv.symm_apply_eq _).mpr (fixv i).symm)⟩

theorem existsFamilyOfDynamics_of_familySolvable (hP1 : ExistsProductChart k Ω) (hLF : ChartHenselizationClosed k Ω (normValuation Ω)) (hS : FamilySolvable (X := X) (Y := Y))
    (hE : FamilyPreservesPointsAndBalls (X := X) (Y := Y)) : ExistsFamilyOfDynamics (X := X) (Y := Y) := by
  intro Z D J R₀ A₀ hH t ht g hG
  obtain ⟨hLev, hΘ, -, hCl, hE0, hE1, -, hb1, hsm, -, -, -, -, -, hGa, -⟩ := id hH
  obtain ⟨hs1, hs2⟩ := hS Z D J R₀ A₀ hH t ht g hG
  obtain ⟨he1, hgs⟩ := hE Z D J R₀ A₀ hH t ht g hG
  let F : Desingularization.HenselianFunctions.CompatibleBijection D :=
    { φ := mapByFamily Z true t
      φi := mapByFamily Z false t
      φ_lev := ?_
      φi_φ := ?_
      Psi := fun Q s s' => X.Psi t Q.1 s s'
      close := ?_
      φ_E0 := ?_
      φ_E1 := ?_
      gsφ := ?_
      solve := hs1
      solve_inv := hs2 }
  refine ⟨F, rfl, rfl⟩
  · intro l hl Q hQ
    rw [hLev] at hQ ⊢
    exact ⟨⟨(X.m_lev l hl Q.1 hQ.1).2.1 true t, hQ.2⟩, ⟨(X.m_lev l hl Q.1 hQ.1).2.1 false t, hQ.2⟩⟩
  · intro Q hQ
    rw [hLev] at hQ
    exact ⟨Prod.ext ((X.m_inv Q.1 hQ.1 true).2 t) rfl, Prod.ext ((X.m_inv Q.1 hQ.1 false).2 t) rfl⟩
  · intro Q hQ s hs s' hs' hψ
    rw [hLev] at hQ
    rw [hCl, hΘ]
    exact ⟨X.close_φ Q.1 hQ.1 t s s' ((hsm s).mp hs) ((hsm s').mp hs') hψ, rfl⟩
  · intro P hP
    have hl : P ∈ D.Lev 6 := D.E0_lev P hP
    rw [hLev] at hl
    rw [hE0] at hP ⊢
    exact isConjugateOfIdentity_mapByFamily hP1 hLF Z hGa t g hG P hP hl.1
  · intro Q hQ
    rw [hE1] at hQ ⊢
    exact he1 Q hQ
  · intro Q Q' hQ hQQ
    rw [hE1] at hQ
    rw [hb1] at hQQ ⊢
    exact hgs Q Q' hQ hQQ

end FamilyEquivariance
end StableToricRefinement
end Desingularization.LogResolution.PushedBall

end FamilyOfDynamicsOfSolvable

section FamilyGenericPoints

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
namespace StableToricRefinement
namespace FamilyEquivariance
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (_root_.Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}
variable [Desingularization.LogResolution.IsPerfectPrimeField k]
open Desingularization.LogResolution.LocalMonomialization

omit [Desingularization.LogResolution.IsPerfectPrimeField k] in
theorem mem_field_of_mem_chart_R {K : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) K) {f : Ω}
    (hf : f ∈ C.R) : f ∈ K := by
  obtain ⟨κ, B, hB, hR⟩ := C.aff
  have hf' : f ∈ (C.R : Set Ω) := hf
  rw [hR] at hf'
  obtain ⟨g, hg, h, hh, -, rfl⟩ := hf'
  have hBK : ∀ x ∈ B, x ∈ K := fun x hx => (hB.2.2 x).2 ⟨x, hx, 1, B.one_mem, (div_one x).symm⟩
  exact div_mem (hBK g hg) (hBK h hh)

theorem familyPreservesGenericPoints_of_existsPointOfHenselization (hP1 : ExistsProductChart k Ω) (hLF : ChartHenselizationClosed k Ω (normValuation Ω)) (hQP : ExistsPointOfHenselization (X := X) (Y := Y)) :
    FamilyPreservesGenericPoints (X := X) (Y := Y) := by
  intro Z D J R₀ A₀ hH t ht _g _hg Q hQ
  have hH' := hH
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hGa, -, -, hJ, -⟩ := hH'
  have hGK : IsGaussTuple (normValuation Ω) K.val a 1 :=
    isGaussTuple_mono (le_sup_left.trans le_sup_left) hGa
  obtain ⟨S₂, hS₂, hRa2, -, -, -⟩ := exists_localHenselization_subalgebra_identityPoint (X := X) hP1 hLF hGK
  obtain ⟨ρ, hρc, hρQ, hρa, -⟩ := hQP Z D J R₀ A₀ hH S₂ hS₂
  obtain ⟨g₁, hg₁i, hg₁F, hg₁b, -⟩ := hJ t ht
  simp only [ChartDynamics.IsConjugateOverChartPoint, ChartDynamics.LiesOver, GaussExtension.LiesUnder] at hQ
  obtain ⟨j, hji, hja, ⟨hL1, hL2⟩, hL3⟩ := hQ
  have h12 : X.C₁.R ≤ X.C₂.R := (X.h₂ true).le.1.1
  have h23 : X.C₂.R ≤ X.C₃.R := (X.h₃ true).le.1.1
  let π : S₂ →ₐ[k] Ω := (j : Ω →ₐ[k] Ω).comp ρ
  have hπ : IsCentredPoint S₂ X.C₂.x π := isCentredPoint_comp_isometry hρc j hji
  have hQ1 : Q.1 = π.comp (Subalgebra.inclusion hRa2) := by
    apply centerSubalgebraAdjoin_ext_of_apply_eq X.C₁ a
    · intro f hf
      have hfK : (f : Ω) ∈ K := mem_field_of_mem_chart_R X.C₁ hf
      let fK : adjoinTuple K ![Y.u] := ⟨f, (le_sup_left : K ≤ adjoinTuple K ![Y.u]) hfK⟩
      let fb : adjoinTuple (adjoinTuple K ![Y.u]) Z.b :=
        ⟨f, (le_sup_left : adjoinTuple K ![Y.u] ≤ adjoinTuple (adjoinTuple K ![Y.u]) Z.b) fK.2⟩
      have hQb : Z.Qb fb = Y.Q fK := Z.Qb_Q fK fb rfl
      have hC3 : (fb : Ω) ∈ X.C₃.R := h23 (h12 hf)
      have hR1 : Z.Qb fb ∈ centerSubalgebraSupAdjoin Z.R₁ a :=
        le_centerSubalgebra _ _ ((le_sup_left : Z.R₁.R ≤ Z.R₁.R ⊔ Algebra.adjoin k (Set.range a)) (Z.above fb hC3).1)
      rw [hL1 fb f ⟨_, hR1⟩ hf rfl rfl]
      simp only [AlgHom.comp_apply, Subalgebra.coe_val, π]
      rw [hρQ fK (Subalgebra.inclusion hRa2 f) (h12 hf) rfl, hQb]
    · intro i f hf
      have ha1 : a i ∈ centerSubalgebraSupAdjoin Z.R₁ a :=
        le_centerSubalgebra _ _ ((le_sup_right : Algebra.adjoin k (Set.range a) ≤ Z.R₁.R ⊔ Algebra.adjoin k (Set.range a))
          (Algebra.subset_adjoin ⟨i, rfl⟩))
      rw [hL2 i f ⟨a i, ha1⟩ hf rfl]
      simp only [AlgHom.comp_apply, Subalgebra.coe_val, π]
      rw [hρa i (Subalgebra.inclusion hRa2 f) hf]
  have hQfr : ∀ fK : adjoinTuple K ![Y.u], Y.Q fK ∈ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c) := fun fK =>
    (le_sup_left : Y.Q.fieldRange ≤ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c)) (AlgHom.mem_fieldRange.2 ⟨fK, rfl⟩)
  have hg₁a : ∀ i, g₁ (a i) = a i := by
    intro i
    have hm : a i ∈ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c) := by
      apply (le_sup_right : adjoin k (Set.range (Fin.append a Y.c)) ≤ adjoinTuple Y.Q.fieldRange (Fin.append a Y.c))
      apply IntermediateField.subset_adjoin
      exact ⟨Fin.castAdd _ i, Fin.append_left _ _ _⟩
    rw [hg₁F _ hm]
    have := (Y.FF₁ t).apply_param_eq (Fin.castAdd _ i)
    rwa [Fin.append_left] at this
  have hg₁u : g₁ Y.u = Y.u := by
    let fu : adjoinTuple K ![Y.u] :=
      ⟨Y.u, (le_sup_right : adjoin k (Set.range ![Y.u]) ≤ adjoinTuple K ![Y.u]) (IntermediateField.subset_adjoin _ _ ⟨0, by simp⟩)⟩
    have hfu : Y.Q fu = Y.u := Y.Q_u fu rfl
    rw [← hfu, hg₁F _ (hQfr fu), hfu]
    exact Y.pushedFamilies_apply_gaussVariable_eq.1 t
  have hg₁v : ∀ i, g₁ (ChartDynamics.allGaussVars Z i) = ChartDynamics.allGaussVars Z i := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa [ChartDynamics.allGaussVars] using hg₁u
    · simpa [ChartDynamics.allGaussVars] using hg₁b i
  have key : ∀ (b : Bool) (gb : Ω ≃ₐ[k] Ω), (∀ y, ‖gb y‖ = ‖y‖) → (∀ i, gb (a i) = a i) →
      (∀ i, gb (ChartDynamics.allGaussVars Z i) = ChartDynamics.allGaussVars Z i) →
      (∀ fK : adjoinTuple K ![Y.u], (fK : Ω) ∈ X.C₁.R → ∀ f' : S₂,
        (f' : Ω) = (if b then (FF t).g else (FF t).g.symm) fK → gb (Y.Q fK) = ρ f') →
      ChartDynamics.IsConjugateOverChartPoint Z (mapByFamily Z b t Q) := by
    intro b gb hgi hga hgv hgQ
    simp only [ChartDynamics.IsConjugateOverChartPoint, ChartDynamics.LiesOver, GaussExtension.LiesUnder]
    refine ⟨gb.trans j, fun z => by simp [hji, hgi], fun i => by simp [hga, hja], ⟨?_, ?_⟩, ?_⟩
    · intro f f₀ f₁ hf hf0 hf1
      have hC1 : (f₀ : Ω) ∈ X.C₁.R := hf0 ▸ hf
      have hmem : (if b then (FF t).g else (FF t).g.symm) (f₀ : Ω) ∈ S₂ := by
        have hg := X.g_mem t _ hC1
        show _ ∈ (S₂ : Set Ω)
        rw [hS₂]
        cases b
        · simpa using hg.2
        · simpa using hg.1
      have hfK : (f : Ω) ∈ K := mem_field_of_mem_chart_R X.C₁ hf
      let fK : adjoinTuple K ![Y.u] := ⟨f, (le_sup_left : K ≤ adjoinTuple K ![Y.u]) hfK⟩
      have hQb : Z.Qb f = Y.Q fK := Z.Qb_Q fK f rfl
      show X.mφ b t Q.1 f₀ = _
      rw [hQ1, X.mφ_eq S₂ hRa2 hS₂ π hπ b t f₀ ⟨_, hmem⟩ rfl]
      simp only [AlgHom.comp_apply, Subalgebra.coe_val, AlgEquiv.coe_toAlgHom, AlgEquiv.trans_apply, π]
      rw [hf1, hQb, hgQ fK hf ⟨_, hmem⟩ (by rw [hf0])]
    · intro i f₀ f₁ h0 h1
      show X.mφ b t Q.1 f₀ = _
      have hφa : ((Subalgebra.inclusion hRa2 f₀ : S₂) : Ω) = (if b then (FF t).g else (FF t).g.symm) (f₀ : Ω) := by
        simp only [Subalgebra.coe_inclusion, h0]
        cases b
        · simp only [Bool.false_eq_true, if_false]
          exact ((AlgEquiv.symm_apply_eq _).2 ((FF t).apply_param_eq i).symm).symm
        · simp only [if_true]
          exact ((FF t).apply_param_eq i).symm
      rw [hQ1, X.mφ_eq S₂ hRa2 hS₂ π hπ b t f₀ _ hφa]
      simp only [AlgHom.comp_apply, Subalgebra.coe_val, AlgEquiv.coe_toAlgHom, AlgEquiv.trans_apply, π]
      rw [hρa i _ (by simp [h0]), h1, hga]
    · intro i f hf
      simp only [AlgHom.comp_apply, Subalgebra.coe_val, AlgEquiv.coe_toAlgHom, AlgEquiv.trans_apply]
      rw [hf, hgv]
      have := hL3 i f hf
      simp only [AlgHom.comp_apply, Subalgebra.coe_val, AlgEquiv.coe_toAlgHom] at this
      rw [hf] at this
      exact this
  refine ⟨key true g₁ hg₁i hg₁a hg₁v ?_, key false g₁.symm ?_ ?_ ?_ ?_⟩
  · intro fK hf f' hf'
    rw [hg₁F _ (hQfr fK)]
    exact ((Y.ind S₂ hS₂ ρ hρc hρQ hρa t fK hf f').1 (by simpa using hf'))
  · intro y
    rw [← hg₁i (g₁.symm y), AlgEquiv.apply_symm_apply]
  · intro i
    exact (AlgEquiv.symm_apply_eq g₁).2 (hg₁a i).symm
  · intro i
    exact (AlgEquiv.symm_apply_eq g₁).2 (hg₁v i).symm
  · intro fK hf f' hf'
    rw [symm_eq_automorphismFamily_symm (Y.FF₁ t) g₁ hg₁i hg₁F (Y.Q fK) (AlgHom.mem_fieldRange.2 ⟨fK, rfl⟩)]
    exact ((Y.ind S₂ hS₂ ρ hρc hρQ hρa t fK hf f').2 (by simpa using hf'))

end FamilyEquivariance
end StableToricRefinement
end Desingularization.LogResolution.PushedBall

end FamilyGenericPoints

section PointOnChartRing

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace StableToricRefinement
namespace FamilyEquivariance
namespace ChartRingPoint
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}
variable [Desingularization.LogResolution.IsPerfectPrimeField k]

theorem norm_embedding_sub_lt_one [CompleteSpace Ω] (Y : PushedValuationWithFamilies X) (b : centerSubring X.C₃) (f : adjoinTuple K ![Y.u])
    (hf : (f : Ω) = ((b : K) : Ω)) : ‖Y.Q f - f‖ < 1 := by
  have hb4 : ((b : K) : Ω) ∈ X.C₄.R := X.h₄.le.1.1 b.2
  set σ : Fin X.e → Ω := fun i => ((X.ν₄ : K) : Ω) * (Y.s' i / Y.u) with hσ
  have hadm : Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (centerSubring X.C₄) X.e) (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (centerSubring X.C₄)) σ) := by
    refine PointExtension.isAdmissible_evalPoint_of_norm_le_one (v := Desingularization.restrict (normValuation Ω) K) (centerSubring X.C₄) _ (fun r => ⟨?_, fun hr => ?_⟩) σ (MonomialElements.norm_fourthScale_mul_scaledParams_div_le_one Y)
    · have h0 := MonomialElements.nnnorm_le_one_of_mem_centerRing X.C₄ r.2
      show ‖((r : K) : Ω)‖ ≤ 1
      exact_mod_cast h0
    · exact hr
  have h := (IsPresentedFunction.norm_sub_lt_one_and_norm_le_one (X.h₄.hf b ⟨b, hb4⟩ rfl) _ hadm).1
  have e : Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (centerSubring X.C₄)) σ (MvPolynomial.C ⟨b, hb4⟩) = ((b : K) : Ω) := by
    simp [Desingularization.HenselianFunctions.evalPoint, restrictPoint]
  rw [e] at h
  rw [Y.Q_eq b f hf, hf]
  exact h

theorem mem_adjoinTuple_gaussVariable_of_mem_secondChart (Y : PushedValuationWithFamilies X) {f : Ω} (hf : f ∈ X.C₂.R) : f ∈ adjoinTuple K ![Y.u] :=
  (le_sup_left : K ≤ adjoinTuple K ![Y.u]) (MonomialElements.mem_of_mem_centerRing X.C₂ hf)

theorem mem_thirdChart_of_mem_secondChart {f : Ω} (hf : f ∈ X.C₂.R) : f ∈ X.C₃.R := (X.h₃ true).le.1.1 hf

noncomputable def pointOnChartRing (Y : PushedValuationWithFamilies X) : X.C₂.R →ₐ[k] Ω where
  toFun f := Y.Q ⟨f, mem_adjoinTuple_gaussVariable_of_mem_secondChart Y f.2⟩
  map_one' := map_one Y.Q
  map_mul' x y := map_mul Y.Q ⟨x, mem_adjoinTuple_gaussVariable_of_mem_secondChart Y x.2⟩ ⟨y, mem_adjoinTuple_gaussVariable_of_mem_secondChart Y y.2⟩
  map_zero' := map_zero Y.Q
  map_add' x y := map_add Y.Q ⟨x, mem_adjoinTuple_gaussVariable_of_mem_secondChart Y x.2⟩ ⟨y, mem_adjoinTuple_gaussVariable_of_mem_secondChart Y y.2⟩
  commutes' c := Y.Q.commutes c

theorem pointOnChartRing_apply (Y : PushedValuationWithFamilies X) (f : X.C₂.R) : pointOnChartRing Y f = Y.Q ⟨f, mem_adjoinTuple_gaussVariable_of_mem_secondChart Y f.2⟩ := rfl

theorem norm_pointOnChartRing_sub_lt_one [CompleteSpace Ω] (Y : PushedValuationWithFamilies X) (f : X.C₂.R) : ‖pointOnChartRing Y f - f‖ < 1 :=
  norm_embedding_sub_lt_one Y ⟨⟨f, MonomialElements.mem_of_mem_centerRing X.C₂ f.2⟩, mem_thirdChart_of_mem_secondChart f.2⟩ ⟨f, mem_adjoinTuple_gaussVariable_of_mem_secondChart Y f.2⟩ rfl

theorem norm_pointOnChartRing_monomialCoords [CompleteSpace Ω] (Y : PushedValuationWithFamilies X) (i : Fin X.C₂.r) (f : X.C₂.R) (hf : (f : Ω) = X.C₂.x i) :
    ‖pointOnChartRing Y f‖ = ‖X.C₂.x i‖ := by
  have hm : X.C₃.IsMonomial (X.C₂.x i) := MonomialElements.isMonomial_of_isDominatedBy (X.h₃ true).le (MonomialElements.isMonomial_monomialCoords X.C₂ i)
  rw [← hf] at hm ⊢
  exact MonomialElements.norm_embedding_eq_of_isMonomial Y ⟨⟨f, MonomialElements.mem_of_mem_centerRing X.C₂ f.2⟩, mem_thirdChart_of_mem_secondChart f.2⟩ hm ⟨f, mem_adjoinTuple_gaussVariable_of_mem_secondChart Y f.2⟩ rfl

end ChartRingPoint
end FamilyEquivariance
end StableToricRefinement
end Desingularization.LogResolution.PushedBall

end PointOnChartRing

section PointOfHenselization

open IntermediateField MvPolynomial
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
variable [Desingularization.LogResolution.IsPerfectPrimeField k]

namespace ChartRingPoint

theorem exists_point_extending_pointOnChartRing [CompleteSpace Ω] (Z : GaussExtension Y) (hGK : IsGaussTuple (normValuation Ω) K.val a 1) :
    ∃ ρ₀ : centerSubalgebraSupAdjoin X.C₂ a →ₐ[k] Ω, (∀ f : X.C₂.R, ρ₀ (Subalgebra.inclusion (MonomialElements.centerRing_le_centerSubalgebraAdjoin X.C₂ a) f) = pointOnChartRing Y f) ∧
      (∀ i (f : centerSubalgebraSupAdjoin X.C₂ a), (f : Ω) = a i → ρ₀ f = a i) ∧ IsCentredPoint (centerSubalgebraSupAdjoin X.C₂ a) X.C₂.x ρ₀ ∧
      ∀ f, ρ₀ f ∈ centerSubalgebraSupAdjoin Z.R₁ a := by
  obtain ⟨ρ₀, h1, h2, h3⟩ := CenterNormBounds.exists_extension_to_centerSubalgebraAdjoin X.C₂ hGK (pointOnChartRing Y) (norm_pointOnChartRing_sub_lt_one Y) a (fun i => by simp)
  refine ⟨ρ₀, h1, h2, ⟨fun f => ⟨?_, fun hf => ?_⟩, fun i f hf => ?_⟩, fun f => ?_⟩
  · have e : ρ₀ f = (ρ₀ f - f) + f := by ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h3 f).le (CenterNormBounds.norm_le_one_of_mem_centerSubalgebraAdjoin X.C₂ hGK f f.2))
  · have e : ρ₀ f = (ρ₀ f - f) + f := by ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (h3 f) hf)
  · have hx : X.C₂.x i ∈ X.C₂.R := (X.C₂.x_mem i).1
    have e : f = Subalgebra.inclusion (MonomialElements.centerRing_le_centerSubalgebraAdjoin X.C₂ a) ⟨X.C₂.x i, hx⟩ := Subtype.ext hf
    rw [e, h1]
    exact norm_pointOnChartRing_monomialCoords Y i _ rfl
  · set B' : Subalgebra k Ω := Z.R₁.R ⊔ Algebra.adjoin k (Set.range a) with hB'
    have hB : ∀ g (hg : g ∈ X.C₂.R ⊔ Algebra.adjoin k (Set.range a)), ρ₀ ⟨g, MonomialElements.le_centerSubalgebra _ hg⟩ ∈ B' := by
      intro g hg
      have hle : X.C₂.R ⊔ Algebra.adjoin k (Set.range a) ≤ (B'.comap ρ₀).map (centerSubalgebraSupAdjoin X.C₂ a).val := by
        refine sup_le (fun c hc => ?_) (Algebra.adjoin_le ?_)
        · refine ⟨Subalgebra.inclusion (MonomialElements.centerRing_le_centerSubalgebraAdjoin X.C₂ a) ⟨c, hc⟩, ?_, rfl⟩
          show ρ₀ _ ∈ B'
          rw [h1, pointOnChartRing_apply]
          have hcb : c ∈ adjoinTuple (adjoinTuple K ![Y.u]) Z.b := (le_sup_left : adjoinTuple K ![Y.u] ≤ _) (mem_adjoinTuple_gaussVariable_of_mem_secondChart Y hc)
          rw [← Z.Qb_Q ⟨c, mem_adjoinTuple_gaussVariable_of_mem_secondChart Y hc⟩ ⟨c, hcb⟩ rfl]
          exact (le_sup_left : Z.R₁.R ≤ B') (Z.above ⟨c, hcb⟩ (mem_thirdChart_of_mem_secondChart hc)).1
        · rintro _ ⟨i, rfl⟩
          have haB : a i ∈ centerSubalgebraSupAdjoin X.C₂ a := MonomialElements.le_centerSubalgebra _
            ((le_sup_right : Algebra.adjoin k (Set.range a) ≤ _) (Algebra.subset_adjoin ⟨i, rfl⟩))
          refine ⟨⟨a i, haB⟩, ?_, rfl⟩
          show ρ₀ _ ∈ B'
          rw [h2 i _ rfl]
          exact (le_sup_right : Algebra.adjoin k (Set.range a) ≤ B') (Algebra.subset_adjoin ⟨i, rfl⟩)
      obtain ⟨x, hx, hxg⟩ := hle hg
      have : (⟨g, MonomialElements.le_centerSubalgebra _ hg⟩ : centerSubalgebraSupAdjoin X.C₂ a) = x := Subtype.ext hxg.symm
      rw [this]; exact hx
    have hf2 : (f : Ω) ∈ centerLocalization (normValuation Ω) (X.C₂.R ⊔ Algebra.adjoin k (Set.range a)) := f.2
    obtain ⟨g, hg, h, hh, hh1, hf⟩ := hf2
    let gR : centerSubalgebraSupAdjoin X.C₂ a := ⟨g, MonomialElements.le_centerSubalgebra _ hg⟩
    let hR : centerSubalgebraSupAdjoin X.C₂ a := ⟨h, MonomialElements.le_centerSubalgebra _ hh⟩
    have h0 : h ≠ 0 := by intro e; rw [e, map_zero] at hh1; exact zero_ne_one hh1
    have hfe : f * hR = gR := Subtype.ext (by
      show (f : Ω) * h = g
      rw [hf, div_mul_cancel₀ _ h0])
    have hhn : ‖h‖ = 1 := by
      have h1' : ‖h‖₊ = 1 := hh1
      rw [← coe_nnnorm, h1', NNReal.coe_one]
    have hn : ‖ρ₀ hR‖ = 1 := by
      rw [← hhn]; exact PointExtension.norm_eq_of_norm_sub_lt (by rw [hhn]; exact h3 hR)
    have hnn : normValuation Ω (ρ₀ hR) = 1 := by
      show ‖ρ₀ hR‖₊ = 1
      exact NNReal.eq (by rw [coe_nnnorm, hn, NNReal.coe_one])
    have hρ0 : ρ₀ hR ≠ 0 := by intro e; rw [e, norm_zero] at hn; exact zero_ne_one hn
    have e : ρ₀ f = ρ₀ gR / ρ₀ hR := by rw [eq_div_iff hρ0, ← map_mul, hfe]
    show ρ₀ f ∈ centerLocalization (normValuation Ω) B'
    exact ⟨ρ₀ gR, hB g hg, ρ₀ hR, hB h hh, hnn, e⟩

end ChartRingPoint

theorem existsPointOfHenselization (hP1 : ExistsProductChart k Ω) (hPointsExtend : PointsExtendToHenselization k Ω) (hHF : HenselianFunctionValuesMemHenselization k Ω) : ExistsPointOfHenselization (X := X) (Y := Y) := by
  intro Z D J R₀ A₀ hH S₂ hS₂
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hCS, -, -, hGa, -⟩ := id hH
  have : CompleteSpace Ω := hCS
  have hGK : IsGaussTuple (normValuation Ω) K.val a 1 := isGaussTuple_mono (le_sup_left.trans le_sup_left) hGa
  obtain ⟨ρ₀, h1, h2, hpt, hval⟩ := ChartRingPoint.exists_point_extending_pointOnChartRing Z hGK
  obtain ⟨C', hC', -, hG', -⟩ := hP1 K X.C₂ N a hGK
  have hle : C'.R ≤ S₂ := fun f hf => by
    rw [← SetLike.mem_coe, hS₂]; rw [hC'] at hf; exact mem_localHenselization_of_mem _ _ (fun c hc => le_centerSubalgebra _ _ ((le_sup_left : X.C₂.R ≤ _) (mem_centerRing_of_isCenterOfFiniteType X.secondChart_isCenterOfFiniteType c hc))) f hf
  have hS₂' : (S₂ : Set Ω) = localHenselization κg (normValuation Ω) C'.R := by rw [hC', hS₂]
  let π : C'.R →ₐ[k] Ω := ρ₀.comp (Subalgebra.inclusion hC'.le)
  have hπ : IsCentredPoint C'.R ![] π := ⟨fun f => hpt.1 (Subalgebra.inclusion hC'.le f), fun i => Fin.elim0 i⟩
  obtain ⟨hex, -, hrep⟩ := hPointsExtend _ (adjoinTuple K a) C' (hG' _ X.secondChart_isCenterOfFiniteType) (isFull_adjoinTuple X.vff.1.1 X.full hGK) S₂ hle hS₂'
  obtain ⟨ρ, ⟨hρpt, hρe⟩, -⟩ := hex π hπ
  have key : ∀ (f : S₂) (hf : (f : Ω) ∈ centerSubalgebraSupAdjoin X.C₂ a), ρ f = ρ₀ ⟨f, hf⟩ := by
    intro f hf
    have hf' : (f : Ω) ∈ C'.R := by rw [hC']; exact hf
    have e : ρ (Subalgebra.inclusion hle ⟨f, hf'⟩) = ρ₀ (Subalgebra.inclusion hC'.le ⟨f, hf'⟩) := by
      rw [← AlgHom.comp_apply, hρe]; rfl
    have e1 : Subalgebra.inclusion hle ⟨f, hf'⟩ = f := Subtype.ext rfl
    have e2 : Subalgebra.inclusion hC'.le ⟨f, hf'⟩ = ⟨f, hf⟩ := Subtype.ext rfl
    rw [e1, e2] at e; exact e
  have hRa : ∀ c ∈ X.C₂.R, c ∈ centerSubalgebraSupAdjoin X.C₂ a := fun c hc => MonomialElements.centerRing_le_centerSubalgebraAdjoin X.C₂ a hc
  refine ⟨ρ, ⟨fun f => hρpt.1 f, fun i f hf => ?_⟩, fun f f' hf hff' => ?_, fun i f' hf' => ?_, fun f => ?_⟩
  · have hm : (f : Ω) ∈ centerSubalgebraSupAdjoin X.C₂ a := by rw [hf]; exact hRa _ (X.C₂.x_mem i).1
    rw [key f hm]; exact hpt.2 i _ hf
  · have hm : (f' : Ω) ∈ centerSubalgebraSupAdjoin X.C₂ a := by rw [← hff']; exact hRa _ hf
    rw [key f' hm]
    have e : (⟨f', hm⟩ : centerSubalgebraSupAdjoin X.C₂ a) = Subalgebra.inclusion (MonomialElements.centerRing_le_centerSubalgebraAdjoin X.C₂ a) ⟨f, hf⟩ :=
      Subtype.ext hff'.symm
    rw [e, h1, ChartRingPoint.pointOnChartRing_apply]
  · have hm : (f' : Ω) ∈ centerSubalgebraSupAdjoin X.C₂ a := by
      rw [hf']
      exact MonomialElements.le_centerSubalgebra _ ((le_sup_right : Algebra.adjoin k (Set.range a) ≤ _) (Algebra.subset_adjoin ⟨i, rfl⟩))
    rw [key f' hm]; exact h2 i _ hf'
  · obtain ⟨F, z₀, -, hF, hFv⟩ := hrep f
    rw [← hFv ρ hρpt, hρe]
    obtain ⟨C'', hC'', -, hG'', -⟩ := hP1 Z.Qb.fieldRange Z.R₁ N a (MonomialElements.isGaussTuple_extendedPoint_fieldRange Z)
    have hvals : ∀ z : C'.R, (π : C'.R →+* Ω) z ∈ localHenselization Y.pushedGround (normValuation Ω) C''.R := fun z => by
      rw [hC'']; exact mem_localHenselization_of_mem _ _ (fun c hc => le_centerSubalgebra _ _ ((le_sup_left : Z.R₁.R ≤ _) (mem_centerRing_of_isCenterOfFiniteType Z.chart_isCenterOfFiniteType c hc))) _ (hval _)
    have hI : ∀ z ∈ Ideal.span {f : C'.R | ‖(f : Ω)‖ < 1}, ‖(π : C'.R →+* Ω) z‖ < 1 :=
      fun z hz => (NormValuationIdeal.isAdmissible_of_norm_le_one (π : C'.R →+* Ω) (fun f => (hpt.1 (Subalgebra.inclusion hC'.le f)).1)
        (fun f hf => (hpt.1 (Subalgebra.inclusion hC'.le f)).2 hf)).2 z hz
    have hπκ : ∀ (c : C'.R) (hc : (c : Ω) ∈ κg),
        (π : C'.R →+* Ω) c = Y.Q ⟨c, (le_sup_left : K ≤ _) (X.mem_of_mem_ground _ hc)⟩ := fun c hc => by
      have e : Subalgebra.inclusion hC'.le c =
          Subalgebra.inclusion (MonomialElements.centerRing_le_centerSubalgebraAdjoin X.C₂ a) ⟨c, mem_centerRing_of_isCenterOfFiniteType X.secondChart_isCenterOfFiniteType _ hc⟩ := Subtype.ext rfl
      show ρ₀ (Subalgebra.inclusion hC'.le c) = _
      rw [e, h1, ChartRingPoint.pointOnChartRing_apply]
    have := (hHF _ (adjoinTuple Z.Qb.fieldRange a) C'' (hG'' _ Z.chart_isCenterOfFiniteType) C'.R _ _ F z₀ (π : C'.R →+* Ω) hF hvals hI fun _ =>
      ⟨((π : C'.R →+* Ω).comp (groundSubalgebra κg C'.R).subtype).codRestrict Y.pushedGround fun c => ⟨_, c.2, (hπκ c c.2).symm⟩,
        by
          rintro ⟨_, c, hc, rfl⟩
          exact ⟨⟨⟨c, mem_centerRing_of_isCenterOfFiniteType (hG' _ X.secondChart_isCenterOfFiniteType) _ hc⟩, hc⟩, Subtype.ext (hπκ ⟨c, mem_centerRing_of_isCenterOfFiniteType (hG' _ X.secondChart_isCenterOfFiniteType) _ hc⟩ hc)⟩,
        0, one_pos, fun c => by
          show ‖(π : C'.R →+* Ω) c - (π : C'.R →+* Ω) c‖ ≤ 0
          rw [sub_self, norm_zero]⟩).1
    rwa [hC''] at this

end FamilyEquivariance
end StableToricRefinement
end Desingularization.LogResolution.PushedBall

end PointOfHenselization

section DiscEquivariance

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
variable [Desingularization.LogResolution.IsPerfectPrimeField k]

theorem extendsToLargerChartRing_of_mem_disc (hLF : ChartHenselizationClosed k Ω (normValuation Ω)) (Z : GaussExtension Y) (D : Desingularization.HenselianFunctions.TranslationDynamics (ChartDynamics.Point Z) (Fin X.e → Ω)) (J : Set (Fin n))
    (R₀ : ValuationChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) (A₀ : Subalgebra k Ω) (hH : StabilityHypotheses Z D J R₀ A₀)
    (R : ChartDynamics.Point Z) (hR : R ∈ D.disc (ChartDynamics.identityPoint Z) (Y.s' / fun _ => Y.u)) : AutomorphismAction.ExtendsToLargerChartRing X R.1 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hGa, -, -, -, -, ⟨hG₀, hBI⟩, -, -, hMo, hC2⟩ := id hH
  obtain ⟨⟨S₀, hS₀, hRS₀, -, -⟩, -⟩ := hLF _ _ R₀ hG₀
  obtain ⟨π₀, hπ₀, h1, h2, -⟩ := (hBI S₀ hS₀ R).mp hR
  have hGK : IsGaussTuple (normValuation Ω) K.val a 1 := isGaussTuple_mono (le_sup_left.trans le_sup_left) hGa
  have hC2S : X.C₂.R ≤ S₀ := fun f hf => hRS₀ (hC2 hf)
  let P : X.C₂.R →ₐ[k] Ω := π₀.comp (Subalgebra.inclusion hC2S)
  have hPapp : ∀ (f : X.C₂.R) (z : S₀), (z : Ω) = f → P f = π₀ z := fun f z hz => by
    rw [AlgHom.comp_apply]; congr 1; exact Subtype.ext ((Subalgebra.coe_inclusion _ _).trans hz.symm)
  have hP : ∀ f : X.C₂.R, ‖P f - f‖ < 1 := fun f => by
    rw [hPapp f ⟨f, hC2S f.2⟩ rfl]; exact norm_lt_one_of_normValuation_lt_one (hπ₀.normValuation_sub_lt_one ⟨f, hC2S f.2⟩)
  have hRa1 : ∀ i, a i ∈ centerSubalgebraSupAdjoin X.C₁ a := fun i => MonomialElements.le_centerSubalgebra _
    ((le_sup_right : Algebra.adjoin k (Set.range a) ≤ X.C₁.R ⊔ Algebra.adjoin k (Set.range a))
      (Algebra.subset_adjoin ⟨i, rfl⟩))
  let v : Fin N → Ω := fun i => R.1 ⟨a i, hRa1 i⟩
  have hv : ∀ i, ‖v i - a i‖ < 1 := fun i => h2 i ⟨a i, hRa1 i⟩ rfl
  obtain ⟨π₂, hπC, hπa, hπn⟩ := CenterNormBounds.exists_extension_to_centerSubalgebraAdjoin X.C₂ hGK P hP v hv
  refine ⟨AutomorphismAction.centerSubalgebraAdjoin_first_le_second X, π₂, ⟨fun f => ⟨?_, fun hf => ?_⟩, fun i f hf => ?_⟩, ?_⟩
  · have e : π₂ f = (π₂ f - f) + f := by ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hπn f).le (CenterNormBounds.norm_le_one_of_mem_centerSubalgebraAdjoin X.C₂ hGK f f.2))
  · have e : π₂ f = (π₂ f - f) + f := by ring
    rw [e]; exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (hπn f) hf)
  · have hx : X.C₂.x i ∈ X.C₂.R := (X.C₂.x_mem i).1
    have ef : f = Subalgebra.inclusion (MonomialElements.centerRing_le_centerSubalgebraAdjoin X.C₂ a) ⟨X.C₂.x i, hx⟩ :=
      Subtype.ext (hf.trans
        (Subalgebra.coe_inclusion (MonomialElements.centerRing_le_centerSubalgebraAdjoin X.C₂ a) (⟨X.C₂.x i, hx⟩ : X.C₂.R)).symm)
    rw [ef, hπC, hPapp _ ⟨X.C₂.x i, hRS₀ (hC2 hx)⟩ rfl]
    exact norm_eq_of_normValuation_eq (normValuation_map_monomial_of_isInUnitBall R₀ S₀ hRS₀ π₀ hπ₀ ⟨X.C₂.x i, hRS₀ (hC2 hx)⟩ (hMo i))
  · refine centerSubalgebraAdjoin_ext_of_apply_eq X.C₁ a _ _ (fun f hf => ?_) (fun i f hf => ?_)
    · rw [AlgHom.comp_apply]
      have ef : Subalgebra.inclusion (AutomorphismAction.centerSubalgebraAdjoin_first_le_second X) f =
          Subalgebra.inclusion (MonomialElements.centerRing_le_centerSubalgebraAdjoin X.C₂ a) ⟨f, AutomorphismAction.firstChart_centerRing_le_secondChart X hf⟩ :=
        Subtype.ext (by rw [Subalgebra.coe_inclusion, Subalgebra.coe_inclusion])
      rw [ef, hπC, hPapp _ ⟨f, hRS₀ (hC2 (AutomorphismAction.firstChart_centerRing_le_secondChart X hf))⟩ rfl]
      exact h1 f ⟨f, hRS₀ (hC2 (AutomorphismAction.firstChart_centerRing_le_secondChart X hf))⟩ rfl
    · rw [AlgHom.comp_apply, hπa i _ ((Subalgebra.coe_inclusion _ _).trans hf)]
      show R.1 f = R.1 ⟨a i, hRa1 i⟩
      congr 1; exact Subtype.ext hf

theorem extendsToLargerChartRing_identityPoint (Z : GaussExtension Y) (hGK : IsGaussTuple (normValuation Ω) K.val a 1) : AutomorphismAction.ExtendsToLargerChartRing X (ChartDynamics.identityPoint Z).1 := by
  refine ⟨AutomorphismAction.centerSubalgebraAdjoin_first_le_second X, (centerSubalgebraSupAdjoin X.C₂ a).val, ⟨fun f => ⟨CenterNormBounds.norm_le_one_of_mem_centerSubalgebraAdjoin X.C₂ hGK f f.2, id⟩,
    fun i f hf => by rw [Subalgebra.coe_val, hf]⟩, ?_⟩
  exact AlgHom.ext fun x => by
    show (centerSubalgebraSupAdjoin X.C₁ a).val x = _
    rw [AlgHom.comp_apply, Subalgebra.val_apply, Subalgebra.val_apply, Subalgebra.coe_inclusion]

theorem disc_equivariant (_hP1 : ExistsProductChart k Ω) (hLF : ChartHenselizationClosed k Ω (normValuation Ω)) (hGI : IsGenericAtIdentity (X := X) (Y := Y)) :
    DomainEquivariant (X := X) (Y := Y) := by
  intro Z D J R₀ A₀ hH h hi ha s hs P' hP'
  obtain ⟨hLev, hTh, -, -, hE0, -, hGen, hB1, hSm, -, -, hCS, hAC, -, hGa, -⟩ := id hH
  have : CompleteSpace Ω := hCS
  have : IsAlgClosed Ω := hAC
  have hGK : IsGaussTuple (normValuation Ω) K.val a 1 := isGaussTuple_mono (le_sup_left.trans le_sup_left) hGa
  have hi' : ∀ y, ‖h.symm y‖ = ‖y‖ := fun y => by
    have := hi (h.symm y); rw [AlgEquiv.apply_symm_apply] at this; exact this.symm
  have hE : D.E0 (ChartDynamics.identityPoint Z) := by
    rw [hE0]; exact ⟨AlgEquiv.refl, fun z => rfl, fun i => rfl, fun f => rfl, fun i => rfl⟩
  have hg : D.Gen (ChartDynamics.identityPoint Z) s := by rw [hGen]; exact hs
  have hsD : s ∈ D.small := D.gen_small _ _ hg
  have hsm : ∀ i, ‖s i‖₊ ≤ X.ρ := (hSm s).1 hsD
  have hsm' : ∀ i, ‖h (s i)‖₊ ≤ X.ρ := fun i => by
    have : ‖h (s i)‖₊ = ‖s i‖₊ := NNReal.eq (hi _)
    rw [this]; exact hsm i
  have hsD' : (fun i => h (s i)) ∈ D.small := (hSm _).2 hsm'
  have eqTh : ∀ Q : ChartDynamics.Point Z, AutomorphismAction.ExtendsToLargerChartRing X Q.1 →
      D.Θ (fun i => h (s i)) (mapByAut Z h Q) = mapByAut Z h (D.Θ s Q) := by
    intro Q hQ
    rw [hTh]
    exact Prod.ext (AutomorphismAction.comp_letterMove h hi Q.1 hQ true s hsm).symm rfl
  obtain ⟨Q'', hQ''b, rfl⟩ := hP'
  have hb : D.b1 (D.Θ (fun i => h (s i)) (mapByAut Z h (ChartDynamics.identityPoint Z))) Q'' := hQ''b
  rw [eqTh _ (extendsToLargerChartRing_identityPoint Z hGK), hB1] at hb
  have hb1 : ChartDynamics.SameChartBall Z (D.Θ s (ChartDynamics.identityPoint Z)) (mapByAut Z h.symm Q'') := by
    have := AutomorphismAction.sameChartBall_mapPointByAut Z h.symm hi' _ _ hb
    rw [show AutomorphismAction.mapPointByAut Z h.symm (mapByAut Z h (D.Θ s (ChartDynamics.identityPoint Z))) = D.Θ s (ChartDynamics.identityPoint Z) from
      AutomorphismAction.mapPointByAut_symm_mapPointByAut Z h _] at this
    exact this
  have hb1D : D.b1 (D.Θ s (ChartDynamics.identityPoint Z)) (mapByAut Z h.symm Q'') := by rw [hB1]; exact hb1
  have hE1 : D.E1 (D.Θ s (ChartDynamics.identityPoint Z)) := D.gen_E1 _ _ hE hg
  have hQ'6 : mapByAut Z h.symm Q'' ∈ D.Lev 6 := D.b1_lev _ _ hE1 hb1D
  have hQ'2 : mapByAut Z h.symm Q'' ∈ D.Lev 2 :=
    D.lev_anti _ (D.lev_anti _ (D.lev_anti _ (D.lev_anti _ hQ'6)))
  have hP''D : D.Θi s (mapByAut Z h.symm Q'') ∈ D.disc (ChartDynamics.identityPoint Z) s := ⟨_, hb1D, rfl⟩
  obtain ⟨hDeq, -, -, hD5⟩ := Desingularization.HenselianFunctions.disc_independent_of_param _ _ D
  have hgen' : D.Gen (ChartDynamics.identityPoint Z) (Y.s' / fun _ => Y.u) := by rw [hGen]; exact hGI Z D J R₀ A₀ hH
  have hP''D' : D.Θi s (mapByAut Z h.symm Q'') ∈ D.disc (ChartDynamics.identityPoint Z) (Y.s' / fun _ => Y.u) := by
    rw [← hDeq _ _ _ hE hg hgen']; exact hP''D
  have hP''5 := hD5 _ _ _ hE hg hP''D
  have hFC := extendsToLargerChartRing_of_mem_disc hLF Z D J R₀ A₀ hH _ hP''D'
  have hΘP'' : D.Θ s (D.Θi s (mapByAut Z h.symm Q'')) = mapByAut Z h.symm Q'' := D.Θ_Θi s hsD _ hQ'2
  have hhP2 : mapByAut Z h (D.Θi s (mapByAut Z h.symm Q'')) ∈ D.Lev 2 := by
    rw [hLev] at hP''5 ⊢
    refine ⟨?_, fun i => ?_⟩
    · exact AutomorphismAction.pointLevel_subset_pointLevel_of_le X (by norm_num) (AutomorphismAction.mem_pointLevel_six_of_extendsToLargerChartRing X _ (AutomorphismAction.extendsToLargerChartRing_comp X h hi _ hFC))
    · show ‖h ((D.Θi s (mapByAut Z h.symm Q'')).2 i)‖ = _
      rw [hi]; exact hP''5.2 i
  refine ⟨_, hP''D, ?_⟩
  have e1 : D.Θ (fun i => h (s i)) (mapByAut Z h (D.Θi s (mapByAut Z h.symm Q''))) = Q'' := by
    rw [eqTh _ hFC, hΘP'']; exact AutomorphismAction.mapPointByAut_mapPointByAut_symm Z h Q''
  have := D.Θi_Θ _ hsD' _ hhP2
  rw [e1] at this
  exact this

end FamilyEquivariance
end StableToricRefinement
end Desingularization.LogResolution.PushedBall

end DiscEquivariance

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace StableToricRefinement
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}
variable [Desingularization.LogResolution.IsPerfectPrimeField k]
namespace FamilyEquivariance

theorem preservesBallNormsFamilies_of_conjugatesDomainByAut (hP1 : ExistsProductChart k Ω) (hLF : ChartHenselizationClosed k Ω (normValuation Ω)) (hV : VarsMemHenselization (X := X) (Y := Y))
    (hC : ConjugatesDomainByAut (X := X) (Y := Y)) : PreservesBallNormsFamilies (X := X) (Y := Y) := by
  intro Z D J R₀ A₀ hH S S₀ hS hS₀ t ht g hi hg hu hb
  have hV0 : ∀ i, ChartDynamics.allGaussVars Z i ∈ S₀ := fun i => by
    rw [← SetLike.mem_coe, hS₀]
    exact hV Z D J R₀ A₀ hH i
  have hK : ∀ f ∈ X.C₁.R, f ∈ K := mem_of_mem_centerRing X.C₁
  have fixv : ∀ i, g (ChartDynamics.allGaussVars Z i) = ChartDynamics.allGaussVars Z i := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [ChartDynamics.allGaussVars] using hu
    · simpa [ChartDynamics.allGaussVars] using hb j
  have hi' : ∀ y, ‖g.symm y‖ = ‖y‖ := fun y => by
    have h := hi (g.symm y)
    rw [AlgEquiv.apply_symm_apply] at h
    exact h.symm
  have hCompatibleAut : IsIsometricExtensionOfFamily Z t g := ⟨hi, hg, hu, hb⟩
  refine ⟨preservesBallNorms_of_mapByFamily_eq_mapByAut hP1 hLF Z D J R₀ A₀ hH S S₀ hS hS₀ hV0 t g hi true
      (fun f hf => hg f ((le_sup_left : K ≤ adjoinTuple K a) (hK f hf))) fixv
      (fun P hP => (hC Z D J R₀ A₀ hH t ht g hCompatibleAut P hP).1),
    preservesBallNorms_of_mapByFamily_eq_mapByAut hP1 hLF Z D J R₀ A₀ hH S S₀ hS hS₀ hV0 t g.symm hi' false
      (fun f hf => symm_eq_automorphismFamily_symm (FF t) g hi hg f (hK f hf))
      (fun i => (AlgEquiv.symm_apply_eq _).mpr (fixv i).symm)
      (fun P hP => (hC Z D J R₀ A₀ hH t ht g hCompatibleAut P hP).2)⟩

end FamilyEquivariance

theorem preservesBallNormsFamilies (hP1 : ExistsProductChart k Ω) (hLF : ChartHenselizationClosed k Ω (normValuation Ω)) (hV : VarsMemHenselization (X := X) (Y := Y))
    (hPointsExtend : PointsExtendToHenselization k Ω) (hHF : HenselianFunctionValuesMemHenselization k Ω) (hGS : FamilyEquivariance.AdditiveSystems.SolutionsPreserveGeneric (X := X) (Y := Y)) :
    PreservesBallNormsFamilies (X := X) (Y := Y) :=
  FamilyEquivariance.preservesBallNormsFamilies_of_conjugatesDomainByAut hP1 hLF hV (FamilyEquivariance.conjugatesDomainByAut_of_families hP1 hLF
    (FamilyEquivariance.existsFamilyOfDynamics_of_familySolvable hP1 hLF
      (FamilyEquivariance.familySolvable_of_solutionsPreserveGeneric hP1 hLF hPointsExtend hGS FamilyEquivariance.isGenericAtIdentity
        (FamilyEquivariance.disc_equivariant hP1 hLF FamilyEquivariance.isGenericAtIdentity))
      (FamilyEquivariance.familyPreservesPointsAndBalls_of_familyMapsUnitBalls (FamilyEquivariance.familyPreservesGenericPoints_of_existsPointOfHenselization hP1 hLF (FamilyEquivariance.existsPointOfHenselization hP1 hPointsExtend hHF))
      (FamilyEquivariance.familyMapsUnitBalls_of_existsPointOfHenselization (FamilyEquivariance.existsPointOfHenselization hP1 hPointsExtend hHF)))) FamilyEquivariance.isGenericAtIdentity
    (FamilyEquivariance.disc_equivariant hP1 hLF FamilyEquivariance.isGenericAtIdentity))

end StableToricRefinement
end Desingularization.LogResolution.PushedBall
