module

public import Desingularization.LogResolution.StableChartRefinement.MapPointByAutomorphism
public import Desingularization.LogResolution.StableChartRefinement.PresentedFunction
public import Desingularization.LogResolution.StableChartRefinement.ExtendedPointFieldRange
public import Desingularization.LogResolution.StableChartRefinement.VariablesInHenselization
public import Desingularization.LogResolution.StableChartRefinement.GaussTuplePermutation

@[expose] public section

section CenterSubalgebraAdjoin

section MapPointByAutomorphismDisc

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

theorem mapPointByAut_thetaMap [CompleteSpace Ω] [IsAlgClosed Ω] (Z : GaussExtension Y) (j : Ω ≃ₐ[k] Ω) (hj : ∀ z, ‖j z‖ = ‖z‖)
    (b : Bool) (s : Fin X.e → Ω) (hs : ∀ i, ‖s i‖₊ ≤ X.ρ) (hjs : ∀ i, j (s i) = s i) (P : ChartDynamics.Point Z)
    (hP : ExtendsToLargerChartRing X P.1) : mapPointByAut Z j (ChartDynamics.thetaMap Z b s P) = ChartDynamics.thetaMap Z b s (mapPointByAut Z j P) := by
  have e := comp_letterMove j hj P.1 hP b s hs
  have hs' : (fun i => j (s i)) = s := funext hjs
  rw [hs'] at e
  simp only [mapPointByAut, ChartDynamics.thetaMap]
  rw [e]

theorem mapPointByAut_symm_mem_disc_of_mem [CompleteSpace Ω] [IsAlgClosed Ω] (Z : GaussExtension Y) (D : Desingularization.HenselianFunctions.TranslationDynamics (ChartDynamics.Point Z) (Fin X.e → Ω))
    (hL : D.Lev = ChartDynamics.levelSet Z) (hT : D.Θ = ChartDynamics.thetaMap Z true) (hTi : D.Θi = ChartDynamics.thetaMap Z false) (hE : D.E1 = ChartDynamics.IsConjugateOverChartPoint Z)
    (hb : D.b1 = ChartDynamics.SameChartBall Z) (j : Ω ≃ₐ[k] Ω) (hj : ∀ z, ‖j z‖ = ‖z‖)
    (s : Fin X.e → Ω) (hs : ∀ i, ‖s i‖₊ ≤ X.ρ) (hjs : ∀ i, j (s i) = s i) (P P' : ChartDynamics.Point Z)
    (hP : ExtendsToLargerChartRing X P.1) (hP' : ExtendsToLargerChartRing X P'.1) (hE1 : ChartDynamics.IsConjugateOverChartPoint Z (ChartDynamics.thetaMap Z true s (mapPointByAut Z j P)))
    (hD : P' ∈ D.disc (mapPointByAut Z j P) s) : mapPointByAut Z j.symm P' ∈ D.disc P s := by
  have hjs' : ∀ i, j.symm (s i) = s i := fun i => by
    rw [AlgEquiv.symm_apply_eq]; exact (hjs i).symm
  have hj' : ∀ z, ‖j.symm z‖ = ‖z‖ := fun z => by
    rw [← hj (j.symm z), AlgEquiv.apply_symm_apply]
  simp only [Desingularization.HenselianFunctions.TranslationDynamics.disc, hT, hTi, hb, Set.mem_image, Set.mem_setOf_eq] at hD ⊢
  obtain ⟨Q, hQ, rfl⟩ := hD
  have hQ6 : Q ∈ D.Lev 6 := D.b1_lev _ Q (hE ▸ hE1) (hb ▸ hQ)
  rw [hL] at hQ6
  have hQ2 : Q.1 ∈ X.Lev 2 := pointLevel_subset_pointLevel_of_le X (by norm_num) hQ6.1
  have hjP : ExtendsToLargerChartRing X (mapPointByAut Z j P).1 := extendsToLargerChartRing_comp X j hj P.1 hP
  refine ⟨mapPointByAut Z j.symm Q, ?_, ?_⟩
  · have h1 := sameChartBall_mapPointByAut Z j.symm hj' _ _ hQ
    rwa [mapPointByAut_thetaMap Z j.symm hj' true s hs hjs' _ hjP, mapPointByAut_symm_mapPointByAut] at h1
  · have hP'' : ExtendsToLargerChartRing X (mapPointByAut Z j.symm (ChartDynamics.thetaMap Z false s Q)).1 :=
      extendsToLargerChartRing_comp X j.symm hj' _ hP'
    have hTQ : ChartDynamics.thetaMap Z true s (ChartDynamics.thetaMap Z false s Q) = Q := by
      have hm := (X.m_inv Q.1 hQ2 false).1 s hs
      simp only [Bool.not_false] at hm
      exact Prod.ext hm rfl
    have e1 := mapPointByAut_thetaMap Z j.symm hj' true s hs hjs' _ hP'
    rw [hTQ] at e1
    rw [e1]
    have hL2 : (mapPointByAut Z j.symm (ChartDynamics.thetaMap Z false s Q)).1 ∈ X.Lev 2 :=
      pointLevel_subset_pointLevel_of_le X (by norm_num) (mem_pointLevel_six_of_extendsToLargerChartRing X _ hP'')
    have hm := (X.m_inv _ hL2 true).1 s hs
    simp only [Bool.not_true] at hm
    exact Prod.ext hm rfl

end
end AutomorphismAction
end StableToricRefinement
end Desingularization.LogResolution.PushedBall

end MapPointByAutomorphismDisc

section CenterSubalgebraAdjoin

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace StableToricRefinement
namespace AutomorphismAction
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem centerSubalgebra_algHom_ext (B : Subalgebra k Ω) (φ ψ : centerSubalgebra (normValuation Ω) B →ₐ[k] Ω)
    (hB : ∀ f (hf : f ∈ B), φ ⟨f, le_centerSubalgebra B hf⟩ = ψ ⟨f, le_centerSubalgebra B hf⟩) : φ = ψ := by
  ext ⟨x, hx⟩
  obtain ⟨g, hg, h, hh, h1, rfl⟩ := hx
  have h0 : h ≠ 0 := by rintro rfl; simp at h1
  let G : centerSubalgebra (normValuation Ω) B := ⟨g, le_centerSubalgebra B hg⟩
  let H : centerSubalgebra (normValuation Ω) B := ⟨h, le_centerSubalgebra B hh⟩
  let Hi : centerSubalgebra (normValuation Ω) B := ⟨h⁻¹, ⟨1, one_mem _, h, hh, h1, by rw [one_div]⟩⟩
  have hX : (⟨g / h, ⟨g, hg, h, hh, h1, rfl⟩⟩ : centerSubalgebra (normValuation Ω) B) = G * Hi :=
    Subtype.ext (by simp [G, Hi, div_eq_mul_inv])
  have hH1 : H * Hi = 1 := Subtype.ext (by simp [H, Hi, mul_inv_cancel₀ h0])
  have hHi : φ Hi = ψ Hi := by
    have e1 : φ H * φ Hi = 1 := by rw [← map_mul, hH1, map_one]
    have e2 : ψ H * ψ Hi = 1 := by rw [← map_mul, hH1, map_one]
    have hne : φ H ≠ 0 := fun h0' => by rw [h0', zero_mul] at e1; exact zero_ne_one e1
    rw [← hB h hh] at e2
    exact mul_left_cancel₀ hne (e1.trans e2.symm)
  rw [hX, map_mul, map_mul, hB g hg, hHi]

variable {N : ℕ} (a : Fin N → Ω)

variable (k) in
abbrev centerSubalgebraAdjoin : Subalgebra k Ω := centerSubalgebra (normValuation Ω) (Algebra.adjoin k (Set.range a))

theorem centerOfAdjoin_le_centerSubalgebra {B : Subalgebra k Ω} (h : Algebra.adjoin k (Set.range a) ≤ B) : centerSubalgebraAdjoin k a ≤ centerSubalgebra (normValuation Ω) B := by
  rintro _ ⟨g, hg, h', hh, h1, rfl⟩
  exact ⟨g, h hg, h', h hh, h1, rfl⟩

theorem centerOfAdjoin_le_centerSubalgebraAdjoin {K' : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) K') : centerSubalgebraAdjoin k a ≤ centerSubalgebraSupAdjoin C a :=
  centerOfAdjoin_le_centerSubalgebra a le_sup_right

theorem mem_centerOfAdjoin (i : Fin N) : a i ∈ centerSubalgebraAdjoin k a := le_centerSubalgebra _ (Algebra.subset_adjoin ⟨i, rfl⟩)

theorem apply_eq_of_mem_centerOfAdjoin {B₁ B₂ : Subalgebra k Ω} (h₁ : centerSubalgebraAdjoin k a ≤ B₁) (h₂ : centerSubalgebraAdjoin k a ≤ B₂) (φ : B₁ →ₐ[k] Ω)
    (ψ : B₂ →ₐ[k] Ω) (ha : ∀ i (f₁ : B₁) (f₂ : B₂), (f₁ : Ω) = a i → (f₂ : Ω) = a i → φ f₁ = ψ f₂) :
    ∀ (f₁ : B₁) (f₂ : B₂), (f₁ : Ω) = f₂ → (f₁ : Ω) ∈ centerSubalgebraAdjoin k a → φ f₁ = ψ f₂ := by
  let φT := φ.comp (Subalgebra.inclusion h₁)
  let ψT := ψ.comp (Subalgebra.inclusion h₂)
  have hA : Algebra.adjoin k (Set.range a) ≤ (AlgHom.equalizer (φT.comp (Subalgebra.inclusion (le_centerSubalgebra _)))
      (ψT.comp (Subalgebra.inclusion (le_centerSubalgebra _)))).map (Algebra.adjoin k (Set.range a)).val := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨a i, Algebra.subset_adjoin ⟨i, rfl⟩⟩, ha i _ _ rfl rfl, rfl⟩
  have hT : φT = ψT := centerSubalgebra_algHom_ext _ φT ψT fun f hf => by
    obtain ⟨z, hz, hzf⟩ := hA hf
    have hz' : z = ⟨f, hf⟩ := Subtype.ext hzf
    rw [hz'] at hz
    exact hz
  intro f₁ f₂ e hf
  have key := congrArg (fun F => F ⟨f₁, hf⟩) hT
  simp only [φT, ψT, AlgHom.comp_apply] at key
  have e1 : Subalgebra.inclusion h₁ ⟨(f₁ : Ω), hf⟩ = f₁ := Subtype.ext rfl
  have e2 : Subalgebra.inclusion h₂ ⟨(f₁ : Ω), hf⟩ = f₂ := Subtype.ext e
  rw [e1, e2] at key
  exact key

end
end AutomorphismAction
end StableToricRefinement
end Desingularization.LogResolution.PushedBall

end CenterSubalgebraAdjoin

end CenterSubalgebraAdjoin

section TorusActionDisc

section LocalHenselizationExtension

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

theorem norm_eq_of_norm_sub_lt {x y : Ω} (h : ‖y - x‖ < ‖x‖) : ‖y‖ = ‖x‖ := by
  have h1 : ‖y‖ ≤ max ‖y - x‖ ‖x‖ := by simpa using IsUltrametricDist.norm_add_le_max (y - x) x
  have h2 : ‖x‖ ≤ max ‖x - y‖ ‖y‖ := by simpa using IsUltrametricDist.norm_add_le_max (x - y) y
  rw [norm_sub_rev] at h2
  rcases le_max_iff.1 h2 with h2 | h2
  · exact absurd h2 (not_le.2 h)
  · exact le_antisymm (h1.trans (max_le h.le le_rfl)) h2

theorem exists_localHenselization_extending_points (hP1 : ExistsProductChart k Ω) (hLF : ChartHenselizationClosed k Ω (normValuation Ω)) (hPointsExtend : PointsExtendToHenselization k Ω) (Z : GaussExtension Y) :
    ∃ (S₁ : Subalgebra k Ω) (hRS : centerSubalgebraSupAdjoin Z.R₁ a ≤ S₁), (S₁ : Set Ω) = localHenselization Y.pushedGround (normValuation Ω) (centerSubalgebraSupAdjoin Z.R₁ a) ∧
      (∀ f ∈ S₁, normValuation Ω f = 1 → f⁻¹ ∈ S₁) ∧
      (∀ π : centerSubalgebraSupAdjoin Z.R₁ a →ₐ[k] Ω, (∀ f, ‖π f‖ ≤ 1 ∧ (‖(f : Ω)‖ < 1 → ‖π f‖ < 1)) →
        ∃ π' : S₁ →ₐ[k] Ω, IsCentredPoint S₁ ![] π' ∧ π'.comp (Subalgebra.inclusion hRS) = π) ∧
      (∀ π' ρ' : S₁ →ₐ[k] Ω, IsCentredPoint S₁ ![] π' → IsCentredPoint S₁ ![] ρ' →
        ∀ θ : ℝ, (∀ f : centerSubalgebraSupAdjoin Z.R₁ a, ‖ρ' (Subalgebra.inclusion hRS f) - π' (Subalgebra.inclusion hRS f)‖ ≤ θ) →
          ∀ f, ‖ρ' f - π' f‖ ≤ θ) := by
  obtain ⟨C', hC', -, hG, -⟩ := hP1 _ Z.R₁ N a (MonomialElements.isGaussTuple_extendedPoint_fieldRange Z)
  have hG' := hG _ Z.chart_isCenterOfFiniteType
  obtain ⟨⟨S₁, hS₁, hRS, -, hinv⟩, -⟩ := hLF _ _ C' hG'
  obtain ⟨hex, hcl, -⟩ := hPointsExtend _ _ C' hG' (isFull_adjoinTuple Z.isValuedFunctionFieldOverGround_extendedPoint.1.1 Z.isFull_extendedPoint_fieldRange (MonomialElements.isGaussTuple_extendedPoint_fieldRange Z)) S₁ hRS hS₁
  rw [← hC']
  refine ⟨S₁, hRS, hS₁, hinv, fun π hπ => ?_, fun π' ρ' h1 h2 => (hcl π' h1 ρ' h2).2⟩
  obtain ⟨π', ⟨h1, h2⟩, -⟩ := hex π ⟨hπ, fun i => Fin.elim0 i⟩
  exact ⟨π', h1, h2⟩

end
end AutomorphismAction
end StableToricRefinement
end Desingularization.LogResolution.PushedBall

end LocalHenselizationExtension

section TorusAction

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

def torusAct (Z : GaussExtension Y) (w : Fin (Z.m + 1) → centerSubalgebraSupAdjoin X.C₁ a) (P : ChartDynamics.Point Z) : ChartDynamics.Point Z :=
  (P.1, fun i => P.2 i * P.1 (w i))

theorem norm_apply_eq_one_of_inv_mem {S : Subalgebra k Ω} (π : S →ₐ[k] Ω) (hπ : ∀ f, ‖π f‖ ≤ 1) (c : S)
    (hc : (c : Ω)⁻¹ ∈ S) (c0 : (c : Ω) ≠ 0) : ‖π c‖ = 1 := by
  let ci : S := ⟨(c : Ω)⁻¹, hc⟩
  have h1 : c * ci = 1 := Subtype.ext (by simp [ci, mul_inv_cancel₀ c0])
  have e : ‖π c‖ * ‖π ci‖ = 1 := by rw [← norm_mul, ← map_mul, h1, map_one, norm_one]
  have a1 := hπ c
  have a2 := hπ ci
  by_contra hne
  have : ‖π c‖ * ‖π ci‖ < 1 :=
    calc ‖π c‖ * ‖π ci‖ ≤ ‖π c‖ * 1 := mul_le_mul_of_nonneg_left a2 (norm_nonneg _)
      _ < 1 := by rw [mul_one]; exact lt_of_le_of_ne a1 hne
  linarith

structure IsTorusAction (Z : GaussExtension Y) (w : Fin (Z.m + 1) → centerSubalgebraSupAdjoin X.C₁ a) (g₁ : Ω ≃ₐ[k] Ω) : Prop where
  iso : ∀ z, ‖g₁ z‖ = ‖z‖
  fixa : ∀ i, g₁ (a i) = a i
  fixes_baseField : ∀ f : K, g₁ (Y.Q (inclusion le_sup_left f)) = Y.Q (inclusion le_sup_left f)
  vars : ∀ i, g₁ (ChartDynamics.allGaussVars Z i) = ChartDynamics.allGaussVars Z i * w i
  wT : ∀ i, (w i : Ω) ∈ centerSubalgebraAdjoin k a
  stab : (∀ f ∈ Z.R₁.R, g₁ f ∈ localHenselization Y.pushedGround (normValuation Ω) (centerSubalgebraSupAdjoin Z.R₁ a)) ∧ ∀ i, g₁ (Z.R₁.x i) / Z.R₁.x i ∈ localHenselization Y.pushedGround (normValuation Ω) (centerSubalgebraSupAdjoin Z.R₁ a)

theorem sameChartBall_torusAct (hP1 : ExistsProductChart k Ω) (hLF : ChartHenselizationClosed k Ω (normValuation Ω)) (hPointsExtend : PointsExtendToHenselization k Ω) (Z : GaussExtension Y)
    (w : Fin (Z.m + 1) → centerSubalgebraSupAdjoin X.C₁ a) (g₁ : Ω ≃ₐ[k] Ω) (hg : IsTorusAction Z w g₁) (A Q : ChartDynamics.Point Z)
    (h : ChartDynamics.SameChartBall Z A Q) : ChartDynamics.SameChartBall Z (torusAct Z w A) (torusAct Z w Q) := by
  rcases h with rfl | ⟨π, π', hπ, ho, ho', hsb⟩
  · exact Or.inl rfl
  obtain ⟨S₁, hRS, hS₁, hinv, hext, hcl⟩ := exists_localHenselization_extending_points hP1 hLF hPointsExtend Z (a := a)
  obtain ⟨θ, hθ, hsθ⟩ := hsb.1
  have hs1 : ∀ f, ‖π' f - π f‖ < 1 := fun f => (hsθ f).trans_lt hθ
  have inS : ∀ f ∈ localHenselization Y.pushedGround (normValuation Ω) (centerSubalgebraSupAdjoin Z.R₁ a), f ∈ S₁ := fun f hf => by rw [← SetLike.mem_coe, hS₁]; exact hf
  have hB : Z.R₁.R ⊔ Algebra.adjoin k (Set.range a) ≤ S₁.comap (g₁ : Ω →ₐ[k] Ω) := by
    refine sup_le (fun f hf => inS _ (hg.stab.1 f hf)) (Algebra.adjoin_le ?_)
    rintro _ ⟨i, rfl⟩
    show g₁ (a i) ∈ S₁
    rw [hg.fixa]; exact hRS (centerOfAdjoin_le_centerSubalgebraAdjoin a Z.R₁ (mem_centerOfAdjoin a i))
  have hgS : ∀ f ∈ centerSubalgebraSupAdjoin Z.R₁ a, g₁ f ∈ S₁ := by
    rintro _ ⟨x, hx, y, hy, hy1, rfl⟩
    have gx : g₁ x ∈ S₁ := hB hx
    have gy : g₁ y ∈ S₁ := hB hy
    have gy1 : normValuation Ω (g₁ y) = 1 := by
      have : ‖g₁ y‖₊ = ‖y‖₊ := NNReal.eq (hg.iso y)
      exact this.trans hy1
    rw [map_div₀, div_eq_mul_inv]
    exact mul_mem gx (hinv _ gy gy1)
  let G : centerSubalgebraSupAdjoin Z.R₁ a →ₐ[k] S₁ := ((g₁ : Ω →ₐ[k] Ω).comp (centerSubalgebraSupAdjoin Z.R₁ a).val).codRestrict S₁ (fun f => hgS f f.2)
  have hGv : ∀ f, (G f : Ω) = g₁ f := fun f => rfl
  have hπ0 : ∀ f, ‖π f‖ ≤ 1 ∧ (‖(f : Ω)‖ < 1 → ‖π f‖ < 1) := hπ.1
  have hπ'0 : ∀ f, ‖π' f‖ ≤ 1 ∧ (‖(f : Ω)‖ < 1 → ‖π' f‖ < 1) := fun f => by
    have e : π' f = π f + (π' f - π f) := by ring
    refine ⟨?_, fun hf => ?_⟩
    · rw [e]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hπ0 f).1 (hs1 f).le)
    · rw [e]; exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ((hπ0 f).2 hf) (hs1 f))
  obtain ⟨ph, hph, hphe⟩ := hext π hπ0
  obtain ⟨ph', hph', hphe'⟩ := hext π' hπ'0
  have hv : ∀ f : centerSubalgebraSupAdjoin Z.R₁ a, ph (Subalgebra.inclusion hRS f) = π f := fun f => AlgHom.congr_fun hphe f
  have hv' : ∀ f : centerSubalgebraSupAdjoin Z.R₁ a, ph' (Subalgebra.inclusion hRS f) = π' f := fun f => AlgHom.congr_fun hphe' f
  have hGfix : ∀ f : centerSubalgebraSupAdjoin Z.R₁ a, g₁ f = f → G f = Subalgebra.inclusion hRS f := fun f e => Subtype.ext e
  have hwR : ∀ i, (w i : Ω) ∈ centerSubalgebraSupAdjoin Z.R₁ a := fun i => centerOfAdjoin_le_centerSubalgebraAdjoin a Z.R₁ (hg.wT i)
  have hGvar : ∀ i (f : centerSubalgebraSupAdjoin Z.R₁ a), (f : Ω) = ChartDynamics.allGaussVars Z i →
      G f = Subalgebra.inclusion hRS f * Subalgebra.inclusion hRS ⟨w i, hwR i⟩ := fun i f e =>
    Subtype.ext (by simp only [hGv, Subalgebra.coe_mul, Subalgebra.coe_inclusion]; rw [e, hg.vars])
  have hwval : ∀ (ρ : centerSubalgebraSupAdjoin Z.R₁ a →ₐ[k] Ω) (P : ChartDynamics.Point Z), Z.LiesUnder ρ P.1 → ∀ i,
      ρ ⟨w i, hwR i⟩ = P.1 (w i) := fun ρ P hu i =>
    apply_eq_of_mem_centerOfAdjoin a (centerOfAdjoin_le_centerSubalgebraAdjoin a Z.R₁) (centerOfAdjoin_le_centerSubalgebraAdjoin a X.C₁) ρ P.1 (fun l f₁ f₂ e1 e2 => (hu.2 l f₂ f₁ e2 e1).symm)
      _ _ rfl (hg.wT i)
  have hfixQ : ∀ (f : adjoinTuple (adjoinTuple K ![Y.u]) Z.b), (f : Ω) ∈ X.C₁.R → g₁ (Z.Qb f) = Z.Qb f := fun f hf => by
    have hfK : (f : Ω) ∈ K := mem_field_of_mem_centerRing X.C₁ _ hf
    have hfu : (f : Ω) ∈ adjoinTuple K ![Y.u] := (le_sup_left : K ≤ adjoinTuple K ![Y.u]) hfK
    rw [Z.Qb_Q ⟨f, hfu⟩ f rfl]
    have : (⟨f, hfu⟩ : adjoinTuple K ![Y.u]) = inclusion le_sup_left ⟨(f : Ω), hfK⟩ := Subtype.ext rfl
    rw [this]; exact hg.fixes_baseField _
  have hover : ∀ (ρ : centerSubalgebraSupAdjoin Z.R₁ a →ₐ[k] Ω) (ρh : S₁ →ₐ[k] Ω), (∀ f, ρh (Subalgebra.inclusion hRS f) = ρ f) →
      ∀ P : ChartDynamics.Point Z, ChartDynamics.LiesOver Z ρ P → ChartDynamics.LiesOver Z (ρh.comp G) (torusAct Z w P) := by
    intro ρ ρh hρ P ⟨⟨u1, u2⟩, u3⟩
    refine ⟨⟨fun f f₀ f₁ hf e0 e1 => ?_, fun i f₀ f₁ e0 e1 => ?_⟩, fun i f hf => ?_⟩
    · show P.1 f₀ = ρh (G f₁)
      rw [hGfix f₁ (by rw [e1]; exact hfixQ f hf), hρ]; exact u1 f f₀ f₁ hf e0 e1
    · show P.1 f₀ = ρh (G f₁)
      rw [hGfix f₁ (by rw [e1]; exact hg.fixa i), hρ]; exact u2 i f₀ f₁ e0 e1
    · show ρh (G f) = P.2 i * P.1 (w i)
      rw [hGvar i f hf, map_mul, hρ, hρ, u3 i f hf, hwval ρ P ⟨u1, u2⟩ i]
  have hx0 : ∀ i, Z.R₁.x i ≠ 0 := Z.R₁.valIndep.1
  have hc : ∀ i, g₁ (Z.R₁.x i) / Z.R₁.x i ∈ S₁ := fun i => inS _ (hg.stab.2 i)
  have hcn : ∀ i, ‖g₁ (Z.R₁.x i) / Z.R₁.x i‖ = 1 := fun i => by
    rw [norm_div, hg.iso, div_self (norm_ne_zero_iff.2 (hx0 i))]
  have hc0 : ∀ i, g₁ (Z.R₁.x i) / Z.R₁.x i ≠ 0 := fun i h0 => by
    have := hcn i; rw [h0, norm_zero] at this; exact zero_ne_one this
  have hci : ∀ i, (g₁ (Z.R₁.x i) / Z.R₁.x i)⁻¹ ∈ S₁ := fun i =>
    hinv _ (hc i) (by have : ‖g₁ (Z.R₁.x i) / Z.R₁.x i‖₊ = 1 := NNReal.eq (hcn i); exact this)
  have hGx : ∀ i (f : centerSubalgebraSupAdjoin Z.R₁ a), (f : Ω) = Z.R₁.x i →
      G f = Subalgebra.inclusion hRS f * ⟨_, hc i⟩ := fun i f e =>
    Subtype.ext (by
      simp only [hGv, Subalgebra.coe_mul, Subalgebra.coe_inclusion]
      rw [e, mul_div_cancel₀ _ (hx0 i)])
  have hphc : ∀ i, ‖ph ⟨_, hc i⟩‖ = 1 := fun i => norm_apply_eq_one_of_inv_mem ph (fun f => (hph.1 f).1) _ (hci i) (hc0 i)
  have hphc' : ∀ i, ‖ph' ⟨_, hc i⟩‖ = 1 := fun i => norm_apply_eq_one_of_inv_mem ph' (fun f => (hph'.1 f).1) _ (hci i) (hc0 i)
  refine Or.inr ⟨ph.comp G, ph'.comp G, ⟨fun f => ⟨(hph.1 _).1, fun hf => (hph.1 _).2 ?_⟩, fun i f hf => ?_⟩,
    hover π ph hv A ho, hover π' ph' hv' Q ho', ⟨⟨θ, hθ, fun f => ?_⟩, fun i f hf => ?_⟩⟩
  · show ‖g₁ f‖ < 1; rw [hg.iso]; exact hf
  · show ‖ph (G f)‖ = ‖Z.R₁.x i‖
    rw [hGx i f hf, map_mul, norm_mul, hphc, mul_one, hv]; exact hπ.2 i f hf
  · show ‖ph' (G f) - ph (G f)‖ ≤ θ
    exact hcl ph ph' hph hph' θ (fun f => by rw [hv, hv']; exact hsθ f) _
  · show ‖ph' (G f) - ph (G f)‖ < ‖ph (G f)‖
    have hxn : ‖π f‖ = ‖Z.R₁.x i‖ := hπ.2 i f hf
    have hxn' : ‖π' f‖ = ‖Z.R₁.x i‖ := (norm_eq_of_norm_sub_lt (hxn ▸ hsb.2 i f hf)).trans hxn
    have hxp : 0 < ‖Z.R₁.x i‖ := norm_pos_iff.2 (hx0 i)
    rw [hGx i f hf, map_mul, map_mul, hv, hv', norm_mul, hphc, mul_one, hxn]
    have e : π' f * ph' ⟨_, hc i⟩ - π f * ph ⟨_, hc i⟩ =
        π' f * (ph' ⟨_, hc i⟩ - ph ⟨_, hc i⟩) + (π' f - π f) * ph ⟨_, hc i⟩ := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · rw [norm_mul, hxn']
      have := (hcl ph ph' hph hph' θ (fun f => by rw [hv, hv']; exact hsθ f) ⟨_, hc i⟩).trans_lt hθ
      calc ‖Z.R₁.x i‖ * ‖ph' ⟨_, hc i⟩ - ph ⟨_, hc i⟩‖ < ‖Z.R₁.x i‖ * 1 :=
            mul_lt_mul_of_pos_left this hxp
        _ = ‖Z.R₁.x i‖ := mul_one _
    · rw [norm_mul, hphc, mul_one, ← hxn]; exact hsb.2 i f hf

end
end AutomorphismAction
end StableToricRefinement
end Desingularization.LogResolution.PushedBall

end TorusAction

section TorusActionDisc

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

theorem torusAct_thetaMap (Z : GaussExtension Y) (w : Fin (Z.m + 1) → centerSubalgebraSupAdjoin X.C₁ a) (hw : ∀ i, (w i : Ω) ∈ centerSubalgebraAdjoin k a) (b : Bool)
    (s : Fin X.e → Ω) (hs : ∀ i, ‖s i‖₊ ≤ X.ρ) (Q : ChartDynamics.Point Z) (hQ : Q.1 ∈ X.Lev 1) :
    torusAct Z w (ChartDynamics.thetaMap Z b s Q) = ChartDynamics.thetaMap Z b s (torusAct Z w Q) := by
  have key : ∀ i, X.mΘ b s Q.1 (w i) = Q.1 (w i) := fun i =>
    apply_eq_of_mem_centerOfAdjoin a (centerOfAdjoin_le_centerSubalgebraAdjoin a X.C₁) (centerOfAdjoin_le_centerSubalgebraAdjoin a X.C₁) _ _
      (fun l f₁ f₂ e1 e2 => by
        have h12 : f₁ = f₂ := Subtype.ext (e1.trans e2.symm)
        rw [h12]
        exact (X.moves_apply_eq_of_mem_pointLevel_one Q.1 hQ l f₂ e2).1 b s hs) _ _ rfl (hw i)
  simp only [torusAct, ChartDynamics.thetaMap, key]

theorem torusAct_mem_disc (hP1 : ExistsProductChart k Ω) (hLF : ChartHenselizationClosed k Ω (normValuation Ω)) (hPointsExtend : PointsExtendToHenselization k Ω) (Z : GaussExtension Y)
    (D : Desingularization.HenselianFunctions.TranslationDynamics (ChartDynamics.Point Z) (Fin X.e → Ω))
    (hL : D.Lev = ChartDynamics.levelSet Z) (hT : D.Θ = ChartDynamics.thetaMap Z true) (hTi : D.Θi = ChartDynamics.thetaMap Z false) (hE : D.E1 = ChartDynamics.IsConjugateOverChartPoint Z)
    (hb : D.b1 = ChartDynamics.SameChartBall Z) (w : Fin (Z.m + 1) → centerSubalgebraSupAdjoin X.C₁ a) (g₁ : Ω ≃ₐ[k] Ω) (hg : IsTorusAction Z w g₁)
    (s : Fin X.e → Ω) (hs : ∀ i, ‖s i‖₊ ≤ X.ρ) (P₀ P : ChartDynamics.Point Z) (hP₀ : P₀.1 ∈ X.Lev 1)
    (hE1 : ChartDynamics.IsConjugateOverChartPoint Z (ChartDynamics.thetaMap Z true s P₀)) (hP : P ∈ D.disc P₀ s) : torusAct Z w P ∈ D.disc (torusAct Z w P₀) s := by
  simp only [Desingularization.HenselianFunctions.TranslationDynamics.disc, hT, hTi, hb, Set.mem_image, Set.mem_setOf_eq] at hP ⊢
  obtain ⟨Q, hQ, rfl⟩ := hP
  have hQ6 : Q ∈ D.Lev 6 := D.b1_lev _ Q (hE ▸ hE1) (hb ▸ hQ)
  rw [hL] at hQ6
  have hQ1 : Q.1 ∈ X.Lev 1 := pointLevel_subset_pointLevel_of_le X (by norm_num) hQ6.1
  refine ⟨torusAct Z w Q, ?_, (torusAct_thetaMap Z w hg.wT false s hs Q hQ1).symm⟩
  rw [← torusAct_thetaMap Z w hg.wT true s hs P₀ hP₀]
  exact sameChartBall_torusAct hP1 hLF hPointsExtend Z w g₁ hg _ _ hQ

end
end AutomorphismAction
end StableToricRefinement
end Desingularization.LogResolution.PushedBall

end TorusActionDisc

end TorusActionDisc

section TorusActionHenselizedChart

section IdentityPoint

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

theorem norm_le_one_of_mem_centerSubalgebraAdjoin (hw : ∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1) {K' : IntermediateField k Ω}
    (C : ValuationChart (normValuation Ω) K') (ha : ∀ i, ‖a i‖ ≤ 1) : ∀ f ∈ centerSubalgebraSupAdjoin C a, ‖f‖ ≤ 1 := by
  let O : Subalgebra k Ω :=
    { carrier := {x | ‖x‖ ≤ 1}
      mul_mem' := fun {x y} hx hy => by
        simp only [Set.mem_setOf_eq, norm_mul] at *; exact mul_le_one₀ hx (norm_nonneg _) hy
      add_mem' := fun {x y} hx hy => (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)
      algebraMap_mem' := fun c => by
        by_cases hc : c = 0
        · simp [hc]
        · exact (hw c hc).le }
  have hB : C.R ⊔ Algebra.adjoin k (Set.range a) ≤ O := by
    refine sup_le (fun f hf => ?_) (Algebra.adjoin_le ?_)
    · have := normValuation_le_one_of_mem_centerRing C f hf
      show ‖f‖ ≤ 1
      exact_mod_cast this
    · rintro _ ⟨i, rfl⟩; exact ha i
  rintro _ ⟨g, hg, h, hh, h1, rfl⟩
  have h1' : ‖h‖ = 1 := by have : ‖h‖₊ = 1 := h1; exact congrArg NNReal.toReal this
  rw [norm_div, h1', div_one]; exact hB hg

theorem val_eq_val_comp_inclusion (B B' : Subalgebra k Ω) (h : B ≤ B') : B.val = B'.val.comp (Subalgebra.inclusion h) :=
  AlgHom.ext fun _ => rfl

theorem isCenteredPoint_val_secondChart (hw : ∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1) (ha : ∀ i, ‖a i‖ ≤ 1) :
    IsCentredPoint (centerSubalgebraSupAdjoin X.C₂ a) X.C₂.x (centerSubalgebraSupAdjoin X.C₂ a).val :=
  ⟨fun f => ⟨norm_le_one_of_mem_centerSubalgebraAdjoin hw X.C₂ ha f f.2, id⟩, fun i f hf => by simp only [Subalgebra.coe_val]; rw [hf]⟩

theorem identityPoint_fst_eq_val (Z : GaussExtension Y) : (ChartDynamics.identityPoint Z).1 = (centerSubalgebraSupAdjoin X.C₁ a).val := rfl

theorem extendsToLargerChartRing_identityPoint (hw : ∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1) (Z : GaussExtension Y) (ha : ∀ i, ‖a i‖ ≤ 1) :
    ExtendsToLargerChartRing X (ChartDynamics.identityPoint Z).1 := by
  rw [identityPoint_fst_eq_val]
  exact ⟨centerSubalgebraAdjoin_first_le_second X, (centerSubalgebraSupAdjoin X.C₂ a).val, isCenteredPoint_val_secondChart hw ha, val_eq_val_comp_inclusion _ _ _⟩

theorem comp_val_centerSubalgebraAdjoin_of_fixes (h : Ω ≃ₐ[k] Ω) (hK : ∀ f ∈ K, h f = f) (ha : ∀ i, h (a i) = a i) (C : ValuationChart (normValuation Ω) K) :
    (h : Ω →ₐ[k] Ω).comp (centerSubalgebraSupAdjoin C a).val = (centerSubalgebraSupAdjoin C a).val :=
  centerSubalgebraAdjoin_ext C _ _ (fun f hf => hK f (mem_field_of_mem_centerRing C f hf)) (fun i => ha i)

end
end AutomorphismAction
end StableToricRefinement
end Desingularization.LogResolution.PushedBall

end IdentityPoint

section TorusActionHenselizedChart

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

theorem comp_inclusion_trans {B₁ B₂ B₃ : Subalgebra k Ω} (h12 : B₁ ≤ B₂) (h23 : B₂ ≤ B₃) (π : B₃ →ₐ[k] Ω) :
    π.comp (Subalgebra.inclusion (h12.trans h23)) = (π.comp (Subalgebra.inclusion h23)).comp (Subalgebra.inclusion h12) :=
  AlgHom.ext fun _ => rfl

theorem preservesHenselizedChart_of_torusAction [CompleteSpace Ω] [IsAlgClosed Ω] (hw : ∀ c : k, c ≠ 0 → ‖algebraMap k Ω c‖ = 1)
    (hP1 : ExistsProductChart k Ω) (hLF : ChartHenselizationClosed k Ω (normValuation Ω)) (hPointsExtend : PointsExtendToHenselization k Ω) (Z : GaussExtension Y)
    (D : Desingularization.HenselianFunctions.TranslationDynamics (ChartDynamics.Point Z) (Fin X.e → Ω))
    (hL : D.Lev = ChartDynamics.levelSet Z) (hT : D.Θ = ChartDynamics.thetaMap Z true) (hTi : D.Θi = ChartDynamics.thetaMap Z false) (hE0 : D.E0 = ChartDynamics.IsConjugateOfIdentity Z)
    (hE : D.E1 = ChartDynamics.IsConjugateOverChartPoint Z) (hGn : D.Gen = ChartDynamics.IsGenericParam Z) (hb : D.b1 = ChartDynamics.SameChartBall Z)
    (hsm : ∀ s, s ∈ D.small ↔ ∀ i, ‖s i‖₊ ≤ X.ρ)
    (hGa : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1)
    (R₀ : ValuationChart (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) (A₀ : Subalgebra k Ω) (hBI : ChartDynamics.IsUnitBallOfDynamics Z D R₀)
    (hA₀ : A₀ ≤ X.C₁.R ⊔ Algebra.adjoin k (Set.range (ChartDynamics.allGaussVars Z)))
    (hMono : ∀ i, R₀.IsMonomial (X.C₂.x i)) (hC2 : (X.C₂.R : Set Ω) ⊆ R₀.R)
    (S S₀ : Subalgebra k Ω) (hS : (S : Set Ω) = localHenselization κg (normValuation Ω) (R₀.R ⊔ Algebra.adjoin k (Set.range a)))
    (hS₀ : (S₀ : Set Ω) = localHenselization κg (normValuation Ω) R₀.R)
    (hV : ∀ i, ChartDynamics.allGaussVars Z i ∈ S₀) (hGI : ChartDynamics.IsGenericParam Z (ChartDynamics.identityPoint Z) (Y.s' / fun _ => Y.u))
    (h : Ω ≃ₐ[k] Ω) (hh : ∀ z, ‖h z‖ = ‖z‖) (hhK : ∀ f ∈ K, h f = f) (hha : ∀ i, h (a i) = a i)
    (hhs0 : ∀ i, h (Y.s' i / Y.u) = Y.s' i / Y.u)
    (w : Fin (Z.m + 1) → centerSubalgebraSupAdjoin X.C₁ a) (hhv : ∀ i, h (ChartDynamics.allGaussVars Z i) = ChartDynamics.allGaussVars Z i * w i)
    (g₁ : Ω ≃ₐ[k] Ω) (hg₁ : IsTorusAction Z w g₁) : PreservesBallNorms R₀ A₀ S S₀ h := by
  intro π hπ
  set s₀ : Fin X.e → Ω := Y.s' / fun _ => Y.u with hs₀def
  have ha1 : ∀ i, ‖a i‖ ≤ 1 := fun i => by
    have : ‖a i‖₊ = 1 := hGa.1 i
    exact (congrArg NNReal.toReal this).le
  have hhs : ∀ i, h (s₀ i) = s₀ i := hhs0
  have hs : ∀ i, ‖s₀ i‖₊ ≤ X.ρ := (hsm s₀).1 (D.gen_small _ _ (hGn ▸ hGI))
  have hR0S₀ : R₀.R ≤ S₀ := fun f hf => by rw [← SetLike.mem_coe, hS₀]; exact mem_localHenselization_of_mem _ _ (mem_centerRing_of_isCenterOfFiniteType hBI.1) f hf
  have hSS : S₀ ≤ S := fun f hf => by
    rw [← SetLike.mem_coe, hS]; rw [← SetLike.mem_coe, hS₀] at hf; exact localHenselization_mono _ le_sup_left hf
  have hR0S : R₀.R ≤ S := hR0S₀.trans hSS
  have hC2' : X.C₂.R ≤ R₀.R := hC2
  have hR2S : centerSubalgebraSupAdjoin X.C₂ a ≤ S := by
    rintro _ ⟨g, hg, g', hg', h1, rfl⟩
    rw [← SetLike.mem_coe, hS]
    exact centerLocalization_subset_localHenselization _ _ (fun c hc => (le_sup_left : R₀.R ≤ _) (mem_centerRing_of_isCenterOfFiniteType hBI.1 c hc)) ⟨g, sup_le_sup_right hC2' _ hg, g', sup_le_sup_right hC2' _ hg', h1, rfl⟩
  have hR1S : centerSubalgebraSupAdjoin X.C₁ a ≤ S := (centerSubalgebraAdjoin_first_le_second X).trans hR2S
  have hVS : ∀ i, ChartDynamics.allGaussVars Z i ∈ S := fun i => hSS (hV i)
  let P : ChartDynamics.Point Z := (π.comp (Subalgebra.inclusion hR1S), fun i => π ⟨ChartDynamics.allGaussVars Z i, hVS i⟩)
  have hP : P ∈ D.disc (ChartDynamics.identityPoint Z) s₀ := by
    rw [hBI.2 S₀ hS₀ P]
    refine ⟨π.comp (Subalgebra.inclusion hSS), ⟨hπ.1.imp fun θ hθ => ⟨hθ.1, fun f => hθ.2 _⟩, fun i f hf => hπ.2 i _ hf⟩,
      fun f z e => ?_, fun i f e => ?_, fun i z e => ?_⟩
    · show π (Subalgebra.inclusion hR1S f) = π (Subalgebra.inclusion hSS z)
      congr 1; exact Subtype.ext e
    · show ‖π (Subalgebra.inclusion hR1S f) - a i‖ < 1
      have := hπ.normValuation_sub_lt_one (Subalgebra.inclusion hR1S f)
      have e' : ((Subalgebra.inclusion hR1S f : S) : Ω) = a i := e
      rw [e'] at this
      exact this
    · show π ⟨ChartDynamics.allGaussVars Z i, hVS i⟩ = π (Subalgebra.inclusion hSS z)
      congr 1; exact Subtype.ext e.symm
  have hid : ExtendsToLargerChartRing X (ChartDynamics.identityPoint Z).1 := extendsToLargerChartRing_identityPoint hw Z ha1
  have hidL1 : (ChartDynamics.identityPoint Z).1 ∈ X.Lev 1 := pointLevel_subset_pointLevel_of_le X (by norm_num) (mem_pointLevel_six_of_extendsToLargerChartRing X _ hid)
  have hE1 : ChartDynamics.IsConjugateOverChartPoint Z (ChartDynamics.thetaMap Z true s₀ (ChartDynamics.identityPoint Z)) := by
    have := D.gen_E1 (ChartDynamics.identityPoint Z) s₀
      (by rw [hE0]; exact ⟨AlgEquiv.refl, fun z => rfl, fun i => rfl, fun f => rfl, fun i => rfl⟩)
      (by rw [hGn]; exact hGI)
    rw [hE, hT] at this; exact this
  have hT1 := torusAct_mem_disc hP1 hLF hPointsExtend Z D hL hT hTi hE hb w g₁ hg₁ s₀ hs (ChartDynamics.identityPoint Z) P hidL1 hE1 hP
  have htid : torusAct Z w (ChartDynamics.identityPoint Z) = mapPointByAut Z h (ChartDynamics.identityPoint Z) := by
    refine Prod.ext ?_ (funext fun i => ?_)
    · show (ChartDynamics.identityPoint Z).1 = (h : Ω →ₐ[k] Ω).comp (ChartDynamics.identityPoint Z).1
      rw [identityPoint_fst_eq_val, comp_val_centerSubalgebraAdjoin_of_fixes h hhK hha X.C₁]
    · show ChartDynamics.allGaussVars Z i * (ChartDynamics.identityPoint Z).1 (w i) = h (ChartDynamics.allGaussVars Z i)
      rw [hhv, identityPoint_fst_eq_val, Subalgebra.coe_val]
  rw [htid] at hT1
  have hE1' : ChartDynamics.IsConjugateOverChartPoint Z (ChartDynamics.thetaMap Z true s₀ (mapPointByAut Z h (ChartDynamics.identityPoint Z))) := by
    rw [← mapPointByAut_thetaMap Z h hh true s₀ hs hhs _ hid]; exact isConjugateOverChartPoint_mapPointByAut Z h hh hha _ hE1
  have hPfrom : ExtendsToLargerChartRing X (torusAct Z w P).1 := by
    refine ⟨centerSubalgebraAdjoin_first_le_second X, π.comp (Subalgebra.inclusion hR2S), ⟨fun f => ⟨?_, fun hf => ?_⟩, fun i f hf => ?_⟩, ?_⟩
    · have e : π (Subalgebra.inclusion hR2S f) = (π (Subalgebra.inclusion hR2S f) - f) + f := by ring
      show ‖π (Subalgebra.inclusion hR2S f)‖ ≤ 1
      rw [e]
      have h1 : ‖π (Subalgebra.inclusion hR2S f) - f‖ < 1 := hπ.normValuation_sub_lt_one (Subalgebra.inclusion hR2S f)
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1.le (norm_le_one_of_mem_centerSubalgebraAdjoin hw X.C₂ ha1 f f.2))
    · have e : π (Subalgebra.inclusion hR2S f) = (π (Subalgebra.inclusion hR2S f) - f) + f := by ring
      show ‖π (Subalgebra.inclusion hR2S f)‖ < 1
      rw [e]
      have h1 : ‖π (Subalgebra.inclusion hR2S f) - f‖ < 1 := hπ.normValuation_sub_lt_one (Subalgebra.inclusion hR2S f)
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h1 hf)
    · have := normValuation_map_monomial_of_isInUnitBall R₀ S hR0S π hπ (Subalgebra.inclusion hR2S f)
        (by show R₀.IsMonomial (f : Ω); rw [hf]; exact hMono i)
      show ‖π (Subalgebra.inclusion hR2S f)‖ = ‖X.C₂.x i‖
      have e2 : ((Subalgebra.inclusion hR2S f : S) : Ω) = X.C₂.x i := hf
      rw [e2] at this
      exact congrArg NNReal.toReal this
    · exact comp_inclusion_trans (centerSubalgebraAdjoin_first_le_second X) hR2S π
  have hback := mapPointByAut_symm_mem_disc_of_mem Z D hL hT hTi hE hb h hh s₀ hs hhs (ChartDynamics.identityPoint Z) (torusAct Z w P) hid hPfrom hE1' hT1
  obtain ⟨π'', hb'', h1, -, h4⟩ := (hBI.2 S₀ hS₀ _).1 hback
  refine ⟨π'', hb'', fun f hf f' f₀ e' e₀ => ?_⟩
  have hR1S₀ : X.C₁.R ≤ S₀ := (firstChart_centerRing_le_secondChart X).trans (hC2'.trans hR0S₀)
  let T : Subalgebra k Ω :=
    { carrier := {x | ∃ (h0 : x ∈ S₀) (h1 : h x ∈ S), π ⟨h x, h1⟩ = h (π'' ⟨x, h0⟩)}
      mul_mem' := by
        rintro x y ⟨hx0, hx1, ex⟩ ⟨hy0, hy1, ey⟩
        refine ⟨mul_mem hx0 hy0, by rw [map_mul]; exact mul_mem hx1 hy1, ?_⟩
        have e1 : (⟨h (x * y), by rw [map_mul]; exact mul_mem hx1 hy1⟩ : S) = ⟨h x, hx1⟩ * ⟨h y, hy1⟩ :=
          Subtype.ext (map_mul h x y)
        have e2 : (⟨x * y, mul_mem hx0 hy0⟩ : S₀) = ⟨x, hx0⟩ * ⟨y, hy0⟩ := rfl
        rw [e1, e2, map_mul, map_mul, map_mul, ex, ey]
      add_mem' := by
        rintro x y ⟨hx0, hx1, ex⟩ ⟨hy0, hy1, ey⟩
        refine ⟨add_mem hx0 hy0, by rw [map_add]; exact add_mem hx1 hy1, ?_⟩
        have e1 : (⟨h (x + y), by rw [map_add]; exact add_mem hx1 hy1⟩ : S) = ⟨h x, hx1⟩ + ⟨h y, hy1⟩ :=
          Subtype.ext (map_add h x y)
        have e2 : (⟨x + y, add_mem hx0 hy0⟩ : S₀) = ⟨x, hx0⟩ + ⟨y, hy0⟩ := rfl
        rw [e1, e2, map_add, map_add, map_add, ex, ey]
      algebraMap_mem' := fun c => by
        refine ⟨S₀.algebraMap_mem c, by rw [AlgEquiv.commutes]; exact S.algebraMap_mem c, ?_⟩
        have e1 : (⟨h (algebraMap k Ω c), by rw [AlgEquiv.commutes]; exact S.algebraMap_mem c⟩ : S) =
            algebraMap k S c := Subtype.ext (AlgEquiv.commutes h c)
        have e2 : (⟨algebraMap k Ω c, S₀.algebraMap_mem c⟩ : S₀) = algebraMap k S₀ c := rfl
        rw [e1, e2, AlgHom.commutes, AlgHom.commutes, AlgEquiv.commutes] }
  have hBT : X.C₁.R ⊔ Algebra.adjoin k (Set.range (ChartDynamics.allGaussVars Z)) ≤ T := by
    refine sup_le (fun x hx => ?_) (Algebra.adjoin_le ?_)
    · have hxK : h x = x := hhK x (mem_field_of_mem_centerRing X.C₁ x hx)
      refine ⟨hR1S₀ hx, by rw [hxK]; exact hSS (hR1S₀ hx), ?_⟩
      have hx1 : x ∈ centerSubalgebraSupAdjoin X.C₁ a := le_centerSubalgebra _ (le_sup_left (a := X.C₁.R) hx)
      have := h1 ⟨x, hx1⟩ ⟨x, hR1S₀ hx⟩ rfl
      change h.symm (π (Subalgebra.inclusion hR1S ⟨x, hx1⟩)) = _ at this
      rw [← this, AlgEquiv.apply_symm_apply]
      congr 1; exact Subtype.ext hxK
    · rintro _ ⟨i, rfl⟩
      have hw1 : ((w i : centerSubalgebraSupAdjoin X.C₁ a) : Ω) ∈ S := hR1S (w i).2
      refine ⟨hV i, by rw [hhv]; exact mul_mem (hVS i) hw1, ?_⟩
      have := h4 i ⟨ChartDynamics.allGaussVars Z i, hV i⟩ rfl
      change h.symm (π ⟨ChartDynamics.allGaussVars Z i, hVS i⟩ * π (Subalgebra.inclusion hR1S (w i))) = _ at this
      rw [← this, AlgEquiv.apply_symm_apply, ← map_mul]
      congr 1; exact Subtype.ext (hhv i)
  obtain ⟨h0, h1', eq⟩ := hBT (hA₀ hf)
  have ef' : f' = ⟨h f, h1'⟩ := Subtype.ext e'
  have ef₀ : f₀ = ⟨f, h0⟩ := Subtype.ext e₀
  rw [ef', ef₀, eq, hh]

end
end AutomorphismAction
end StableToricRefinement
end Desingularization.LogResolution.PushedBall

end TorusActionHenselizedChart

end TorusActionHenselizedChart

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

theorem apply_eq_self_of_mem_adjoin (j : Ω ≃ₐ[k] Ω) (ha : ∀ i, j (a i) = a i) : ∀ x ∈ Algebra.adjoin k (Set.range a), j x = x := by
  have : Algebra.adjoin k (Set.range a) ≤ AlgHom.equalizer (j : Ω →ₐ[k] Ω) (AlgHom.id k Ω) := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨i, rfl⟩
    exact ha i
  exact fun x hx => this hx

theorem apply_eq_self_of_mem_centerOfAdjoin (j : Ω ≃ₐ[k] Ω) (ha : ∀ i, j (a i) = a i) : ∀ x ∈ centerSubalgebraAdjoin k a, j x = x := by
  rintro _ ⟨g, hg, h, hh, -, rfl⟩
  rw [map_div₀, apply_eq_self_of_mem_adjoin j ha g hg, apply_eq_self_of_mem_adjoin j ha h hh]

theorem isUniformlyNearId_of_isTorusAction {Z : GaussExtension Y} {w : Fin (Z.m + 1) → centerSubalgebraSupAdjoin X.C₁ a} {g₁ : Ω ≃ₐ[k] Ω} (hg : IsTorusAction Z w g₁) : IsUniformlyNearId Y.pushedGround g₁ :=
  isUniformlyNearId_of_forall_eq (by rintro _ ⟨c, hc, rfl⟩; exact hg.fixes_baseField ⟨c, X.mem_of_mem_ground _ hc⟩)

theorem isTorusAction_symm (hStabilityCriteriaHold : StabilityProperties k Ω) (hP1 : ExistsProductChart k Ω) (hLF : ChartHenselizationClosed k Ω (normValuation Ω)) (Z : GaussExtension Y)
    (w w' : Fin (Z.m + 1) → centerSubalgebraSupAdjoin X.C₁ a) (g₁ : Ω ≃ₐ[k] Ω) (hg : IsTorusAction Z w g₁) (hst : MapsCenterToHenselization Y.pushedGround Z.R₁ a g₁)
    (hw' : ∀ i, (w' i : Ω) * w i = 1) (hw'T : ∀ i, (w' i : Ω) ∈ centerSubalgebraAdjoin k a) : IsTorusAction Z w' g₁.symm := by
  have hiso : ∀ z, ‖g₁.symm z‖ = ‖z‖ := fun z => by rw [← hg.iso (g₁.symm z), AlgEquiv.apply_symm_apply]
  have hsa : ∀ i, g₁.symm (a i) = a i := fun i => by rw [AlgEquiv.symm_apply_eq]; exact (hg.fixa i).symm
  refine ⟨hiso, hsa, fun f => by rw [AlgEquiv.symm_apply_eq]; exact (hg.fixes_baseField f).symm, fun i => ?_, hw'T,
    fun f hf => (hst.1 f hf).2, fun i => ?_⟩
  · rw [AlgEquiv.symm_apply_eq, map_mul, hg.vars, apply_eq_self_of_mem_centerOfAdjoin g₁ hg.fixa _ (hw'T i), mul_assoc,
      mul_comm (w i : Ω), hw', mul_one]
  · have hSt := ((hStabilityCriteriaHold _ _ Z.R₁ Z.chart_isCenterOfFiniteType N a g₁ (MonomialElements.isGaussTuple_extendedPoint_fieldRange Z) hg.iso hg.fixa (isUniformlyNearId_of_isTorusAction hg)).1).1 hst
    obtain ⟨C', hC', -, hG, -⟩ := hP1 _ Z.R₁ N a (MonomialElements.isGaussTuple_extendedPoint_fieldRange Z)
    obtain ⟨⟨S₁, hS₁, -, -, hinv⟩, -⟩ := hLF _ _ C' (hG _ Z.chart_isCenterOfFiniteType)
    have hL : localHenselization Y.pushedGround (normValuation Ω) (centerSubalgebraSupAdjoin Z.R₁ a) = localHenselization Y.pushedGround (normValuation Ω) (Z.R₁.R ⊔ Algebra.adjoin k (Set.range a)) :=
      LocalHenselization.localHenselization_centerSubalgebra _
    have hS₁' : (S₁ : Set Ω) = localHenselization Y.pushedGround (normValuation Ω) (centerSubalgebraSupAdjoin Z.R₁ a) := by rw [hS₁, hC']
    have hx0 : Z.R₁.x i ≠ 0 := Z.R₁.valIndep.1 i
    set c := g₁ (Z.R₁.x i) / Z.R₁.x i with hc
    have hcm : c ∈ S₁ := by rw [← SetLike.mem_coe, hS₁']; exact hg.stab.2 i
    have hc1 : normValuation Ω c = 1 := by
      have : ‖c‖ = 1 := by rw [hc, norm_div, hg.iso, div_self (norm_ne_zero_iff.2 hx0)]
      show ‖c‖₊ = 1
      exact NNReal.eq this
    have hci : c⁻¹ ∈ localHenselization Y.pushedGround (normValuation Ω) (centerSubalgebraSupAdjoin Z.R₁ a) := by rw [← hS₁']; exact hinv c hcm hc1
    rw [hL] at hci ⊢
    rw [← hSt.1] at hci
    obtain ⟨z, hz, hzc⟩ := hci
    have : g₁.symm (Z.R₁.x i) / Z.R₁.x i = z := by
      have e : g₁ z = (g₁ (Z.R₁.x i) / Z.R₁.x i)⁻¹ := hzc
      rw [inv_div] at e
      apply g₁.injective
      rw [map_div₀, AlgEquiv.apply_symm_apply, e]
    rw [this]
    exact hz

end
end AutomorphismAction
end StableToricRefinement
end Desingularization.LogResolution.PushedBall
