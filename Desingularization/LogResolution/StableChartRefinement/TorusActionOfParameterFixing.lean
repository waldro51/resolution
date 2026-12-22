module

public import Desingularization.LogResolution.StableChartRefinement.CenteredPointImage
public import Desingularization.LogResolution.StableChartRefinement.PointCompAutomorphismExtension
public import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.HenselizationOver
public import Desingularization.LogResolution.StableChartRefinement.BaseFieldImage
public import Desingularization.LogResolution.HahnFieldEmbeddings.LetterOfFamily
public import Desingularization.LogResolution.ValuationCharts.NewtonIteration
public import Desingularization.LogResolution.StableChartRefinement.ImageGenerators
public import Desingularization.LogResolution.StableChartRefinement.MonomialSumAdjoinTuple

@[expose] public section

section ParameterFixingAutomorphism

open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation Desingularization.LogResolution.AdditiveWords.GaussTupleAppend

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] [IsAlgClosed Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {κg : Subfield Ω} [Desingularization.LogResolution.IsPerfectPrimeField k]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem mem_of_mem_firstChart_centerRing (X : ChartTower p K a FF ℓA) (S : Subalgebra k Ω) (hS : (S : Set Ω) = localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin X.C₂ a))
    {f : Ω} (hf : f ∈ X.C₁.R) : f ∈ S := by
  rw [← SetLike.mem_coe, hS]
  exact mem_localHenselization_of_mem_centerSubalgebraAdjoin X ⟨f, (le_sup_left : X.C₂.R ≤ _) ((X.h₂ true).le.1.1 hf), 1, Subalgebra.one_mem _,
    by simp, by simp⟩

theorem exists_fixesParameterAndMatchesPoints (hBig : IsLargeHahnField k Ω) (hLH : PointsExtendToHenselization k Ω) (hP1 : ExistsProductChart k Ω)
    (Y : PushedValuation X) (hY : PushedHasSmallerCorank Y) (hg1 : IsGaussTuple (normValuation Ω) Y.Q.fieldRange.val (Fin.append a Y.c) 1)
    (hga : IsGaussTuple (normValuation Ω) K.val a 1) (hKfin : IsSmall K) (hIso : AutomorphismPreservesGaussNorm Y) (hPt : ExistsUniquePoint Y)
    (hSex : ∃ S : Subalgebra k Ω, (S : Set Ω) = localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin X.C₂ a) ∧ ∀ f ∈ S, normValuation Ω f = 1 → f⁻¹ ∈ S)
    (hCU : ∀ Qa : adjoinTuple K a →ₐ[k] Ω, (∀ f : K, Qa (IntermediateField.inclusion le_sup_left f) = imageOnBase Y f) →
      (∀ i, Qa ⟨a i, apply_mem_adjoinTuple i⟩ = a i) →
      IsGaussTuple (normValuation Ω) Qa.fieldRange.val (Fin.append Y.c ![Y.u]) (Fin.append 1 ![Y.ru]))
    (hSymm : ∀ (t : Fin n) (S : Subalgebra k Ω), (S : Set Ω) = localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin X.C₂ a) →
      (∀ f ∈ S, normValuation Ω f = 1 → f⁻¹ ∈ S) → ∀ (π : S →ₐ[k] Ω), IsPointOfImage Y S π → ∀ (g₁ : Ω ≃ₐ[k] Ω), (∀ z, ‖g₁ z‖ = ‖z‖) →
      (∀ i, g₁ (a i) = a i) → (∀ (f₀ f' : S), (f₀ : Ω) ∈ X.C₁.R → (f' : Ω) = (FF t).g f₀ → g₁ (π f₀) = π f') →
      ∀ (f₀ f' : S), (f₀ : Ω) ∈ X.C₁.R → (f' : Ω) = (FF t).g.symm f₀ → g₁ (π f') = π f₀)
    (hInd' : ∀ (t : Fin n) (S : Subalgebra k Ω) (hS : (S : Set Ω) = localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin X.C₂ a)),
      (∀ f ∈ S, normValuation Ω f = 1 → f⁻¹ ∈ S) → ∀ (π : S →ₐ[k] Ω), IsPointOfImage Y S π → ∀ (Qa : adjoinTuple K a →ₐ[k] Ω),
      (∀ f : K, Qa (IntermediateField.inclusion le_sup_left f) = imageOnBase Y f) → (∀ i, Qa ⟨a i, apply_mem_adjoinTuple i⟩ = a i) →
      (∀ q : MvPolynomial (Fin N) K, Qa (evalTupleHom le_sup_left apply_mem_adjoinTuple q) = eval₂ (imageOnBase Y : K →+* Ω) a q) →
      ∀ (σ₁ : adjoinTuple K a →ₐ[k] Ω), (∀ z : firstChartRingAdjoin X, σ₁ ⟨z, mem_adjoinTuple_of_mem_firstChartRingAdjoin X z z.2⟩ = pointCompAutomorphism X t S hS π z) →
      ∀ (g₁ : Ω ≃ₐ[k] Ω), (∀ x, g₁ (Qa x) = σ₁ x) →
      ∀ (Qa' : adjoinTuple (adjoinTuple K ![Y.u]) a →ₐ[k] Ω),
        (∀ (f : adjoinTuple K ![Y.u]) (f' : adjoinTuple (adjoinTuple K ![Y.u]) a), (f : Ω) = f' → Qa' f' = Y.Q f) →
        (∀ i (f' : adjoinTuple (adjoinTuple K ![Y.u]) a), (f' : Ω) = a i → Qa' f' = a i) →
        ∀ (f : adjoinTuple K ![Y.u]) (h : adjoinTuple (adjoinTuple K ![Y.u]) a), (f : Ω) ∈ K → (FF t).g f = h → g₁ (Y.Q f) = Qa' h) :
    ∀ t, ∃ Φ₁ : AutomorphismFamily Y.pushedGround Y.Q.fieldRange (Fin.append a Y.c), FixesParameterAndMatchesPoints Y t Φ₁ := by
  intro t
  obtain ⟨S, hS, hSinv⟩ := hSex
  obtain ⟨⟨π, hπ⟩, huniq⟩ := hPt S hS
  obtain ⟨Qa, hQK, hQa_a, hQa⟩ := exists_algHom_adjoinTuple_extending_imageOnBase Y hg1 hga
  obtain ⟨σ₁, g₁, hσR, hg₁n, hg₁Q, hg₁c, hg₁u⟩ :=
    exists_isometric_algEquiv_extending_point hBig hLH hP1 Y hY hg1 hga hKfin hIso t S hS π hπ Qa hQK hQa_a hQa (hCU Qa hQK hQa_a)
  have hRS : ∀ w ∈ centerSubalgebraSupAdjoin X.C₂ a, w ∈ S := fun w hw => by
    rw [← SetLike.mem_coe, hS]; exact mem_localHenselization_of_mem_centerSubalgebraAdjoin X hw
  have hR1Ra : ∀ f ∈ X.C₁.R, f ∈ centerSubalgebraSupAdjoin X.C₂ a := fun f hf =>
    ⟨f, (le_sup_left : X.C₂.R ≤ _) ((X.h₂ true).le.1.1 hf), 1, Subalgebra.one_mem _, by simp, by simp⟩
  have hπR1 : ∀ (f₀ : S) (hf : (f₀ : Ω) ∈ X.C₁.R), π f₀ = Qa ⟨f₀, mem_adjoinTuple_of_mem_firstChartRingAdjoin X _ ((le_sup_left : X.C₁.R ≤ firstChartRingAdjoin X) hf)⟩ :=
    fun f₀ hf => apply_eq_of_isPointOfImage Y hY hg1 hga Qa hQK hQa_a hQa S hRS π hπ f₀ (hR1Ra _ hf)
  have hg₁R : ∀ (f₀ f' : S), (f₀ : Ω) ∈ X.C₁.R → (f' : Ω) = (FF t).g f₀ → g₁ (π f₀) = π f' := by
    intro f₀ f' hf hf'
    rw [hπR1 f₀ hf, hg₁Q, hσR ⟨f₀, (le_sup_left : X.C₁.R ≤ firstChartRingAdjoin X) hf⟩, pointCompAutomorphism_apply]
    congr 1; exact Subtype.ext hf'.symm
  have hg₁a : ∀ i, g₁ (a i) = a i := by
    intro i
    have ha : a i ∈ firstChartRingAdjoin X := (le_sup_right : Algebra.adjoin k (range a) ≤ firstChartRingAdjoin X) (Algebra.subset_adjoin ⟨i, rfl⟩)
    have e1 : Qa ⟨a i, mem_adjoinTuple_of_mem_firstChartRingAdjoin X _ ha⟩ = a i := hQa_a i
    have := hg₁Q ⟨a i, mem_adjoinTuple_of_mem_firstChartRingAdjoin X _ ha⟩
    rw [e1, hσR ⟨a i, ha⟩, pointCompAutomorphism_apply] at this
    rw [this]
    have hai : (FF t).g (a i) = a i := (FF t).apply_param_eq i
    exact hπ.2.2 i _ (by simp [hai])
  have hsym := hSymm t S hS hSinv π hπ g₁ hg₁n hg₁a hg₁R
  let L' := adjoinTuple Y.Q.fieldRange (Fin.append a Y.c)
  have haL : ∀ i, a i ∈ L' := fun i => (le_sup_right : adjoin k _ ≤ L') (subset_adjoin k _ ⟨Fin.castAdd _ i, by simp⟩)
  have hcL : ∀ i, Y.c i ∈ L' := fun i => (le_sup_right : adjoin k _ ≤ L') (subset_adjoin k _ ⟨Fin.natAdd _ i, by simp⟩)
  have huQ : Y.u ∈ Y.Q.fieldRange :=
    ⟨⟨Y.u, (le_sup_right : adjoin k _ ≤ adjoinTuple K ![Y.u]) (subset_adjoin k _ ⟨0, rfl⟩)⟩, Y.Q_u _ rfl⟩
  have huL : Y.u ∈ L' := (le_sup_left : Y.Q.fieldRange ≤ L') huQ
  have hKQ : ∀ (x : Ω) (hx : x ∈ K), Y.Q ⟨x, (le_sup_left : K ≤ adjoinTuple K ![Y.u]) hx⟩ =
      Qa (IntermediateField.inclusion le_sup_left ⟨x, hx⟩) := fun x hx => by rw [hQK]; rfl
  have hF0L : Qa.fieldRange ≤ L' := by
    rintro _ ⟨x, rfl⟩
    refine forall_map_mem_of_mem_sup_adjoin (L₀ := K) (s := range a) Qa L' (fun x hx => ?_) (fun x hx => ?_) x
    · rw [show (⟨x, _⟩ : adjoinTuple K a) = IntermediateField.inclusion le_sup_left ⟨x, hx⟩ from rfl, hQK]
      exact (le_sup_left : Y.Q.fieldRange ≤ L') ⟨_, rfl⟩
    · obtain ⟨i, rfl⟩ := hx
      rw [show (⟨a i, _⟩ : adjoinTuple K a) = ⟨a i, apply_mem_adjoinTuple i⟩ from rfl, hQa_a]; exact haL i
  let Eh := RelativeHenselization.sharpClosureIntermediateField Y.pushedGround L'
  have hL'h : ∀ y ∈ L', y ∈ Eh := fun y hy => RelativeHenselization.le_sharpClosureIntermediateField hy
  have hκQa : ∀ c ∈ Y.pushedGround, c ∈ Qa.fieldRange := by
    rintro _ ⟨c, hc, rfl⟩
    exact ⟨_, (hKQ c (X.mem_of_mem_ground _ hc)).symm⟩
  have hπE : ∀ z : S, π z ∈ Eh := fun z =>
    RelativeHenselization.henselizationOver_mono hκQa hF0L (mem_henselizationOver_of_isPointOfImage hLH hP1 Y hY hg1 hga S hS π hπ Qa hQK hQa_a hQa z)
  have hσh : ∀ x, σ₁ x ∈ Eh := by
    intro x
    obtain ⟨y, hy, z, hz, -, hx⟩ := exists_eq_div_of_mem_firstChartRingAdjoin X x x.2
    have ex : x = (⟨y, mem_adjoinTuple_of_mem_firstChartRingAdjoin X y hy⟩ : adjoinTuple K a) / ⟨z, mem_adjoinTuple_of_mem_firstChartRingAdjoin X z hz⟩ := Subtype.ext (by rw [hx]; rfl)
    rw [ex, map_div₀, hσR ⟨y, hy⟩, hσR ⟨z, hz⟩, pointCompAutomorphism_apply, pointCompAutomorphism_apply]
    exact Eh.div_mem (hπE _) (hπE _)
  have hu0 : ∀ (x : Ω) (hx : x ∈ range ![Y.u]), x = Y.u := by
    rintro x ⟨i, rfl⟩; rw [Subsingleton.elim i 0]; rfl
  have hmemQ : ∀ y ∈ Y.Q.fieldRange, g₁ y ∈ Eh := by
    rintro _ ⟨x, rfl⟩
    refine forall_map_mem_of_mem_sup_adjoin (L₀ := K) (s := range ![Y.u]) ((g₁ : Ω →ₐ[k] Ω).comp Y.Q) Eh
      (fun x hx => ?_) (fun x hx => ?_) x
    · show g₁ (Y.Q _) ∈ Eh
      rw [hKQ x hx, hg₁Q]; exact hσh _
    · show g₁ (Y.Q _) ∈ Eh
      have hx' := hu0 x hx
      subst hx'
      rw [Y.Q_u _ rfl, hg₁u]; exact hL'h _ huL
  have hsymQ : ∀ (x : Ω) (hx : x ∈ X.C₁.R),
      g₁.symm (Y.Q ⟨x, (le_sup_left : K ≤ adjoinTuple K ![Y.u]) (mem_of_mem_centerRing X.C₁ hx)⟩) ∈ Eh := by
    intro x hx
    let f₀ : S := ⟨x, mem_of_mem_firstChart_centerRing X S hS hx⟩
    let f' : S := ⟨(FF t).g.symm x, by rw [← SetLike.mem_coe, hS]; exact (X.g_mem t x hx).2⟩
    have hQf : Y.Q ⟨x, (le_sup_left : K ≤ adjoinTuple K ![Y.u]) (mem_of_mem_centerRing X.C₁ hx)⟩ = π f₀ :=
      (hπ.2.1 _ f₀ ((X.h₂ true).le.1.1 hx) rfl).symm
    rw [hQf, ← hsym f₀ f' hx rfl, AlgEquiv.symm_apply_apply]
    exact hπE f'
  have hmemQ' : ∀ y ∈ Y.Q.fieldRange, g₁.symm y ∈ Eh := by
    rintro _ ⟨x, rfl⟩
    refine forall_map_mem_of_mem_sup_adjoin (L₀ := K) (s := range ![Y.u]) ((g₁.symm : Ω →ₐ[k] Ω).comp Y.Q) Eh
      (fun x hx => ?_) (fun x hx => ?_) x
    · show g₁.symm (Y.Q _) ∈ Eh
      obtain ⟨_, B, hB, hR⟩ := X.C₁.aff
      obtain ⟨g, hg, h, hh, rfl⟩ := (hB.2.2 x).1 hx
      have hBR : ∀ y ∈ B, y ∈ X.C₁.R := fun y hy => by
        rw [← SetLike.mem_coe, hR]; exact ⟨y, hy, 1, B.one_mem, by simp, by simp⟩
      have e : (⟨g / h, (le_sup_left : K ≤ adjoinTuple K ![Y.u]) hx⟩ : adjoinTuple K ![Y.u]) =
          ⟨g, (le_sup_left : K ≤ adjoinTuple K ![Y.u]) (mem_of_mem_centerRing X.C₁ (hBR g hg))⟩ /
          ⟨h, (le_sup_left : K ≤ adjoinTuple K ![Y.u]) (mem_of_mem_centerRing X.C₁ (hBR h hh))⟩ := Subtype.ext (by simp)
      rw [e, map_div₀, map_div₀]
      exact Eh.div_mem (hsymQ g (hBR g hg)) (hsymQ h (hBR h hh))
    · show g₁.symm (Y.Q _) ∈ Eh
      have hx' := hu0 x hx
      subst hx'
      rw [Y.Q_u _ rfl, ← hg₁u, AlgEquiv.symm_apply_apply]; exact hL'h _ huL
  have hfix : ∀ i, g₁ (Fin.append a Y.c i) = Fin.append a Y.c i := fun i =>
    Fin.addCases (fun j => by simp [hg₁a]) (fun j => by simp [hg₁c]) i
  have hfixs : ∀ i, g₁.symm (Fin.append a Y.c i) = Fin.append a Y.c i := fun i => by
    conv_lhs => rw [← hfix i]
    exact AlgEquiv.symm_apply_apply _ _
  have hmemL : ∀ i, Fin.append a Y.c i ∈ L' := fun i =>
    (le_sup_right : adjoin k _ ≤ L') (subset_adjoin k _ ⟨i, rfl⟩)
  have h1 : ∀ y ∈ L', g₁ y ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver Y.pushedGround (normValuation Ω) L' :=
    RelativeHenselization.apply_mem_henselizationOver_of_generators g₁ _ hmemQ (by rintro _ ⟨i, rfl⟩; rw [hfix]; exact RelativeHenselization.mem_henselizationOver_of_mem (hmemL i))
  have h2 : ∀ y ∈ L', g₁.symm y ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver Y.pushedGround (normValuation Ω) L' :=
    RelativeHenselization.apply_mem_henselizationOver_of_generators g₁.symm _ hmemQ' (by rintro _ ⟨i, rfl⟩; rw [hfixs]; exact RelativeHenselization.mem_henselizationOver_of_mem (hmemL i))
  have hlk : ∃ ρ : ℝ, ρ < 1 ∧ ∀ c ∈ Y.pushedGround, ‖g₁ c - c‖ ≤ ρ := by
    obtain ⟨θ, hθ, hb⟩ := exists_norm_le_lt_one_of_isCentredPoint hLH hP1 X.C₂ X.secondChart_isCenterOfFiniteType X.full hga S hS π ⟨hπ.1.1, fun i => Fin.elim0 i⟩
    obtain ⟨ρ, hρ, hl⟩ := (FF t).linked
    refine ⟨θ, hθ, ?_⟩
    rintro _ ⟨c, hc, rfl⟩
    have hc1 : (c : Ω) ∈ X.C₁.R := mem_centerRing_of_isCenterOfFiniteType X.G₁ _ hc
    let f₀ : S := ⟨c, mem_of_mem_firstChart_centerRing X S hS hc1⟩
    let f' : S := ⟨(FF t).g c, by rw [← SetLike.mem_coe, hS]; exact (X.g_mem t _ hc1).1⟩
    have hQf : Y.Q c = π f₀ := (hπ.2.1 c f₀ ((X.h₂ true).le.1.1 hc1) rfl).symm
    show ‖g₁ (Y.Q c) - Y.Q c‖ ≤ θ
    rw [hQf, hg₁R f₀ f' hc1 rfl, ← map_sub]
    exact hb _ ((hl _ hc).trans_lt hρ)
  have hV : IsSmallFiniteTypeOverGround Y.pushedGround L' := hY.2.2.2.2.1.1.adjoinTuple norm_algebraMap_eq_one_of_ne_zero _
  let Φ₁ : AutomorphismFamily Y.pushedGround Y.Q.fieldRange (Fin.append a Y.c) :=
    { g := g₁, iso := hg₁n, apply_param_eq := hfix, linked := hlk,
      hens_eq := RelativeHenselization.image_henselizationOver_eq hV.isFFiniteSubfield hV.mem_of_mem_ground (RelativeHenselization.norm_eq_one_of_isAffineModel_of_ne_zero hV.1.choose_spec) g₁ hg₁n hlk h1 h2 }
  refine ⟨Φ₁, hg₁u, ?_, hInd' t S hS hSinv π hπ Qa hQK hQa_a hQa σ₁ hσR g₁ hg₁Q⟩
  intro S' hS' π' hpt' hQ' ha' f hf f'
  have hSS : S' = S := SetLike.coe_injective (hS'.trans hS.symm)
  subst hSS
  have hππ : π' = π := huniq π' π ⟨hpt', hQ', ha'⟩ hπ
  subst hππ
  let f₀ : S' := ⟨f, mem_of_mem_firstChart_centerRing X S' hS hf⟩
  have hQf : Y.Q f = π' f₀ := (hπ.2.1 f f₀ ((X.h₂ true).le.1.1 hf) rfl).symm
  refine ⟨fun hf' => ?_, fun hf' => ?_⟩
  · show g₁ (Y.Q f) = π' f'
    rw [hQf]; exact hg₁R f₀ f' hf hf'
  · show g₁.symm (Y.Q f) = π' f'
    rw [hQf, ← hsym f₀ f' hf hf', AlgEquiv.symm_apply_apply]

end
end Desingularization.LogResolution.PushedBall.PushedFamilies

end ParameterFixingAutomorphism

section AlgEquivSymmMap

open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies
open Desingularization.LogResolution.LocalMonomialization

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {κg : Subfield Ω} [Desingularization.LogResolution.IsPerfectPrimeField k]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem map_symm_toAlgEquiv_of_map_toAlgEquiv (Y : PushedValuation X) (t : Fin n) (S : Subalgebra k Ω)
    (hS : (S : Set Ω) = localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin X.C₂ a)) (hSinv : ∀ f ∈ S, normValuation Ω f = 1 → f⁻¹ ∈ S)
    (π : S →ₐ[k] Ω) (hπ : IsPointOfImage Y S π) (g₁ : Ω ≃ₐ[k] Ω) (hg₁n : ∀ z, ‖g₁ z‖ = ‖z‖) (hg₁a : ∀ i, g₁ (a i) = a i)
    (hg₁R : ∀ (f₀ f' : S), (f₀ : Ω) ∈ X.C₁.R → (f' : Ω) = (FF t).g f₀ → g₁ (π f₀) = π f') :
    ∀ (f₀ f' : S), (f₀ : Ω) ∈ X.C₁.R → (f' : Ω) = (FF t).g.symm f₀ → g₁ (π f') = π f₀ := by
  have hRS2 : centerSubalgebraSupAdjoin X.C₂ a ≤ S := fun z hz => by
    rw [← SetLike.mem_coe, hS]; exact mem_localHenselization_of_mem_centerSubalgebraAdjoin X hz
  have hC12 : X.C₁.R ≤ X.C₂.R := (X.h₂ true).le.1.1
  have h12 : centerSubalgebraSupAdjoin X.C₁ a ≤ centerSubalgebraSupAdjoin X.C₂ a := by
    rintro z ⟨g', hg', h', hh', h1, e⟩
    exact ⟨g', sup_le_sup_right hC12 _ hg', h', sup_le_sup_right hC12 _ hh', h1, e⟩
  have hS1 : centerSubalgebraSupAdjoin X.C₁ a ≤ S := fun z hz => hRS2 (h12 hz)
  have hC1Ra : ∀ z ∈ X.C₁.R, z ∈ centerSubalgebraSupAdjoin X.C₁ a := fun z hz =>
    ⟨z, (le_sup_left : X.C₁.R ≤ _) hz, 1, Subalgebra.one_mem _, by simp, by simp⟩
  have hw : ∀ z, normValuation Ω ((FF t).g z) = normValuation Ω z := fun z => Subtype.ext ((FF t).iso z)
  have hinvπ : ∀ (s s' : S), (s : Ω) * s' = 1 → π s' = (π s)⁻¹ := fun s s' h => by
    have h' : π s * π s' = 1 := by rw [← map_mul, show s * s' = 1 from Subtype.ext h, map_one]
    exact eq_inv_of_mul_eq_one_right h'
  let E : Subalgebra k Ω :=
    { carrier := {z | z ∈ S ∧ (FF t).g z ∈ S ∧
        ∀ (u v : S), (u : Ω) = (FF t).g z → (v : Ω) = z → π u = g₁ (π v)}
      mul_mem' := by
        rintro x y ⟨h1, h2, e⟩ ⟨h1', h2', e'⟩
        refine ⟨S.mul_mem h1 h1', by rw [map_mul]; exact S.mul_mem h2 h2', fun u v hu hv => ?_⟩
        have hu' : u = ⟨(FF t).g x, h2⟩ * ⟨(FF t).g y, h2'⟩ := Subtype.ext (by rw [hu, map_mul]; rfl)
        have hv' : v = ⟨x, h1⟩ * ⟨y, h1'⟩ := Subtype.ext (by rw [hv]; rfl)
        rw [hu', hv', map_mul, map_mul, map_mul, e ⟨_, h2⟩ ⟨x, h1⟩ rfl rfl, e' ⟨_, h2'⟩ ⟨y, h1'⟩ rfl rfl]
      add_mem' := by
        rintro x y ⟨h1, h2, e⟩ ⟨h1', h2', e'⟩
        refine ⟨S.add_mem h1 h1', by rw [map_add]; exact S.add_mem h2 h2', fun u v hu hv => ?_⟩
        have hu' : u = ⟨(FF t).g x, h2⟩ + ⟨(FF t).g y, h2'⟩ := Subtype.ext (by rw [hu, map_add]; rfl)
        have hv' : v = ⟨x, h1⟩ + ⟨y, h1'⟩ := Subtype.ext (by rw [hv]; rfl)
        rw [hu', hv', map_add, map_add, map_add, e ⟨_, h2⟩ ⟨x, h1⟩ rfl rfl, e' ⟨_, h2'⟩ ⟨y, h1'⟩ rfl rfl]
      algebraMap_mem' := fun c => by
        refine ⟨S.algebraMap_mem c, by rw [AlgEquiv.commutes]; exact S.algebraMap_mem c, fun u v hu hv => ?_⟩
        have hu' : u = algebraMap k S c := Subtype.ext (by rw [hu, AlgEquiv.commutes]; rfl)
        have hv' : v = algebraMap k S c := Subtype.ext (by rw [hv]; rfl)
        rw [hu', hv', AlgHom.commutes, AlgEquiv.commutes] }
  have hC1E : X.C₁.R ≤ E := fun z hz => by
    refine ⟨hS1 (hC1Ra z hz), by rw [← SetLike.mem_coe, hS]; exact (X.g_mem t z hz).1, fun u v hu hv => ?_⟩
    exact (hg₁R v u (by rw [hv]; exact hz) (by rw [hu, hv])).symm
  have haE : Algebra.adjoin k (Set.range a) ≤ E := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    have hai : a i ∈ S := hRS2 (mem_centerSubalgebraAdjoin_secondChart X i)
    refine ⟨hai, by rw [(FF t).apply_param_eq i]; exact hai, fun u v hu hv => ?_⟩
    rw [hπ.2.2 i u (by rw [hu, (FF t).apply_param_eq i]), hπ.2.2 i v hv, hg₁a]
  have hR1E : firstChartRingAdjoin X ≤ E := sup_le hC1E haE
  have hinvE : ∀ z ∈ E, normValuation Ω z = 1 → z⁻¹ ∈ E := by
    rintro z ⟨h1, h2, e⟩ hz1
    have hz0 : z ≠ 0 := by rintro rfl; simp at hz1
    have hgz1 : normValuation Ω ((FF t).g z) = 1 := by rw [hw]; exact hz1
    have hgz0 : (FF t).g z ≠ 0 := by intro h0; rw [h0] at hgz1; simp at hgz1
    refine ⟨hSinv z h1 hz1, by rw [map_inv₀]; exact hSinv _ h2 hgz1, fun u v hu hv => ?_⟩
    rw [hinvπ ⟨_, h2⟩ u (by rw [hu, map_inv₀]; exact mul_inv_cancel₀ hgz0),
      hinvπ ⟨z, h1⟩ v (by rw [hv]; exact mul_inv_cancel₀ hz0), map_inv₀, e ⟨_, h2⟩ ⟨z, h1⟩ rfl rfl]
  have hRaE : centerSubalgebraSupAdjoin X.C₁ a ≤ E := by
    rintro z ⟨g', hg', h', hh', h1, rfl⟩
    rw [div_eq_mul_inv]
    exact E.mul_mem (hR1E hg') (hinvE _ (hR1E hh') h1)
  have hgS : ∀ f : centerSubalgebraSupAdjoin X.C₁ a, (FF t).g f ∈ S := fun f => (hRaE f.2).2.1
  have hPt2 : IsCentredPoint (centerSubalgebraSupAdjoin X.C₂ a) X.C₂.x (π.comp (Subalgebra.inclusion hRS2)) := by
    refine ⟨fun f => ?_, fun i f hf => ?_⟩
    · have h := hπ.1.1 (Subalgebra.inclusion hRS2 f)
      rw [Subalgebra.coe_inclusion] at h
      rw [AlgHom.comp_apply]; exact h
    · rw [AlgHom.comp_apply]
      exact hπ.1.2 i _ (by rw [Subalgebra.coe_inclusion]; exact hf)
  have hP6 : π.comp (Subalgebra.inclusion hS1) ∈ X.Lev 6 := by
    have e : (π.comp (Subalgebra.inclusion hRS2)).comp (Subalgebra.inclusion h12) =
      π.comp (Subalgebra.inclusion hS1) := AlgHom.ext fun f => by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, Subalgebra.inclusion_inclusion]
    rw [← e]; exact X.lev_top h12 _ hPt2
  have hP2 : π.comp (Subalgebra.inclusion hS1) ∈ X.Lev 2 :=
    X.lev_anti 2 (X.lev_anti 3 (X.lev_anti 4 (X.lev_anti 5 hP6)))
  let π₂ : S →ₐ[k] Ω := (g₁ : Ω →ₐ[k] Ω).comp π
  have hπ₂app : ∀ f, π₂ f = g₁ (π f) := fun f => rfl
  have hπ₂ : IsCentredPoint S X.C₂.x π₂ := by
    refine ⟨fun f => ?_, fun i f hf => ?_⟩
    · rw [hπ₂app, hg₁n]; exact hπ.1.1 f
    · rw [hπ₂app, hg₁n]; exact hπ.1.2 i f hf
  have hfwd : X.mφ true t (π.comp (Subalgebra.inclusion hS1)) = π₂.comp (Subalgebra.inclusion hS1) := by
    ext f
    rw [X.mφ_eq S hS1 hS π hπ.1 true t f ⟨_, hgS f⟩ (by rw [if_pos rfl]), AlgHom.comp_apply, hπ₂app]
    exact (hRaE f.2).2.2 ⟨_, hgS f⟩ (Subalgebra.inclusion hS1 f) rfl (Subalgebra.coe_inclusion _ _)
  have hinv : X.mφ false t (X.mφ true t (π.comp (Subalgebra.inclusion hS1))) = π.comp (Subalgebra.inclusion hS1) :=
    (X.m_inv _ hP2 true).2 t
  intro f₀ f' hf₀ hf'
  have e1 : X.mφ false t (π₂.comp (Subalgebra.inclusion hS1)) ⟨f₀, hC1Ra _ hf₀⟩ =
      (π.comp (Subalgebra.inclusion hS1)) ⟨f₀, hC1Ra _ hf₀⟩ := by rw [← hfwd, hinv]
  rw [X.mφ_eq S hS1 hS π₂ hπ₂ false t _ f' (by rw [hf', if_neg Bool.false_ne_true])] at e1
  rw [hπ₂app, AlgHom.comp_apply] at e1
  exact e1.trans (congrArg π (Subtype.ext (by rw [Subalgebra.coe_inclusion])))

end
end Desingularization.LogResolution.PushedBall.PushedFamilies

end AlgEquivSymmMap

section EmbeddingMapOfAlgEquiv

section HenselizationOverGaussTuple

open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation Desingularization.LogResolution.AdditiveWords.GaussTupleAppend

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {κg : Subfield Ω}

theorem mem_of_mem_henselizationOver_of_isGaussTuple [CompleteSpace Ω] {L : IntermediateField k Ω} {u : Ω} {ru : ℝ≥0} (hru : 0 < ru)
    (hG : IsGaussTuple (normValuation Ω) L.val ![u] ![ru]) {z : Ω} (hz : z ∈ L ⊔ adjoin k (range ![u]))
    (hzh : z ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) L) : z ∈ L := by
  classical
  let E := RelativeHenselization.sharpClosureIntermediateField κg L
  have hLE : L ≤ E := RelativeHenselization.le_sharpClosureIntermediateField
  have hGE : IsGaussTuple (normValuation Ω) E.val ![u] ![ru] := by
    refine isGaussTuple_of_dense hG fun y hy ε hε => ?_
    obtain ⟨c, hc, hlt⟩ := Metric.mem_closure_iff.1 (RelativeHenselization.mem_closure_of_mem_henselizationOver (RelativeHenselization.mem_sharpClosureIntermediateField_iff.1 hy)) ε hε
    exact ⟨c, hc, by rwa [dist_eq_norm] at hlt⟩
  let M : IntermediateField k Ω := L ⊔ adjoin k (range ![u])
  have hM2 : ∀ i, (![u] : Fin 1 → Ω) i ∈ M := fun i => (le_sup_right : adjoin k (range ![u]) ≤ M)
    (subset_adjoin k _ ⟨i, rfl⟩)
  obtain ⟨P, R, hPR⟩ := exists_eq_evalTupleHom_div (le_sup_left : L ≤ M) hM2 le_rfl ⟨z, hz⟩
  have hv := congrArg Subtype.val hPR
  simp only [IntermediateField.coe_div, coe_evalTupleHom] at hv
  by_cases hR : eval₂ (L.val : L →+* Ω) ![u] R = 0
  · rw [hR, div_zero] at hv; rw [hv]; exact zero_mem L
  have hinj := injective_eval₂Hom_of_isGaussTuple hGE (fun i => by fin_cases i; simpa using hru)
  let ι : L →+* E := ((IntermediateField.inclusion hLE : L →ₐ[k] E) : L →+* E)
  have hι : (E.val : E →+* Ω).comp ι = (L.val : L →+* Ω) := by ext; rfl
  have key : MvPolynomial.map ι P = C ⟨z, hzh⟩ * MvPolynomial.map ι R := by
    apply hinj
    simp only [coe_eval₂Hom, eval₂_map, eval₂_mul, eval₂_C, hι]
    show _ = z * _
    rw [hv, div_mul_cancel₀ _ hR]
  have hR0 : R ≠ 0 := by rintro rfl; exact hR (by simp)
  obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 hR0
  have hc := congrArg (fun q => ((q.coeff d : E) : Ω)) key
  simp only [coeff_map, coeff_C_mul] at hc
  change ((P.coeff d : L) : Ω) = z * ((R.coeff d : L) : Ω) at hc
  have hd' : ((R.coeff d : L) : Ω) ≠ 0 := fun h0 => hd (Subtype.ext h0)
  have : z = ((P.coeff d : L) : Ω) / ((R.coeff d : L) : Ω) := by rw [hc, mul_div_cancel_right₀ _ hd']
  rw [this]
  exact L.div_mem (P.coeff d).2 (R.coeff d).2

theorem exists_eq_div_of_mem_adjoinTuple {K : IntermediateField k Ω} {N : ℕ} (a : Fin N → Ω) (C : ValuationChart (normValuation Ω) K) :
    ∀ x ∈ adjoinTuple K a, ∃ y ∈ C.R ⊔ Algebra.adjoin k (range a), ∃ z ∈ C.R ⊔ Algebra.adjoin k (range a),
      z ≠ 0 ∧ x = y / z := by
  classical
  let B' : Subalgebra k Ω := C.R ⊔ Algebra.adjoin k (range a)
  let F' : IntermediateField k Ω :=
    { carrier := {x | ∃ y ∈ B', ∃ z ∈ B', z ≠ 0 ∧ x = y / z}
      mul_mem' := by
        rintro _ _ ⟨y, hy, z, hz, hz0, rfl⟩ ⟨y', hy', z', hz', hz0', rfl⟩
        exact ⟨y * y', mul_mem hy hy', z * z', mul_mem hz hz', mul_ne_zero hz0 hz0', by rw [div_mul_div_comm]⟩
      one_mem' := ⟨1, one_mem _, 1, one_mem _, one_ne_zero, by simp⟩
      add_mem' := by
        rintro _ _ ⟨y, hy, z, hz, hz0, rfl⟩ ⟨y', hy', z', hz', hz0', rfl⟩
        exact ⟨y * z' + z * y', add_mem (mul_mem hy hz') (mul_mem hz hy'), z * z', mul_mem hz hz',
          mul_ne_zero hz0 hz0', by rw [div_add_div _ _ hz0 hz0']⟩
      zero_mem' := ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, by simp⟩
      algebraMap_mem' := fun c => ⟨algebraMap k Ω c, Subalgebra.algebraMap_mem _ c, 1, one_mem _, one_ne_zero, by simp⟩
      inv_mem' := by
        rintro _ ⟨y, hy, z, hz, hz0, rfl⟩
        by_cases hy0 : y = 0
        · exact ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, by simp [hy0]⟩
        · exact ⟨z, hz, y, hy, hy0, by rw [inv_div]⟩ }
  have hK : K ≤ F' := by
    intro x hx
    obtain ⟨_, B, hB, hR⟩ := C.aff
    obtain ⟨g, hg, h, hh, rfl⟩ := (hB.2.2 x).1 hx
    have hBR : ∀ y ∈ B, y ∈ B' := fun y hy => (le_sup_left : C.R ≤ B') (by
      rw [← SetLike.mem_coe, hR]; exact ⟨y, hy, 1, B.one_mem, by simp, by simp⟩)
    by_cases h0 : h = 0
    · exact ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, by simp [h0]⟩
    · exact ⟨g, hBR g hg, h, hBR h hh, h0, rfl⟩
  have ha : adjoin k (range a) ≤ F' := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact ⟨a i, (le_sup_right : Algebra.adjoin k (range a) ≤ B') (Algebra.subset_adjoin ⟨i, rfl⟩), 1, one_mem _,
      one_ne_zero, by simp⟩
  intro x hx
  exact sup_le hK ha hx

end
end Desingularization.LogResolution.PushedBall.PushedFamilies

end HenselizationOverGaussTuple

section EmbeddingMapOfAlgEquiv

open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {κg : Subfield Ω} [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem map_embedding_eq_of_toAlgEquiv_apply (Y : PushedValuation X) (hY : PushedHasSmallerCorank Y) (hg1 : IsGaussTuple (normValuation Ω) Y.Q.fieldRange.val (Fin.append a Y.c) 1)
    (hga : IsGaussTuple (normValuation Ω) K.val a 1) (t : Fin n) (S : Subalgebra k Ω)
    (hS : (S : Set Ω) = localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin X.C₂ a)) (hSinv : ∀ f ∈ S, normValuation Ω f = 1 → f⁻¹ ∈ S)
    (π : S →ₐ[k] Ω) (hπ : IsPointOfImage Y S π) (Qa : adjoinTuple K a →ₐ[k] Ω)
    (hQK : ∀ f : K, Qa (IntermediateField.inclusion le_sup_left f) = imageOnBase Y f) (hQa_a : ∀ i, Qa ⟨a i, apply_mem_adjoinTuple i⟩ = a i)
    (hQa : ∀ q : MvPolynomial (Fin N) K, Qa (evalTupleHom le_sup_left apply_mem_adjoinTuple q) = eval₂ (imageOnBase Y : K →+* Ω) a q)
    (σ₁ : adjoinTuple K a →ₐ[k] Ω) (hσR : ∀ z : firstChartRingAdjoin X, σ₁ ⟨z, mem_adjoinTuple_of_mem_firstChartRingAdjoin X z z.2⟩ = pointCompAutomorphism X t S hS π z)
    (g₁ : Ω ≃ₐ[k] Ω) (hg₁ : ∀ x, g₁ (Qa x) = σ₁ x) :
    ∀ (Qa' : adjoinTuple (adjoinTuple K ![Y.u]) a →ₐ[k] Ω),
      (∀ (f : adjoinTuple K ![Y.u]) (f' : adjoinTuple (adjoinTuple K ![Y.u]) a), (f : Ω) = f' → Qa' f' = Y.Q f) →
      (∀ i (f' : adjoinTuple (adjoinTuple K ![Y.u]) a), (f' : Ω) = a i → Qa' f' = a i) →
      ∀ (f : adjoinTuple K ![Y.u]) (h : adjoinTuple (adjoinTuple K ![Y.u]) a), (f : Ω) ∈ K → (FF t).g f = h → g₁ (Y.Q f) = Qa' h := by
  intro Qa' hQ1 hQ2 f h hfK hfh
  have hle : adjoinTuple K a ≤ adjoinTuple (adjoinTuple K ![Y.u]) a := sup_le (le_sup_left.trans le_sup_left) le_sup_right
  have hQQ : Qa'.comp (IntermediateField.inclusion hle) = Qa := by
    refine algHom_ext_of_eq_on_tuple (le_sup_left : K ≤ adjoinTuple K a) apply_mem_adjoinTuple le_rfl (fun x => ?_) (fun i => ?_)
    · rw [AlgHom.comp_apply, hQK]
      exact hQ1 (IntermediateField.inclusion le_sup_left x) _ rfl
    · rw [AlgHom.comp_apply, hQa_a]
      exact hQ2 i _ rfl
  have hu : IsGaussTuple (normValuation Ω) (adjoinTuple K a).val ![Y.u] ![Y.ru] := by
    have := Desingularization.LogResolution.AdditiveWords.GaussTupleAppend.isGaussTuple_comp_of_injective Y.gauss (Fin.castAdd_injective 1 (X.e + X.e))
    simp only [Function.comp_def, Fin.append_left] at this
    exact this
  have hh : (h : Ω) ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple K a) := by
    rw [← hfh, ← (FF t).hens_eq]
    exact ⟨f, RelativeHenselization.mem_henselizationOver_of_mem ((le_sup_left : K ≤ adjoinTuple K a) hfK), rfl⟩
  have hz : (h : Ω) ∈ adjoinTuple K a ⊔ adjoin k (range ![Y.u]) :=
    (sup_le (sup_le (le_sup_left.trans le_sup_left) le_sup_right) (le_sup_right.trans le_sup_left) :
      adjoinTuple (adjoinTuple K ![Y.u]) a ≤ adjoinTuple K a ⊔ adjoin k (range ![Y.u])) h.2
  have hKa : (h : Ω) ∈ adjoinTuple K a := mem_of_mem_henselizationOver_of_isGaussTuple Y.ru_pos hu hz hh
  have e2 : Qa' h = Qa ⟨h, hKa⟩ := by rw [← hQQ]; rfl
  have e1 : Y.Q f = Qa (IntermediateField.inclusion le_sup_left (⟨f, hfK⟩ : K)) := by
    rw [hQK]; exact congrArg Y.Q (Subtype.ext rfl)
  rw [e1, hg₁, e2]
  have hfa : (f : Ω) ∈ adjoinTuple K a := (le_sup_left : K ≤ adjoinTuple K a) hfK
  obtain ⟨y, hy, z, hzR, hz0, hfyz⟩ := exists_eq_div_of_mem_firstChartRingAdjoin X f hfa
  have ex0 : IntermediateField.inclusion le_sup_left (⟨f, hfK⟩ : K) = (⟨f, hfa⟩ : adjoinTuple K a) := rfl
  have ex1 : (⟨f, hfa⟩ : adjoinTuple K a) * ⟨z, mem_adjoinTuple_of_mem_firstChartRingAdjoin X z hzR⟩ = ⟨y, mem_adjoinTuple_of_mem_firstChartRingAdjoin X y hy⟩ := Subtype.ext (by
    rw [IntermediateField.coe_mul]; show (f : Ω) * z = y; rw [hfyz, div_mul_cancel₀ _ hz0])
  rw [ex0]
  have hσy : σ₁ ⟨y, mem_adjoinTuple_of_mem_firstChartRingAdjoin X y hy⟩ = π ⟨(FF t).g y, toAlgEquiv_mem_of_mem_firstChartRingAdjoin X t S hS y hy⟩ := hσR ⟨y, hy⟩
  have hσz : σ₁ ⟨z, mem_adjoinTuple_of_mem_firstChartRingAdjoin X z hzR⟩ = π ⟨(FF t).g z, toAlgEquiv_mem_of_mem_firstChartRingAdjoin X t S hS z hzR⟩ := hσR ⟨z, hzR⟩
  have E1 : σ₁ ⟨f, hfa⟩ * π ⟨(FF t).g z, toAlgEquiv_mem_of_mem_firstChartRingAdjoin X t S hS z hzR⟩ = π ⟨(FF t).g y, toAlgEquiv_mem_of_mem_firstChartRingAdjoin X t S hS y hy⟩ := by
    rw [← hσz, ← hσy, ← map_mul, ex1]
  obtain ⟨P, hP, Q', hQ', hQ0, hPQ⟩ := exists_eq_div_of_mem_adjoinTuple a X.C₂ (h : Ω) hKa
  have hRS : ∀ z ∈ centerSubalgebraSupAdjoin X.C₂ a, z ∈ S := fun z hz => by
    rw [← SetLike.mem_coe, hS]; exact mem_localHenselization_of_mem_centerSubalgebraAdjoin X hz
  have hPRa : P ∈ centerSubalgebraSupAdjoin X.C₂ a := ⟨P, hP, 1, one_mem _, by simp, by simp⟩
  have hQRa : Q' ∈ centerSubalgebraSupAdjoin X.C₂ a := ⟨Q', hQ', 1, one_mem _, by simp, by simp⟩
  have agP := apply_eq_of_isPointOfImage Y hY hg1 hga Qa hQK hQa_a hQa S hRS π hπ P hPRa
  have agQ := apply_eq_of_isPointOfImage Y hY hg1 hga Qa hQK hQa_a hQa S hRS π hπ Q' hQRa
  have eh1 : (⟨h, hKa⟩ : adjoinTuple K a) * ⟨Q', centerSubalgebraAdjoin_le_adjoinTuple X hQRa⟩ = ⟨P, centerSubalgebraAdjoin_le_adjoinTuple X hPRa⟩ := Subtype.ext (by
    rw [IntermediateField.coe_mul]; show (h : Ω) * Q' = P; rw [hPQ, div_mul_cancel₀ _ hQ0])
  have E2 : Qa ⟨h, hKa⟩ * π ⟨Q', hRS Q' hQRa⟩ = π ⟨P, hRS P hPRa⟩ := by
    rw [agQ, agP, ← map_mul, eh1]
  have hgz0 : (FF t).g z ≠ 0 := fun h0 => hz0 ((map_eq_zero_iff _ (FF t).g.injective).1 h0)
  have hhz : (h : Ω) * (FF t).g z = (FF t).g y := by
    rw [← hfh, hfyz, map_div₀, div_mul_cancel₀ _ hgz0]
  have heq : Q' * (FF t).g y = P * (FF t).g z := by
    rw [← hhz, hPQ]; field_simp
  have hS' : (⟨Q', hRS Q' hQRa⟩ : S) * ⟨(FF t).g y, toAlgEquiv_mem_of_mem_firstChartRingAdjoin X t S hS y hy⟩ =
      ⟨P, hRS P hPRa⟩ * ⟨(FF t).g z, toAlgEquiv_mem_of_mem_firstChartRingAdjoin X t S hS z hzR⟩ :=
    Subtype.ext (by rw [Subalgebra.coe_mul, Subalgebra.coe_mul]; exact heq)
  have E3 := congrArg π hS'
  rw [map_mul, map_mul] at E3
  have hπz : π ⟨(FF t).g z, toAlgEquiv_mem_of_mem_firstChartRingAdjoin X t S hS z hzR⟩ ≠ 0 := by
    rw [← hσz]; intro h0
    exact hz0 (congrArg Subtype.val ((map_eq_zero_iff σ₁ (RingHom.injective (σ₁ : adjoinTuple K a →+* Ω))).1 h0))
  have hπQ : π ⟨Q', hRS Q' hQRa⟩ ≠ 0 := by
    rw [agQ]; intro h0
    exact hQ0 (congrArg Subtype.val ((map_eq_zero_iff Qa (RingHom.injective (Qa : adjoinTuple K a →+* Ω))).1 h0))
  have key : (σ₁ ⟨f, hfa⟩ - Qa ⟨h, hKa⟩) * (π ⟨(FF t).g z, toAlgEquiv_mem_of_mem_firstChartRingAdjoin X t S hS z hzR⟩ * π ⟨Q', hRS Q' hQRa⟩) = 0 := by
    linear_combination π ⟨Q', hRS Q' hQRa⟩ * E1 - π ⟨(FF t).g z, toAlgEquiv_mem_of_mem_firstChartRingAdjoin X t S hS z hzR⟩ * E2 + E3
  rcases mul_eq_zero.1 key with h0 | h0
  · exact sub_eq_zero.1 h0
  · exact absurd h0 (mul_ne_zero hπz hπQ)

end
end Desingularization.LogResolution.PushedBall.PushedFamilies

end EmbeddingMapOfAlgEquiv

end EmbeddingMapOfAlgEquiv

section ParameterFixingHahnSeries

open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation Desingularization.LogResolution.AdditiveWords.GaussTupleAppend

section
variable {k : Type u} {Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem range_append {N M : ℕ} (x : Fin N → Ω) (y : Fin M → Ω) : range (Fin.append x y) = range x ∪ range y := by
  ext z
  constructor
  · rintro ⟨i, rfl⟩
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · exact Or.inl ⟨i, by simp⟩
    · exact Or.inr ⟨j, by simp⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨Fin.castAdd M i, by simp⟩
    · exact ⟨Fin.natAdd N i, by simp⟩

theorem adjoinTuple_adjoinTuple_eq_append (K₀ : IntermediateField k Ω) {j m : ℕ} (T : Fin j → Ω) (u : Fin m → Ω) :
    adjoinTuple (adjoinTuple K₀ T) u = adjoinTuple K₀ (Fin.append T u) := by
  simp only [adjoinTuple]
  rw [sup_assoc, ← IntermediateField.adjoin_union, range_append]
end

section
variable {k κ : Type u} [Field k] [Desingularization.LogResolution.IsPerfectPrimeField k] [Field κ] [Algebra k κ] [IsAlgClosed κ] {p : ℕ} [Fact p.Prime]
  [CharP k p] {κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)}
variable {K₀ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} {j : ℕ} {T : Fin j → Desingularization.AbsorbingWords.RealHahnSeries κ} {N n nA : ℕ}
  {a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ} {FF : Fin n → AutomorphismFamily κg (adjoinTuple K₀ T) a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation _) (adjoinTuple K₀ T)) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1} {X : ChartTower p (adjoinTuple K₀ T) a FF ℓA}

theorem exists_fixesParameterAndMatchesPoints_realHahnSeries (hLH : PointsExtendToHenselization k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (hP1 : ExistsProductChart k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (Y : PushedValuation X)
    (H : StandingHypotheses K₀ T a FF ℓA X Y) (hIso : AutomorphismPreservesGaussNorm Y) :
    ∀ t, ∃ Φ₁, FixesParameterAndMatchesPoints Y t Φ₁ := by
  have hLargeComplete := Desingularization.LogResolution.AdditiveWords.hahnFieldIsLargeComplete k κ p H.inf
  have : CompleteSpace (Desingularization.AbsorbingWords.RealHahnSeries κ) := hLargeComplete.2
  have : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
  have hw : Henselization.IsTrivialOn k (Desingularization.AbsorbingWords.RealHahnSeries κ) (normValuation _) := Desingularization.LogResolution.AdditiveWords.GaussExtension.isTrivialOn_of_isLargeHahnField hLargeComplete.1
  have hg1 := isGaussTuple_append_familyParams_fieldRange IsPresentedFunction.exists_tateExpansion Y H.ga
  have hKfin : IsSmall (adjoinTuple K₀ T) := X.isSmall
  have hPt := existsUniquePoint_of_isGaussTuple hP1 hLH Y H.preserves_center_lowers_corank hg1 H.ga
  have hSex : ∃ S : Subalgebra k (Desingularization.AbsorbingWords.RealHahnSeries κ), (S : Set (Desingularization.AbsorbingWords.RealHahnSeries κ)) = localHenselization κg (normValuation _) (centerSubalgebraSupAdjoin X.C₂ a) ∧
      ∀ f ∈ S, normValuation _ f = 1 → f⁻¹ ∈ S := by
    obtain ⟨C', hC'R, -, hG', -⟩ := hP1 (adjoinTuple K₀ T) X.C₂ N a H.ga
    obtain ⟨⟨S, hS, -, -, hinv⟩, -⟩ := HahnFieldRefinements.chartHenselizationClosed hw κg (adjoinTuple (adjoinTuple K₀ T) a) C' (hG' _ X.secondChart_isCenterOfFiniteType)
    exact ⟨S, by rw [hS, hC'R], hinv⟩
  have hCU : ∀ Qa : adjoinTuple (adjoinTuple K₀ T) a →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ,
      (∀ f : adjoinTuple K₀ T, Qa (IntermediateField.inclusion le_sup_left f) = imageOnBase Y f) →
      (∀ i, Qa ⟨a i, apply_mem_adjoinTuple i⟩ = a i) →
      IsGaussTuple (normValuation _) Qa.fieldRange.val (Fin.append Y.c ![Y.u]) (Fin.append 1 ![Y.ru]) := by
    intro Qa hQK hQa_a
    have hKQ : ThetaPush.baseFieldImage Y ≤ Y.Q.fieldRange := by
      rintro _ ⟨x, rfl⟩
      exact ⟨_, rfl⟩
    have h1 : IsGaussTuple (normValuation _) (ThetaPush.baseFieldImage Y).val (Fin.append a Y.c) (Fin.append 1 1) := by
      rw [append_one_one]
      exact isGaussTuple_mono hKQ hg1
    have hc : IsGaussTuple (normValuation _) (adjoinTuple (ThetaPush.baseFieldImage Y) a).val Y.c 1 := isGaussTuple_of_append h1
    have hu : IsGaussTuple (normValuation _) (adjoinTuple (adjoinTuple (ThetaPush.baseFieldImage Y) a) Y.c).val ![Y.u] ![Y.ru] := by
      rw [adjoinTuple_adjoinTuple_eq_append]
      exact ThetaPush.isGaussTuple_gaussVariable IsPresentedFunction.exists_tateExpansion Y
    have hcu := isGaussTuple_append hc hu
    refine isGaussTuple_mono ?_ hcu
    rintro _ ⟨x, rfl⟩
    refine forall_map_mem_of_mem_sup_adjoin (L₀ := adjoinTuple K₀ T) (s := range a) Qa (adjoinTuple (ThetaPush.baseFieldImage Y) a)
      (fun x hx => ?_) (fun x hx => ?_) x
    · rw [show (⟨x, _⟩ : adjoinTuple (adjoinTuple K₀ T) a) = IntermediateField.inclusion le_sup_left ⟨x, hx⟩ from rfl,
        hQK]
      exact (le_sup_left : ThetaPush.baseFieldImage Y ≤ adjoinTuple (ThetaPush.baseFieldImage Y) a) ⟨⟨x, hx⟩, rfl⟩
    · obtain ⟨i, rfl⟩ := hx
      rw [show (⟨a i, _⟩ : adjoinTuple (adjoinTuple K₀ T) a) = ⟨a i, apply_mem_adjoinTuple i⟩ from rfl, hQa_a]
      exact (le_sup_right : adjoin k _ ≤ adjoinTuple (ThetaPush.baseFieldImage Y) a) (subset_adjoin k _ ⟨i, rfl⟩)
  exact exists_fixesParameterAndMatchesPoints hLargeComplete.1 hLH hP1 Y H.preserves_center_lowers_corank hg1 H.ga hKfin hIso hPt hSex hCU
    (fun t S hS hSinv π hπ g₁ hg₁n hg₁a hg₁R => map_symm_toAlgEquiv_of_map_toAlgEquiv Y t S hS hSinv π hπ g₁ hg₁n hg₁a hg₁R)
    (fun t S hS hSinv π hπ Qa hQK hQa_a hQa σ₁ hσR g₁ hg₁ =>
      map_embedding_eq_of_toAlgEquiv_apply Y H.preserves_center_lowers_corank hg1 H.ga t S hS hSinv π hπ Qa hQK hQa_a hQa σ₁ hσR g₁ hg₁)

end
end Desingularization.LogResolution.PushedBall.PushedFamilies

end ParameterFixingHahnSeries

open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation Desingularization.LogResolution.AdditiveWords.GaussTupleAppend

section
variable {k κ : Type u} [Field k] [Desingularization.LogResolution.IsPerfectPrimeField k] [Field κ] [Algebra k κ] [IsAlgClosed κ] {p : ℕ} [Fact p.Prime]
  [CharP k p]
variable {κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)}
variable {K₀ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} {j : ℕ} {T : Fin j → Desingularization.AbsorbingWords.RealHahnSeries κ} {N n nA : ℕ}
  {a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ} {FF : Fin n → AutomorphismFamily κg (adjoinTuple K₀ T) a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation _) (adjoinTuple K₀ T)) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1} {X : ChartTower p (adjoinTuple K₀ T) a FF ℓA}

theorem exists_extension_embedding_adjoinTuple (Y : PushedValuation X) (H : StandingHypotheses K₀ T a FF ℓA X Y) :
    ∃ Qa' : adjoinTuple (adjoinTuple (adjoinTuple K₀ T) ![Y.u]) a →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ,
      (∀ (f : adjoinTuple (adjoinTuple K₀ T) ![Y.u]) (f' : adjoinTuple (adjoinTuple (adjoinTuple K₀ T) ![Y.u]) a), (f : Desingularization.AbsorbingWords.RealHahnSeries κ) = f' → Qa' f' = Y.Q f) ∧
      (∀ i (f' : adjoinTuple (adjoinTuple (adjoinTuple K₀ T) ![Y.u]) a), (f' : Desingularization.AbsorbingWords.RealHahnSeries κ) = a i → Qa' f' = a i) := by
  have hu : IsGaussTuple (normValuation _) (adjoinTuple (adjoinTuple K₀ T) a).val ![Y.u] ![Y.ru] := by
    have := isGaussTuple_comp_of_injective Y.gauss (Fin.castAdd_injective 1 (X.e + X.e))
    have e1 : (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ∘ Fin.castAdd (X.e + X.e) = ![Y.u] :=
      funext fun i => Fin.append_left _ _ i
    have e2 : (Fin.append ![Y.ru] (1 : Fin (X.e + X.e) → ℝ≥0)) ∘ Fin.castAdd (X.e + X.e) = ![Y.ru] :=
      funext fun i => Fin.append_left _ _ i
    rw [e1, e2] at this
    exact this
  have hGK : IsGaussTuple (normValuation _) (adjoinTuple (adjoinTuple K₀ T) ![Y.u]).val a 1 := HomogeneousSums.isGaussTuple_adjoinTuple_swap H.ga hu
  have : CompleteSpace (Desingularization.AbsorbingWords.RealHahnSeries κ) := (Desingularization.LogResolution.AdditiveWords.hahnFieldIsLargeComplete k κ p H.inf).2
  have hg1 := isGaussTuple_append_familyParams_fieldRange IsPresentedFunction.exists_tateExpansion Y H.ga
  have hGQ : IsGaussTuple (normValuation _) Y.Q a 1 := by
    have h := isGaussTuple_of_forall_mem (φ := Y.Q) (M := Y.Q.fieldRange) (fun x => ⟨_, rfl⟩) hg1
    have := isGaussTuple_comp_of_injective h (Fin.castAdd_injective N X.e)
    simp only [Function.comp_def, Fin.append_left] at this
    exact this
  have hM2 : ∀ i, a i ∈ adjoinTuple (adjoinTuple (adjoinTuple K₀ T) ![Y.u]) a := fun i =>
    (le_sup_right : adjoin k (range a) ≤ _) (subset_adjoin k _ ⟨i, rfl⟩)
  obtain ⟨ψ, hψL, hψb, -⟩ := exists_algHom_extension_of_isGaussTuple le_sup_left hM2 le_rfl (fun _ => zero_lt_one) hGK hGQ
  refine ⟨ψ, fun f f' hff' => ?_, fun i f' hf' => ?_⟩
  · have e : f' = IntermediateField.inclusion le_sup_left f := Subtype.ext (by
      rw [IntermediateField.coe_inclusion]; exact hff'.symm)
    rw [e, hψL]
  · have e : f' = ⟨a i, hM2 i⟩ := Subtype.ext hf'
    rw [e, hψb]

theorem isTorusAction_of_fixesParameterAndMatchesPoints (Y : PushedValuation X) (H : StandingHypotheses K₀ T a FF ℓA X Y) (t : Fin n) (i : Fin j)
    (htor : (FF t).IsTorusAction K₀ T i) (Φ₁ : AutomorphismFamily Y.pushedGround Y.Q.fieldRange (Fin.append a Y.c)) (hC : FixesParameterAndMatchesPoints Y t Φ₁) :
    Φ₁.IsTorusAction (ImageGenerators.baseFieldImage Y) (ImageGenerators.imageGenerators Y) i ∧ Φ₁.g Y.u = Y.u := by
  obtain ⟨Qa', h1, h2⟩ := exists_extension_embedding_adjoinTuple Y H
  obtain ⟨l, hK0, hT⟩ := htor
  have hind := hC.2.2 Qa' h1 h2
  have hmemKu : ∀ z ∈ adjoinTuple K₀ T, z ∈ adjoinTuple (adjoinTuple K₀ T) ![Y.u] := fun z hz => (le_sup_left : adjoinTuple K₀ T ≤ _) hz
  have hmemKua : ∀ z ∈ adjoinTuple (adjoinTuple K₀ T) ![Y.u], z ∈ adjoinTuple (adjoinTuple (adjoinTuple K₀ T) ![Y.u]) a := fun z hz =>
    (le_sup_left : adjoinTuple (adjoinTuple K₀ T) ![Y.u] ≤ _) hz
  have hTK : ∀ i', T i' ∈ adjoinTuple K₀ T := fun i' => (le_sup_right : adjoin k (range T) ≤ adjoinTuple K₀ T) (subset_adjoin k _ ⟨i', rfl⟩)
  refine ⟨⟨Fin.castAdd X.e l, fun f hf => ?_, fun i' => ?_⟩, hC.1⟩
  · obtain ⟨x, rfl⟩ := hf
    have hx : ((x : K₀) : Desingularization.AbsorbingWords.RealHahnSeries κ) ∈ adjoinTuple K₀ T := (le_sup_left : K₀ ≤ adjoinTuple K₀ T) x.2
    have e1 := hind ⟨x, hmemKu _ hx⟩ ⟨x, hmemKua _ (hmemKu _ hx)⟩ hx (by simp [hK0 x x.2])
    rw [h1 ⟨x, hmemKu _ hx⟩ ⟨x, hmemKua _ (hmemKu _ hx)⟩ rfl] at e1
    exact e1
  · have hT' := hT i'
    have hTu : T i' ∈ adjoinTuple (adjoinTuple K₀ T) ![Y.u] := hmemKu _ (hTK i')
    have ha : ∀ m, a m ∈ adjoinTuple (adjoinTuple (adjoinTuple K₀ T) ![Y.u]) a := fun m =>
      (le_sup_right : adjoin k (range a) ≤ _) (subset_adjoin k _ ⟨m, rfl⟩)
    split_ifs with hi
    · have hh : T i' * (1 + a l) ∈ adjoinTuple (adjoinTuple (adjoinTuple K₀ T) ![Y.u]) a :=
        mul_mem (hmemKua _ hTu) (add_mem (one_mem _) (ha l))
      have e1 := hind ⟨T i', hTu⟩ ⟨_, hh⟩ (hTK i') (by rw [if_pos hi] at hT'; exact hT')
      have e2 : (⟨T i' * (1 + a l), hh⟩ : adjoinTuple (adjoinTuple (adjoinTuple K₀ T) ![Y.u]) a) =
          ⟨T i', hmemKua _ hTu⟩ * (1 + ⟨a l, ha l⟩) := Subtype.ext (by simp)
      rw [e2, map_mul, map_add, map_one, h1 ⟨T i', hTu⟩ _ rfl, h2 l _ rfl] at e1
      show Φ₁.g (Y.Q ⟨T i', _⟩) = Y.Q ⟨T i', _⟩ * (1 + Fin.append a Y.c (Fin.castAdd X.e l))
      rw [Fin.append_left]; exact e1
    · have e1 := hind ⟨T i', hTu⟩ ⟨T i', hmemKua _ hTu⟩ (hTK i') (by rw [if_neg hi] at hT'; exact hT')
      rw [h1 ⟨T i', hTu⟩ _ rfl] at e1
      exact e1

end
end Desingularization.LogResolution.PushedBall.PushedFamilies
