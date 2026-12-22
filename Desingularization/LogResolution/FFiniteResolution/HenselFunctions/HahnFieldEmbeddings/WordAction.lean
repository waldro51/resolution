module

public import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HahnFieldEmbeddings.PointClassDefinitionField
public import Desingularization.LogResolution.HahnFieldEmbeddings.WordActionFold

@[expose] public section

open Set
open scoped NNReal

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.RationalFunctionEmbedding
open Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords Desingularization.LogResolution.AdditiveWords.TransformedEmbedding Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.AbsorbingWords.HahnSeriesApproximation Desingularization.LogResolution.AdditiveWords.ResidueClassMoves Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.AlgebraicClosureMatroid Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ResidueIntermediateField
universe u

section
variable {k g κ : Type u} [Field k] [Field g] [Field κ] [Algebra k κ] {K : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)}
  [Algebra k g] [Algebra g K] [IsScalarTower k g K] {ι₀ : g →ₐ[k] κ} {N : ℕ}
variable {I : Type*} {E : I → Type*} [∀ i, NormedField (E i)] [∀ i, IsUltrametricDist (E i)]
  [∀ i, Algebra k (E i)] {T : ∀ i, Desingularization.AbsorbingWords.GaussFamily k (E i) (normAbsoluteValue K) N} {n : ℕ}
  {S : Desingularization.AbsorbingWords.MoveSystem ι₀.fieldRange κ (isometriesFixingResidue k κ ι₀.fieldRange) (PointClassOver K (normAbsoluteValue K) ι₀) (GradedClassOver K (normAbsoluteValue K) ι₀) I N n}
variable [CompleteSpace (Desingularization.AbsorbingWords.RealHahnSeries κ)] [IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ)] {i₀ : I} {j₀ : Fin N} {R : S.AdditiveFamily i₀ j₀}
  {M : ℕ} {sh : List (((I × Bool) × Fin M) ⊕ Bool)}
  {u : ∀ y₀ : PointClassOver K (normAbsoluteValue K) ι₀, MvPolynomial (Fin (M * N)) (S.L (S.xi y₀))}
  {h : ∀ y₀ : PointClassOver K (normAbsoluteValue K) ι₀, (Fin (M * N) → κ) → κ → S.finiteRankSupportSubgroup y₀} (hExt : ExtendsToOpenParameters S R sh u h)
  {e : ℕ} (A : GradedClassOver K (normAbsoluteValue K) ι₀ → Fin e → Fin (M * N) → κ)
  (hα : ∀ y₀ j, MvPolynomial.aeval (A (S.xi y₀) j) (u y₀) ≠ 0)
  (Θb : (Fin e → κ) → PointClassOver K (normAbsoluteValue K) ι₀ → PointClassOver K (normAbsoluteValue K) ι₀)
  (hΘ : ∀ y₀ s (y : S.Fiber y₀), Θb s y.1 = ((Desingularization.AbsorbingWords.valueWord (h y₀) (fun _ => 1) (A (S.xi y₀)) s).1 y).1)
  (ℓ : Fin e → ParametrizedPointMap k (Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1)
  (hstep : ∀ j P hP gP (s : Desingularization.AbsorbingWords.RealHahnSeries κ), ‖s‖ ≤ 1 → ∃ hQ gQ,
    ((h (pointClass (normAbsoluteValue K) P hP gP) (A (S.xi (pointClass (normAbsoluteValue K) P hP gP)) j) (s.coeff 0)).1
      ⟨pointClass (normAbsoluteValue K) P hP gP, rfl⟩).1 = pointClass (normAbsoluteValue K) ((ℓ j).act P ![s]) hQ gQ)
include hExt hα hΘ hstep

theorem pointClass_foldr_act_eq {P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hP : P ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K)) (gP : HasResidueMap ι₀ P) (s : Fin e → Desingularization.AbsorbingWords.RealHahnSeries κ)
    (hs : ∀ i, ‖s i‖ ≤ 1) : ∃ hQ gQ,
    pointClass (normAbsoluteValue K) ((List.finRange e).foldr (fun i Q => (ℓ i).act Q ![s i]) P) hQ gQ =
      Θb (fun i => (s i).coeff 0) (pointClass (normAbsoluteValue K) P hP gP) := by
  -- All letters act in the fiber of the starting class.
  let y₀ := pointClass (normAbsoluteValue K) P hP gP
  let step (j : Fin e) := h y₀ (A (S.xi y₀) j) ((s j).coeff 0)
  have single (j : Fin e) (y : S.Fiber y₀) :
      ((h y.1 (A (S.xi y.1) j) ((s j).coeff 0)).1 ⟨y.1, rfl⟩).1 = ((step j).1 y).1 := by
    rw [show A (S.xi y.1) j = A (S.xi y₀) j from congrArg (fun i => A i j) y.2]
    exact apply_eq_of_index_eq hExt y.2.symm (hα y₀ j) ((s j).coeff 0) y.1 y.2 rfl
  -- Track both the admissible point and its class in a single induction.
  have lift : ∀ l : List (Fin e), ∃ hQ gQ,
      pointClass (normAbsoluteValue K) (l.foldr (fun i Q => (ℓ i).act Q ![s i]) P) hQ gQ =
        (((l.map step).prod).1 ⟨y₀, rfl⟩).1 := by
    intro l
    induction l with
    | nil => exact ⟨hP, gP, rfl⟩
    | cons j l ih =>
      obtain ⟨hQ, gQ, eq⟩ := ih
      obtain ⟨hR, gR, eR⟩ := hstep j _ hQ gQ (s j) (hs j)
      refine ⟨hR, gR, eR.symm.trans ?_⟩
      rw [eq, List.map_cons, List.prod_cons]
      exact single j (((l.map step).prod).1 ⟨y₀, rfl⟩)
  rw [hΘ y₀ (fun i => (s i).coeff 0) ⟨y₀, rfl⟩]
  unfold Desingularization.AbsorbingWords.valueWord
  simp only [zpow_one, List.ofFn_eq_map]
  exact lift (List.finRange e)

variable (Θ : ParametrizedPointMap k (Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K) (Desingularization.AbsorbingWords.RealHahnSeries κ) e)
  (hfold : ∀ P s, IsIsometricPoint (Desingularization.restrict (normValuation (Desingularization.AbsorbingWords.RealHahnSeries κ)) K) P → (∀ i, ‖s i‖ ≤ 1) →
    Θ.act P s = (List.finRange e).foldr (fun i Q => (ℓ i).act Q ![s i]) P)
include hfold

theorem pointClass_act_eq {P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hP : P ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K)) (gP : HasResidueMap ι₀ P) (s : Fin e → Desingularization.AbsorbingWords.RealHahnSeries κ)
    (hs : ∀ i, ‖s i‖ ≤ 1) : ∃ hQ gQ,
    pointClass (normAbsoluteValue K) (Θ.act P s) hQ gQ = Θb (fun i => (s i).coeff 0) (pointClass (normAbsoluteValue K) P hP gP) := by
  rw [hfold P s (isIsometricPoint_of_mem_pointsOver hP) hs]
  exact pointClass_foldr_act_eq hExt A hα Θb hΘ ℓ hstep hP gP s hs

theorem isNear_act_act_add (hadd : ∀ s t y, Θb (s + t) y = Θb s (Θb t y)) {P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ}
    (hP : P ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K)) (gP : HasResidueMap ι₀ P) (s c : Fin e → Desingularization.AbsorbingWords.RealHahnSeries κ) (hs : ∀ i, ‖s i‖ ≤ 1)
    (hc : ∀ i, ‖c i‖ ≤ 1) : Desingularization.LogResolution.PushedBall.IsNear (Θ.act (Θ.act P s) c) (Θ.act P (s + c)) := by
  obtain ⟨h1, g1, e1⟩ := pointClass_act_eq hExt A hα Θb hΘ ℓ hstep Θ hfold hP gP s hs
  obtain ⟨h2, g2, e2⟩ := pointClass_act_eq hExt A hα Θb hΘ ℓ hstep Θ hfold h1 g1 c hc
  have hsc : ∀ i, ‖(s + c) i‖ ≤ 1 := fun i => norm_add_le_one (hs i) (hc i)
  obtain ⟨h3, g3, e3⟩ := pointClass_act_eq hExt A hα Θb hΘ ℓ hstep Θ hfold hP gP (s + c) hsc
  refine isNear_iff_isNear.2 (isNear_of_pointClass_eq (hP := h2) (hQ := h3) (gP := g2) (gQ := g3) ?_)
  rw [e2, e1, e3, ← hadd]
  congr 1
  funext i
  exact (add_comm ((c i).coeff 0) ((s i).coeff 0)).trans
    (Desingularization.AbsorbingWords.RealHahnSeries.coeff_add (s i) (c i) 0).symm

theorem exists_not_isNear_act (hne : ∀ y, ∃ s, Θb s y ≠ y) {P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hP : P ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K))
    (gP : HasResidueMap ι₀ P) : ∃ s : Fin e → Desingularization.AbsorbingWords.RealHahnSeries κ, (∀ i, ‖s i‖ ≤ 1) ∧ ¬ Desingularization.LogResolution.PushedBall.IsNear P (Θ.act P s) := by
  obtain ⟨sb, hsb⟩ := hne (pointClass (normAbsoluteValue K) P hP gP)
  refine ⟨fun i => Desingularization.AbsorbingWords.RealHahnSeries.C (sb i), fun i => Desingularization.AbsorbingWords.RealHahnSeries.norm_C_le_one _, fun hn => hsb ?_⟩
  obtain ⟨h1, g1, e1⟩ :=
    pointClass_act_eq hExt A hα Θb hΘ ℓ hstep Θ hfold hP gP _ fun i => Desingularization.AbsorbingWords.RealHahnSeries.norm_C_le_one (sb i)
  have e2 : (fun i => (Desingularization.AbsorbingWords.RealHahnSeries.C (sb i)).coeff 0) = sb := funext fun i => Desingularization.AbsorbingWords.RealHahnSeries.coeff_C_zero _
  rw [e2] at e1
  rw [← e1]
  exact (pointClass_eq_of_isNear hP h1 gP g1 (isNear_iff_isNear.1 hn)).symm

theorem isNear_act_of_pointClass_move_commute (hC : IsAttachedSystem T S)
    (hlink : ∀ i (c : g), ‖(T i).Φ ((T i).ι (algebraMap g K c)) - (T i).ι (algebraMap g K c)‖ < 1)
    (t : I) {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K)) (gQ : HasResidueMap ι₀ Q)
    {a' : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ} {s s' : Fin e → Desingularization.AbsorbingWords.RealHahnSeries κ} (hs : ∀ i, ‖s i‖ ≤ 1) (hs' : ∀ i, ‖s' i‖ ≤ 1)
    (hcm : Θb (fun i => (s i).coeff 0) (S.mv (t, true) (fun j => (a' j).coeff 0) (pointClass (normAbsoluteValue K) Q hQ gQ)) =
      S.mv (t, true) (fun j => (a' j).coeff 0) (Θb (fun i => (s' i).coeff 0) (pointClass (normAbsoluteValue K) Q hQ gQ)))
    {Q₁ Q₂ : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (h1 : (T t).IsTransformedEmbedding true a' Q Q₁)
    (h2 : (T t).IsTransformedEmbedding true a' (Θ.act Q s') Q₂) : Desingularization.LogResolution.PushedBall.IsNear (Θ.act Q₁ s) Q₂ := by
  have hQ₁ := Desingularization.AbsorbingWords.GaussPointIsometries.mem_pointsOver_of_isTransformedEmbedding h1
  have gQ₁ : HasResidueMap ι₀ Q₁ := hasResidueMap_of_isTransformedEmbedding (hlink t) h1 gQ
  obtain ⟨hΘQ, gΘQ, eΘQ⟩ := pointClass_act_eq hExt A hα Θb hΘ ℓ hstep Θ hfold hQ gQ s' hs'
  obtain ⟨hΘQ₁, gΘQ₁, eΘQ₁⟩ := pointClass_act_eq hExt A hα Θb hΘ ℓ hstep Θ hfold hQ₁ gQ₁ s hs
  have gQ₂ : HasResidueMap ι₀ Q₂ := hasResidueMap_of_isTransformedEmbedding (hlink t) h2 gΘQ
  have m1 := move_pointClass hC hQ gQ gQ₁ h1
  have m2 := move_pointClass hC hΘQ gΘQ gQ₂ h2
  refine isNear_iff_isNear.2 (isNear_of_pointClass_eq (hP := hΘQ₁) (hQ := Desingularization.AbsorbingWords.GaussPointIsometries.mem_pointsOver_of_isTransformedEmbedding h2) (gP := gΘQ₁) (gQ := gQ₂) ?_)
  rw [eΘQ₁, ← m1, hcm, ← eΘQ, m2]

theorem isNear_act_of_movePreservesIndex (hC : IsAttachedSystem T S)
    (hlink : ∀ i (c : g), ‖(T i).Φ ((T i).ι (algebraMap g K c)) - (T i).ι (algebraMap g K c)‖ < 1)
    (t : I) (hgt : S.MovePreservesIndex t)
    (hcomm : ∀ i b s y, S.MovePreservesIndex i → S.IsLegal y b →
      Θb s (S.mv (i, true) b y) = S.mv (i, true) b (Θb s y))
    {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ (normAbsoluteValue K)) (gQ : HasResidueMap ι₀ Q) {a' : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ}
    {s : Fin e → Desingularization.AbsorbingWords.RealHahnSeries κ} (hs : ∀ i, ‖s i‖ ≤ 1) {Q₁ Q₂ : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (h1 : (T t).IsTransformedEmbedding true a' Q Q₁)
    (h2 : (T t).IsTransformedEmbedding true a' (Θ.act Q s) Q₂) : Desingularization.LogResolution.PushedBall.IsNear (Θ.act Q₁ s) Q₂ := by
  -- Index-preserving moves give the same commutation square with s' = s.
  exact isNear_act_of_pointClass_move_commute hExt A hα Θb hΘ ℓ hstep Θ hfold hC hlink t hQ gQ
    (s := s) (s' := s) hs hs
    (hcomm t _ _ _ hgt (isLegal_of_isTransformedEmbedding hC hQ gQ h1)) h1 h2

end

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.RationalFunctionEmbedding
