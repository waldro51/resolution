module

public import Desingularization.LogResolution.StableChartRefinement.EvalThroughSecondChart

@[expose] public section

section SecondChartAdjoinPoint

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace GaussStableDynamics
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

abbrev secondChartAdjoin (X : ChartTower p K a FF ℓA) : Subalgebra k Ω := X.C₂.R ⊔ Algebra.adjoin k (Set.range a)

def secondChartAdjoinPoint (Z : GaussExtension Y) (hGaussTupleAdjoin : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1)
    (π : centerSubalgebraSupAdjoin Z.R₁ a →ₐ[k] Ω) : secondChartAdjoin X →ₐ[k] Ω :=
  MonomialElements.pointOnAdjoin X.C₂.R (mem_adjoinTuple_of_mem_secondChart Z) hGaussTupleAdjoin (secondChartPoint Z π) (valuesAt Z π)

theorem secondChartAdjoinPoint_eq_eval₂ (Z : GaussExtension Y) (hGaussTupleAdjoin : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1)
    (π : centerSubalgebraSupAdjoin Z.R₁ a →ₐ[k] Ω) (g : secondChartAdjoin X) (Pg : MvPolynomial (Fin N) X.C₂.R)
    (hg : (g : Ω) = eval₂ (X.C₂.R.val : X.C₂.R →+* Ω) a Pg) :
    secondChartAdjoinPoint Z hGaussTupleAdjoin π g = eval₂ (secondChartPoint Z π : X.C₂.R →+* Ω) (valuesAt Z π) Pg :=
  MonomialElements.pointOnAdjoin_eq_eval₂ X.C₂.R (mem_adjoinTuple_of_mem_secondChart Z) hGaussTupleAdjoin (secondChartPoint Z π) (valuesAt Z π) g Pg hg

theorem secondChartAdjoinPoint_eq_apply_evalThroughSecondChart (Z : GaussExtension Y) (hGaussTupleAdjoin : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1)
    (π : centerSubalgebraSupAdjoin Z.R₁ a →ₐ[k] Ω) (g : secondChartAdjoin X) (Pg : MvPolynomial (Fin N) X.C₂.R)
    (hg : (g : Ω) = eval₂ (X.C₂.R.val : X.C₂.R →+* Ω) a Pg) :
    secondChartAdjoinPoint Z hGaussTupleAdjoin π g = π ⟨evalThroughSecondChart Z Pg, evalThroughSecondChart_mem_centerSubalgebraAdjoin Z Pg⟩ := by
  rw [secondChartAdjoinPoint_eq_eval₂ Z hGaussTupleAdjoin π g Pg hg, map_evalThroughSecondChart]

theorem apply_evalThroughSecondChart_ne_zero [CompleteSpace Ω] (hB : IsLargeHahnField k Ω) (Z : GaussExtension Y) (hGQ : IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val a 1)
    (π : centerSubalgebraSupAdjoin Z.R₁ a →ₐ[k] Ω) (Pg : MvPolynomial (Fin N) X.C₂.R)
    (h1 : ‖eval₂ (X.C₂.R.val : X.C₂.R →+* Ω) a Pg‖₊ = 1) : π ⟨evalThroughSecondChart Z Pg, evalThroughSecondChart_mem_centerSubalgebraAdjoin Z Pg⟩ ≠ 0 := by
  have hu := nnnorm_evalThroughSecondChart_eq_one hB Z hGQ Pg h1
  have hw : normValuation Ω (evalThroughSecondChart Z Pg) = 1 := by rw [normValuation_apply]; exact hu
  have h0 : evalThroughSecondChart Z Pg ≠ 0 := by intro h; rw [h, nnnorm_zero] at hu; exact zero_ne_one hu
  exact map_ne_zero_of_inv_mem π _ (inv_mem_centerSubalgebra (evalThroughSecondChart_mem_centerSubalgebraAdjoin Z Pg) hw) h0

theorem norm_apply_evalThroughSecondChart_eq_one [CompleteSpace Ω] (hB : IsLargeHahnField k Ω) (Z : GaussExtension Y) (hGQ : IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val a 1)
    (π : centerSubalgebraSupAdjoin Z.R₁ a →ₐ[k] Ω) (hπ : IsCentredPoint (centerSubalgebraSupAdjoin Z.R₁ a) Z.R₁.x π) (Pg : MvPolynomial (Fin N) X.C₂.R)
    (h1 : ‖eval₂ (X.C₂.R.val : X.C₂.R →+* Ω) a Pg‖₊ = 1) : ‖π ⟨evalThroughSecondChart Z Pg, evalThroughSecondChart_mem_centerSubalgebraAdjoin Z Pg⟩‖ = 1 :=
  MonomialElements.norm_centerSubalgebra_point_eq_one (Z.R₁.R ⊔ Algebra.adjoin k (Set.range a)) π (fun f => (hπ.1 f).1) _ (evalThroughSecondChart_mem_sup_adjoin Z Pg)
    (nnnorm_evalThroughSecondChart_eq_one hB Z hGQ Pg h1)

theorem secondChartAdjoinPoint_ne_zero [CompleteSpace Ω] (hB : IsLargeHahnField k Ω) (Z : GaussExtension Y)
    (hGaussTupleAdjoin : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1) (hGQ : IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val a 1)
    (π : centerSubalgebraSupAdjoin Z.R₁ a →ₐ[k] Ω) (h : secondChartAdjoin X) (h1 : ‖(h : Ω)‖₊ = 1) : secondChartAdjoinPoint Z hGaussTupleAdjoin π h ≠ 0 := by
  obtain ⟨Pg, hPg⟩ := MonomialElements.exists_eval₂_eq_of_mem_sup_adjoin X.C₂.R a h.2
  rw [secondChartAdjoinPoint_eq_apply_evalThroughSecondChart Z hGaussTupleAdjoin π h Pg hPg]
  exact apply_evalThroughSecondChart_ne_zero hB Z hGQ π Pg (by rw [← hPg]; exact h1)

section
variable [CompleteSpace Ω] (hB : IsLargeHahnField k Ω) (Z : GaussExtension Y)
  (hGaussTupleAdjoin : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1) (hGQ : IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val a 1)
  (π : centerSubalgebraSupAdjoin Z.R₁ a →ₐ[k] Ω)

def extendedSecondChartPoint : centerSubalgebraSupAdjoin X.C₂ a →ₐ[k] Ω :=
  Classical.choose (MonomialElements.exists_extend_to_centerSubalgebra (secondChartAdjoin X) (secondChartAdjoinPoint Z hGaussTupleAdjoin π) (secondChartAdjoinPoint_ne_zero hB Z hGaussTupleAdjoin hGQ π))

theorem extendedSecondChartPoint_inclusion (g : secondChartAdjoin X) :
    extendedSecondChartPoint hB Z hGaussTupleAdjoin hGQ π (Subalgebra.inclusion (MonomialElements.le_centerSubalgebra (secondChartAdjoin X)) g) = secondChartAdjoinPoint Z hGaussTupleAdjoin π g :=
  Classical.choose_spec (MonomialElements.exists_extend_to_centerSubalgebra (secondChartAdjoin X) (secondChartAdjoinPoint Z hGaussTupleAdjoin π) (secondChartAdjoinPoint_ne_zero hB Z hGaussTupleAdjoin hGQ π)) g

theorem extendedSecondChartPoint_eq_secondChartAdjoinPoint (f : centerSubalgebraSupAdjoin X.C₂ a) (hf : (f : Ω) ∈ secondChartAdjoin X) :
    extendedSecondChartPoint hB Z hGaussTupleAdjoin hGQ π f = secondChartAdjoinPoint Z hGaussTupleAdjoin π ⟨f, hf⟩ := by
  rw [← extendedSecondChartPoint_inclusion]; rfl

theorem norm_extendedSecondChartPoint_le_one_and_lt_one (hπ : IsCentredPoint (centerSubalgebraSupAdjoin Z.R₁ a) Z.R₁.x π) : ∀ z : centerSubalgebraSupAdjoin X.C₂ a,
    ‖extendedSecondChartPoint hB Z hGaussTupleAdjoin hGQ π z‖ ≤ 1 ∧ (‖(z : Ω)‖ < 1 → ‖extendedSecondChartPoint hB Z hGaussTupleAdjoin hGQ π z‖ < 1) := by
  intro z
  obtain ⟨g, hg, h, hh, h1, hz⟩ := z.2
  have h1' : ‖h‖₊ = 1 := by rw [← normValuation_apply]; exact h1
  have h0 : h ≠ 0 := by intro h0; rw [h0, nnnorm_zero] at h1'; exact zero_ne_one h1'
  obtain ⟨Pg, hPg⟩ := MonomialElements.exists_eval₂_eq_of_mem_sup_adjoin X.C₂.R a hg
  obtain ⟨Ph, hPh⟩ := MonomialElements.exists_eval₂_eq_of_mem_sup_adjoin X.C₂.R a hh
  have hgR : g ∈ centerSubalgebraSupAdjoin X.C₂ a := Desingularization.LogResolution.LocalMonomialization.le_centerSubalgebra _ hg
  have hhR : h ∈ centerSubalgebraSupAdjoin X.C₂ a := Desingularization.LogResolution.LocalMonomialization.le_centerSubalgebra _ hh
  have e : z * ⟨h, hhR⟩ = ⟨g, hgR⟩ := Subtype.ext (by
    show (z : Ω) * h = g; rw [hz, div_mul_cancel₀ _ h0])
  have vg : extendedSecondChartPoint hB Z hGaussTupleAdjoin hGQ π ⟨g, hgR⟩ = π ⟨evalThroughSecondChart Z Pg, evalThroughSecondChart_mem_centerSubalgebraAdjoin Z Pg⟩ := by
    rw [extendedSecondChartPoint_eq_secondChartAdjoinPoint hB Z hGaussTupleAdjoin hGQ π _ hg]; exact secondChartAdjoinPoint_eq_apply_evalThroughSecondChart Z hGaussTupleAdjoin π _ Pg hPg
  have vh : ‖extendedSecondChartPoint hB Z hGaussTupleAdjoin hGQ π ⟨h, hhR⟩‖ = 1 := by
    rw [extendedSecondChartPoint_eq_secondChartAdjoinPoint hB Z hGaussTupleAdjoin hGQ π _ hh, secondChartAdjoinPoint_eq_apply_evalThroughSecondChart Z hGaussTupleAdjoin π _ Ph hPh]
    exact norm_apply_evalThroughSecondChart_eq_one hB Z hGQ π hπ Ph (by rw [← hPh]; exact h1')
  have key : ‖extendedSecondChartPoint hB Z hGaussTupleAdjoin hGQ π z‖ = ‖π ⟨evalThroughSecondChart Z Pg, evalThroughSecondChart_mem_centerSubalgebraAdjoin Z Pg⟩‖ := by
    have := congrArg (fun w => ‖extendedSecondChartPoint hB Z hGaussTupleAdjoin hGQ π w‖) e
    simp only [map_mul, norm_mul, vh, mul_one] at this
    rw [this, vg]
  rw [key]
  refine ⟨(hπ.1 _).1, fun hlt => (hπ.1 _).2 ?_⟩
  apply norm_evalThroughSecondChart_lt_one Z hGaussTupleAdjoin Pg
  rw [← hPg]
  have : ‖g‖ = ‖(z : Ω)‖ := by
    have hn : ‖h‖ = 1 := by rw [← coe_nnnorm, h1']; rfl
    rw [hz, norm_div, hn, div_one]
  rw [this]; exact hlt
end
end
end Desingularization.LogResolution.PushedBall.ChartDynamics.GaussStableDynamics

end SecondChartAdjoinPoint

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace GaussStableDynamics
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem eq_comp_inclusion_of_forall_mem_equalizerSubalgebra {A B : Subalgebra k Ω} (h : A ≤ B) (Q₀ : A →ₐ[k] Ω) (π₂ : B →ₐ[k] Ω)
    (H : ∀ z ∈ A, z ∈ equalizerSubalgebra Q₀ (π₂.comp (Subalgebra.inclusion h))) : Q₀ = π₂.comp (Subalgebra.inclusion h) := by
  ext z
  obtain ⟨hz, e⟩ := (mem_equalizerSubalgebra _ _).1 (H z z.2)
  exact e

theorem secondChartAdjoinPoint_of_mem_centerRing (Z : GaussExtension Y) (hGaussTupleAdjoin : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1)
    (π : centerSubalgebraSupAdjoin Z.R₁ a →ₐ[k] Ω) (f : Ω) (hf : f ∈ X.C₂.R) :
    secondChartAdjoinPoint Z hGaussTupleAdjoin π ⟨f, (le_sup_left (a := X.C₂.R) (b := Algebra.adjoin k (Set.range a))) hf⟩ =
      π (Subalgebra.inclusion (centerRing_chart_le_centerSubalgebraAdjoin Z) (secondChartToFirstChartRing Z ⟨f, hf⟩)) := by
  rw [secondChartAdjoinPoint_eq_eval₂ Z hGaussTupleAdjoin π _ (MvPolynomial.C ⟨f, hf⟩) (by simp)]
  simp [secondChartPoint]

theorem secondChartAdjoinPoint_tuple (Z : GaussExtension Y) (hGaussTupleAdjoin : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1)
    (π : centerSubalgebraSupAdjoin Z.R₁ a →ₐ[k] Ω) (i : Fin N) (h : a i ∈ secondChartAdjoin X) :
    secondChartAdjoinPoint Z hGaussTupleAdjoin π ⟨a i, h⟩ = π ⟨a i, apply_mem_centerSubalgebraAdjoin Z.R₁ i⟩ := by
  rw [secondChartAdjoinPoint_eq_eval₂ Z hGaussTupleAdjoin π _ (MvPolynomial.X i) (by simp)]
  simp [valuesAt]

theorem thirdChart_isMonomial_secondChart_monomialCoords (X : ChartTower p K a FF ℓA) (i : Fin X.C₂.r) : X.C₃.IsMonomial (X.C₂.x i) :=
  MonomialElements.isMonomial_of_isDominatedBy (X.h₃ true).le (MonomialElements.isMonomial_monomialCoords X.C₂ i)

theorem norm_secondChartToFirstChartRing_monomialCoords [CompleteSpace Ω] (Z : GaussExtension Y) (i : Fin X.C₂.r) :
    ‖((secondChartToFirstChartRing Z ⟨X.C₂.x i, (X.C₂.x_mem i).1⟩ : Z.R₁.R) : Ω)‖ = ‖X.C₂.x i‖ := by
  have h3 : X.C₂.x i ∈ X.C₃.R := centerRing_secondChart_le_thirdChart X (X.C₂.x_mem i).1
  have hK : X.C₂.x i ∈ K := MonomialElements.mem_of_mem_centerRing X.C₃ h3
  let f : adjoinTuple K ![Y.u] := ⟨X.C₂.x i, (le_sup_left : K ≤ adjoinTuple K ![Y.u]) hK⟩
  rw [coe_secondChartToFirstChartRing, Z.Qb_Q f _ rfl]
  exact MonomialElements.norm_embedding_eq_of_isMonomial Y (⟨⟨X.C₂.x i, hK⟩, h3⟩ : centerSubring X.C₃) (thirdChart_isMonomial_secondChart_monomialCoords X i) f rfl

theorem norm_extendedSecondChartPoint_monomialCoords [CompleteSpace Ω] (hB : IsLargeHahnField k Ω) (Z : GaussExtension Y)
    (hGaussTupleAdjoin : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1) (hGQ : IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val a 1)
    (π : centerSubalgebraSupAdjoin Z.R₁ a →ₐ[k] Ω) (hπ : IsCentredPoint (centerSubalgebraSupAdjoin Z.R₁ a) Z.R₁.x π) (i : Fin X.C₂.r) (f : centerSubalgebraSupAdjoin X.C₂ a)
    (hf : (f : Ω) = X.C₂.x i) : ‖extendedSecondChartPoint hB Z hGaussTupleAdjoin hGQ π f‖ = ‖X.C₂.x i‖ := by
  have hS : (f : Ω) ∈ secondChartAdjoin X := by
    rw [hf]; exact (le_sup_left (a := X.C₂.R) (b := Algebra.adjoin k (Set.range a))) (X.C₂.x_mem i).1
  rw [extendedSecondChartPoint_eq_secondChartAdjoinPoint hB Z hGaussTupleAdjoin hGQ π f hS]
  have e : (⟨f, hS⟩ : secondChartAdjoin X) = ⟨X.C₂.x i,
      (le_sup_left (a := X.C₂.R) (b := Algebra.adjoin k (Set.range a))) (X.C₂.x_mem i).1⟩ :=
    Subtype.ext hf
  rw [e, secondChartAdjoinPoint_of_mem_centerRing Z hGaussTupleAdjoin π _ (X.C₂.x_mem i).1, ← norm_secondChartToFirstChartRing_monomialCoords Z i]
  have hm : Z.R₁.IsMonomial ((Subalgebra.inclusion (centerRing_chart_le_centerSubalgebraAdjoin Z) (secondChartToFirstChartRing Z ⟨X.C₂.x i, (X.C₂.x_mem i).1⟩) : centerSubalgebraSupAdjoin Z.R₁ a) : Ω) :=
    (Z.above ⟨X.C₂.x i, mem_adjoinTuple_of_mem_thirdChart Z (centerRing_secondChart_le_thirdChart X (X.C₂.x_mem i).1)⟩ (centerRing_secondChart_le_thirdChart X (X.C₂.x_mem i).1)).2.2 (thirdChart_isMonomial_secondChart_monomialCoords X i)
  exact norm_map_eq_of_isMonomial Z.R₁ (centerRing_chart_le_centerSubalgebraAdjoin Z) (inv_mem_centerSubalgebraAdjoin Z.R₁) π (fun f => (hπ.1 f).1) hπ.2 _ hm

theorem isCentredPoint_extendedSecondChartPoint [CompleteSpace Ω] (hB : IsLargeHahnField k Ω) (Z : GaussExtension Y)
    (hGaussTupleAdjoin : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1) (hGQ : IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val a 1)
    (π : centerSubalgebraSupAdjoin Z.R₁ a →ₐ[k] Ω) (hπ : IsCentredPoint (centerSubalgebraSupAdjoin Z.R₁ a) Z.R₁.x π) : IsCentredPoint (centerSubalgebraSupAdjoin X.C₂ a) X.C₂.x (extendedSecondChartPoint hB Z hGaussTupleAdjoin hGQ π) :=
  ⟨norm_extendedSecondChartPoint_le_one_and_lt_one hB Z hGaussTupleAdjoin hGQ π hπ, fun i f hf => norm_extendedSecondChartPoint_monomialCoords hB Z hGaussTupleAdjoin hGQ π hπ i f hf⟩

theorem eq_extendedSecondChartPoint_comp_of_liesUnder [CompleteSpace Ω] (hB : IsLargeHahnField k Ω) (Z : GaussExtension Y)
    (hGaussTupleAdjoin : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1) (hGQ : IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val a 1)
    (π : centerSubalgebraSupAdjoin Z.R₁ a →ₐ[k] Ω) (Q₀ : centerSubalgebraSupAdjoin X.C₁ a →ₐ[k] Ω) (hU : Z.LiesUnder π Q₀) :
    Q₀ = (extendedSecondChartPoint hB Z hGaussTupleAdjoin hGQ π).comp (Subalgebra.inclusion centerSubalgebraAdjoin_firstChart_le_secondChart) := by
  apply eq_comp_inclusion_of_forall_mem_equalizerSubalgebra
  refine mem_equalizerSubalgebra_of_centerSubalgebra _ _ rfl (sup_le (fun f hf => ?_) (Algebra.adjoin_le ?_))
  · refine (mem_equalizerSubalgebra _ _).2 ⟨centerRing_firstChart_le_centerSubalgebraAdjoin X hf, ?_⟩
    have h2 : f ∈ X.C₂.R := centerRing_firstChart_le_secondChart X hf
    have hS : f ∈ secondChartAdjoin X := (le_sup_left (a := X.C₂.R) (b := Algebra.adjoin k (Set.range a))) h2
    have l := hU.1 ⟨f, mem_adjoinTuple_of_mem_thirdChart Z (centerRing_secondChart_le_thirdChart X h2)⟩ ⟨f, centerRing_firstChart_le_centerSubalgebraAdjoin X hf⟩ ⟨_, centerRing_chart_le_centerSubalgebraAdjoin Z (extendedPoint_mem_centerRing_chart Z (centerRing_secondChart_le_thirdChart X h2))⟩ hf rfl rfl
    rw [l]
    show _ = extendedSecondChartPoint hB Z hGaussTupleAdjoin hGQ π ⟨f, centerSubalgebraAdjoin_firstChart_le_secondChart (centerRing_firstChart_le_centerSubalgebraAdjoin X hf)⟩
    rw [extendedSecondChartPoint_eq_secondChartAdjoinPoint hB Z hGaussTupleAdjoin hGQ π _ hS, secondChartAdjoinPoint_of_mem_centerRing Z hGaussTupleAdjoin π f h2]
    rfl
  · rintro _ ⟨i, rfl⟩
    refine (mem_equalizerSubalgebra _ _).2 ⟨apply_mem_centerSubalgebraAdjoin X.C₁ i, ?_⟩
    have hS : a i ∈ secondChartAdjoin X := (le_sup_right (a := X.C₂.R) (b := Algebra.adjoin k (Set.range a)))
      (Algebra.subset_adjoin ⟨i, rfl⟩)
    rw [hU.2 i ⟨a i, apply_mem_centerSubalgebraAdjoin X.C₁ i⟩ ⟨a i, apply_mem_centerSubalgebraAdjoin Z.R₁ i⟩ rfl rfl]
    show _ = extendedSecondChartPoint hB Z hGaussTupleAdjoin hGQ π ⟨a i, centerSubalgebraAdjoin_firstChart_le_secondChart (apply_mem_centerSubalgebraAdjoin X.C₁ i)⟩
    rw [extendedSecondChartPoint_eq_secondChartAdjoinPoint hB Z hGaussTupleAdjoin hGQ π _ hS, secondChartAdjoinPoint_tuple Z hGaussTupleAdjoin π i hS]

theorem underPointMemLevelSix [CompleteSpace Ω] (hB : IsLargeHahnField k Ω) (Z : GaussExtension Y)
    (hGaussTupleAdjoin : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1) (hGQ : IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val a 1) :
    UnderPointMemLevelSix Z := by
  intro π Q₀ hπ hU
  rw [eq_extendedSecondChartPoint_comp_of_liesUnder hB Z hGaussTupleAdjoin hGQ π Q₀ hU]
  exact X.lev_top centerSubalgebraAdjoin_firstChart_le_secondChart _ (isCentredPoint_extendedSecondChartPoint hB Z hGaussTupleAdjoin hGQ π hπ)

end
end GaussStableDynamics
end ChartDynamics
end Desingularization.LogResolution.PushedBall
