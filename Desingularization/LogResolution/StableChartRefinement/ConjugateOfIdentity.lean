module

public import Desingularization.LogResolution.StableChartRefinement.ChartDynamics
public import Desingularization.LogResolution.ValuationCharts.Monomials

@[expose] public section

section DynamicsLevelSets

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

def closedBallSubgroup (e : ℕ) (r : ℝ≥0) : AddSubgroup (Fin e → Ω) where
  carrier := {s | ∀ i, ‖s i‖₊ ≤ r}
  zero_mem' := by intro i; simp
  add_mem' := by
    intro s t hs ht i
    exact (IsUltrametricDist.norm_add_le_max (s i) (t i)).trans (max_le (hs i) (ht i))
  neg_mem' := by intro s hs i; simpa using hs i

def normMulLtOneSubgroup (e : ℕ) (ru : ℝ≥0) : AddSubgroup (Fin e → Ω) where
  carrier := {s | ∀ i, ‖s i‖₊ * ru < 1}
  zero_mem' := by intro i; simp
  add_mem' := by
    intro s t hs ht i
    calc ‖(s + t) i‖₊ * ru ≤ max ‖s i‖₊ ‖t i‖₊ * ru :=
          mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max (s i) (t i)) (by positivity)
      _ < 1 := by
          rcases le_total ‖s i‖₊ ‖t i‖₊ with h | h
          · rw [max_eq_right h]; exact ht i
          · rw [max_eq_left h]; exact hs i
  neg_mem' := by intro s hs i; simpa using hs i

theorem normMulLtOneSubgroup_le_closedBallSubgroup {e : ℕ} {ρ ru : ℝ≥0} (h : 1 < ρ * ru) : normMulLtOneSubgroup (Ω := Ω) e ru ≤ closedBallSubgroup e ρ := by
  intro s hs i
  by_contra hc
  rw [not_le] at hc
  have h1 : ρ * ru ≤ ‖s i‖₊ * ru := mul_le_mul_of_nonneg_right hc.le (by positivity)
  exact absurd (hs i) (not_lt.2 (h.le.trans h1))

theorem levelSet_succ_subset (Z : GaussExtension Y) (l : ℕ) : levelSet Z (l+1) ⊆ levelSet Z l :=
  fun _ hP => ⟨X.lev_anti l hP.1, hP.2⟩

theorem thetaMap_mem_levelSet_of_mem_succ (Z : GaussExtension Y) (b : Bool) (l : ℕ) (hl : l < 6) (s : Fin X.e → Ω) (hs : s ∈ closedBallSubgroup X.e X.ρ)
    (Q : Point Z) (hQ : Q ∈ levelSet Z (l+1)) : thetaMap Z b s Q ∈ levelSet Z l :=
  ⟨(X.m_lev l hl Q.1 hQ.1).1 b s hs, hQ.2⟩

theorem thetaMap_not_thetaMap (Z : GaussExtension Y) (b : Bool) (s : Fin X.e → Ω) (hs : s ∈ closedBallSubgroup X.e X.ρ) (Q : Point Z)
    (hQ : Q ∈ levelSet Z 2) : thetaMap Z (!b) s (thetaMap Z b s Q) = Q :=
  Prod.ext ((X.m_inv Q.1 hQ.1 b).1 s hs) rfl

theorem isClose_symm (Z : GaussExtension Y) (P P' : Point Z) (h : IsClose Z P P') : IsClose Z P' P := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, h2.symm⟩
  rw [X.close_def] at h1 ⊢
  obtain ⟨a1, a2, a3⟩ := h1
  obtain ⟨θ, hθ, a1⟩ := a1
  refine ⟨⟨θ, hθ, fun f => ?_⟩, fun i f hf => ?_, fun i f hf => (a3 i f hf).symm⟩
  · rw [norm_sub_rev]; exact a1 f
  · rw [← nnnorm_neg, neg_sub]; exact a2 i f hf

theorem isClose_thetaMap_thetaMap_add (Z : GaussExtension Y) (s : Fin X.e → Ω) (hs : s ∈ closedBallSubgroup X.e X.ρ) (c : Fin X.e → Ω)
    (hc : c ∈ closedBallSubgroup X.e X.ρ) (Q : Point Z) (hQ : Q ∈ levelSet Z 3) :
    IsClose Z (thetaMap Z true c (thetaMap Z true s Q)) (thetaMap Z true (s + c) Q) :=
  ⟨X.close_add Q.1 hQ.1 s c hs hc, rfl⟩

end
end GaussStableDynamics
end ChartDynamics
end Desingularization.LogResolution.PushedBall

end DynamicsLevelSets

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

theorem normValuation_apply (f : Ω) : normValuation Ω f = ‖f‖₊ := rfl

theorem norm_tuple_apply_eq_one (Y : PushedValuationWithFamilies X) (i : Fin N) : ‖a i‖ = 1 := by
  have h := Y.gauss₁.1 (Fin.castAdd _ i)
  rw [normValuation_apply, Fin.append_left] at h
  simpa using congrArg (fun r : ℝ≥0 => (r : ℝ)) h

theorem normValuation_algebraMap_eq_one (hB : IsLargeHahnField k Ω) : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1 := by
  intro c hc
  rw [normValuation_apply]
  ext
  simpa using hB.triv c hc

theorem norm_le_one_of_mem_centerSubalgebraAdjoin (hB : IsLargeHahnField k Ω) (Y : PushedValuationWithFamilies X) {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L)
    (f : Ω) (hf : f ∈ centerSubalgebraSupAdjoin C a) : ‖f‖ ≤ 1 := by
  have h := centerSubalgebra_le_one (sup_adjoin_le_one (normValuation_algebraMap_eq_one hB) (fun g hg => C.valuation_le_one hg)
    (s := Set.range a) (by rintro _ ⟨i, rfl⟩; rw [normValuation_apply]; exact_mod_cast (norm_tuple_apply_eq_one Y i).le)) f hf
  rw [normValuation_apply] at h
  exact_mod_cast h

theorem isCentredPoint_comp_of_isometry (hB : IsLargeHahnField k Ω) (Y : PushedValuationWithFamilies X) {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L)
    (j : Ω ≃ₐ[k] Ω) (hj : ∀ z, ‖j z‖ = ‖z‖) :
    IsCentredPoint (centerSubalgebraSupAdjoin C a) C.x ((j : Ω →ₐ[k] Ω).comp (centerSubalgebraSupAdjoin C a).val) := by
  refine ⟨fun f => ?_, fun i f hf => ?_⟩
  · simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Subalgebra.coe_val, hj]
    exact ⟨norm_le_one_of_mem_centerSubalgebraAdjoin hB Y C f f.2, id⟩
  · simp [hj, hf]

theorem centerSubalgebraAdjoin_firstChart_le_secondChart : centerSubalgebraSupAdjoin X.C₁ a ≤ centerSubalgebraSupAdjoin X.C₂ a := by
  have h2 : X.C₁.R ≤ X.C₂.R := (X.h₂ true).le.1.1
  have h3 : X.C₁.R ⊔ Algebra.adjoin k (Set.range a) ≤ X.C₂.R ⊔ Algebra.adjoin k (Set.range a) :=
    sup_le_sup_right h2 _
  exact centerSubalgebra_mono h3

theorem algHom_eq_comp_inclusion {A B : Subalgebra k Ω} (h : A ≤ B) (π : A →ₐ[k] Ω) (j : Ω →ₐ[k] Ω)
    (h1 : ∀ f : A, π f = j f) : π = (j.comp B.val).comp (Subalgebra.inclusion h) :=
  AlgHom.ext fun f => h1 f

theorem mem_levelSet_six_of_isConjugateOfIdentity (hB : IsLargeHahnField k Ω) (Z : GaussExtension Y) (P : Point Z) (hP : IsConjugateOfIdentity Z P) : P ∈ levelSet Z 6 := by
  obtain ⟨j, hj, -, h1, h2⟩ := hP
  refine ⟨?_, fun i => by rw [h2, hj]⟩
  rw [algHom_eq_comp_inclusion centerSubalgebraAdjoin_firstChart_le_secondChart P.1 (j : Ω →ₐ[k] Ω) h1]
  exact X.lev_top centerSubalgebraAdjoin_firstChart_le_secondChart _ (isCentredPoint_comp_of_isometry hB Y X.C₂ j hj)

end
end GaussStableDynamics
end ChartDynamics
end Desingularization.LogResolution.PushedBall
