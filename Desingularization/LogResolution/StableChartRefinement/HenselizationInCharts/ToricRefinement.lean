import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.LaurentMonomial

section PowerScaledCoefficients

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization
namespace RingAlphaBetaBallCriterion
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  [CompleteSpace Ω]
variable {L : IntermediateField k Ω} (A : PowerSeriesFlow L) (C : ValuationChart (normValuation Ω) L) (z : C.R)

theorem pow_mul_coeff_mem_centerRing (hSg : (A.Sg : Set Ω) ⊆ C.R) (g : L) (hg : (g : Ω) ∈ A.Sg) (e : ℕ) :
    (z : Ω) ^ e * A.coeff e g ∈ C.R :=
  Subalgebra.mul_mem _ (Subalgebra.pow_mem _ z.2 e) (hSg (A.Sg_co g e hg))

theorem norm_apply_pow_mul_coeff_le [IsAlgClosed Ω] (Z : Set Ω) (hSg : (A.Sg : Set Ω) ⊆ C.R)
    (hz0 : (z : Ω) ≠ 0) (hz1 : ‖(z : Ω)‖ < 1) (hzM : C.IsMonomial (z : Ω))
    (hball : ∀ π, IsInUnitBall C.R C.x π → ∀ c : Ω, ‖c‖ < 1 →
      ∃ π', IsInUnitBall C.R C.x π' ∧ IsFlowTranslate k Ω A z c Z π π')
    (f : L) (hf : (f : Ω) ∈ C.R) (d : L) (hdM : C.IsMonomial (d : Ω)) (hdR : (d : Ω) ∈ C.R)
    (hnSg : ((f * d : L) : Ω) ∈ A.Sg) (D : ℝ) (hD : 0 ≤ D)
    (hfD : ∀ π', IsInUnitBall C.R C.x π' → ‖π' ⟨f, hf⟩‖ * ‖(d : Ω)‖ ≤ D)
    (π : C.R →ₐ[k] Ω) (hπ : IsInUnitBall C.R C.x π) (e : ℕ) :
    ‖π ⟨(z : Ω) ^ e * A.coeff e (f * d), pow_mul_coeff_mem_centerRing A C z hSg _ hnSg e⟩‖ ≤ D := by
  have hz : ‖π z‖ = ‖(z : Ω)‖ := norm_apply_eq_of_isMonomial C hπ z hzM
  let coR : ℕ → C.R := fun e => ⟨A.coeff e (f * d), hSg (A.Sg_co _ e hnSg)⟩
  have hsplit : ∀ e, (⟨(z : Ω) ^ e * A.coeff e (f * d), pow_mul_coeff_mem_centerRing A C z hSg _ hnSg e⟩ : C.R) = z ^ e * coR e :=
    fun e => Subtype.ext (by simp [coR])
  let a : ℕ → Ω := fun e => π ⟨(z : Ω) ^ e * A.coeff e (f * d), pow_mul_coeff_mem_centerRing A C z hSg _ hnSg e⟩
  have ha : ∀ e, ‖a e‖ ≤ 1 * ‖(z : Ω)‖ ^ e := by
    intro e
    simp only [a]
    rw [hsplit, map_mul, map_pow, norm_mul, norm_pow, hz, one_mul]
    calc ‖(z : Ω)‖ ^ e * ‖π (coR e)‖ ≤ ‖(z : Ω)‖ ^ e * 1 := by
          gcongr; exact norm_apply_le_one_of_isInUnitBall C hπ _
      _ = ‖(z : Ω)‖ ^ e := mul_one _
  refine norm_coeff_le_of_norm_tsum_le (z : Ω) hz0 hz1 a 1 ha D hD (fun c hc => ?_) e
  obtain ⟨π', hπ', hmv⟩ := hball π hπ c hc
  obtain ⟨co, hco, hs⟩ := hmv.2 (f * d) ⟨((f * d : L) : Ω), hSg hnSg⟩ hnSg rfl
  have heq : (fun e => π (co e) * (π z * c) ^ e) = fun e => a e * c ^ e := by
    ext e
    have hce : co e = coR e := Subtype.ext (hco e)
    simp only [a]
    rw [hsplit, hce, map_mul, map_pow, mul_pow]; ring
  rw [heq] at hs
  rw [hs.tsum_eq]
  have hfd : (⟨((f * d : L) : Ω), hSg hnSg⟩ : C.R) = ⟨f, hf⟩ * ⟨d, hdR⟩ :=
    Subtype.ext (by simp)
  rw [hfd, map_mul, norm_mul, norm_apply_eq_of_isMonomial C hπ' ⟨d, hdR⟩ hdM]
  exact hfD π' hπ'

end RingAlphaBetaBallCriterion
end Desingularization.LogResolution.FormalFlows

end PowerScaledCoefficients

section ToricRefinement

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization
namespace RingAlphaBetaBallCriterion
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L)

theorem centerRing_le_of_isToricRefinement {C' : ValuationChart (normValuation Ω) L} (h : IsToricRefinement C C') : C.R ≤ C'.R := h.1.1.1

theorem exists_isToricRefinement_div_laurentMonomial_mem (hN : IsNoetherianRing C.R) (hToricMonomializationOnBall : ToricMonomializationOnBall k Ω) {ι : Type*} [Fintype ι] (g : ι → ℕ → C.R) (a : ι → Fin C.r → ℤ)
    (hg : ∀ j π, IsInUnitBall C.R C.x π → ∀ e, ‖π (g j e)‖ ≤ ‖laurentMonomial C.x (a j)‖) :
    ∃ C' : ValuationChart (normValuation Ω) L, IsToricRefinement C C' ∧ ∀ j e, (g j e : Ω) / laurentMonomial C.x (a j) ∈ C'.R := by
  classical
  choose E r hr using fun j => exists_eq_sum_mul_of_isNoetherianRing (g j)
  let s₂ : Finset (C.R × (Fin C.r → ℤ)) :=
    Finset.univ.biUnion (fun j => (Finset.range (E j + 1)).image (fun e => (g j e, a j)))
  obtain ⟨C', hT, -, hdiv⟩ := hToricMonomializationOnBall L C ∅ s₂ (by simp) (by
    intro p hp π hπ
    simp only [s₂, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at hp
    obtain ⟨j, e, -, rfl⟩ := hp
    exact hg j π hπ e)
  refine ⟨C', hT, fun j e => ?_⟩
  have hle := centerRing_le_of_isToricRefinement C hT
  have hgen : ∀ i : Fin (E j + 1), (g j i : Ω) / laurentMonomial C.x (a j) ∈ C'.R := by
    intro i
    refine hdiv (g j i, a j) ?_
    simp only [s₂, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨j, i, Finset.mem_range.2 i.2, rfl⟩
  rw [hr j e]
  push_cast
  rw [Finset.sum_div]
  refine Subalgebra.sum_mem _ (fun i _ => ?_)
  rw [mul_div_assoc]
  exact Subalgebra.mul_mem _ (hle (r j e i).2) (hgen i)

end RingAlphaBetaBallCriterion
end Desingularization.LogResolution.FormalFlows

end ToricRefinement
