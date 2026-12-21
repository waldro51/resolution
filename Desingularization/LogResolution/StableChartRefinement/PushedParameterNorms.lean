module

public import Desingularization.LogResolution.StableChartRefinement.MonomialElements
public import Desingularization.LogResolution.StableChartRefinement.ChartAtlasPoints

@[expose] public section

section MonomialPointNorm

open IntermediateField MvPolynomial
open scoped NNReal

universe u

namespace Desingularization.LogResolution.PushedBall

open Desingularization.LogResolution.LocalMonomialization

namespace MonomialElements

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω}

theorem norm_point_eq_one_of_nnnorm_eq_one {B : Subalgebra k Ω} {C : ValuationChart (normValuation Ω) L} (hB : C.R ≤ B) (π : B →ₐ[k] Ω)
    (hπ : ∀ f : B, ‖π f‖ ≤ 1) {e : Ω} (he : e ∈ C.R) (h1 : ‖e‖₊ = 1) : ‖π ⟨e, hB he⟩‖ = 1 := by
  have hi := inv_mem_centerRing_of_nnnorm_eq_one C he h1
  have he0 : e ≠ 0 := by
    rintro rfl
    simp at h1
  have hm : (⟨e, hB he⟩ : B) * ⟨e⁻¹, hB hi⟩ = 1 := Subtype.ext (by simp [he0])
  have h := congrArg (fun z => ‖π z‖) hm
  simp only [map_mul, norm_mul, map_one, norm_one] at h
  have h2 := hπ ⟨e⁻¹, hB hi⟩
  have h3 := hπ ⟨e, hB he⟩
  nlinarith [norm_nonneg (π ⟨e, hB he⟩), norm_nonneg (π ⟨e⁻¹, hB hi⟩)]

theorem norm_point_eq_of_isMonomial {B : Subalgebra k Ω} {C : ValuationChart (normValuation Ω) L} (hB : C.R ≤ B) (π : B →ₐ[k] Ω)
    (hπ : IsCentredPoint B C.x π) (f : B) (hf : C.IsMonomial (f : Ω)) : ‖π f‖ = ‖(f : Ω)‖ := by
  obtain ⟨e, he, he1, a, hfe⟩ := hf
  let xB : Fin C.r → B := fun i => ⟨C.x i, hB (C.x_mem i).1⟩
  let D : B := ∏ i, xB i ^ (-a i).toNat
  let Nn : B := ⟨e, hB he⟩ * ∏ i, xB i ^ (a i).toNat
  have hx : ∀ i, ‖π (xB i)‖ = ‖C.x i‖ := fun i => (hπ.2 i (xB i) rfl)
  have hDc : (D : Ω) = ∏ i, C.x i ^ (-a i).toNat := by simp [D, xB]
  have hNc : (Nn : Ω) = e * ∏ i, C.x i ^ (a i).toNat := by simp [Nn, xB]
  have he' : ‖e‖ = 1 := by
    rw [← coe_nnnorm, show ‖e‖₊ = 1 from he1]
    rfl
  have hFD : f * D = Nn := by
    apply Subtype.ext
    rw [Subalgebra.coe_mul, hDc, hNc, hfe, mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (monomialCoords_ne_zero C i)]
    congr 1
    omega
  have hD : ‖π D‖ = ‖(D : Ω)‖ := by
    rw [hDc]
    simp only [D, map_prod, map_pow, norm_prod, norm_pow, hx]
  have hN : ‖π Nn‖ = ‖(Nn : Ω)‖ := by
    rw [hNc]
    simp only [Nn, map_mul, map_prod, map_pow, norm_mul, norm_prod, norm_pow, hx,
      norm_point_eq_one_of_nnnorm_eq_one hB π (fun g => (hπ.1 g).1) he he1, he']
  have hD0 : ‖(D : Ω)‖ ≠ 0 := by
    rw [hDc, norm_prod]
    exact Finset.prod_ne_zero_iff.2 fun i _ => by
      rw [norm_pow]
      exact pow_ne_zero _ (norm_ne_zero_iff.2 (monomialCoords_ne_zero C i))
  have h1 : ‖π f‖ * ‖(D : Ω)‖ = ‖(f : Ω)‖ * ‖(D : Ω)‖ := by
    calc ‖π f‖ * ‖(D : Ω)‖ = ‖π f‖ * ‖π D‖ := by rw [hD]
      _ = ‖π Nn‖ := by rw [← norm_mul, ← map_mul, hFD]
      _ = ‖(Nn : Ω)‖ := hN
      _ = ‖(f : Ω)‖ * ‖(D : Ω)‖ := by rw [← hFD, Subalgebra.coe_mul, norm_mul]
  exact mul_right_cancel₀ hD0 h1

end MonomialElements

end Desingularization.LogResolution.PushedBall

end MonomialPointNorm

section PushedParameterNorms

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace MonomialElements
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

def toParameterData (Y : PushedValuationWithFamilies X) : PushedValuation X where
  u := Y.u
  ru := Y.ru
  s' := Y.s'
  c := Y.c
  ru_pos := Y.ru_pos
  ru_lt := Y.ru_lt
  ru_gt := Y.ru_gt
  indep := Y.indep
  gauss := Y.gauss
  Q := Y.Q
  Q_u := Y.Q_u
  Q_eq := Y.Q_eq

theorem nnnorm_gaussVariable_and_scaledParams (Y : PushedValuationWithFamilies X) : ‖Y.u‖₊ = Y.ru ∧ ∀ i, ‖Y.s' i‖₊ = 1 := by
  have h := Y.gauss.1
  refine ⟨?_, fun i => ?_⟩
  · have h0 := h (Fin.castAdd (X.e + X.e) 0)
    simp only [Fin.append_left] at h0
    exact h0
  · have h0 := h (Fin.natAdd 1 (Fin.castAdd X.e i))
    simp only [Fin.append_right, Fin.append_left, Pi.one_apply] at h0
    exact h0

theorem norm_fourthScale_mul_scaledParams_div_le_one (Y : PushedValuationWithFamilies X) (i : Fin X.e) : ‖((X.ν₄ : K) : Ω) * (Y.s' i / Y.u)‖ ≤ 1 := by
  obtain ⟨hu, hs⟩ := nnnorm_gaussVariable_and_scaledParams Y
  have key : ‖((X.ν₄ : K) : Ω)‖₊ ≤ Y.ru := by
    by_contra hc
    push Not at hc
    have h2 : X.ρ * Y.ru ≤ X.ρ * ‖((X.ν₄ : K) : Ω)‖₊ := mul_le_mul_of_nonneg_left hc.le zero_le
    exact absurd (lt_of_lt_of_le Y.ru_gt (h2.trans X.ν_le.2.2)) (lt_irrefl 1)
  rw [← coe_nnnorm, nnnorm_mul, nnnorm_div, hu, hs i, ← mul_div_assoc, mul_one]
  exact_mod_cast div_le_one_of_le₀ key zero_le

theorem norm_embedding_eq_of_isMonomial [CompleteSpace Ω] (Y : PushedValuationWithFamilies X) (b : centerSubring X.C₃) (hb : X.C₃.IsMonomial ((b : K) : Ω))
    (f : adjoinTuple K ![Y.u]) (hf : (f : Ω) = ((b : K) : Ω)) : ‖Y.Q f‖ = ‖((b : K) : Ω)‖ := by
  have hb4 : ((b : K) : Ω) ∈ X.C₄.R := X.h₄.le.1.1 b.2
  obtain ⟨y, hy, hT⟩ := X.h₄.unit b ⟨b, hb4⟩ rfl hb
  set σ : Fin X.e → Ω := fun i => ((X.ν₄ : K) : Ω) * (Y.s' i / Y.u) with hσ
  have hadm : Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) K) (centerSubring X.C₄) X.e) (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (centerSubring X.C₄)) σ) := by
    refine PointExtension.isAdmissible_evalPoint_of_norm_le_one (v := Desingularization.restrict (normValuation Ω) K) (centerSubring X.C₄) _ (fun r => ⟨?_, fun hr => ?_⟩) σ (norm_fourthScale_mul_scaledParams_div_le_one Y)
    · have h0 := nnnorm_le_one_of_mem_centerRing X.C₄ r.2
      show ‖((r : K) : Ω)‖ ≤ 1
      exact_mod_cast h0
    · exact hr
  rw [Y.Q_eq b f hf, hT _ hadm, norm_mul]
  have h1 := (IsPresentedFunction.norm_sub_lt_one_and_norm_le_one hy _ hadm).1
  rw [map_one] at h1
  have hy1 : ‖y (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (centerSubring X.C₄)) σ)‖ = 1 := by
    have h2 := PointExtension.norm_eq_of_norm_sub_lt (x := y (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (centerSubring X.C₄)) σ)) (y := (1 : Ω)) (by rwa [norm_one])
    rwa [norm_one] at h2
  rw [hy1, mul_one]
  simp [Desingularization.HenselianFunctions.evalPoint, restrictPoint]

end MonomialElements
end Desingularization.LogResolution.PushedBall

end PushedParameterNorms
