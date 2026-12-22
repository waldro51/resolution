module

public import Desingularization.LogResolution.StableChartRefinement.CenterSubalgebraAdjoinExtension

@[expose] public section

section CenterRingMembership

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace MonomialElements
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω}

theorem mem_centerRing_of_mem_field (C : ValuationChart (normValuation Ω) L) {N : ℕ} {a : Fin N → Ω} (hG : IsGaussTuple (normValuation Ω) L.val a 1)
    (f : centerSubalgebraSupAdjoin C a) (hfL : (f : Ω) ∈ L) : (f : Ω) ∈ C.R := by
  have hf2 : (f : Ω) ∈ centerLocalization (normValuation Ω) (C.R ⊔ Algebra.adjoin k (Set.range a)) := f.2
  obtain ⟨g, hg, h, hh, h1, hf⟩ := hf2
  obtain ⟨Qg, rfl⟩ := exists_eval₂_eq_of_mem_sup_adjoin C.R a hg
  obtain ⟨Qh, rfl⟩ := exists_eval₂_eq_of_mem_sup_adjoin C.R a hh
  have h0 : eval₂ (C.R.val : C.R →+* Ω) a Qh ≠ 0 := by
    intro e; rw [e, map_zero] at h1; exact zero_ne_one h1
  let ι : C.R →+* L := (C.R.val : C.R →+* Ω).codRestrict L.toSubfield fun r => mem_of_mem_centerRing C r.2
  have eι : (L.val : L →+* Ω).comp ι = C.R.val := RingHom.ext fun _ => rfl
  let fL : L := ⟨f, hfL⟩
  let Q' : MvPolynomial (Fin N) L := MvPolynomial.C fL * MvPolynomial.map ι Qh - MvPolynomial.map ι Qg
  have hev : eval₂ (L.val : L →+* Ω) a Q' = 0 := by
    simp only [Q', eval₂_sub, eval₂_mul, eval₂_C, eval₂_map, eι]
    show (f : Ω) * _ - _ = 0
    rw [hf, div_mul_cancel₀ _ h0, sub_self]
  have hco : ∀ d, (f : Ω) * ((Qh.coeff d : C.R) : Ω) = ((Qg.coeff d : C.R) : Ω) := by
    intro d
    have h2 := hG.2 Q' d
    rw [hev, map_zero] at h2
    simp only [Pi.one_apply, one_pow, Finset.prod_const_one, mul_one, nonpos_iff_eq_zero,
      map_eq_zero] at h2
    have h3 : ((Q'.coeff d : L) : Ω) = 0 := by rw [h2]; rfl
    simp only [Q', MvPolynomial.coeff_sub, coeff_C_mul, coeff_map] at h3
    have h4 : (f : Ω) * ((Qh.coeff d : C.R) : Ω) - ((Qg.coeff d : C.R) : Ω) = 0 := h3
    exact sub_eq_zero.1 h4
  have hex : ∃ d, ‖((Qh.coeff d : C.R) : Ω)‖₊ = 1 := by
    by_contra hne
    push Not at hne
    have hlt : ∀ d, ‖((Qh.coeff d : C.R) : Ω)‖ < 1 := fun d => by
      have hle := nnnorm_le_one_of_mem_centerRing C (Qh.coeff d).2
      have : ‖((Qh.coeff d : C.R) : Ω)‖₊ < 1 := lt_of_le_of_ne hle (hne d)
      exact_mod_cast this
    have ha : ∀ i, ‖a i‖ = 1 := fun i => by
      have := hG.1 i; rw [normValuation_eq_nnnorm] at this; rw [← coe_nnnorm, this]; rfl
    have hlt2 : ‖eval₂ (C.R.val : C.R →+* Ω) a Qh‖ < 1 := by
      rw [eval₂_eq']
      refine norm_sum_lt_one _ _ fun d _ => ?_
      rw [norm_mul, norm_prod]
      simp only [norm_pow, ha, one_pow, Finset.prod_const_one, mul_one]
      exact hlt d
    have h4 : ‖eval₂ (C.R.val : C.R →+* Ω) a Qh‖ = 1 := by
      rw [← coe_nnnorm, show ‖eval₂ (C.R.val : C.R →+* Ω) a Qh‖₊ = 1 from h1]; rfl
    linarith
  obtain ⟨d, hd⟩ := hex
  have hc0 : ((Qh.coeff d : C.R) : Ω) ≠ 0 := by
    intro e; rw [e, nnnorm_zero] at hd; exact zero_ne_one hd
  have : (f : Ω) = ((Qg.coeff d : C.R) : Ω) * ((Qh.coeff d : C.R) : Ω)⁻¹ := by
    rw [← hco d, mul_assoc, mul_inv_cancel₀ hc0, mul_one]
  rw [this]
  exact mul_mem (Qg.coeff d).2 (inv_mem_centerRing_of_nnnorm_eq_one C (Qh.coeff d).2 hd)

end MonomialElements
end Desingularization.LogResolution.PushedBall

end CenterRingMembership

section LogNormalizer

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace MonomialElements
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

section
variable {L : IntermediateField k Ω}

theorem isMonomial_monomialCoords (C : ValuationChart (normValuation Ω) L) (i : Fin C.r) : C.IsMonomial (C.x i) := by
  refine ⟨1, one_mem _, by simp, Pi.single i 1, ?_⟩
  rw [one_mul, Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
  simp

theorem isMonomial_logNormalizer (C : ValuationChart (normValuation Ω) L) (i : C.CoordinateIndex) : C.IsMonomial (C.logNormalizer i) := by
  rcases i with i | i
  · exact isMonomial_monomialCoords C i
  · exact isMonomial_of_nnnorm_eq_one C (one_mem _) (by simp [ValuationChart.logNormalizer])

theorem logNormalizer_mem_centerRing (C : ValuationChart (normValuation Ω) L) (i : C.CoordinateIndex) : C.logNormalizer i ∈ C.R := by
  rcases i with i | i
  · exact (C.x_mem i).1
  · exact one_mem _
end

variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem firstChart_centerRing_le_thirdChart (X : ChartTower p K a FF ℓA) : X.C₁.R ≤ X.C₃.R :=
  fun _ hx => (X.h₃ true).le.1.1 ((X.h₂ true).le.1.1 hx)

theorem isMonomial_thirdChart_of_firstChart (X : ChartTower p K a FF ℓA) {f : Ω} (hf : X.C₁.IsMonomial f) : X.C₃.IsMonomial f :=
  isMonomial_of_isDominatedBy (X.h₃ true).le (isMonomial_of_isDominatedBy (X.h₂ true).le hf)

theorem norm_extendedPoint_logNormalizer [CompleteSpace Ω] (Z : GaussExtension Y) (i : X.C₁.CoordinateIndex) (g' : adjoinTuple (adjoinTuple K ![Y.u]) Z.b)
    (hg' : (g' : Ω) = X.C₁.logNormalizer i) : ‖Z.Qb g'‖ = ‖X.C₁.logNormalizer i‖ := by
  have hn := logNormalizer_mem_centerRing X.C₁ i
  have hK : X.C₁.logNormalizer i ∈ K := mem_of_mem_centerRing X.C₁ hn
  let g'' : adjoinTuple K ![Y.u] := ⟨X.C₁.logNormalizer i, (le_sup_left : K ≤ adjoinTuple K ![Y.u]) hK⟩
  rw [Z.Qb_Q g'' g' hg'.symm]
  exact norm_embedding_eq_of_isMonomial Y ⟨⟨X.C₁.logNormalizer i, hK⟩, firstChart_centerRing_le_thirdChart X hn⟩ (isMonomial_thirdChart_of_firstChart X (isMonomial_logNormalizer _ i)) g'' rfl

theorem gaussVariable_mem_extendedPoint_fieldRange (Z : GaussExtension Y) : Y.u ∈ Z.Qb.fieldRange := by
  let fu : adjoinTuple K ![Y.u] :=
    ⟨Y.u, (le_sup_right : adjoin k _ ≤ adjoinTuple K ![Y.u]) (subset_adjoin k _ ⟨0, rfl⟩)⟩
  let fu' : adjoinTuple (adjoinTuple K ![Y.u]) Z.b := ⟨Y.u, (le_sup_left : adjoinTuple K ![Y.u] ≤ adjoinTuple _ Z.b) fu.2⟩
  exact ⟨fu', (Z.Qb_Q fu fu' rfl).trans (Y.Q_u fu rfl)⟩

theorem gaussVars_mem_extendedPoint_fieldRange (Z : GaussExtension Y) (i : Fin Z.m) : Z.b i ∈ Z.Qb.fieldRange := by
  let fb : adjoinTuple (adjoinTuple K ![Y.u]) Z.b :=
    ⟨Z.b i, (le_sup_right : adjoin k _ ≤ adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (subset_adjoin k _ ⟨i, rfl⟩)⟩
  exact ⟨fb, Z.Qb_b i fb rfl⟩

end MonomialElements
end Desingularization.LogResolution.PushedBall

end LogNormalizer
