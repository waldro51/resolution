module

public import Desingularization.LogResolution.ThickLocalUniformization.SimpleZeroTruncation
public import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HenselSolution

@[expose] public section

section SharpClosureValueGaussTuple

section SharpClosureValueFromFiniteSet

open MvPolynomial Filter Topology

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization
open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions Desingularization.LogResolution.ThickLocalUniformization.CoefficientNormBounds

theorem sharpClosureValueFromFiniteSet : SharpClosureValueFromFiniteSet.{u} := by
  classical
  rintro Ω _ _ _ κ L hκL hsol hc ⟨x, hxL, hx0, hx1⟩ _ ⟨S, y, j₀, hy, rfl⟩ hz1
  obtain ⟨θ, h0, h1, hθ'⟩ := exists_pos_lt_one_forall_le_of_lt_one (fun p : Σ l, Fin (S.n l) => ‖y (S.arg p.1 p.2)‖) fun p => hy.2.1 p.1 p.2
  have hθ : ∀ l i, ‖y (S.arg l i)‖ ≤ θ := fun l i => hθ' ⟨l, i⟩
  let ρ := Σ l, Fin (S.n l)
  let σ := (Fin S.m ⊕ ρ) ⊕ ρ
  have hc₀ : 1 ≤ 1 + ‖y‖ := by linarith [norm_nonneg y]
  choose ck hck hkey using fun k => exists_isFirstOrderExpansion_and_isCloseWithin_aeval (σ := σ) (m := S.m) (mappedEquation S k) (1 + ‖y‖) hc₀
  set c : ℝ := 1 + ∑ k, ck k with hcdef
  have hck0 : ∀ k, 0 ≤ ck k := fun k => zero_le_one.trans (hck k)
  have hc1 : 1 ≤ c := by have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => hck0 k; linarith
  have hcc : ∀ k, ck k ≤ c := fun k => by
    have := Finset.single_le_sum (f := ck) (fun k _ => hck0 k) (Finset.mem_univ k); linarith
  set δ := ‖(S.jacobian y).det‖ with hδdef
  have hδ : 0 < δ := norm_pos_iff.2 hy.2.2.2
  have hcm : 0 < c ^ S.m := by positivity
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (lt_min h0 (by positivity : 0 < δ / (4 * c ^ S.m * c))) hx1
  set lam := x ^ N with hlam
  have hl0 : lam ≠ 0 := pow_ne_zero _ hx0
  have hlp : 0 < ‖lam‖ := norm_pos_iff.2 hl0
  have hlθ : ‖lam‖ ≤ θ := by rw [hlam, norm_pow]; exact hN.le.trans (min_le_left _ _)
  have hlδ : ‖lam‖ ≤ δ / (4 * c ^ S.m * c) := by rw [hlam, norm_pow]; exact hN.le.trans (min_le_right _ _)
  have hl1 : ‖lam‖ ≤ 1 := hlθ.trans h1.le
  have hlL : lam ∈ L := pow_mem hxL _
  set β := ‖lam‖ * δ / (4 * c ^ S.m) with hβdef
  obtain ⟨M, t, htL, hM, hv, hJ, hyt⟩ := exists_truncation_approximating_isSimpleZero S hc h0 h1 y hy hθ (c := c) (β := β) (by positivity) hlp
  have hnt : ∀ i (r : ℝ), ‖y i‖ ≤ r → ‖lam‖ ≤ r → ‖t i‖ ≤ r := fun i r a b => by
    rw [show t i = y i + -(y i - t i) by ring]
    exact norm_add_le_of_norm_le a (by rw [norm_neg]; exact (hyt i).le.trans b)
  have htθ : ∀ l i, ‖t (S.arg l i)‖ ≤ θ := fun l i => hnt _ _ (hθ l i) hlθ
  let W : Fin S.m → MvPolynomial σ Ω := fun a => X (Sum.inl (Sum.inl a))
  have hW : ∀ a, CoeffNormLe 1 (W a) := fun a => coeffNormLe_X _
  let Yp : Fin S.m → MvPolynomial σ Ω := fun a => C (t a) + C lam * W a
  have hYT : ∀ a (r : ℝ), 1 ≤ r → ‖t a‖ ≤ r → IsFirstOrderExpansion lam W r (Yp a) (t a) (Pi.single a 1) := fun a r hr ha => by
    refine ⟨ha, fun b => ?_, ?_⟩
    · rw [Pi.single_apply]; split_ifs
      · simpa using hr
      · simpa using zero_le_one.trans hr
    · rw [linearForm_piSingle_one, show Yp a - C (t a) - C lam * W a = 0 by simp only [Yp]; ring]
      exact coeffNormLe_zero (by positivity)
  let u : Fin S.m ⊕ Fin S.r → MvPolynomial σ Ω := Sum.elim Yp fun l => aeval (Yp ∘ S.arg l) (truncatedSeries S M l)
  let u' : Fin S.m ⊕ Fin S.r → MvPolynomial σ Ω := Sum.elim Yp fun l =>
    aeval (Yp ∘ S.arg l) (truncatedSeries S M l) + ∑ i, Yp (S.arg l i) ^ (M + 1) * X (Sum.inr ⟨l, i⟩)
  have hT1 : ∀ l, IsFirstOrderExpansion lam W 1 (u (Sum.inr l)) (truncatedValues S M t (Sum.inr l)) (truncatedLinearTerms S M t (Sum.inr l)) := fun l =>
    isFirstOrderExpansion_one_aeval_sum_monomial hl1 hW (Yp ∘ S.arg l) (t ∘ S.arg l) (fun i => Pi.single (S.arg l i) 1)
      (fun i => hYT _ 1 le_rfl ((htθ l i).trans h1.le)) _ _ fun d => hc _
  have hTu : ∀ i, IsFirstOrderExpansion lam W (1 + ‖y‖) (u i) (truncatedValues S M t i) (truncatedLinearTerms S M t i) := by
    rintro (a | l)
    · exact hYT a _ hc₀ (hnt a _ ((norm_le_pi_norm y a).trans (by linarith)) (hl1.trans hc₀))
    · exact (hT1 l).mono hc₀
  have hη : 0 ≤ θ ^ (M + 1) := by positivity
  have hDu : ∀ i, IsCloseWithin (1 + ‖y‖) (θ ^ (M + 1)) (u i) (u' i) := by
    rintro (a | l)
    · refine ⟨(hTu _).coeffNormLe hl1 hW, (hTu (Sum.inl a)).coeffNormLe hl1 hW, ?_⟩
      rw [show u' (Sum.inl a) - u (Sum.inl a) = 0 from sub_self _]; exact coeffNormLe_zero (by positivity)
    · have hs : CoeffNormLe (θ ^ (M + 1)) (∑ i, Yp (S.arg l i) ^ (M + 1) * (X (Sum.inr ⟨l, i⟩) : MvPolynomial σ Ω)) :=
        coeffNormLe_sum _ _ hη fun i _ => by
          have : CoeffNormLe θ (Yp (S.arg l i)) := (coeffNormLe_C (htθ l i)).add (by simpa using (coeffNormLe_C hlθ).mul (hW _))
          simpa using (this.pow (M + 1)).mul (coeffNormLe_X (Sum.inr ⟨l, i⟩))
      refine ⟨(hTu _).coeffNormLe hl1 hW, ((hTu (Sum.inr l)).coeffNormLe hl1 hW).add
        (hs.mono ((pow_le_one₀ h0.le h1.le).trans hc₀)), ?_⟩
      rw [show u' (Sum.inr l) - u (Sum.inr l) = _ from add_sub_cancel_left _ _]
      exact hs.mono (le_mul_of_one_le_left hη hc₀)
  have hK := fun k => hkey k lam W _ u u' _ _ hl1 hW hη hTu hDu
  set A := truncatedJacobian S M t with hA
  have hAe : ∀ k a, ‖A k a‖ ≤ c := fun k a => ((hK k).1.2.1 a).trans (hcc k)
  have hA0 : A.det ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le (by positivity) hJ)
  obtain ⟨hdL, haL⟩ := det_mem_and_adjugate_mem A (truncatedJacobian_mem S hκL M t htL)
  let row : Fin S.m → MvPolynomial σ Ω := fun j => C (lam * A.det)⁻¹ * ∑ k, C (A.adjugate j k) * aeval u' (mappedEquation S k)
  let E : Fin S.m ⊕ ρ → MvPolynomial σ Ω := Sum.elim (fun j => row j - W j) fun p => -(C lam * W (S.arg p.1 p.2))
  have hE : ∀ j, CoeffNormLe (max (1 / 2) θ) (E j) := by
    rintro (j | p)
    · have e : row j - W j = C (lam * A.det)⁻¹ * ∑ k, C (A.adjugate j k) *
          ((aeval u' (mappedEquation S k) - aeval u (mappedEquation S k)) + ((aeval u (mappedEquation S k) - C (eval (truncatedValues S M t) (mappedEquation S k)) -
            C lam * linearForm W (A k)) + C (eval (truncatedValues S M t) (mappedEquation S k)))) := by
        have e1 : W j = C (lam * A.det)⁻¹ * (C lam * ∑ k, C (A.adjugate j k) * linearForm W (A k)) := by
          rw [sum_C_adjugate_mul_linearForm, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, mul_assoc, inv_mul_cancel₀ (mul_ne_zero hl0 hA0),
            map_one, one_mul]
        simp only [row]
        conv_lhs => rw [e1]
        rw [← mul_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
        congr 1
        exact Finset.sum_congr rfl fun k _ => by ring
      show CoeffNormLe _ (row j - W j)
      rw [e]
      have hb : ∀ k, CoeffNormLe β ((aeval u' (mappedEquation S k) - aeval u (mappedEquation S k)) + ((aeval u (mappedEquation S k) - C (eval (truncatedValues S M t) (mappedEquation S k)) -
            C lam * linearForm W (A k)) + C (eval (truncatedValues S M t) (mappedEquation S k)))) := fun k => by
        refine ((hK k).2.2.2.mono ((mul_le_mul_of_nonneg_right (hcc k) hη).trans hM)).add
          (((hK k).1.2.2.mono ?_).add (coeffNormLe_C (hv k)))
        calc ck k * ‖lam‖ ^ 2 ≤ c * (‖lam‖ * (δ / (4 * c ^ S.m * c))) := by
              rw [sq]; exact mul_le_mul (hcc k) (mul_le_mul_of_nonneg_left hlδ hlp.le) (by positivity) (by positivity)
          _ = β := by rw [hβdef]; field_simp
      have hi : ‖(lam * A.det)⁻¹‖ ≤ (‖lam‖ * (δ / 2))⁻¹ := by
        rw [norm_inv, norm_mul]
        exact inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hJ hlp.le)
      refine ((coeffNormLe_C hi).mul (coeffNormLe_sum _ _ (by positivity) fun k _ => (coeffNormLe_C (norm_adjugate_apply_le hc1 A hAe j k)).mul (hb k))).mono ?_
      refine le_trans (le_of_eq ?_) (le_max_left _ _)
      rw [hβdef]; field_simp; ring
    · exact (((coeffNormLe_C hlθ).mul (hW _)).neg).mono (by simp)
  have hYL : ∀ a, Yp a ∈ mvPolynomialWithCoeffsIn L σ := fun a => add_mem (C_mem_mvPolynomialWithCoeffsIn (htL a)) (mul_mem (C_mem_mvPolynomialWithCoeffsIn hlL) (X_mem_mvPolynomialWithCoeffsIn _))
  have hEL : ∀ j, E j ∈ mvPolynomialWithCoeffsIn L σ := by
    rintro (j | p)
    · refine sub_mem (mul_mem (C_mem_mvPolynomialWithCoeffsIn (inv_mem (mul_mem hlL hdL))) (sum_mem fun k _ => mul_mem (C_mem_mvPolynomialWithCoeffsIn (haL j k))
        (aeval_mem_mvPolynomialWithCoeffsIn (mappedEquation_mem_mvPolynomialWithCoeffsIn S k) _ ?_))) (X_mem_mvPolynomialWithCoeffsIn _)
      rintro (a | l)
      · exact hYL a
      · exact add_mem (aeval_mem_mvPolynomialWithCoeffsIn (truncatedSeries_mem_mvPolynomialWithCoeffsIn S hκL M l) _ fun i => hYL _)
          (sum_mem fun i _ => mul_mem (pow_mem (hYL _) _) (X_mem_mvPolynomialWithCoeffsIn _))
    · exact neg_mem (mul_mem (C_mem_mvPolynomialWithCoeffsIn hlL) (X_mem_mvPolynomialWithCoeffsIn _))
  let cc : Fin S.m ⊕ ρ → Ω := Sum.elim (fun _ => 0) fun p => t (S.arg p.1 p.2)
  let Y : Fin S.m ⊕ ρ → Ω := Sum.elim (fun a => (y a - t a) / lam) fun p => y (S.arg p.1 p.2)
  have hε : max (1 / 2 : ℝ) θ < 1 := max_lt (by norm_num) h1
  refine ⟨(Finset.univ.biUnion fun j => (E j).support.image fun d => AddMonoidAlgebra.coeff (E j) d) ∪
    (Finset.univ.image cc ∪ {t j₀, lam}), fun w hw => ?_, fun B _ hκ hB hT => ?_⟩
  · simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with ⟨j, -, d, -, rfl⟩ | ⟨j, -, rfl⟩ | rfl | rfl
    · exact ⟨coeff_mem_of_mem_mvPolynomialWithCoeffsIn (hEL j) d, (hE j d).trans hε.le⟩
    · rcases j with a | p
      · exact ⟨zero_mem _, by simp [cc]⟩
      · exact ⟨htL _, (htθ _ _).trans h1.le⟩
    · exact ⟨htL _, hnt _ _ hz1 hl1⟩
    · exact ⟨hlL, hl1⟩
  have hyv : y j₀ = t j₀ + lam * Y (Sum.inl j₀) := by simp only [Y, Sum.elim_inl]; field_simp; ring
  rw [hyv]
  refine isPresentedFunctionValue_add_mul_of_solution κ hsol B hκ hB (fun p : ρ => S.n p.1) (fun p i => Sum.inr ⟨p.1, i⟩) (fun p => tailSeries M (S.φ p.1) p.2) E cc Y _ hε hE
    (fun j d => ?_) (fun j => hT (by simp)) (fun p i => (htθ _ _).trans_lt h1) ?_ ?_ _ _ (hT (by simp)) (hT (by simp)) _ rfl
  · by_cases hd : d ∈ (E j).support
    · exact hT (by
        simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_image]
        exact Or.inl ⟨j, Finset.mem_univ _, d, hd, rfl⟩)
    · rw [notMem_support_iff.1 hd]; exact zero_mem _
  · rintro (a | p)
    · simp only [Y, cc, Sum.elim_inl, sub_zero, norm_div]
      exact (div_lt_one hlp).2 (hyt a)
    · exact (hyt _).trans_le hl1
  · set ev : σ → Ω := Sum.elim Y fun p : ρ => ∑' d : Fin (S.n p.1) →₀ ℕ,
      ((tailSeries M (S.φ p.1) p.2 d : κ) : Ω) * ∏ i, Y (Sum.inr ⟨p.1, i⟩) ^ d i with hev
    have hWv : ∀ a, eval ev (W a) = (y a - t a) / lam := fun a => by simp [W, hev, Y]
    have hYv : ∀ a, eval ev (Yp a) = y a := fun a => by
      simp only [Yp, map_add, map_mul, eval_C, hWv]; field_simp; ring
    have hu : (fun i => eval ev (u' i)) = Sum.elim y (S.seriesValue y) := by
      funext i
      rcases i with a | l
      · exact hYv a
      · have e1 : (fun i => eval ev ((Yp ∘ S.arg l) i)) = y ∘ S.arg l := funext fun i => hYv _
        simp only [u', Sum.elim_inr, map_add, map_sum, map_mul, map_pow, hYv, eval_X, eval_aeval, e1, eval_truncatedSeries, PowerSeriesSystem.seriesValue]
        refine Eq.trans ?_ (tsum_eq_sum_box_add_tailSeries h0.le h1 (fun d => (S.φ l d : Ω)) (fun d => hc _) (y ∘ S.arg l) (hθ l) M).symm
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        simp only [hev, Sum.elim_inr]
        refine tsum_congr fun d => ?_
        congr 1
        unfold tailSeries; split_ifs <;> simp
    rintro (j | p)
    · have hG : ∀ k, eval ev (aeval u' (mappedEquation S k)) = 0 := fun k => by
        rw [eval_aeval, hu, mappedEquation, eval_map]; exact hy.2.2.1 k
      show (y j - t j) / lam - 0 + eval ev (row j - W j) = 0
      simp only [row, map_sub, map_mul, map_sum, hG, hWv, mul_zero, Finset.sum_const_zero]; ring
    · show y (S.arg p.1 p.2) - t (S.arg p.1 p.2) + eval ev (-(C lam * W (S.arg p.1 p.2))) = 0
      simp only [map_neg, map_mul, eval_C, hWv]; field_simp; ring

end Desingularization.LogResolution.ThickLocalUniformization

end SharpClosureValueFromFiniteSet

section SharpClosureValueGaussTuple

open MvPolynomial

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization
open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions Desingularization.LogResolution.ThickLocalUniformization.CoefficientNormBounds

variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]

namespace CoefficientNormBounds

theorem norm_le_one_of_mem_closure (R : Subring Ω) (hR : ∀ x ∈ R, ‖x‖ ≤ 1) {N : ℕ} (a : Fin N → Ω) (ha : ∀ i, ‖a i‖ ≤ 1) :
    ∀ x ∈ Subring.closure ((R : Set Ω) ∪ Set.range a), ‖x‖ ≤ 1 := by
  intro x hx
  induction hx using Subring.closure_induction with
  | mem x hx =>
    rcases hx with hx | ⟨i, rfl⟩
    · exact hR x hx
    · exact ha i
  | zero => simp
  | one => simp
  | add x y _ _ hx hy => exact norm_add_le_of_norm_le hx hy
  | neg x _ hx => simpa using hx
  | mul x y _ _ hx hy => simpa using norm_mul_le_mul_of_norm_le hx hy

theorem norm_le_one_of_mem_localizationAtNormOne (R : Subring Ω) (hR : ∀ x ∈ R, ‖x‖ ≤ 1) {N : ℕ} (a : Fin N → Ω) (ha : ∀ i, ‖a i‖ ≤ 1) :
    ∀ x ∈ localizationAtNormOne R a, ‖x‖ ≤ 1 := by
  rintro _ ⟨g, hg, h, -, h1, rfl⟩
  rw [norm_div, h1, div_one]; exact norm_le_one_of_mem_closure R hR a ha g hg

omit [IsUltrametricDist Ω] in
theorem eval₂_mem_closure_of_coeff_mem (K : Subfield Ω) (R : Subring Ω) {N : ℕ} (a : Fin N → Ω) (P : MvPolynomial (Fin N) K)
    (h : ∀ d ∈ P.support, ((P.coeff d : K) : Ω) ∈ R) :
    eval₂ K.subtype a P ∈ Subring.closure ((R : Set Ω) ∪ Set.range a) := by
  rw [eval₂_eq]
  refine sum_mem fun d hd => mul_mem (Subring.subset_closure (Or.inl (h d hd))) (prod_mem fun i _ => pow_mem ?_ _)
  exact Subring.subset_closure (Or.inr ⟨i, rfl⟩)

theorem exists_finset_mem_localizationAtNormOne (K : Subfield Ω) {N : ℕ} (a : Fin N → Ω) (ha : ∀ i, ‖a i‖ ≤ 1)
    (hG : ∀ (P : MvPolynomial (Fin N) K) d, ‖((P.coeff d : K) : Ω)‖ ≤ ‖eval₂ K.subtype a P‖) (x : Ω)
    (hx : x ∈ Subfield.closure ((K : Set Ω) ∪ Set.range a)) (hx1 : ‖x‖ ≤ 1) :
    ∃ S : Finset Ω, (∀ y ∈ S, y ∈ K ∧ ‖y‖ ≤ 1) ∧ ∀ R : Subring Ω, (↑S : Set Ω) ⊆ R → x ∈ localizationAtNormOne R a := by
  classical
  have hrng : ∀ g ∈ Subring.closure ((K : Set Ω) ∪ Set.range a), ∃ P : MvPolynomial (Fin N) K, eval₂ K.subtype a P = g := by
    intro g hg
    have : Subring.closure ((K : Set Ω) ∪ Set.range a) ≤ (eval₂Hom K.subtype a).range := by
      rw [Subring.closure_le]
      rintro y (hy | ⟨i, rfl⟩)
      · exact ⟨C ⟨y, hy⟩, by simp⟩
      · exact ⟨X i, by simp⟩
    exact this hg
  obtain ⟨g, hg, h, hh, rfl⟩ := Subfield.mem_closure_iff.1 hx
  obtain ⟨P, rfl⟩ := hrng g hg
  obtain ⟨Q, rfl⟩ := hrng h hh
  by_cases hQ : Q = 0
  · exact ⟨∅, by simp, fun R _ => by rw [hQ]; simpa using zero_mem (_root_.Desingularization.LogResolution.ThickLocalUniformization.localizationAtNormOne R a)⟩
  obtain ⟨d₀, hd₀, hmax⟩ := Finset.exists_max_image Q.support (fun d => ‖((Q.coeff d : K) : Ω)‖)
    (support_nonempty.2 hQ)
  set c : K := Q.coeff d₀ with hc
  have hc0 : c ≠ 0 := mem_support_iff.1 hd₀
  have hc0' : (c : Ω) ≠ 0 := fun h => hc0 (Subtype.ext h)
  have hcn : 0 < ‖(c : Ω)‖ := norm_pos_iff.2 hc0'
  let P' : MvPolynomial (Fin N) K := C c⁻¹ * P
  let Q' : MvPolynomial (Fin N) K := C c⁻¹ * Q
  have hQ'c : ∀ d, ‖((Q'.coeff d : K) : Ω)‖ ≤ 1 := fun d => by
    have : ‖((Q.coeff d : K) : Ω)‖ ≤ ‖(c : Ω)‖ := by
      by_cases hd : d ∈ Q.support
      · exact hmax d hd
      · rw [notMem_support_iff.1 hd]; simp
    simp only [Q', coeff_C_mul]
    push_cast
    rw [norm_mul, norm_inv, inv_mul_le_iff₀ hcn, mul_one]; exact this
  have hQ'1 : ‖eval₂ K.subtype a Q'‖ = 1 := by
    refine le_antisymm ?_ ?_
    · rw [eval₂_eq]
      refine norm_sum_le_of_forall_norm_le _ _ zero_le_one fun d _ => ?_
      have : ‖∏ i ∈ d.support, a i ^ d i‖ ≤ 1 := by
        rw [norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => by
          rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (ha i)
      simpa using norm_mul_le_mul_of_norm_le (hQ'c d) this
    · have := hG Q' d₀
      simp only [Q', coeff_C_mul, ← hc, inv_mul_cancel₀ hc0] at this
      simpa [Q'] using this
  have hxe : eval₂ K.subtype a P / eval₂ K.subtype a Q = eval₂ K.subtype a P' / eval₂ K.subtype a Q' := by
    simp only [P', Q', eval₂_mul, eval₂_C]
    rw [mul_div_mul_left]
    simpa using hc0
  have hP'c : ∀ d, ‖((P'.coeff d : K) : Ω)‖ ≤ 1 := fun d => by
    refine (hG P' d).trans ?_
    rwa [hxe, norm_div, hQ'1, div_one] at hx1
  refine ⟨P'.support.image (fun d => ((P'.coeff d : K) : Ω)) ∪ Q'.support.image (fun d => ((Q'.coeff d : K) : Ω)),
    fun y hy => ?_, fun R hR => ⟨_, eval₂_mem_closure_of_coeff_mem K R a P' fun d hd => hR ?_, _, eval₂_mem_closure_of_coeff_mem K R a Q' fun d hd => hR ?_,
      hQ'1, hxe⟩⟩
  · simp only [Finset.mem_union, Finset.mem_image] at hy
    rcases hy with ⟨d, -, rfl⟩ | ⟨d, -, rfl⟩
    · exact ⟨(P'.coeff d).2, hP'c d⟩
    · exact ⟨(Q'.coeff d).2, hQ'c d⟩
  · exact Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hd))
  · exact Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hd))

end CoefficientNormBounds

theorem sharpClosureValueGaussTuple : SharpClosureValueGaussTuple.{u} := by
  classical
  rintro Ω _ _ _ κ K hκK hsol hc ⟨x, hxK, hx0, hx1⟩ N a ha hG z hz hz1
  have hKL : K ≤ Subfield.closure ((K : Set Ω) ∪ Set.range a) := fun y hy => Subfield.subset_closure (Or.inl hy)
  obtain ⟨T, hT, hB⟩ := sharpClosureValueFromFiniteSet Ω κ _ (hκK.trans hKL) hsol hc ⟨x, hKL hxK, hx0, hx1⟩ z hz hz1
  choose S hS1 hS2 using fun w : T => exists_finset_mem_localizationAtNormOne K a ha hG w (hT w w.2).1 (hT w w.2).2
  refine ⟨Finset.univ.biUnion S, fun y hy => ?_, fun R hR hR1 _ hκ => hB _ hκ (norm_le_one_of_mem_localizationAtNormOne R hR1 a ha) fun w hw => ?_⟩
  · obtain ⟨w, -, hw⟩ := Finset.mem_biUnion.1 hy
    exact hS1 w y hw
  · exact hS2 ⟨w, hw⟩ R fun y hy => hR (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨⟨w, hw⟩, Finset.mem_univ _, hy⟩))

end Desingularization.LogResolution.ThickLocalUniformization

end SharpClosureValueGaussTuple

end SharpClosureValueGaussTuple

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization

theorem hasUniqueSolutions {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] (κ : Subfield Ω) : HasUniqueSolutions κ :=
  fun _ _ _ _ P π hπ => Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.UniqueSolutionOnBall.existsUnique_isSolutionAt_of_isAdmissible P π hπ

end Desingularization.LogResolution.ThickLocalUniformization
