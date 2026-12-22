module

public import Desingularization.LogResolution.HahnFieldEmbeddings.MonomialBasisChange
public import Desingularization.LogResolution.StableChartRefinement.RefinedSecondChart
public import Desingularization.LogResolution.StableChartRefinement.SecondScaleGaussVariable

@[expose] public section

section UnitMonomialExponent

open Set MvPolynomial IntermediateField
open scoped NNReal
namespace Desingularization.LogResolution.AdditiveWords.MonomialChartExtension
open Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation
universe u
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

namespace UnitMonomialExponent
variable {r₀ jT : ℕ} {x : Fin r₀ → Ω} {T : Fin jT → Ω} (D : MonomialBasisChange x T)

noncomputable def unitMonomialExponent (m : Fin D.c' →₀ ℕ) : Fin r₀ ⊕ Fin jT → ℤ := ∑ l, (m l : ℤ) • D.b (Sum.inr l)

variable (hu : ∀ o, Sum.elim x T o ≠ 0)
include hu

theorem prod_unitMonomial_pow_eq_laurentMonomial (m : Fin D.c' →₀ ℕ) : ∏ l, D.unitMonomial l ^ m l = laurentMonomial (Sum.elim x T) (unitMonomialExponent D m) := by
  rw [unitMonomialExponent, laurentMonomial_sum hu]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [laurentMonomial_zsmul, zpow_natCast]
  rfl

theorem laurentMonomial_unitMonomialExponent_eq_mul (m : Fin D.c' →₀ ℕ) : laurentMonomial (Sum.elim x T) (unitMonomialExponent D m) =
    laurentMonomial x (fun j => unitMonomialExponent D m (Sum.inl j)) * laurentMonomial T (fun i => unitMonomialExponent D m (Sum.inr i)) := by
  rw [laurentMonomial_sum_eq_prod_mul_prod]; rfl

theorem norm_laurentMonomial_unitMonomialExponent (m : Fin D.c' →₀ ℕ) : ‖laurentMonomial (Sum.elim x T) (unitMonomialExponent D m)‖ = 1 := by
  rw [← prod_unitMonomial_pow_eq_laurentMonomial D hu, norm_prod]
  exact Finset.prod_eq_one fun l _ => by rw [norm_pow, D.norm_unitMonomial hu l, one_pow]

theorem unitMonomialExponent_injective (hVx : Desingularization.MultiplicativelyIndependentValues (normValuation (Ω)) x) {m m' : Fin D.c' →₀ ℕ}
    (h : (fun i => unitMonomialExponent D m (Sum.inr i)) = (fun i => unitMonomialExponent D m' (Sum.inr i))) : m = m' := by
  have hx : ∀ i, x i ≠ 0 := fun i => hu (Sum.inl i)
  have hT : ∀ i, T i ≠ 0 := fun i => hu (Sum.inr i)
  have e1 := norm_laurentMonomial_unitMonomialExponent D hu m
  have e2 := norm_laurentMonomial_unitMonomialExponent D hu m'
  rw [laurentMonomial_unitMonomialExponent_eq_mul D hu, norm_mul] at e1 e2
  rw [h] at e1
  have hTn : ‖laurentMonomial T (fun i => unitMonomialExponent D m' (Sum.inr i))‖ ≠ 0 := norm_ne_zero_iff.2 (laurentMonomial_ne_zero hT _)
  have h1 : ‖laurentMonomial x (fun j => unitMonomialExponent D m (Sum.inl j))‖ = ‖laurentMonomial x (fun j => unitMonomialExponent D m' (Sum.inl j))‖ :=
    mul_right_cancel₀ hTn (e1.trans e2.symm)
  set a := (fun j => unitMonomialExponent D m (Sum.inl j)) - (fun j => unitMonomialExponent D m' (Sum.inl j)) with ha
  have hm : laurentMonomial x a = laurentMonomial x (fun j => unitMonomialExponent D m (Sum.inl j)) * (laurentMonomial x (fun j => unitMonomialExponent D m' (Sum.inl j)))⁻¹ := by
    rw [ha, sub_eq_add_neg, laurentMonomial_add hx, laurentMonomial_neg]
  have hn : ‖laurentMonomial x a‖ = 1 := by
    rw [hm, norm_mul, norm_inv, h1]
    exact mul_inv_cancel₀ (norm_ne_zero_iff.2 (laurentMonomial_ne_zero hx _))
  have hw : ∏ i, normValuation (Ω) (x i) ^ a i = 1 := by
    have : normValuation (Ω) (laurentMonomial x a) = 1 := NNReal.eq (by rw [normValuation_apply, coe_nnnorm, NNReal.coe_one]; exact hn)
    rw [← this, laurentMonomial, map_prod]
    exact Finset.prod_congr rfl fun i _ => (map_zpow₀ _ _ _).symm
  have ha0 := hVx.2 a hw
  have hV : unitMonomialExponent D m = unitMonomialExponent D m' := by
    funext o
    cases o with
    | inl j => have := congrFun ha0 j; simp only [ha, Pi.sub_apply, Pi.zero_apply] at this; linarith
    | inr i => exact congrFun h i
  have hli : LinearIndependent ℤ (D.b ∘ Sum.inr) := D.b.linearIndependent.comp _ Sum.inr_injective
  have hs : ∑ l, ((m l : ℤ) - m' l) • (D.b ∘ Sum.inr) l = 0 := by
    simp only [Function.comp_apply, sub_smul, Finset.sum_sub_distrib]
    have := hV; unfold unitMonomialExponent at this; rw [this, sub_self]
  have hz := Fintype.linearIndependent_iff.1 hli _ hs
  ext l
  have := hz l
  omega

end UnitMonomialExponent

theorem isGaussTuple_unitMonomial {K : IntermediateField k Ω} (C₀ : ValuationChart (normValuation Ω) K) {jT : ℕ} {T : Fin jT → Ω} (hT0 : ∀ i, T i ≠ 0)
    (hG : IsGaussTuple (normValuation Ω) K.val T (fun i => ‖T i‖₊)) (D : MonomialBasisChange C₀.x T) (hu : ∀ o, Sum.elim C₀.x T o ≠ 0) :
    Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions.IsGaussTuple (normValuation Ω) K D.unitMonomial := by
  classical
  refine ⟨D.unitMonomial_ne_zero hu, fun P d => ?_⟩
  have h1 : ∀ i, normValuation Ω (D.unitMonomial i) = 1 := D.heq1
  simp only [h1, one_pow, Finset.prod_const_one, mul_one]
  by_cases hd : d ∈ P.support
  swap
  · rw [MvPolynomial.notMem_support_iff.1 hd]; simp
  have hxK : ∀ m : Fin D.c' →₀ ℕ, laurentMonomial C₀.x (fun j => UnitMonomialExponent.unitMonomialExponent D m (Sum.inl j)) ∈ K := fun m =>
    prod_mem fun j _ => zpow_mem (C₀.mem_of_mem_centerRing (C₀.x_mem j).1) _
  let c : (Fin D.c' →₀ ℕ) → K := fun m => P.coeff m * ⟨_, hxK m⟩
  have ht : ∀ m, (c m : Ω) * laurentMonomial T (fun i => UnitMonomialExponent.unitMonomialExponent D m (Sum.inr i)) = (P.coeff m : K) * ∏ l, D.unitMonomial l ^ m l := fun m => by
    rw [UnitMonomialExponent.prod_unitMonomial_pow_eq_laurentMonomial D hu, UnitMonomialExponent.laurentMonomial_unitMonomialExponent_eq_mul D hu]; simp only [c]; push_cast; ring
  have h := norm_term_le_norm_sum_of_isGaussTuple hT0 hG P.support c (fun m i => UnitMonomialExponent.unitMonomialExponent D m (Sum.inr i))
    (fun m _ m' _ h => UnitMonomialExponent.unitMonomialExponent_injective D hu C₀.valIndep h) d hd
  simp only [ht] at h
  have e : MvPolynomial.aeval D.unitMonomial P = ∑ m ∈ P.support, ((P.coeff m : K) : Ω) * ∏ l, D.unitMonomial l ^ m l := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']; rfl
  rw [norm_mul, UnitMonomialExponent.prod_unitMonomial_pow_eq_laurentMonomial D hu, UnitMonomialExponent.norm_laurentMonomial_unitMonomialExponent D hu, mul_one, ← e] at h
  rw [normValuation_apply, normValuation_apply]; exact_mod_cast h

end Desingularization.LogResolution.AdditiveWords.MonomialChartExtension

end UnitMonomialExponent

section MonomialChartExtensionExists

section MonomialDenominators

open Set MvPolynomial IntermediateField
open scoped NNReal

namespace Desingularization.LogResolution.AdditiveWords.MonomialChartExtension
open Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.LocalMonomialization

universe u

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {L : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) L)

theorem exists_monomial_denominator_laurentMonomial (A₀ : Subalgebra k Ω) {ι : Type} [Fintype ι] (u g h : ι → Ω)
    (hg : ∀ o, g o ∈ A₀) (hh : ∀ o, h o ∈ A₀) (hgM : ∀ o, C.IsMonomial (g o)) (hhM : ∀ o, C.IsMonomial (h o))
    (hug : ∀ o, u o * h o = g o) (hu : ∀ o, u o ≠ 0) (c : ι → ℤ) :
    ∃ b ∈ A₀, C.IsMonomial b ∧ laurentMonomial u c * b ∈ A₀ := by
  classical
  let F : ι → Ω := fun o => if 0 ≤ c o then h o ^ (c o).toNat else g o ^ (-c o).toNat
  let G : ι → Ω := fun o => if 0 ≤ c o then g o ^ (c o).toNat else h o ^ (-c o).toNat
  have hFG : ∀ o, u o ^ c o * F o = G o := fun o => by
    simp only [F, G]
    split_ifs with hc
    · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hc
      rw [hn, Int.toNat_natCast, zpow_natCast, ← mul_pow, hug]
    · push_neg at hc
      obtain ⟨n, hn⟩ := Int.exists_eq_neg_ofNat hc.le
      rw [hn, neg_neg, Int.toNat_natCast, zpow_neg, zpow_natCast, ← hug, mul_pow, ← mul_assoc,
        inv_mul_cancel₀ (pow_ne_zero _ (hu o)), one_mul]
  refine ⟨∏ o, F o, prod_mem fun o _ => ?_, ValuationChart.IsMonomial.prod _ fun o _ => ?_, ?_⟩
  · simp only [F]; split_ifs
    · exact pow_mem (hh o) _
    · exact pow_mem (hg o) _
  · simp only [F]; split_ifs
    · exact (hhM o).pow _
    · exact (hgM o).pow _
  · rw [laurentMonomial, ← Finset.prod_mul_distrib]
    simp only [hFG]
    refine prod_mem fun o _ => ?_
    simp only [G]; split_ifs
    · exact pow_mem (hg o) _
    · exact pow_mem (hh o) _

theorem exists_monomial_denominator_of_mem_adjoin (A₀ : Subalgebra k Ω) (s : Set Ω) (hs : ∀ z ∈ s, ∃ b ∈ A₀, C.IsMonomial b ∧ z * b ∈ A₀) :
    ∀ f ∈ Algebra.adjoin k s, ∃ b ∈ A₀, C.IsMonomial b ∧ f * b ∈ A₀ := by
  intro f hf
  induction hf using Algebra.adjoin_induction with
  | mem z hz => exact hs z hz
  | algebraMap r => exact ⟨1, one_mem _, C.isMonomial_one, by rw [mul_one]; exact A₀.algebraMap_mem r⟩
  | add f f' _ _ ih ih' =>
    obtain ⟨b, hb, hbM, hfb⟩ := ih
    obtain ⟨b', hb', hbM', hfb'⟩ := ih'
    refine ⟨b * b', mul_mem hb hb', hbM.mul hbM', ?_⟩
    have : (f + f') * (b * b') = (f * b) * b' + (f' * b') * b := by ring
    rw [this]; exact add_mem (mul_mem hfb hb') (mul_mem hfb' hb)
  | mul f f' _ _ ih ih' =>
    obtain ⟨b, hb, hbM, hfb⟩ := ih
    obtain ⟨b', hb', hbM', hfb'⟩ := ih'
    refine ⟨b * b', mul_mem hb hb', hbM.mul hbM', ?_⟩
    have : (f * f') * (b * b') = (f * b) * (f' * b') := by ring
    rw [this]; exact mul_mem hfb hfb'

theorem hasMonomialDenominators_of_eq_centerLocalization (A₀ A' : Subalgebra k Ω) (hR : (C.R : Set Ω) = centerLocalization (normValuation Ω) A') (hA₀ : A₀ ≤ C.R)
    (hden : ∀ f ∈ A', ∃ b ∈ A₀, C.IsMonomial b ∧ f * b ∈ A₀) : C.HasMonomialDenominators A₀ := by
  refine ⟨hA₀, fun f hf => ?_⟩
  have hf' : f ∈ centerLocalization (normValuation Ω) A' := by rw [← hR]; exact hf
  obtain ⟨g, hg, h, hh, h1, rfl⟩ := hf'
  obtain ⟨bg, hbg, hbgM, hgb⟩ := hden g hg
  obtain ⟨bh, hbh, hbhM, hhb⟩ := hden h hh
  have hhR : h ∈ C.R := by
    have : h ∈ centerLocalization (normValuation Ω) A' := ⟨h, hh, 1, one_mem _, by simp, by simp⟩
    rw [← hR] at this; exact this
  have h0 : h ≠ 0 := by rintro rfl; simp at h1
  refine ⟨(h * bh) * bg, mul_mem hhb hbg, ((C.isMonomial_of_valuation_eq_one hhR h1).mul hbhM).mul hbgM, ?_⟩
  have : g / h * (h * bh * bg) = (g * bg) * bh := by field_simp
  rw [this]; exact mul_mem hgb hbh

theorem isAffineModel_of_eq_centerLocalization (A' : Subalgebra k Ω)
    (hFG : (∀ c ∈ κg, c ∈ A') ∧ (∃ _ : ExpChar κg (ringExpChar Ω), (frobenius κg (ringExpChar Ω)).Finite) ∧
      ∃ S : Finset Ω, A' = Algebra.adjoin k ((κg : Set Ω) ∪ ↑S)) (hR : (C.R : Set Ω) = centerLocalization (normValuation Ω) A') :
    IsAffineModel κg (normValuation Ω) L A' := by
  have hle : ∀ f ∈ A', f ∈ C.R := fun f hf => by
    have : f ∈ centerLocalization (normValuation Ω) A' := ⟨f, hf, 1, one_mem _, by simp, by simp⟩
    rw [← hR] at this; exact this
  refine ⟨hFG, fun f hf => C.valuation_le_one (hle f hf), fun f => ⟨fun hf => ?_, ?_⟩⟩
  · obtain ⟨κ, B, hB, hBR⟩ := C.aff
    obtain ⟨g, hg, h, hh, rfl⟩ := (hB.2.2 f).1 hf
    have hc : ∀ z ∈ B, z ∈ centerLocalization (normValuation Ω) A' := fun z hz => by
      rw [← hR, hBR]; exact ⟨z, hz, 1, one_mem _, by simp, by simp⟩
    obtain ⟨g1, hg1, g2, hg2, hg21, rfl⟩ := hc g hg
    obtain ⟨h1, hh1, h2, hh2, hh21, rfl⟩ := hc h hh
    have hg20 : g2 ≠ 0 := by rintro rfl; simp at hg21
    have hh20 : h2 ≠ 0 := by rintro rfl; simp at hh21
    by_cases hh10 : h1 = 0
    · exact ⟨0, zero_mem _, 1, one_mem _, by simp [hh10]⟩
    · exact ⟨g1 * h2, mul_mem hg1 hh2, g2 * h1, mul_mem hg2 hh1, by field_simp⟩
  · rintro ⟨g, hg, h, hh, rfl⟩
    exact div_mem (C.mem_of_mem_centerRing (hle g hg)) (C.mem_of_mem_centerRing (hle h hh))

end Desingularization.LogResolution.AdditiveWords.MonomialChartExtension

end MonomialDenominators

section CenterRingMonomials

open Set MvPolynomial IntermediateField
open scoped NNReal

namespace Desingularization.LogResolution.AdditiveWords.MonomialChartExtension
open Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.LocalMonomialization

universe u

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} (C₀ : ValuationChart (normValuation Ω) K) {jT : ℕ} {T : Fin jT → Ω} (D : MonomialBasisChange C₀.x T)
  (hu : ∀ o, Sum.elim C₀.x T o ≠ 0)
  {K' : IntermediateField k Ω} {C : ValuationChart (normValuation Ω) K'}
  (hCR : C.R = centerSubalgebra (normValuation Ω) (C₀.R ⊔ Algebra.adjoin k (range D.unitMonomial ∪ range D.shiftedSmallMonomial)))

section
include hCR

theorem unitMonomial_mem_centerRing (l : Fin D.c') : D.unitMonomial l ∈ C.R := by
  rw [hCR]
  exact le_centerSubalgebra _ ((le_sup_right : Algebra.adjoin k _ ≤ _) (Algebra.subset_adjoin (Or.inl ⟨l, rfl⟩)))

theorem shiftedSmallMonomial_mem_centerRing (j : Fin D.r') : D.shiftedSmallMonomial j ∈ C.R := by
  rw [hCR]
  exact le_centerSubalgebra _ ((le_sup_right : Algebra.adjoin k _ ≤ _) (Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩)))

theorem base_centerRing_le_centerRing : C₀.R ≤ C.R := by
  rw [hCR]
  exact le_sup_left.trans (le_centerSubalgebra _)

include hu

theorem normValuation_unitMonomial (l : Fin D.c') : normValuation Ω (D.unitMonomial l) = 1 := D.heq1 l

theorem inv_unitMonomial_mem_centerRing (l : Fin D.c') : (D.unitMonomial l)⁻¹ ∈ C.R :=
  C.inv_mem (unitMonomial_mem_centerRing C₀ D hCR l) (normValuation_unitMonomial C₀ D hu hCR l)

omit hu hCR in
theorem zpow_mem_centerRing {z : Ω} (hz : z ∈ C.R) (hz' : z⁻¹ ∈ C.R) (n : ℤ) : z ^ n ∈ C.R := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rw [zpow_natCast]
    exact pow_mem hz _
  · rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact pow_mem hz' _

theorem prod_unitMonomial_zpow_mem_centerRing (E : Fin D.c' → ℤ) : (∏ l, D.unitMonomial l ^ E l) ∈ C.R :=
  prod_mem fun l _ => zpow_mem_centerRing (unitMonomial_mem_centerRing C₀ D hCR l) (inv_unitMonomial_mem_centerRing C₀ D hu hCR l) _

theorem normValuation_prod_unitMonomial_zpow (E : Fin D.c' → ℤ) : normValuation Ω (∏ l, D.unitMonomial l ^ E l) = 1 := by
  rw [map_prod]
  exact Finset.prod_eq_one fun l _ => by rw [map_zpow₀, normValuation_unitMonomial C₀ D hu hCR l, one_zpow]

theorem prod_mul_prod_mem_centerRing (A : Fin D.r' → ℤ) (E : Fin D.c' → ℤ) (hA : ∀ j, 0 ≤ A j) :
    (∏ j, D.shiftedSmallMonomial j ^ A j) * ∏ l, D.unitMonomial l ^ E l ∈ C.R := by
  refine mul_mem (prod_mem fun j _ => ?_) (prod_unitMonomial_zpow_mem_centerRing C₀ D hu hCR E)
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (hA j)
  rw [hn, zpow_natCast]
  exact pow_mem (shiftedSmallMonomial_mem_centerRing C₀ D hCR j) _

theorem laurentMonomial_mem_centerRing (γ : Fin C₀.r ⊕ Fin jT → ℤ) (hγ : ∀ j, 0 ≤ D.b.repr γ (Sum.inl j)) :
    laurentMonomial (Sum.elim C₀.x T) γ ∈ C.R := by
  rw [D.laurentMonomial_eq_prod_mul_prod hu γ]
  exact prod_mul_prod_mem_centerRing C₀ D hu hCR _ _ hγ

variable (hxy : C.HasParams D.shiftedSmallMonomial C₀.y)
include hxy

theorem exists_shiftedSmallMonomial_eq_monomialCoords (j : Fin D.r') : ∃ i, D.shiftedSmallMonomial j = C.x i := by
  obtain ⟨hr, -, hx, -⟩ := hxy
  exact ⟨Fin.cast hr.symm j, by rw [hx]; simp⟩

theorem isMonomial_shiftedSmallMonomial (j : Fin D.r') : C.IsMonomial (D.shiftedSmallMonomial j) := by
  obtain ⟨i, hi⟩ := exists_shiftedSmallMonomial_eq_monomialCoords C₀ D hu hCR hxy j
  rw [hi]
  exact C.isMonomial_monomialCoords i

theorem isMonomial_mul_laurentMonomial (e : Ω) (he : e ∈ C.R) (he1 : normValuation Ω e = 1) (γ : Fin C₀.r ⊕ Fin jT → ℤ) :
    C.IsMonomial (e * laurentMonomial (Sum.elim C₀.x T) γ) := by
  rw [D.laurentMonomial_eq_prod_mul_prod hu γ]
  refine (C.isMonomial_of_valuation_eq_one he he1).mul (ValuationChart.IsMonomial.mul (ValuationChart.IsMonomial.prod _ fun j _ =>
    (isMonomial_shiftedSmallMonomial C₀ D hu hCR hxy j).zpow _) (C.isMonomial_of_valuation_eq_one (prod_unitMonomial_zpow_mem_centerRing C₀ D hu hCR _) (normValuation_prod_unitMonomial_zpow C₀ D hu hCR _)))

theorem prod_monomialCoords_eq_prod_shiftedSmallMonomial : ∏ i, C.x i = ∏ j, D.shiftedSmallMonomial j := by
  obtain ⟨hr, -, hx, -⟩ := hxy
  simp only [hx]
  exact Fintype.prod_equiv (finCongr hr) _ _ (fun i => rfl)

theorem isAdaptedMonomial_mul_laurentMonomial (e : Ω) (he : e ∈ C.R) (he1 : normValuation Ω e = 1) (γ : Fin C₀.r ⊕ Fin jT → ℤ)
    (hS : normValuation Ω (laurentMonomial (Sum.elim C₀.x T) γ) < 1 → ∀ j, 0 < D.b.repr γ (Sum.inl j))
    (hz : normValuation Ω (laurentMonomial (Sum.elim C₀.x T) γ) = 1 → ∀ j, D.b.repr γ (Sum.inl j) = 0) :
    C.IsAdaptedMonomial (e * laurentMonomial (Sum.elim C₀.x T) γ) := by
  have hw : normValuation Ω (e * laurentMonomial (Sum.elim C₀.x T) γ) = normValuation Ω (laurentMonomial (Sum.elim C₀.x T) γ) := by
    rw [map_mul, he1, one_mul]
  refine ⟨isMonomial_mul_laurentMonomial C₀ D hu hCR hxy e he he1 γ, fun h1 => ?_, fun h1 => ?_⟩
  · rw [hw] at h1
    refine mul_mem he (laurentMonomial_mem_centerRing C₀ D hu hCR γ fun j => ?_)
    rcases h1.lt_or_eq with h | h
    · exact (hS h j).le
    · exact (hz h j).ge
  · rw [hw] at h1
    show e * laurentMonomial (Sum.elim C₀.x T) γ / ∏ i, C.x i ∈ C.R
    rw [prod_monomialCoords_eq_prod_shiftedSmallMonomial C₀ D hu hCR hxy, D.laurentMonomial_eq_prod_mul_prod hu γ]
    have hx0 : ∀ j, D.shiftedSmallMonomial j ≠ 0 := D.shiftedSmallMonomial_ne_zero hu
    have e1 : e * ((∏ j, D.shiftedSmallMonomial j ^ D.b.repr γ (Sum.inl j)) *
        ∏ l, D.unitMonomial l ^ (D.b.repr γ (Sum.inr l) + D.exponentShift * ∑ j, D.b.repr γ (Sum.inl j))) / ∏ j, D.shiftedSmallMonomial j =
        e * ((∏ j, D.shiftedSmallMonomial j ^ (D.b.repr γ (Sum.inl j) - 1)) *
        ∏ l, D.unitMonomial l ^ (D.b.repr γ (Sum.inr l) + D.exponentShift * ∑ j, D.b.repr γ (Sum.inl j))) := by
      have : (∏ j, D.shiftedSmallMonomial j ^ (D.b.repr γ (Sum.inl j) - 1)) =
          (∏ j, D.shiftedSmallMonomial j ^ D.b.repr γ (Sum.inl j)) / ∏ j, D.shiftedSmallMonomial j := by
        rw [← Finset.prod_div_distrib]
        exact Finset.prod_congr rfl fun j _ => by rw [zpow_sub_one₀ (hx0 j), div_eq_mul_inv]
      rw [this]
      ring
    rw [e1]
    exact mul_mem he (prod_mul_prod_mem_centerRing C₀ D hu hCR _ _ fun j => by have := hS h1 j; omega)

end

end Desingularization.LogResolution.AdditiveWords.MonomialChartExtension

end CenterRingMonomials

section ChartSubalgebra

open Set MvPolynomial IntermediateField
open scoped NNReal

namespace Desingularization.LogResolution.AdditiveWords.MonomialChartExtension
open Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.LocalMonomialization

universe u

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} (C₀ : ValuationChart (normValuation Ω) K) {jT : ℕ} {T : Fin jT → Ω} (D : MonomialBasisChange C₀.x T)
  (hu : ∀ o, Sum.elim C₀.x T o ≠ 0)

noncomputable def adjoinChartSubalgebra (A : Subalgebra k Ω) {r₀ c : ℕ} {x : Fin r₀ → Ω} {T' : Fin c → Ω} (D' : MonomialBasisChange x T')
    {L : IntermediateField k Ω} (C' : ValuationChart (normValuation Ω) L) : Subalgebra k Ω :=
  Algebra.adjoin k ((A : Set Ω) ∪ range T' ∪ range C'.x ∪ range D'.unitMonomial)

include hu in
theorem shiftedSmallMonomial_eq_laurentMonomial (j : Fin D.r') :
    D.shiftedSmallMonomial j = laurentMonomial (Sum.elim C₀.x T) (D.b (Sum.inl j) + (-D.exponentShift) • ∑ l, D.b (Sum.inr l)) := by
  rw [laurentMonomial_add hu, laurentMonomial_zsmul, laurentMonomial_sum hu]
  rfl

variable {K' : IntermediateField k Ω} {C : ValuationChart (normValuation Ω) K'}
  (hCR : C.R = centerSubalgebra (normValuation Ω) (C₀.R ⊔ Algebra.adjoin k (range D.unitMonomial ∪ range D.shiftedSmallMonomial)))
  (hxy : C.HasParams D.shiftedSmallMonomial C₀.y)
  (hTpos : ∀ m j, 0 < D.b.repr (Pi.single (Sum.inr m) 1) (Sum.inl j))
  (A₂ : Subalgebra k Ω) (hC₀ : (C₀.R : Set Ω) = centerLocalization (normValuation Ω) A₂)

include hu hCR hTpos in
theorem tuple_mem_centerRing (m : Fin jT) : T m ∈ C.R := by
  have := laurentMonomial_mem_centerRing C₀ D hu hCR (Pi.single (Sum.inr m) 1) fun j => (hTpos m j).le
  rwa [laurentMonomial_single] at this

include hC₀ in
theorem subalgebra_le_base_centerRing : A₂ ≤ C₀.R := fun a ha => by
  have : a ∈ centerLocalization (normValuation Ω) A₂ := ⟨a, ha, 1, one_mem _, by simp, by simp⟩
  rw [← hC₀] at this; exact this

include hu hCR hTpos hC₀ in
theorem adjoinChartSubalgebra_le_centerRing : adjoinChartSubalgebra A₂ D C ≤ C.R := by
  refine Algebra.adjoin_le ?_
  rintro z (((hz | ⟨m, rfl⟩) | ⟨i, rfl⟩) | hz)
  · exact base_centerRing_le_centerRing C₀ D hCR (subalgebra_le_base_centerRing C₀ A₂ hC₀ hz)
  · exact tuple_mem_centerRing C₀ D hu hCR hTpos m
  · exact (C.x_mem i).1
  · obtain ⟨l, rfl⟩ := hz
    exact unitMonomial_mem_centerRing C₀ D hCR l

include hCR hxy hC₀ in
theorem centerRing_le_centerSubalgebra : C.R ≤ centerSubalgebra (normValuation Ω) (adjoinChartSubalgebra A₂ D C) := by
  have hA : A₂ ≤ adjoinChartSubalgebra A₂ D C := fun a ha =>
    Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ha)))
  have hC0 : ∀ z ∈ C₀.R, z ∈ centerSubalgebra (normValuation Ω) (adjoinChartSubalgebra A₂ D C) := fun z hz => by
    have : z ∈ centerLocalization (normValuation Ω) A₂ := by rw [← hC₀]; exact hz
    exact centerSubalgebra_mono hA this
  rw [hCR]
  refine centerSubalgebra_le_of_le_centerSubalgebra (sup_le hC0 (Algebra.adjoin_le ?_))
  rintro _ (⟨l, rfl⟩ | ⟨j, rfl⟩)
  · exact le_centerSubalgebra _ (Algebra.subset_adjoin (Or.inr ⟨l, rfl⟩))
  · obtain ⟨hr, -, hx, -⟩ := hxy
    refine le_centerSubalgebra _ (Algebra.subset_adjoin (Or.inl (Or.inr ⟨Fin.cast hr.symm j, ?_⟩)))
    rw [hx]; simp

include hu hCR hxy hTpos hC₀ in
theorem centerRing_eq_centerLocalization : (C.R : Set Ω) = centerLocalization (normValuation Ω) (adjoinChartSubalgebra A₂ D C) := by
  have h1 := centerRing_le_centerSubalgebra C₀ D hCR hxy A₂ hC₀
  have h2 : centerSubalgebra (normValuation Ω) (adjoinChartSubalgebra A₂ D C) ≤ C.R := by
    have := adjoinChartSubalgebra_le_centerRing C₀ D hu hCR hTpos A₂ hC₀
    rw [hCR] at this ⊢; exact centerSubalgebra_le_of_le_centerSubalgebra this
  rw [← coe_centerSubalgebra, le_antisymm h1 h2]

include hu hCR hxy in
theorem isMonomial_coords (o : Fin C₀.r ⊕ Fin jT) : C.IsMonomial (Sum.elim C₀.x T o) := by
  have := isMonomial_mul_laurentMonomial C₀ D hu hCR hxy 1 (one_mem _) (map_one _) (Pi.single o 1)
  rwa [one_mul, laurentMonomial_single] at this

include hu hCR hxy hTpos hC₀ in
theorem exists_monomial_denominator_laurentMonomial_coords (γ : Fin C₀.r ⊕ Fin jT → ℤ) : ∃ b ∈ A₂ ⊔ Algebra.adjoin k (range T), C.IsMonomial b ∧
    laurentMonomial (Sum.elim C₀.x T) γ * b ∈ A₂ ⊔ Algebra.adjoin k (range T) := by
  have hx : ∀ i, ∃ g ∈ A₂, ∃ h ∈ A₂, normValuation Ω h = 1 ∧ C₀.x i = g / h := fun i => by
    have : C₀.x i ∈ centerLocalization (normValuation Ω) A₂ := by rw [← hC₀]; exact (C₀.x_mem i).1
    exact this
  choose g hg h hh hh1 hxgh using hx
  have hh0 : ∀ i, h i ≠ 0 := fun i hi => by have := hh1 i; rw [hi] at this; simp at this
  have hhR : ∀ i, h i ∈ C.R := fun i => base_centerRing_le_centerRing C₀ D hCR (subalgebra_le_base_centerRing C₀ A₂ hC₀ (hh i))
  have hA2 : ∀ a ∈ A₂, a ∈ A₂ ⊔ Algebra.adjoin k (range T) := fun a ha =>
    (le_sup_left : A₂ ≤ A₂ ⊔ Algebra.adjoin k (range T)) ha
  have hTm : ∀ m, T m ∈ A₂ ⊔ Algebra.adjoin k (range T) := fun m =>
    (le_sup_right : Algebra.adjoin k (range T) ≤ A₂ ⊔ Algebra.adjoin k (range T))
      (Algebra.subset_adjoin ⟨m, rfl⟩)
  refine exists_monomial_denominator_laurentMonomial C _ (Sum.elim C₀.x T) (Sum.elim g T) (Sum.elim h 1) ?_ ?_ ?_ ?_ ?_ hu γ
  · rintro (i | m)
    · exact hA2 _ (hg i)
    · exact hTm m
  · rintro (i | m)
    · exact hA2 _ (hh i)
    · exact one_mem _
  · rintro (i | m)
    · have : g i = C₀.x i * h i := by rw [hxgh i, div_mul_cancel₀ _ (hh0 i)]
      simp only [Sum.elim_inl]; rw [this]
      exact (isMonomial_coords C₀ D hu hCR hxy (Sum.inl i)).mul (C.isMonomial_of_valuation_eq_one (hhR i) (hh1 i))
    · exact isMonomial_coords C₀ D hu hCR hxy (Sum.inr m)
  · rintro (i | m)
    · exact C.isMonomial_of_valuation_eq_one (hhR i) (hh1 i)
    · exact C.isMonomial_one
  · rintro (i | m)
    · simp only [Sum.elim_inl]; rw [hxgh i, div_mul_cancel₀ _ (hh0 i)]
    · simp

include hu hCR hxy hTpos hC₀ in
theorem hasMonomialDenominators_sup_adjoin_tuple : C.HasMonomialDenominators (A₂ ⊔ Algebra.adjoin k (range T)) := by
  refine hasMonomialDenominators_of_eq_centerLocalization C _ (adjoinChartSubalgebra A₂ D C) (centerRing_eq_centerLocalization C₀ D hu hCR hxy hTpos A₂ hC₀)
    (sup_le ((subalgebra_le_base_centerRing C₀ A₂ hC₀).trans (base_centerRing_le_centerRing C₀ D hCR))
      (Algebra.adjoin_le (by rintro _ ⟨m, rfl⟩; exact tuple_mem_centerRing C₀ D hu hCR hTpos m))) ?_
  refine exists_monomial_denominator_of_mem_adjoin C _ _ ?_
  have hA2 : ∀ a ∈ A₂, a ∈ A₂ ⊔ Algebra.adjoin k (range T) := fun a ha =>
    (le_sup_left : A₂ ≤ A₂ ⊔ Algebra.adjoin k (range T)) ha
  rintro z (((hz | ⟨m, rfl⟩) | ⟨i, rfl⟩) | hz)
  · exact ⟨1, one_mem _, C.isMonomial_one, by rw [mul_one]; exact hA2 z hz⟩
  · exact ⟨1, one_mem _, C.isMonomial_one, by
      rw [mul_one]; exact (le_sup_right : Algebra.adjoin k (range T) ≤ A₂ ⊔ Algebra.adjoin k (range T))
        (Algebra.subset_adjoin ⟨m, rfl⟩)⟩
  · have hxy' := hxy
    obtain ⟨hr, -, hx, -⟩ := hxy'
    rw [hx, shiftedSmallMonomial_eq_laurentMonomial C₀ D hu]
    exact exists_monomial_denominator_laurentMonomial_coords C₀ D hu hCR hxy hTpos A₂ hC₀ _
  · obtain ⟨l, rfl⟩ := hz
    exact exists_monomial_denominator_laurentMonomial_coords C₀ D hu hCR hxy hTpos A₂ hC₀ _

end Desingularization.LogResolution.AdditiveWords.MonomialChartExtension

end ChartSubalgebra

section MonomialChartExtension

open Set MvPolynomial IntermediateField
open scoped NNReal

namespace Desingularization.LogResolution.AdditiveWords.MonomialChartExtension
open Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.LocalMonomialization

universe u

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

theorem fg_adjoin_union_finite_of_isAffineModel {K : IntermediateField k Ω} (A : Subalgebra k Ω) (hA : IsAffineModel κg (normValuation Ω) K A) (t₁ t₂ t₃ : Set Ω)
    (h₁ : t₁.Finite) (h₂ : t₂.Finite) (h₃ : t₃.Finite) :
    (∀ c ∈ κg, c ∈ Algebra.adjoin k ((A : Set Ω) ∪ t₁ ∪ t₂ ∪ t₃)) ∧
      (∃ _ : ExpChar κg (ringExpChar Ω), (frobenius κg (ringExpChar Ω)).Finite) ∧
      ∃ S : Finset Ω, Algebra.adjoin k ((A : Set Ω) ∪ t₁ ∪ t₂ ∪ t₃) = Algebra.adjoin k ((κg : Set Ω) ∪ ↑S) := by
  classical
  obtain ⟨h1, h2, S, hS⟩ := hA.1
  refine ⟨fun c hc => Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl (h1 c hc)))), h2,
    S ∪ (h₁.union (h₂.union h₃)).toFinset, ?_⟩
  rw [union_assoc, union_assoc, Algebra.adjoin_union, Algebra.adjoin_eq, Finset.coe_union, Set.Finite.coe_toFinset,
    ← union_assoc (κg : Set Ω), Algebra.adjoin_union (s := (κg : Set Ω) ∪ ↑S), ← hS]

def IsMonomialChartExtension (κg : Subfield Ω) {K : IntermediateField k Ω} (C₀ : ValuationChart (normValuation Ω) K) (A₂ : Subalgebra k Ω) {jT : ℕ} (T : Fin jT → Ω)
    {K' : IntermediateField k Ω} (Φ : Finset (Fin C₀.r ⊕ Fin jT → ℤ)) (C : ValuationChart (normValuation Ω) K') : Prop :=
  ∃ Z₁ : Finset Ω,
    (∀ i, ∃ γ, C.x i = laurentMonomial (Sum.elim C₀.x T) γ) ∧
    (∀ z ∈ Z₁, normValuation Ω z = 1 ∧ ∃ γ, z = laurentMonomial (Sum.elim C₀.x T) γ) ∧
    (C.R : Set Ω) = centerLocalization (normValuation Ω) (Algebra.adjoin k ((A₂ : Set Ω) ∪ range T ∪ range C.x ∪ (Z₁ : Set Ω))) ∧
    IsAffineModel κg (normValuation Ω) K' (Algebra.adjoin k ((A₂ : Set Ω) ∪ range T ∪ range C.x ∪ (Z₁ : Set Ω))) ∧
    C.HasMonomialDenominators (A₂ ⊔ Algebra.adjoin k (range T)) ∧ C₀.R ≤ C.R ∧
    (∀ e γ, e ∈ C₀.R → normValuation Ω e = 1 → C.IsMonomial (e * laurentMonomial (Sum.elim C₀.x T) γ)) ∧
    ∀ γ ∈ Φ, ∀ e, e ∈ C₀.R → normValuation Ω e = 1 → C.IsAdaptedMonomial (e * laurentMonomial (Sum.elim C₀.x T) γ)

theorem isMonomialChartExtension_of {K : IntermediateField k Ω} (C₀ : ValuationChart (normValuation Ω) K) (A₂ : Subalgebra k Ω)
    (hA₂ : IsAffineModel κg (normValuation Ω) K A₂) (hC₀ : (C₀.R : Set Ω) = centerLocalization (normValuation Ω) A₂) {jT : ℕ} {T : Fin jT → Ω}
    (D : MonomialBasisChange C₀.x T) (hu : ∀ o, Sum.elim C₀.x T o ≠ 0)
    {K' : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) K')
    (hCR : C.R = centerSubalgebra (normValuation Ω) (C₀.R ⊔ Algebra.adjoin k (range D.unitMonomial ∪ range D.shiftedSmallMonomial)))
    (hxy : C.HasParams D.shiftedSmallMonomial C₀.y)
    (hTpos : ∀ m j, 0 < D.b.repr (Pi.single (Sum.inr m) 1) (Sum.inl j))
    (Φ : Finset (Fin C₀.r ⊕ Fin jT → ℤ))
    (hΦ : ∀ γ ∈ Φ, normValuation Ω (laurentMonomial (Sum.elim C₀.x T) γ) < 1 → ∀ j, 0 < D.b.repr γ (Sum.inl j))
    (hz : ∀ γ, normValuation Ω (laurentMonomial (Sum.elim C₀.x T) γ) = 1 → ∀ j, D.b.repr γ (Sum.inl j) = 0) :
    IsMonomialChartExtension κg C₀ A₂ T Φ C := by
  have hReq := centerRing_eq_centerLocalization C₀ D hu hCR hxy hTpos A₂ hC₀
  have hZ : (((finite_range D.unitMonomial).toFinset : Finset Ω) : Set Ω) = range D.unitMonomial := Set.Finite.coe_toFinset _
  unfold adjoinChartSubalgebra at hReq
  rw [← hZ] at hReq
  have hle := base_centerRing_le_centerRing C₀ D hCR
  refine ⟨(finite_range D.unitMonomial).toFinset, fun i => ?_, fun z hz => ?_, hReq,
    isAffineModel_of_eq_centerLocalization C _ (fg_adjoin_union_finite_of_isAffineModel A₂ hA₂ _ _ _ (finite_range T) (finite_range C.x)
      (Finset.finite_toSet _)) hReq, hasMonomialDenominators_sup_adjoin_tuple C₀ D hu hCR hxy hTpos A₂ hC₀, hle,
    fun e γ he he1 => isMonomial_mul_laurentMonomial C₀ D hu hCR hxy e (hle he) he1 γ,
    fun γ hγ e he he1 => isAdaptedMonomial_mul_laurentMonomial C₀ D hu hCR hxy e (hle he) he1 γ (hΦ γ hγ) (hz γ)⟩
  · have hxy' := hxy
    obtain ⟨hr, -, hx, -⟩ := hxy'
    exact ⟨_, by rw [hx, shiftedSmallMonomial_eq_laurentMonomial C₀ D hu]⟩
  · rw [Set.Finite.mem_toFinset] at hz
    obtain ⟨l, rfl⟩ := hz
    exact ⟨D.heq1 l, D.b (Sum.inr l), rfl⟩

end Desingularization.LogResolution.AdditiveWords.MonomialChartExtension

end MonomialChartExtension

section MonomialChartExtensionExists

open Set MvPolynomial IntermediateField
open scoped NNReal

namespace Desingularization.LogResolution.AdditiveWords.MonomialChartExtension
open Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions

universe u

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

theorem exists_monomialBasisChange {K : IntermediateField k Ω} (C₀ : ValuationChart (normValuation Ω) K) {jT : ℕ} (T : Fin jT → Ω)
    (hT0 : ∀ i, T i ≠ 0) (hT1 : ∀ i, normValuation Ω (T i) < 1) (Φ : Finset (Fin C₀.r ⊕ Fin jT → ℤ)) :
    ∃ D : MonomialBasisChange C₀.x T, (∀ m j, 0 < D.b.repr (Pi.single (Sum.inr m) 1) (Sum.inl j)) ∧
      (∀ γ ∈ Φ, normValuation Ω (laurentMonomial (Sum.elim C₀.x T) γ) < 1 → ∀ j, 0 < D.b.repr γ (Sum.inl j)) ∧
      ∀ γ, normValuation Ω (laurentMonomial (Sum.elim C₀.x T) γ) = 1 → ∀ j, D.b.repr γ (Sum.inl j) = 0 := by
  classical
  have hu : ∀ o, Sum.elim C₀.x T o ≠ 0 := by
    rintro (i | m)
    · exact C₀.valIndep.1 i
    · exact hT0 m
  obtain ⟨S, hS, hxS, hTS, hΦS⟩ : ∃ S : Finset (Fin C₀.r ⊕ Fin jT → ℤ),
      (∀ a ∈ S, normValuation Ω (laurentMonomial (Sum.elim C₀.x T) a) < 1) ∧ (∀ i, Pi.single (Sum.inl i) 1 ∈ S) ∧
      (∀ m, Pi.single (Sum.inr m) 1 ∈ S) ∧
      ∀ γ ∈ Φ, normValuation Ω (laurentMonomial (Sum.elim C₀.x T) γ) < 1 → γ ∈ S := by
    refine ⟨(Finset.univ.image fun i => Pi.single (Sum.inl i) 1) ∪
      (Finset.univ.image fun m => Pi.single (Sum.inr m) 1) ∪
      Φ.filter (fun γ => normValuation Ω (laurentMonomial (Sum.elim C₀.x T) γ) < 1), fun a ha => ?_, fun i => ?_, fun m => ?_,
      fun γ hγ h1 => ?_⟩
    · rcases Finset.mem_union.1 ha with ha | ha
      · rcases Finset.mem_union.1 ha with ha | ha
        · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
          rw [laurentMonomial_single]; exact (C₀.x_mem i).2
        · obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 ha
          rw [laurentMonomial_single]; exact hT1 m
      · exact (Finset.mem_filter.1 ha).2
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ m)))
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hγ, h1⟩)
  obtain ⟨r', c', b, hrc, hVI, hlt, heq1, hpos, hz, hmon⟩ :=
    LocalUniformizationCharts.TrivialOnGroundField.existsMonomialBasis (Ω := Ω) (w := normValuation Ω) _ (Sum.elim C₀.x T) hu S hS
  exact ⟨⟨r', c', b, by simpa using hrc, hVI, hlt, heq1, fun i j => hpos _ (hxS i) j, hmon⟩,
    fun m j => hpos _ (hTS m) j, fun γ hγ h1 j => hpos _ (hΦS γ hγ h1) j, hz⟩

set_option maxHeartbeats 800000 in
theorem exists_isMonomialChartExtension [Desingularization.LogResolution.IsPerfectPrimeField k] [IsAlgClosed Ω] (hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1)
    (htriv : ∀ c : k, ‖algebraMap k Ω c‖ ≤ 1)
    {K : IntermediateField k Ω} (C₀ : ValuationChart (normValuation Ω) K) (A₂ : Subalgebra k Ω) (hA₂ : IsAffineModel κg (normValuation Ω) K A₂)
    (hC₀ : (C₀.R : Set Ω) = centerLocalization (normValuation Ω) A₂) {jT : ℕ} (T : Fin jT → Ω) (hT0 : ∀ i, T i ≠ 0)
    (hT1 : ∀ i, normValuation Ω (T i) < 1) (hG : Desingularization.LogResolution.PushedBall.IsGaussTuple (normValuation Ω) K.val T (fun i => ‖T i‖₊))
    (K' : IntermediateField k Ω) (hK' : K' = adjoinTuple K T) (Φ : Finset (Fin C₀.r ⊕ Fin jT → ℤ)) :
    ∃ C : ValuationChart (normValuation Ω) K', IsMonomialChartExtension κg C₀ A₂ T Φ C := by
  classical
  subst hK'
  obtain ⟨p, hp, hch, hk⟩ := Desingularization.LogResolution.LocalUniformizationCharts.exists_prime_charP_and_algebraMap_mem_bot k Ω
  obtain rfl : ringExpChar Ω = p := ringExpChar.eq Ω p
  have hu : ∀ o, Sum.elim C₀.x T o ≠ 0 := by
    rintro (i | m)
    · exact C₀.valIndep.1 i
    · exact hT0 m
  obtain ⟨D, hTpos, hΦ, hz⟩ := exists_monomialBasisChange C₀ T hT0 hT1 Φ
  have hGT : Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions.IsGaussTuple (normValuation Ω) K T := ⟨hT0, fun P d => hG.2 P d⟩
  have hSp := monomialValuesSpan_monomialCoords_of_algebraMap_mem_bot hk C₀
  have hKK₀ : K ≤ adjoinTuple K T := le_sup_left
  have huL : ∀ o, Sum.elim C₀.x T o ∈ adjoinTuple K T := by
    rintro (i | m)
    · exact hKK₀ (C₀.mem_of_mem_centerRing (C₀.x_mem i).1)
    · exact (le_sup_right : adjoin k (range T) ≤ adjoinTuple K T) (subset_adjoin k _ ⟨m, rfl⟩)
  have hx''K : ∀ j, D.shiftedSmallMonomial j ∈ adjoinTuple K T := fun j => D.shiftedSmallMonomial_mem hu huL j
  have hζK : ∀ l, D.unitMonomial l ∈ adjoinTuple K T := fun l => D.unitMonomial_mem hu huL l
  have hζ1 : ∀ l, normValuation Ω (D.unitMonomial l) = 1 := D.heq1
  have hx'' : ∀ j, normValuation Ω (D.shiftedSmallMonomial j) < 1 := fun j => by
    show ‖D.shiftedSmallMonomial j‖₊ < 1
    rw [← NNReal.coe_lt_coe]; simpa using D.norm_shiftedSmallMonomial_lt_one hu j
  have hux : ∀ (α : Fin C₀.r → ℤ) (β : Fin jT → ℤ), laurentMonomial (Sum.elim C₀.x T) (Sum.elim α β) = laurentMonomial C₀.x α * laurentMonomial T β :=
    fun α β => by rw [laurentMonomial_sum_eq_prod_mul_prod]; rfl
  have hζw : ∀ E : Fin D.c' → ℤ, normValuation Ω (∏ l, D.unitMonomial l ^ E l) = 1 := fun E => by
    rw [map_prod]; exact Finset.prod_eq_one fun l _ => by rw [map_zpow₀, hζ1, one_zpow]
  set s : Finset Ω := Finset.univ.image D.shiftedSmallMonomial with hs
  have hsc : (s : Set Ω) = range D.shiftedSmallMonomial := by simp [s]
  set R' := centerSubalgebra (normValuation Ω) (C₀.R ⊔ Algebra.adjoin k (range D.unitMonomial ∪ (s : Set Ω))) with hR'
  have hCR : C₀.R ≤ R' := le_sup_left.trans (le_centerSubalgebra _)
  have hζR : ∀ l, D.unitMonomial l ∈ R' := fun l =>
    le_centerSubalgebra _ ((le_sup_right : Algebra.adjoin k _ ≤ _) (Algebra.subset_adjoin (Or.inl ⟨l, rfl⟩)))
  have hxR : ∀ j, D.shiftedSmallMonomial j ∈ R' := fun j =>
    le_centerSubalgebra _ ((le_sup_right : Algebra.adjoin k _ ≤ _) (Algebra.subset_adjoin (Or.inr (by rw [hsc]; exact ⟨j, rfl⟩))))
  have hR1 : ∀ f ∈ R', normValuation Ω f ≤ 1 := centerSubalgebra_le_one (sup_adjoin_le_one hw (fun f hf => C₀.valuation_le_one hf) (by
    rw [hsc]; rintro _ (⟨l, rfl⟩ | ⟨j, rfl⟩); exacts [(hζ1 l).le, (hx'' j).le]))
  have hi : ∀ f ∈ R', normValuation Ω f = 1 → f⁻¹ ∈ R' := fun f hf h => inv_mem_centerSubalgebra hf h
  have hζP : ∀ E : Fin D.c' → ℤ, ∏ l, D.unitMonomial l ^ E l ∈ R' := fun E =>
    prod_mem fun l _ => zpow_mem_of_inv_mem (hζR l) (hi _ (hζR l) (hζ1 l)) _
  have hFu : ∀ F : Subfield Ω, (∀ j, D.shiftedSmallMonomial j ∈ F) → (∀ l, D.unitMonomial l ∈ F) → ∀ o, Sum.elim C₀.x T o ∈ F := fun F h1 h2 o => by
    have := D.laurentMonomial_eq_prod_mul_prod hu (Pi.single o 1)
    rw [laurentMonomial_single] at this
    rw [this]; exact mul_mem (prod_mem fun j _ => zpow_mem (h1 j) _) (prod_mem fun l _ => zpow_mem (h2 l) _)
  have hKeq : adjoinTuple K T = K ⊔ adjoin k (range D.unitMonomial ∪ (s : Set Ω)) := by
    rw [hsc]
    refine le_antisymm (sup_le le_sup_left (adjoin_le_iff.2 ?_)) (sup_le le_sup_left (adjoin_le_iff.2 ?_))
    · rintro _ ⟨m, rfl⟩
      exact (le_sup_right : adjoin k _ ≤ _) (hFu (adjoin k (range D.unitMonomial ∪ range D.shiftedSmallMonomial)).toSubfield
        (fun j => subset_adjoin k _ (Or.inr ⟨j, rfl⟩)) (fun l => subset_adjoin k _ (Or.inl ⟨l, rfl⟩)) (Sum.inr m))
    · rintro _ (⟨l, rfl⟩ | ⟨j, rfl⟩); exacts [hζK l, hx''K j]
  have hrk : D.r' = Desingularization.rationalRank (Desingularization.restrict (normValuation Ω) (adjoinTuple K T)) := by
    refine eq_rationalRank_restrict hx''K (D.multiplicativelyIndependentValues_shiftedSmallMonomial hu) fun f hf h0 => ?_
    obtain ⟨h, hh, hh0, β, e⟩ := exists_valuation_eq_mul_laurentMonomial_of_isGaussTuple hGT rfl hf h0
    obtain ⟨n, hn, α, hα⟩ := hSp h hh hh0
    refine ⟨n, hn, fun j => D.b.repr (Sum.elim α ((n : ℤ) • β)) (Sum.inl j), ?_⟩
    have h2 := congrArg (normValuation Ω) (D.laurentMonomial_eq_prod_mul_prod hu (Sum.elim α ((n : ℤ) • β)))
    rw [hux, map_mul, map_mul, hζw, mul_one, laurentMonomial_zsmul, map_zpow₀, zpow_natCast] at h2
    rw [e, map_mul, mul_pow, hα]; exact h2
  have hAppendResIndep : Desingularization.LogResolution.LocalMonomialization.IsResidueIntegral (normValuation Ω) (adjoinTuple K T) R' := by
    refine residueIntegral_sup_adjoin_of_isGaussTuple hGT rfl hR1 hi fun h hh β hβ => ?_
    have hh0 : h ≠ 0 := by rintro rfl; simp at hβ
    obtain ⟨n, hn, α, hα⟩ := hSp h hh hh0
    have hm0 := laurentMonomial_ne_zero C₀.monomialCoords_ne_zero α
    have hw1 : normValuation Ω (h ^ n / laurentMonomial C₀.x α) = 1 := by
      rw [map_div₀, map_pow, hα, div_self ((Valuation.ne_zero_iff _).2 hm0)]
    have e : (h * laurentMonomial T β) ^ n = h ^ n / laurentMonomial C₀.x α * laurentMonomial (Sum.elim C₀.x T) (Sum.elim α ((n : ℤ) • β)) := by
      rw [hux, laurentMonomial_zsmul, zpow_natCast, mul_pow]; field_simp
    have hγ1 : normValuation Ω (laurentMonomial (Sum.elim C₀.x T) (Sum.elim α ((n : ℤ) • β))) = 1 := by
      have := congrArg (normValuation Ω) e
      rw [map_pow, hβ, one_pow, map_mul, hw1, one_mul] at this
      exact this.symm
    refine IsResidueIntegral.of_pow hR1 hi hn ?_
    rw [e]
    refine IsResidueIntegral.mul hR1 hi ?_ (IsResidueIntegral.of_mem hR1 ?_)
    · obtain ⟨G, hG1, hG2, hG3⟩ := C₀.res_int _ (K.div_mem (pow_mem hh n)
        (prod_mem fun i _ => zpow_mem (C₀.mem_of_mem_centerRing (C₀.x_mem i).1) (α i))) hw1.le
      exact ⟨hw1.le, G, hG1, fun i => hCR (hG2 i), hG3⟩
    · rw [D.laurentMonomial_eq_prod_mul_prod hu]
      exact mul_mem (prod_mem fun j _ => by rw [hz _ hγ1 j, zpow_zero]; exact one_mem _) (hζP _)
  have hx1 : ∀ i, ‖C₀.x i‖ < 1 := fun i => by
    have := (C₀.x_mem i).2
    rw [GaussTupleEvaluation.normValuation_apply, ← NNReal.coe_lt_coe] at this
    simpa using this
  obtain ⟨C, hC, hxy, -, -⟩ := exists_chart_extension_of_isGaussTuple hw C₀ D.unitMonomial (isGaussTuple_unitMonomial C₀ hT0 hG D hu) hζ1 s D.shiftedSmallMonomial C₀.y R' hKeq rfl
    (fun z hz => by obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hz; exact (hx'' j).le)
    (fun j => ⟨hxR j, hx'' j⟩) (fun j => ⟨hCR (C₀.y_mem j).1, (C₀.y_mem j).2⟩)
    (fun z hz => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hz
      exact MemIdealSpan.apply (z := Sum.elim D.shiftedSmallMonomial C₀.y) (Sum.inl j))
    (fun i => by
      rcases i with i | j
      · have hr : 0 < D.r' := by
          by_contra h0
          have h1 := D.one_le_sum_exponentSmall hu hx1 i
          haveI : IsEmpty (Fin D.r') := ⟨fun j => h0 (lt_of_le_of_lt (Nat.zero_le _) j.2)⟩
          simp at h1
        have := memIdealSpan_laurentMonomial_mul C₀.y hxR (D.shiftedSmallMonomial_ne_zero hu) (hζP (D.shiftedExponentUnit i)) (D.exponentSmall i) (D.hpos i) ⟨0, hr⟩
        show MemIdealSpan R' _ (C₀.x i)
        rw [D.coord_eq_prod_mul_prod hu i]; exact this
      · exact MemIdealSpan.apply (z := Sum.elim D.shiftedSmallMonomial C₀.y) (Sum.inr j))
    (D.multiplicativelyIndependentValues_shiftedSmallMonomial hu) hrk hAppendResIndep
    (isPBasisIn_sup_adjoin_of_isGaussTuple C₀ hGT rfl _ (by
        rintro (i | j | l)
        · exact hx''K i
        · exact hKK₀ (C₀.mem_of_mem_centerRing (C₀.y_mem j).1)
        · refine Fin.addCases (fun i => ?_) (fun i => ?_) l
          · simpa using hKK₀ (C₀.mem_of_mem_centerRing (C₀.W_mem i))
          · simpa using hζK i)
      (by have := D.hrc; simp [ValuationChart.CoordinateIndex]; omega) fun F hF => by
        have h := hFu F (fun j => hF (.inl j)) fun l => by simpa using hF (.inr (.inr (Fin.natAdd C₀.s l)))
        refine ⟨?_, fun m => h (.inr m)⟩
        rintro (i | j | l)
        · exact h (.inl i)
        · exact hF (.inr (.inl j))
        · show C₀.W l ∈ F
          simpa using hF (.inr (.inr (Fin.castAdd D.c' l))))
  exact ⟨C, isMonomialChartExtension_of C₀ A₂ hA₂ hC₀ D hu C (by rw [hC, hR', hsc]) hxy hTpos Φ hΦ hz⟩

end Desingularization.LogResolution.AdditiveWords.MonomialChartExtension

end MonomialChartExtensionExists

end MonomialChartExtensionExists

open Set IntermediateField
open scoped NNReal

namespace Desingularization.LogResolution.AdditiveWords
open Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall.ChartDynamics

universe u

namespace MonomialChartExtension

theorem laurentMonomial_sumElim_eq_prod_mul_prod {Ω : Type u} [Field Ω] {r c : ℕ} (x : Fin r → Ω) (T : Fin c → Ω)
    (γ : Fin r ⊕ Fin c → ℤ) :
    laurentMonomial (Sum.elim x T) γ = (∏ j, x j ^ γ (Sum.inl j)) * ∏ l, T l ^ γ (Sum.inr l) := by
  simp only [laurentMonomial, Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr]

end MonomialChartExtension

open Desingularization.LogResolution.AdditiveWords.MonomialChartExtension

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem existsRefinedSecondChart : ExistsRefinedSecondChart (X := X) (Y := Y) := by
  classical
  intro Z hB hc hΩ hk hGauss A₂ hA₂ hC₂ Ψ
  have hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1 := fun c hc0 => by
    ext; simpa using hB.triv c hc0
  have htriv : ∀ c : k, ‖algebraMap k Ω c‖ ≤ 1 := fun c => by
    by_cases hc0 : c = 0
    · simp [hc0]
    · exact (hB.triv c hc0).le
  have hr : ∀ i, 0 < (Fin.cons Y.ru Z.r : Fin (Z.m + 1) → ℝ≥0) i ∧
      (Fin.cons Y.ru Z.r : Fin (Z.m + 1) → ℝ≥0) i < 1 := by
    intro i; refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.cons_zero]; exact ⟨Y.ru_pos, Y.ru_lt⟩
    · simp only [Fin.cons_succ]; exact Z.r_mem j
  have hρ : (fun i => ‖allGaussVars Z i‖₊) = (Fin.cons Y.ru Z.r : Fin (Z.m + 1) → ℝ≥0) :=
    funext fun i => hGauss.1 i
  have hG : IsGaussTuple (normValuation Ω) K.val (allGaussVars Z) (fun i => ‖allGaussVars Z i‖₊) := by rw [hρ]; exact hGauss
  have hT0 : ∀ i, allGaussVars Z i ≠ 0 := fun i h => by
    have := hGauss.1 i
    rw [h, map_zero] at this
    exact (hr i).1.ne this
  have hT1 : ∀ i, normValuation Ω (allGaussVars Z i) < 1 := fun i => by rw [hGauss.1 i]; exact (hr i).2
  obtain ⟨e, he, he1, aν, haν⟩ := (X.h₂ true).mono
  have hp : ∏ l, allGaussVars Z l ^ ((-(Pi.single (0 : Fin (Z.m + 1)) (1 : ℤ)) : Fin (Z.m + 1) → ℤ) l : ℤ) = (Y.u)⁻¹ := by
    rw [Fin.prod_univ_succ]
    simp [ChartDynamics.allGaussVars, Pi.single_apply, Fin.succ_ne_zero]
  have hν : ((X.ν₂ : K) : Ω) / Y.u =
      e * laurentMonomial (Sum.elim X.C₂.x (allGaussVars Z)) (Sum.elim aν (-(Pi.single (0 : Fin (Z.m + 1)) (1 : ℤ)))) := by
    rw [laurentMonomial_sumElim_eq_prod_mul_prod]
    simp only [Sum.elim_inl, Sum.elim_inr]
    rw [hp, haν, div_eq_mul_inv, mul_assoc]
  obtain ⟨C, Z₁, hx, hZ₁, hR, hAff, hDen, hle, hMono, hSees⟩ := exists_isMonomialChartExtension hw htriv X.C₂ A₂ hA₂ hC₂ (allGaussVars Z)
    hT0 hT1 hG _ (Specialization.adjoinTuple_variables Z).symm
    (insert (Sum.elim aν (-(Pi.single (0 : Fin (Z.m + 1)) (1 : ℤ)))) (Ψ.image fun q => Sum.elim q.1 q.2))
  refine ⟨C, _, ⟨hAff, hR, hDen, fun i => ?_, fun i => ?_, ?_, hle⟩, fun i => ?_, ⟨Z₁, fun z hz => ?_, hR⟩,
    fun q hq => ?_⟩
  · have := hMono 1 (Pi.single (Sum.inl i) 1) (one_mem _) (map_one _)
    rwa [one_mul, laurentMonomial_single] at this
  · have := hMono 1 (Pi.single (Sum.inr i) 1) (one_mem _) (map_one _)
    rwa [one_mul, laurentMonomial_single] at this
  · have h1 := Specialization.normValuation_secondScale_div_gaussVariable_le_one Y
    rw [hν] at h1 ⊢
    exact (hSees _ (Finset.mem_insert_self _ _) e he he1).2.1 h1
  · obtain ⟨γ, hγ⟩ := hx i
    exact ⟨1, fun j => γ (Sum.inl j), fun l => γ (Sum.inr l), one_mem _, norm_one,
      by rw [hγ, laurentMonomial_sumElim_eq_prod_mul_prod, one_mul]⟩
  · obtain ⟨h1, γ, hγ⟩ := hZ₁ z hz
    exact ⟨by have := congrArg NNReal.toReal h1; simpa [GaussTupleEvaluation.normValuation_apply] using this,
      fun j => γ (Sum.inl j), fun l => γ (Sum.inr l), by rw [hγ, laurentMonomial_sumElim_eq_prod_mul_prod]⟩
  · have := hSees (Sum.elim q.1 q.2)
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hq)) 1 (one_mem _) (map_one _)
    rw [one_mul, laurentMonomial_sumElim_eq_prod_mul_prod] at this
    simpa only [Sum.elim_inl, Sum.elim_inr] using this

end Desingularization.LogResolution.AdditiveWords
