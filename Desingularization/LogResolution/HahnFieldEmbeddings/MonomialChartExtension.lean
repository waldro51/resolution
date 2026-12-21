import Desingularization.LogResolution.HahnFieldEmbeddings.UnitMonomialExponent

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
