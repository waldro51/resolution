module

public import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.HenselizationOver
public import Desingularization.LogResolution.ThickLocalUniformization.CoordinatesAtOtherCenters
public import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.ProductCharts
public import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.LocalUniformizationCriterion
public import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.IdentityPrinciple

@[expose] public section

section PrincipalUnits

section ValuationChart

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.GroundAdjunction
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] {κ : Subfield Ω}
  {L : IntermediateField k Ω}

def groundUnionSet (κ : Subfield Ω) (H₀ : Finset L) : Set L := {f | (f : Ω) ∈ κ} ∪ ↑H₀

def groundAdjoin (κ : Subfield Ω) (H₀ : Finset L) : Subalgebra (κ.comap (L.val : L →+* Ω)) L := Algebra.adjoin _ (H₀ : Set L)

omit [IsUltrametricDist Ω] in
theorem mem_groundAdjoin_iff (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) (H₀ : Finset L) (f : L) :
    f ∈ groundAdjoin κ H₀ ↔ f ∈ Algebra.adjoin k (groundUnionSet κ H₀) := by
  constructor
  · intro h
    induction h using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin (Or.inr hx)
    | algebraMap c => exact Algebra.subset_adjoin (Or.inl c.2)
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  · intro h
    induction h using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | hx
      · exact (groundAdjoin κ H₀).algebraMap_mem ⟨x, hx⟩
      · exact Algebra.subset_adjoin hx
    | algebraMap c => exact (groundAdjoin κ H₀).algebraMap_mem ⟨algebraMap k L c, (bot_le : (⊥ : Subfield Ω) ≤ κ) (hk c)⟩
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy

omit [IsUltrametricDist Ω] in
theorem image_groundAdjoin (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) (H₀ : Finset L) (φ : L →ₐ[k] Ω) :
    (φ : L →+* Ω) '' (groundAdjoin κ H₀ : Set L) = Algebra.adjoin k ((fun f => φ f) '' groundUnionSet κ H₀) := by
  rw [← AlgHom.map_adjoin]
  ext z
  exact ⟨fun ⟨f, hf, e⟩ => ⟨f, (mem_groundAdjoin_iff hk H₀ f).1 hf, e⟩, fun ⟨f, hf, e⟩ => ⟨f, (mem_groundAdjoin_iff hk H₀ f).2 hf, e⟩⟩

theorem isFFiniteSubfield_map_comap (hκ : IsFFiniteSubfield κ) (h : ∀ c ∈ κ, c ∈ L) (φ : L →+* Ω) : IsFFiniteSubfield ((κ.comap (L.val : L →+* Ω)).map φ) :=
  IsPresentedFunction.RingEquivTransfer.of_ringEquiv ((κ.comap (L.val : L →+* Ω)).toSubring.equivMapOfInjective φ φ.injective) (RelativeHenselization.isFFiniteSubfield_comap hκ h)

theorem frobenius_finite_of_isFFiniteSubfield {K : Type u} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] {γ : Subfield K} [CharP γ p] (h : IsFFiniteSubfield γ) :
    (frobenius γ p).Finite := by
  have hc : ringChar γ = p := ringChar.eq γ p
  have := IsPresentedFunction.isFrobeniusFinite_of_isFFiniteField h
  subst hc; exact this

theorem exists_expChar_frobenius_finite_of_isFFiniteSubfield {K : Type u} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] {γ : Subfield K} (h : IsFFiniteSubfield γ) :
    ∃ _ : ExpChar γ (ringExpChar K), (frobenius γ (ringExpChar K)).Finite := by
  haveI : CharP γ p := (γ.subtype.charP_iff_charP p).2 inferInstance
  have hq : ringExpChar K = p := ringExpChar.eq K p
  rw [hq]; exact ⟨inferInstance, frobenius_finite_of_isFFiniteSubfield p h⟩

theorem isAffineModel_adjoin_image (p : ℕ) [Fact p.Prime] [CharP Ω p] (hκ : IsFFiniteSubfield κ) (h : ∀ c ∈ κ, c ∈ L) (H₀ : Finset L)
    (hfr : ∀ f : L, ∃ a ∈ Algebra.adjoin k (groundUnionSet κ H₀), ∃ b ∈ Algebra.adjoin k (groundUnionSet κ H₀), f = a / b) (ϑ : L →ₐ[k] Ω)
    (h1 : ∀ f ∈ Algebra.adjoin k (groundUnionSet κ H₀), ‖ϑ f‖ ≤ 1) :
    IsAffineModel ((κ.comap (L.val : L →+* Ω)).map (ϑ : L →+* Ω)) (normValuation Ω) ϑ.fieldRange
      (Algebra.adjoin k ((fun f => ϑ f) '' groundUnionSet κ H₀)) := by
  classical
  refine ⟨⟨?_, exists_expChar_frobenius_finite_of_isFFiniteSubfield p (isFFiniteSubfield_map_comap hκ h _), H₀.image ϑ, ?_⟩, ?_, fun f => ⟨?_, ?_⟩⟩
  · rintro _ ⟨c, hc, rfl⟩; exact Algebra.subset_adjoin ⟨c, Or.inl hc, rfl⟩
  · rw [groundUnionSet, Set.image_union, Finset.coe_image]; rfl
  · rw [← AlgHom.map_adjoin]; rintro _ ⟨f, hf, rfl⟩; exact (h1 f hf : ‖ϑ f‖₊ ≤ 1)
  · rintro ⟨f, rfl⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := hfr f
    rw [← AlgHom.map_adjoin]
    exact ⟨ϑ a, ⟨a, ha, rfl⟩, ϑ b, ⟨b, hb, rfl⟩, map_div₀ ϑ a b⟩
  · rw [← AlgHom.map_adjoin]
    rintro ⟨_, ⟨a, -, rfl⟩, _, ⟨b, -, rfl⟩, rfl⟩
    exact ⟨a / b, map_div₀ ϑ a b⟩

variable (Qb : L →ₐ[k] Ω) (R₁ : ValuationChart (normValuation Ω) Qb.fieldRange) (H₀ : Finset L)
  (hG : (R₁.R : Set Ω) = centerLocalization (normValuation Ω) (Algebra.adjoin k ((fun f => Qb f) '' groundUnionSet κ H₀)))
include hG

theorem exists_eq_div_norm_one_of_mem_centerRing {f : L} (hf : Qb f ∈ R₁.R) : ∃ a ∈ Algebra.adjoin k (groundUnionSet κ H₀), ∃ b ∈ Algebra.adjoin k (groundUnionSet κ H₀),
    ‖Qb b‖ = 1 ∧ f = a / b := by
  have : Qb f ∈ centerLocalization (normValuation Ω) (Algebra.adjoin k ((fun f => Qb f) '' groundUnionSet κ H₀)) := hG ▸ hf
  rw [← AlgHom.map_adjoin] at this
  obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, h1, e⟩ := this
  exact ⟨a, ha, b, hb, congrArg NNReal.toReal h1, Qb.toRingHom.injective (e.trans (map_div₀ Qb a b).symm)⟩

theorem mem_centerRing_of_mem_adjoin {f : L} (hf : f ∈ Algebra.adjoin k (groundUnionSet κ H₀)) : Qb f ∈ R₁.R := by
  rw [← SetLike.mem_coe, hG, ← AlgHom.map_adjoin]
  exact ⟨Qb f, ⟨f, hf, rfl⟩, 1, one_mem _, map_one _, (div_one _).symm⟩

theorem exists_eq_div_adjoin_groundUnionSet (f : L) : ∃ a ∈ Algebra.adjoin k (groundUnionSet κ H₀), ∃ b ∈ Algebra.adjoin k (groundUnionSet κ H₀), f = a / b := by
  obtain ⟨g, hg, h, hh, -, e⟩ := R₁.exists_eq_div (f := Qb f) ⟨f, rfl⟩
  obtain ⟨g', rfl⟩ := R₁.mem_of_mem_centerRing hg
  obtain ⟨h', rfl⟩ := R₁.mem_of_mem_centerRing hh
  obtain ⟨a, ha, b, hb, -, rfl⟩ := exists_eq_div_norm_one_of_mem_centerRing Qb R₁ H₀ hG hg
  obtain ⟨a', ha', b', hb', -, rfl⟩ := exists_eq_div_norm_one_of_mem_centerRing Qb R₁ H₀ hG hh
  refine ⟨a * b', mul_mem ha hb', b * a', mul_mem hb ha', Qb.toRingHom.injective ?_⟩
  rw [← div_div_div_eq]; exact e.trans (map_div₀ Qb _ _).symm

theorem exists_finset_valuationChart_of_norm_eq (p : ℕ) [Fact p.Prime] [CharP Ω p] (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) (hκ : IsFFiniteSubfield κ)
    (h : ∀ c ∈ κ, c ∈ L) : ∃ H : Finset L, H₀ ⊆ H ∧ ∀ ϑ : L →ₐ[k] Ω, (∀ f ∈ H, ‖ϑ f‖ = ‖Qb f‖) →
      (∀ c : L, (c : Ω) ∈ κ → ‖ϑ c‖ ≤ 1) → R₁.r = Desingularization.rationalRank (Desingularization.restrict (normValuation Ω) ϑ.fieldRange) →
      Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.ResidueIntegral (normValuation Ω) ϑ.fieldRange (centerSubalgebra (normValuation Ω) (Algebra.adjoin k ((fun f => ϑ f) '' groundUnionSet κ H₀))) →
      ∃ C' : ValuationChart (normValuation Ω) ϑ.fieldRange, (C'.R : Set Ω) = centerLocalization (normValuation Ω) (Algebra.adjoin k ((fun f => ϑ f) '' groundUnionSet κ H₀)) ∧
        C'.IsCenterOfFiniteType ((κ.comap (L.val : L →+* Ω)).map (ϑ : L →+* Ω)) ∧
        ∃ hr : C'.r = R₁.r, ∀ i, ∃ f, Qb f = R₁.x (Fin.cast hr i) ∧ ϑ f = C'.x i := by
  classical
  haveI : CharP L p := (RingHom.charP_iff_charP L.val.toRingHom p).2 inferInstance
  haveI : CharP (κ.comap (L.val : L →+* Ω)) p := ((κ.comap (L.val : L →+* Ω)).subtype.charP_iff_charP p).2 inferInstance
  have ht : ∀ i, ∃ f : L, Qb f = R₁.coords i := fun i => R₁.mem_of_mem_centerRing (R₁.coords_mem i)
  choose t ht using ht
  have hcen : ∀ f : L, f ∈ centerLocalizationSet ((normValuation Ω).comap (Qb : L →+* Ω)) (groundAdjoin κ H₀ : Set L) ↔ Qb f ∈ R₁.R := fun f => by
    constructor
    · rintro ⟨a, ha, b, hb, h1, rfl⟩
      rw [map_div₀, div_eq_mul_inv]
      exact mul_mem (mem_centerRing_of_mem_adjoin Qb R₁ H₀ hG ((mem_groundAdjoin_iff hk H₀ a).1 ha)) (R₁.inv_mem (mem_centerRing_of_mem_adjoin Qb R₁ H₀ hG ((mem_groundAdjoin_iff hk H₀ b).1 hb)) h1)
    · intro hf
      obtain ⟨a, ha, b, hb, h1, e⟩ := exists_eq_div_norm_one_of_mem_centerRing Qb R₁ H₀ hG hf
      exact ⟨a, (mem_groundAdjoin_iff hk H₀ a).2 ha, b, (mem_groundAdjoin_iff hk H₀ b).2 hb, NNReal.eq h1, e⟩
  have he : Sum.elim (fun i => t (.inl i)) (Sum.elim (fun i => t (.inr (.inl i))) fun i => t (.inr (.inr i))) = t := by
    funext i; rcases i with i | i | i <;> rfl
  have hsum : ∀ a : (R₁.CoordinateIndex → Fin p) → L, Qb (∑ I, (∏ i, t i ^ (I i : ℕ)) * a I ^ p) =
      ∑ I, (∏ i, R₁.coords i ^ (I i : ℕ)) * Qb (a I) ^ p := fun a => by simp [map_sum, map_prod, ht]
  obtain ⟨h₀, hh₀, hv, -, hA⟩ := CenterLocalizationPSpan.hasChartAtOtherCenters p (κ.comap (L.val : L →+* Ω)) L (frobenius_finite_of_isFFiniteSubfield p (RelativeHenselization.isFFiniteSubfield_comap hκ h)) (groundAdjoin κ H₀)
    ((normValuation Ω).comap (Qb : L →+* Ω)) R₁.r R₁.c R₁.s (fun i => t (.inl i)) (fun i => t (.inr (.inl i))) (fun i => t (.inr (.inr i)))
    ⟨H₀, rfl⟩ (fun f => by
      obtain ⟨a, ha, b, hb, e⟩ := exists_eq_div_adjoin_groundUnionSet Qb R₁ H₀ hG f
      exact ⟨a, (mem_groundAdjoin_iff hk H₀ a).2 ha, b, (mem_groundAdjoin_iff hk H₀ b).2 hb, e⟩)
    (fun i => by rw [he, hcen, ht]; exact R₁.coords_mem i)
    (by
      rw [he]; intro f hf
      obtain ⟨a, ha, e⟩ := Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.pSpansWithin_chartRing_coords (p := p) R₁ hk _ ((hcen f).1 hf)
      choose b hb using fun I => (R₁.mem_of_mem_centerRing (ha I) : ∃ b, Qb b = a I)
      refine ⟨b, fun I => (hcen _).2 (hb I ▸ ha I), Qb.toRingHom.injective ?_⟩
      refine e.trans (Eq.trans ?_ (hsum b).symm)
      exact Finset.sum_congr rfl fun I _ => by rw [show Qb (b I) = a I from hb I]; rfl)
    (by
      rw [he]; intro f
      obtain ⟨a, ⟨ha, e⟩, hu⟩ := Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.existsUnique_pMonomial_expansion_of_mem (p := p) R₁ (Qb f) ⟨f, rfl⟩
      choose b hb using fun I => (ha I : ∃ b, Qb b = a I)
      refine ⟨b, Qb.toRingHom.injective (e.trans (Eq.trans ?_ (hsum b).symm)), fun b' hb' => ?_⟩
      · exact Finset.sum_congr rfl fun I _ => by rw [show Qb (b I) = a I from hb I]; rfl
      · have := hu (fun I => Qb (b' I)) ⟨fun I => ⟨_, rfl⟩, by rw [hb']; exact hsum b'⟩
        funext I; exact Qb.toRingHom.injective ((congrFun this I).trans (hb I).symm))
  refine ⟨insert h₀ (H₀ ∪ Finset.univ.image fun i => t (.inl i)), fun f hf => by simp [hf], fun ϑ hK hκ1 hr hint => ?_⟩
  have hx : ∀ i, normValuation Ω (ϑ (t (.inl i))) = normValuation Ω (R₁.x i) := fun i => by
    have := hK (t (.inl i)) (by simp)
    rw [ht] at this; exact NNReal.eq this
  have h1 : ∀ f ∈ Algebra.adjoin k (groundUnionSet κ H₀), ‖ϑ f‖ ≤ 1 := by
    intro f hf
    induction hf using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | hx
      · exact hκ1 x hx
      · rw [hK x (by simp [show x ∈ H₀ from hx])]
        exact (R₁.valuation_le_one (mem_centerRing_of_mem_adjoin Qb R₁ H₀ hG (Algebra.subset_adjoin (Or.inr hx))) : ‖Qb x‖₊ ≤ 1)
    | algebraMap c => exact hκ1 _ ((bot_le : (⊥ : Subfield Ω) ≤ κ) (hk c))
    | add x y _ _ hx hy => rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)
    | mul x y _ _ hx hy => rw [map_mul, norm_mul]; exact mul_le_one₀ hx (norm_nonneg _) hy
  obtain ⟨c', s', y', W', -, hC⟩ := hA Ω (normValuation Ω) (ϑ : L →+* Ω) (fun f hf => (h1 f ((mem_groundAdjoin_iff hk H₀ f).1 hf) : ‖ϑ f‖₊ ≤ 1))
    (NNReal.eq ((hK h₀ (by simp)).trans (congrArg NNReal.toReal hv))) fun i => (hx i).trans_lt (R₁.x_mem i).2
  rw [image_groundAdjoin hk] at hC
  have haff := isAffineModel_adjoin_image p hκ h H₀ (exists_eq_div_adjoin_groundUnionSet Qb R₁ H₀ hG) ϑ h1
  have hq := Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.ringExpChar_eq (Ω := Ω) (p := p)
  subst hq
  refine ⟨⟨R₁.r, c', s', fun i => ϑ (t (.inl i)), y', W', centerSubalgebra (normValuation Ω) _, ⟨_, _, haff, rfl⟩, hC.x_mem, hC.y_mem, hC.W_mem, hC.max_eq,
    ⟨fun i h0 => ?_, fun e he => R₁.valIndep.2 e (by simpa only [hx] using he)⟩, hr, hC.res_pb, hC.res_pind, hint, hC.pb⟩, rfl,
    ⟨_, haff, rfl⟩, rfl, fun i => ⟨t (.inl i), ht _, rfl⟩⟩
  have := hx i
  rw [show ϑ (t (.inl i)) = 0 from h0, map_zero] at this
  exact R₁.monomialCoords_ne_zero i ((map_eq_zero _).1 this.symm)

end Desingularization.LogResolution.PushedBall.GroundAdjunction

end ValuationChart

section PrincipalUnits

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.GroundAdjunction
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] {κ : Subfield Ω}
  {K L : IntermediateField k Ω}

theorem norm_eq_one_of_norm_sub_lt_one {x y : Ω} (hx : ‖x‖ = 1) (h : ‖y - x‖ < 1) : ‖y‖ = 1 := by
  have h1 : ‖y - x‖ < ‖x‖ := by rw [hx]; exact h
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_lt h1)
  rw [sub_add_cancel, max_eq_right h1.le] at this
  rw [this, hx]

def principalUnits (Ω : Type u) [NormedField Ω] [IsUltrametricDist Ω] : Subgroup Ωˣ where
  carrier := {y | ‖(y : Ω) - 1‖ < 1}
  one_mem' := by simp
  mul_mem' := fun {y z} hy hz => by
    show ‖(y : Ω) * z - 1‖ < 1
    rw [show (y : Ω) * z - 1 = (y - 1) * z + (z - 1) by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ hz)
    rw [norm_mul, norm_eq_one_of_norm_sub_lt_one norm_one hz, mul_one]; exact hy
  inv_mem' := fun {y} hy => by
    show ‖((y⁻¹ : Ωˣ) : Ω) - 1‖ < 1
    have h0 : (y : Ω) ≠ 0 := y.ne_zero
    rw [Units.val_inv_eq_inv_val, show (y : Ω)⁻¹ - 1 = (1 - y) / y by field_simp, norm_div, norm_eq_one_of_norm_sub_lt_one norm_one hy, div_one,
      norm_sub_rev]; exact hy

theorem norm_prod_zpow_sub_one_lt_one {ι : Type} [Fintype ι] {y : ι → Ω} (hy : ∀ i, ‖y i - 1‖ < 1) (e : ι → ℤ) : ‖∏ i, y i ^ e i - 1‖ < 1 := by
  have h0 : ∀ i, y i ≠ 0 := fun i h => by have := hy i; rw [h] at this; simp at this
  have : (∏ i, Units.mk0 (y i) (h0 i) ^ e i) ∈ principalUnits Ω := prod_mem fun i _ => zpow_mem (hy i) _
  have h2 : ‖((∏ i, Units.mk0 (y i) (h0 i) ^ e i : Ωˣ) : Ω) - 1‖ < 1 := this
  simpa using h2

theorem norm_le_one_on_adjoin_groundUnionSet {H₀ : Finset L} (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) (ϑ : L →ₐ[k] Ω) (h0 : ∀ f ∈ H₀, ‖ϑ f‖ ≤ 1)
    (hκ1 : ∀ c : L, (c : Ω) ∈ κ → ‖ϑ c‖ ≤ 1) : ∀ f ∈ Algebra.adjoin k (groundUnionSet κ H₀), ‖ϑ f‖ ≤ 1 := by
  intro f hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx => exact hx.elim (hκ1 x) (h0 x)
  | algebraMap c => exact hκ1 _ ((bot_le : (⊥ : Subfield Ω) ≤ κ) (hk c))
  | add x y _ _ hx hy => rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)
  | mul x y _ _ hx hy => rw [map_mul, norm_mul]; exact mul_le_one₀ hx (norm_nonneg _) hy

theorem div_mem_centerSubalgebra_of_norm_eq_one {H₀ : Finset L} (ϑ : L →ₐ[k] Ω) {a b : L} (ha : a ∈ Algebra.adjoin k (groundUnionSet κ H₀))
    (hb : b ∈ Algebra.adjoin k (groundUnionSet κ H₀)) (h1 : ‖ϑ b‖ = 1) :
    ϑ (a / b) ∈ centerSubalgebra (normValuation Ω) (Algebra.adjoin k ((fun f => ϑ f) '' groundUnionSet κ H₀)) := by
  rw [← AlgHom.map_adjoin]
  exact ⟨ϑ a, ⟨a, ha, rfl⟩, ϑ b, ⟨b, hb, rfl⟩, NNReal.eq h1, map_div₀ ϑ a b⟩

variable (Qb : L →ₐ[k] Ω) (R₁ : ValuationChart (normValuation Ω) Qb.fieldRange) (H₀ : Finset L)
  (hG : (R₁.R : Set Ω) = centerLocalization (normValuation Ω) (Algebra.adjoin k ((fun f => Qb f) '' groundUnionSet κ H₀)))
include hG

theorem exists_finset_mem_centerSubalgebra_of_centerRing (hle : K ≤ L) (C : ValuationChart (normValuation Ω) K) (hC : C.IsCenterOfFiniteType κ) (hQ : ∀ f : L, (f : Ω) ∈ C.R → Qb f ∈ R₁.R) :
    ∃ H : Finset L, ∀ ϑ : L →ₐ[k] Ω, (∀ f ∈ H, ‖ϑ f‖ = ‖Qb f‖) → (∀ f : L, (f : Ω) ∈ C.R → ‖(f : Ω)‖ = 1 → ‖ϑ f‖ = 1) →
      ∀ f : L, (f : Ω) ∈ C.R → ϑ f ∈ centerSubalgebra (normValuation Ω) (Algebra.adjoin k ((fun f => ϑ f) '' groundUnionSet κ H₀)) := by
  classical
  obtain ⟨B, hB, hCB⟩ := hC
  obtain ⟨S, hS⟩ := hB.exists_finset_eq_adjoin_union
  have hBR : ∀ g ∈ B, g ∈ C.R := fun g hg => by rw [← SetLike.mem_coe, hCB]; exact le_centerSubalgebra B hg
  have hSubsetB : ∀ s ∈ S, s ∈ B := fun s hs => hS ▸ Algebra.subset_adjoin (Or.inr hs)
  choose a ha b hb h1 e using fun s : S => exists_eq_div_norm_one_of_mem_centerRing Qb R₁ H₀ hG (hQ ⟨s, hle (hB.le_toSubalgebra (hSubsetB s s.2))⟩ (hBR _ (hSubsetB s s.2)))
  refine ⟨Finset.univ.image b, fun ϑ hK hu f hf => ?_⟩
  let T : Subalgebra k Ω := ((centerSubalgebra (normValuation Ω) (Algebra.adjoin k ((fun f => ϑ f) '' groundUnionSet κ H₀))).comap ϑ).map L.val
  have hBT : B ≤ T := by
    rw [hS]; refine Algebra.adjoin_le ?_
    rintro x (hx | hx)
    · exact ⟨⟨x, hle (hB.le_toSubalgebra (hB.ground_subset x hx))⟩, le_centerSubalgebra _ (Algebra.subset_adjoin ⟨_, Or.inl hx, rfl⟩), rfl⟩
    · refine ⟨a ⟨x, hx⟩ / b ⟨x, hx⟩, ?_, congrArg Subtype.val (e ⟨x, hx⟩).symm⟩
      exact div_mem_centerSubalgebra_of_norm_eq_one ϑ (ha _) (hb _) ((hK _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))).trans (h1 _))
  have hf' : (f : Ω) ∈ centerLocalization (normValuation Ω) B := hCB ▸ hf
  obtain ⟨g, hg, h, hh, hh1, hgh⟩ := hf'
  obtain ⟨g', hg', rfl⟩ := hBT hg
  obtain ⟨h', hh', rfl⟩ := hBT hh
  have : f = g' / h' := Subtype.ext hgh
  rw [this, map_div₀, div_eq_mul_inv]
  exact mul_mem hg' (inv_mem_centerSubalgebra hh' (NNReal.eq (hu h' (hBR _ hh) (congrArg NNReal.toReal hh1))))

theorem exists_finset_monomial_mem_centerSubalgebra (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) {ι : Type} [Fintype ι] (e : ι → L) (he : ∀ i, R₁.IsMonomial (Qb (e i))) :
    ∃ H : Finset L, ∀ ϑ : L →ₐ[k] Ω, (∀ f ∈ H, ‖ϑ f‖ = ‖Qb f‖) → ∀ β : ι → ℤ, ‖∏ i, ϑ (e i) ^ β i‖ = 1 →
      ∏ i, ϑ (e i) ^ β i ∈ centerSubalgebra (normValuation Ω) (Algebra.adjoin k ((fun f => ϑ f) '' groundUnionSet κ H₀)) := by
  classical
  choose U hU hU1 γ hγ using he
  choose xt hxt using fun j => (R₁.mem_of_mem_centerRing (R₁.x_mem j).1 : ∃ f, Qb f = R₁.x j)
  choose Ut hUt using fun i => (R₁.mem_of_mem_centerRing (hU i) : ∃ f, Qb f = U i)
  choose a ha b hb h1 eU using fun i => exists_eq_div_norm_one_of_mem_centerRing Qb R₁ H₀ hG (f := Ut i) (by rw [show Qb (Ut i) = U i from hUt i]; exact hU i)
  refine ⟨Finset.univ.image b ∪ Finset.univ.image Ut ∪ Finset.univ.image xt, fun ϑ hK β hβ => ?_⟩
  have hx : ∀ j, normValuation Ω (ϑ (xt j)) = normValuation Ω (R₁.x j) := fun j => by
    have := hK (xt j) (by simp)
    rw [show Qb (xt j) = R₁.x j from hxt j] at this; exact NNReal.eq this
  have hu1 : ∀ i, normValuation Ω (ϑ (Ut i)) = 1 := fun i => by
    have := hK (Ut i) (by simp)
    rw [show Qb (Ut i) = U i from hUt i] at this; exact (show normValuation Ω (ϑ (Ut i)) = normValuation Ω (U i) from NNReal.eq this).trans (hU1 i)
  have hum : ∀ i, ϑ (Ut i) ∈ centerSubalgebra (normValuation Ω) (Algebra.adjoin k ((fun f => ϑ f) '' groundUnionSet κ H₀)) := fun i => by
    rw [eU i]; exact div_mem_centerSubalgebra_of_norm_eq_one ϑ (ha i) (hb i) ((hK _ (by simp)).trans (h1 i))
  have hx0 : ∀ j, ϑ (xt j) ≠ 0 := fun j h => R₁.monomialCoords_ne_zero j ((map_eq_zero _).1 (by rw [← hx, h, map_zero]))
  have hei : ∀ i, ϑ (e i) = ϑ (Ut i) * laurentMonomial (fun j => ϑ (xt j)) (γ i) := fun i => by
    have : e i = Ut i * ∏ j, xt j ^ γ i j := Qb.toRingHom.injective (by
      show Qb (e i) = Qb _
      rw [hγ i, map_mul, map_prod, show Qb (Ut i) = U i from hUt i]
      simp only [map_zpow₀, show ∀ j, Qb (xt j) = R₁.x j from hxt])
    rw [this, map_mul, map_prod]; simp only [map_zpow₀]; rfl
  have hp : ∏ i, ϑ (e i) ^ β i = (∏ i, ϑ (Ut i) ^ β i) * laurentMonomial (fun j => ϑ (xt j)) (∑ i, β i • γ i) := by
    have hs : laurentMonomial (fun j => ϑ (xt j)) (∑ i, β i • γ i) = ∏ i, laurentMonomial (fun j => ϑ (xt j)) (β i • γ i) := by
      induction (Finset.univ : Finset ι) using Finset.induction_on with
      | empty => simp [laurentMonomial_zero]
      | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, laurentMonomial_add hx0, ih]
    rw [hs, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [hei, mul_zpow, laurentMonomial_zsmul]
  have hz : ∑ i, β i • γ i = 0 := by
    refine R₁.valIndep.2 _ ?_
    have h2 : normValuation Ω (∏ i, ϑ (e i) ^ β i) = 1 := NNReal.eq hβ
    rw [hp, map_mul, map_prod, laurentMonomial, map_prod] at h2
    simpa only [map_zpow₀, hu1, one_zpow, Finset.prod_const_one, one_mul, hx] using h2
  rw [hp, hz, laurentMonomial_zero, mul_one]
  refine prod_mem fun i _ => ?_
  rcases Int.eq_nat_or_neg (β i) with ⟨m, h | h⟩
  · rw [h, zpow_natCast]; exact pow_mem (hum i) m
  · rw [h, zpow_neg, zpow_natCast, ← inv_pow]; exact pow_mem (inv_mem_centerSubalgebra (hum i) (hu1 i)) m

theorem exists_finset_residueIntegral (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) {M : ℕ} (z : Fin M → Ω) (hz : Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions.IsGaussTuple (normValuation Ω) K z)
    (hL : L = K ⊔ adjoin k (Set.range z)) (C : ValuationChart (normValuation Ω) K) (hC : C.IsCenterOfFiniteType κ) (hQ : ∀ f : L, (f : Ω) ∈ C.R → Qb f ∈ R₁.R)
    (hx : ∀ i (f : L), (f : Ω) = C.x i → R₁.IsMonomial (Qb f)) (hzm : ∀ i (f : L), (f : Ω) = z i → R₁.IsMonomial (Qb f)) :
    ∃ H : Finset L, ∀ ϑ : L →ₐ[k] Ω, (∀ f ∈ H, ‖ϑ f‖ = ‖Qb f‖) → (∀ f : L, (f : Ω) ∈ C.R → ‖ϑ f - f‖ < 1) →
      (∀ i (f : L), (f : Ω) = C.x i → ‖ϑ f / f - 1‖ < 1) → (∀ i (f : L), (f : Ω) = z i → ϑ f = f) →
      (∀ f, ϑ f ∈ closure (L : Set Ω)) →
      Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.ResidueIntegral (normValuation Ω) ϑ.fieldRange (centerSubalgebra (normValuation Ω) (Algebra.adjoin k ((fun f => ϑ f) '' groundUnionSet κ H₀))) := by
  classical
  have hle : K ≤ L := hL ▸ le_sup_left
  have hzL : ∀ i, z i ∈ L := fun i => hL ▸ (le_sup_right : adjoin k (Set.range z) ≤ _) (subset_adjoin k _ ⟨i, rfl⟩)
  let e : Fin C.r ⊕ Fin M → L := Sum.elim (fun i => ⟨C.x i, hle (C.mem_of_mem_centerRing (C.x_mem i).1)⟩) fun i => ⟨z i, hzL i⟩
  obtain ⟨H1, h1⟩ := exists_finset_mem_centerSubalgebra_of_centerRing Qb R₁ H₀ hG hle C hC hQ
  obtain ⟨H2, h2⟩ := exists_finset_monomial_mem_centerSubalgebra Qb R₁ H₀ hG hk e (by rintro (i | i); exacts [hx i _ rfl, hzm i _ rfl])
  refine ⟨H₀ ∪ H1 ∪ H2, fun ϑ hK hn hu hv hcl => ?_⟩
  set R := centerSubalgebra (normValuation Ω) (Algebra.adjoin k ((fun f => ϑ f) '' groundUnionSet κ H₀))
  have hκC : ∀ c ∈ κ, c ∈ C.R := by
    obtain ⟨B, hB, hCB⟩ := hC
    exact fun c hc => by rw [← SetLike.mem_coe, hCB]; exact le_centerSubalgebra B (hB.ground_subset c hc)
  have hR : ∀ f ∈ R, normValuation Ω f ≤ 1 := centerSubalgebra_le_one (by
    rw [← AlgHom.map_adjoin]; rintro _ ⟨f, hf, rfl⟩
    refine (norm_le_one_on_adjoin_groundUnionSet hk ϑ (fun f hf => ?_) (fun c hc => ?_) f hf : ‖ϑ f‖₊ ≤ 1)
    · rw [hK f (by simp [hf])]; exact (R₁.valuation_le_one (mem_centerRing_of_mem_adjoin Qb R₁ H₀ hG (Algebra.subset_adjoin (Or.inr hf))) : ‖Qb f‖₊ ≤ 1)
    · rw [← sub_add_cancel (ϑ c) c]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hn c (hκC _ hc)).le (C.valuation_le_one (hκC _ hc) : ‖(c : Ω)‖₊ ≤ 1)))
  have hi : ∀ f ∈ R, normValuation Ω f = 1 → f⁻¹ ∈ R := fun f hf h => inv_mem_centerSubalgebra hf h
  have hCR := h1 ϑ (fun f hf => hK f (by simp [hf])) fun f hf h => norm_eq_one_of_norm_sub_lt_one h (hn f hf)
  have hKi : ∀ f ∈ K, normValuation Ω f ≤ 1 → Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions.IsResidueIntegral (normValuation Ω) R f := fun f hf h => ⟨h,
    CenterLocalizationPSpan.isResidueIntegralOfTower Ω (normValuation Ω) K K R.toSubring C.R.toSubring hR (fun f hf => C.valuation_le_one hf)
      (fun a ha ε hε => ⟨a, ha, by simpa using hε⟩) C.res_int (fun τ hτ => Or.inl ⟨ϑ ⟨τ, hle (C.mem_of_mem_centerRing hτ)⟩, hCR _ hτ, by
        have := hn ⟨τ, hle (C.mem_of_mem_centerRing hτ)⟩ hτ
        rw [norm_sub_rev] at this; exact this⟩) f hf h⟩
  have hLi : Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.ResidueIntegral (normValuation Ω) L R := residueIntegral_sup_adjoin_of_isGaussTuple hz hL hR hi fun h hh β h1 => by
    have h0 : h ≠ 0 := by rintro rfl; simp at h1
    obtain ⟨n, hn0, α, hα⟩ := monomialValuesSpan_monomialCoords_of_algebraMap_mem_bot hk C h hh h0
    have hm0 : laurentMonomial C.x α ≠ 0 := laurentMonomial_ne_zero C.monomialCoords_ne_zero α
    refine IsResidueIntegral.of_pow hR hi hn0 ?_
    have e1 : (h * laurentMonomial z β) ^ n = (h ^ n / laurentMonomial C.x α) * (laurentMonomial C.x α * laurentMonomial z ((n : ℤ) • β)) := by
      rw [laurentMonomial_zsmul, zpow_natCast, mul_pow]; field_simp
    have hw1 : normValuation Ω (h ^ n / laurentMonomial C.x α) = 1 := by
      rw [map_div₀, map_pow, hα, div_self ((Valuation.ne_zero_iff _).2 hm0)]
    have hw2 : ‖laurentMonomial C.x α * laurentMonomial z ((n : ℤ) • β)‖ = 1 := by
      have := congrArg (normValuation Ω) e1
      rw [map_pow, h1, one_pow, map_mul, hw1, one_mul] at this
      exact congrArg NNReal.toReal this.symm
    rw [e1]
    refine IsResidueIntegral.mul hR hi (hKi _ (div_mem (pow_mem hh n) (prod_mem fun i _ => zpow_mem (C.mem_of_mem_centerRing (C.x_mem i).1) _)) hw1.le) ?_
    set m := laurentMonomial C.x α * laurentMonomial z ((n : ℤ) • β)
    have e2 : ∏ i, ϑ (e i) ^ Sum.elim α ((n : ℤ) • β) i = m * ∏ i, (ϑ (e (.inl i)) / C.x i) ^ α i := by
      rw [Fintype.prod_sum_type, mul_right_comm]
      congr 1
      · rw [laurentMonomial, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun i _ => by
          rw [← mul_zpow, mul_div_cancel₀ _ (C.monomialCoords_ne_zero i)]; rfl
      · exact Finset.prod_congr rfl fun i _ => by rw [hv i (e (.inr i)) rfl]; rfl
    have hnear := norm_prod_zpow_sub_one_lt_one (fun i => hu i (e (.inl i)) rfl) α
    have hd : ‖∏ i, ϑ (e i) ^ Sum.elim α ((n : ℤ) • β) i - m‖ < 1 := by
      rw [e2, ← mul_sub_one, norm_mul, hw2, one_mul]; exact hnear
    have := IsResidueIntegral.add hR hi (IsResidueIntegral.of_mem hR (h2 ϑ (fun f hf => hK f (by simp [hf])) _ (norm_eq_one_of_norm_sub_lt_one hw2 hd)))
      (IsResidueIntegral.of_lt_one (R := R) (f := m - ∏ i, ϑ (e i) ^ Sum.elim α ((n : ℤ) • β) i) (by rw [norm_sub_rev] at hd; exact hd))
    rwa [add_sub_cancel] at this
  refine CenterLocalizationPSpan.isResidueIntegralOfTower Ω (normValuation Ω) ϑ.fieldRange L R.toSubring R.toSubring hR hR ?_ hLi fun τ hτ => Or.inl ⟨τ, hτ, by simp⟩
  rintro _ ⟨f, rfl⟩ ε hε
  obtain ⟨b, hb, hd⟩ := Metric.mem_closure_iff.1 (hcl f) ε hε
  exact ⟨b, hb, by rw [dist_eq_norm] at hd; exact hd⟩

end Desingularization.LogResolution.PushedBall.GroundAdjunction

end PrincipalUnits

end PrincipalUnits

open IntermediateField Filter Topology
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.GroundAdjunction
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] {κ : Subfield Ω}

theorem isPresentedFunction_eq_zero_of_isThick [CompleteSpace Ω] [IsAlgClosed Ω] (p : ℕ) [Fact p.Prime] [CharP Ω p]
    (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) {E E' : IntermediateField k Ω} (Ψ : E →ₐ[k] Ω)
    (h1 : ∀ x, Ψ x ∈ E') (h2 : ∀ y ∈ E', ∃ x, Ψ x = y) (C : ValuationChart (normValuation Ω) E') (A : Subalgebra k Ω)
    (hA : ∀ x, x ∈ A ↔ ∃ h : x ∈ E, Ψ ⟨x, h⟩ ∈ C.R) (hA1 : ∀ x ∈ A, ‖x‖ ≤ 1) (hT : Desingularization.LogResolution.ThickLocalUniformization.IsThick p (Desingularization.restrict (normValuation Ω) E))
    (hκ : IsFFiniteSubfield κ) (hκA : ∀ c ∈ κ, c ∈ A) (F : (A →+* Ω) → Ω) (hF : IsPresentedFunction (groundSubalgebra κ A) (RelativeHenselization.normLtOneIdeal A) F)
    (h0 : F (A.val : A →+* Ω) = 0) (χ : A →+* Ω) (hχ : Desingularization.HenselianFunctions.IsAdmissible (RelativeHenselization.normLtOneIdeal A) χ) : F χ = 0 := by
  classical
  haveI : CharP E p := (RingHom.charP_iff_charP E.val.toRingHom p).2 inferInstance
  let R : Subring E := C.R.toSubring.comap (Ψ : E →+* Ω)
  have hRA : R.map (E.val : E →+* Ω) = A.toSubring := by
    ext x
    exact ⟨by rintro ⟨y, hy, rfl⟩; exact (hA _).2 ⟨y.2, hy⟩, fun hx => by
      obtain ⟨h, hx'⟩ := (hA x).1 hx; exact ⟨⟨x, h⟩, hx', rfl⟩⟩
  choose t ht using fun i : Fin (C.r + C.c + C.s) => h2 _ (C.mem_of_mem_centerRing (C.coords_mem (finIdxEquiv C i)))
  have hsum : ∀ a : (Fin (C.r + C.c + C.s) → Fin p) → E, Ψ (∑ I, (∏ i, t i ^ (I i : ℕ)) * a I ^ p) =
      ∑ I, (∏ i, C.coords (finIdxEquiv C i) ^ (I i : ℕ)) * Ψ (a I) ^ p := fun a => by simp [map_sum, map_prod, ht]
  let ε : R ≃+* C.R := RingEquiv.ofBijective (((Ψ : E →+* Ω).comp R.subtype).codRestrict C.R.toSubring fun x => x.2)
    ⟨fun x y h => Subtype.ext (Ψ.toRingHom.injective (congrArg Subtype.val h)), fun y => by
      obtain ⟨x, hx⟩ := h2 y (C.mem_of_mem_centerRing y.2)
      exact ⟨⟨x, show Ψ x ∈ C.R from hx ▸ y.2⟩, Subtype.ext hx⟩⟩
  have hTR : IsThickPBasisRing p (Desingularization.restrict (normValuation Ω) E) R t := by
    refine ⟨hT, fun f => ?_, fun f hf => ?_, fun i => show Ψ (t i) ∈ C.R from ht i ▸ C.coords_mem _,
      fun f hf => (hA1 _ ((hA _).2 ⟨f.2, hf⟩) : ‖(f : Ω)‖₊ ≤ 1), ?_⟩
    · obtain ⟨a, e, hu⟩ := isPBasis_comp_equiv (finIdxEquiv C) (isPBasis_coordInField (p := p) C) ⟨Ψ f, h1 f⟩
      choose b hb using fun I => h2 _ (a I).2
      have hc : ∀ a : (Fin (C.r + C.c + C.s) → Fin p) → E', ((∑ I, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p (coordInField C ∘ finIdxEquiv C) I * a I ^ p : E') : Ω) =
          ∑ I, (∏ i, C.coords (finIdxEquiv C i) ^ (I i : ℕ)) * (a I : Ω) ^ p := fun a => by simp [Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial, coordInField]
      refine ⟨b, Ψ.toRingHom.injective ?_, fun b' hb' => ?_⟩
      · refine Eq.trans ?_ (hsum b).symm
        simp only [hb]; rw [← hc, ← e]; rfl
      · have := hu (fun I => ⟨Ψ (b' I), h1 _⟩) (Subtype.ext (by rw [hc]; show Ψ f = _; rw [hb', hsum]))
        funext I
        exact Ψ.toRingHom.injective ((congrArg Subtype.val (congrFun this I)).trans (hb I).symm)
    · obtain ⟨a, e⟩ := (isPBasis_comp_equiv (finIdxEquiv C) (isPBasis_coordInRing (p := p) C hk) ⟨Ψ f, hf⟩).exists
      choose b hb using fun I => h2 _ (C.mem_of_mem_centerRing (a I).2)
      refine ⟨b, fun I => show Ψ (b I) ∈ C.R from hb I ▸ (a I).2, Ψ.toRingHom.injective ?_⟩
      refine Eq.trans ?_ (hsum b).symm
      simp only [hb]
      have := congrArg Subtype.val e
      simpa [Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial, coordInRing] using this
    · haveI := C.isNoetherianRing_centerRing hk
      exact isNoetherianRing_of_ringEquiv _ ε.symm
  have h : κ.toSubring ≤ A.toSubring := hκA
  have key : ∀ S : Subring Ω, R.map (E.val : E →+* Ω) = S → ∀ h : κ.toSubring ≤ S, IdentityPrinciple κ S h := by
    rintro _ rfl h
    exact identityPrinciple_of_isThickPBasisRing p _ R t hTR _ (fun _ => rfl) κ h
  exact (RelativeHenselization.identityPrinciple_iff_forall_isPresentedFunction hκ h).1 (key _ hRA h) F hF h0 χ hχ

theorem norm_sub_le_of_le_on_generators {B : Subalgebra k Ω} {N : ℕ} {a : Fin N → Ω} (P : centerSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin k (Set.range a)) →ₐ[k] Ω)
    (h1 : ∀ f : centerSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin k (Set.range a)), ‖(f : Ω)‖ ≤ 1) (hP : ∀ f, ‖P f - f‖ < 1) {θ : ℝ} (hθ : 0 ≤ θ)
    (hB : ∀ f : centerSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin k (Set.range a)), (f : Ω) ∈ B → ‖P f - f‖ ≤ θ)
    (ha : ∀ i (f : centerSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin k (Set.range a))), (f : Ω) = a i → ‖P f - f‖ ≤ θ) (f) : ‖P f - f‖ ≤ θ := by
  have hP1 : ∀ f, ‖P f‖ ≤ 1 := fun f => by
    rw [← sub_add_cancel (P f) f]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hP f).le (h1 f))
  let T : Subalgebra k (centerSubalgebra (normValuation Ω) (B ⊔ Algebra.adjoin k (Set.range a))) :=
    { carrier := {f | ‖P f - f‖ ≤ θ}
      mul_mem' := fun {x y} hx hy => by
        show ‖P (x * y) - (x * y : Ω)‖ ≤ θ
        rw [map_mul, show P x * P y - (x * y : Ω) = P x * (P y - y) + (P x - x) * y by ring]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_) <;> rw [norm_mul]
        · exact (mul_le_of_le_one_left (norm_nonneg _) (hP1 x)).trans hy
        · exact (mul_le_of_le_one_right (norm_nonneg _) (h1 y)).trans hx
      add_mem' := fun {x y} hx hy => by
        show ‖P (x + y) - (x + y : Ω)‖ ≤ θ
        rw [map_add, show P x + P y - (x + y : Ω) = (P x - x) + (P y - y) by ring]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)
      algebraMap_mem' := fun c => by
        show ‖P (algebraMap k _ c) - algebraMap k Ω c‖ ≤ θ
        rw [AlgHom.commutes, sub_self, norm_zero]; exact hθ }
  have hle : B ⊔ Algebra.adjoin k (Set.range a) ≤ T.map (Subalgebra.val _) := by
    refine sup_le (fun x hx => ⟨⟨x, le_centerSubalgebra _ ((le_sup_left : B ≤ _) hx)⟩, hB _ hx, rfl⟩) (Algebra.adjoin_le ?_)
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨a i, le_centerSubalgebra _ ((le_sup_right : Algebra.adjoin k _ ≤ _) (Algebra.subset_adjoin ⟨i, rfl⟩))⟩, ha i _ rfl, rfl⟩
  obtain ⟨g, hg, h, hh, hw, e⟩ := f.2
  obtain ⟨g', hg', rfl⟩ := hle hg
  obtain ⟨h', hh', rfl⟩ := hle hh
  have hn : ‖(h' : Ω)‖ = 1 := congrArg NNReal.toReal hw
  have h0 : (h' : Ω) ≠ 0 := fun h => by rw [h, norm_zero] at hn; exact zero_ne_one hn
  have hPn : ‖P h'‖ = 1 := norm_eq_one_of_norm_sub_lt_one hn (hP h')
  have e2 : f * h' = g' := Subtype.ext (by show (f : Ω) * h' = g'; rw [e]; exact div_mul_cancel₀ _ h0)
  have e3 : (P f - f) * P h' = (P g' - g') + -((f : Ω) * (P h' - h')) := by
    rw [← e2, map_mul]; push_cast; ring
  have := congrArg norm e3
  rw [norm_mul, hPn, mul_one] at this
  rw [this]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hg' ?_)
  rw [norm_neg, norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (h1 f)).trans hh'

theorem exists_finset_norm_lt_one_preserved (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) {L : IntermediateField k Ω} (φ : L →ₐ[k] Ω) (H₀ : Finset L)
    (hB : ∀ y ∈ Algebra.adjoin k (groundUnionSet κ H₀), ‖φ y‖ ≤ 1) :
    ∃ H : Finset L, ∀ ϑ : L →ₐ[k] Ω, (∀ h ∈ H, ‖ϑ h‖ = ‖φ h‖) → (∀ y ∈ Algebra.adjoin k (groundUnionSet κ H₀), ‖ϑ y‖ ≤ 1) →
      ∀ y ∈ Algebra.adjoin k (groundUnionSet κ H₀), ‖φ y‖ < 1 → ‖ϑ y‖ < 1 := by
  classical
  let idl : ∀ ψ : L →ₐ[k] Ω, (∀ y ∈ Algebra.adjoin k (groundUnionSet κ H₀), ‖ψ y‖ ≤ 1) → Ideal (groundAdjoin κ H₀) := fun ψ hψ =>
    { carrier := {x | ‖ψ (x : L)‖ < 1}
      add_mem' := fun {x y} hx hy => by
        show ‖ψ ((x : L) + y)‖ < 1
        rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hx hy)
      zero_mem' := by simp
      smul_mem' := fun c x hx => by
        show ‖ψ ((c : L) * x)‖ < 1
        rw [map_mul, norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hψ _ ((mem_groundAdjoin_iff hk H₀ _).1 c.2))).trans_lt hx }
  haveI : Algebra.FiniteType _ (groundAdjoin κ H₀) := (Subalgebra.fg_iff_finiteType _).1 ⟨H₀, rfl⟩
  haveI : IsNoetherianRing (groundAdjoin κ H₀) := Algebra.FiniteType.isNoetherianRing (κ.comap (L.val : L →+* Ω)) _
  obtain ⟨G, hG⟩ := (IsNoetherian.noetherian (idl φ hB) : (idl φ hB).FG)
  refine ⟨G.image Subtype.val, fun ϑ hϑ h1 y hy hy1 => ?_⟩
  have hle : idl φ hB ≤ idl ϑ h1 := by
    rw [← hG]; refine Submodule.span_le.2 fun x hx => ?_
    have hx' : x ∈ idl φ hB := hG ▸ Submodule.subset_span hx
    show ‖ϑ (x : L)‖ < 1
    rw [hϑ _ (Finset.mem_image_of_mem _ hx)]; exact hx'
  exact hle (x := ⟨y, (mem_groundAdjoin_iff hk H₀ y).2 hy⟩) hy1

theorem apply_mem_closure_of_isPresentedFunctionWithResidue [CompleteSpace Ω] [IsAlgClosed Ω] {A : Type u} [CommRing A] [IsNoetherianRing A] {g : Subring A} (hg : IsGround g)
    {I : Ideal A} {F : (A →+* Ω) → Ω} {a : A} (hF : IsPresentedFunctionWithResidue g I F a) (π : A →+* Ω) (hπ : Desingularization.HenselianFunctions.IsAdmissible I π) (E : Set Ω)
    (hE : ∀ x, π x ∈ E) : F π ∈ closure E := by
  letI : Field g := hg.1.toField
  obtain ⟨s, hs⟩ := LocalHenselization.exists_seq_tendsto_of_isHenselFunction (κ := g) ⟨a, (IsPresentedFunction.iff_overGroundField_of_isGround hg).1 hF⟩
  exact mem_closure_of_tendsto (hs π hπ) (Eventually.of_forall fun n => hE _)

end Desingularization.LogResolution.PushedBall.GroundAdjunction
