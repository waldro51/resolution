module

public import Desingularization.LogResolution.ThickLocalUniformization.LocalUniformizationDefs
public import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisFractionRing
public import Desingularization.LogResolution.FFiniteResolution.PBasis.SmallValuationOfResidueLift
public import Mathlib.Algebra.CharP.IntermediateField
public import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisLiftUniqueness
public import Desingularization.LogResolution.FFiniteResolution.PBasis.RegularLocalFormCoefficients
public import Desingularization.RegularLocalRing.IntegrallyClosedOfQuotient
public import Desingularization.LogResolution.FunctionFieldModels.FunctionFieldModelProperties
public import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

@[expose] public section

section ChartRingCoordinates

open IntermediateField
open scoped NNReal
universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.ChartProperties
open Desingularization.LogResolution.ValuationCenters Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness

section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem isUnit_iff_valuation_eq_one (R : Subalgebra k Ω) (h1 : ∀ f ∈ R, w f ≤ 1) (h2 : ∀ f ∈ R, w f = 1 → f⁻¹ ∈ R) (f : R) :
    IsUnit f ↔ w (f : Ω) = 1 := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := isUnit_iff_exists_inv.1 h
    have e : w (f : Ω) * w (g : Ω) = 1 := by
      rw [← map_mul]
      have : (f : Ω) * g = 1 := congrArg Subtype.val hg
      rw [this, map_one]
    refine le_antisymm (h1 _ f.2) ?_
    calc (1 : ℝ≥0) = w (f : Ω) * w (g : Ω) := e.symm
      _ ≤ w (f : Ω) * 1 := by gcongr; exact h1 _ g.2
      _ = _ := mul_one _
  · intro h
    have h0 : (f : Ω) ≠ 0 := fun h0 => by rw [h0, map_zero] at h; exact zero_ne_one h
    exact isUnit_iff_exists_inv.2 ⟨⟨(f : Ω)⁻¹, h2 _ f.2 h⟩, Subtype.ext (mul_inv_cancel₀ h0)⟩

theorem isLocalRing_of_valuation_le_one (R : Subalgebra k Ω) (h1 : ∀ f ∈ R, w f ≤ 1) (h2 : ∀ f ∈ R, w f = 1 → f⁻¹ ∈ R) :
    IsLocalRing R := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  rw [isUnit_iff_valuation_eq_one R h1 h2, isUnit_iff_valuation_eq_one R h1 h2]
  rcases lt_or_eq_of_le (h1 _ a.2) with h | h
  · right
    exact Valuation.map_one_sub_of_lt w h
  · exact Or.inl h

theorem mem_maximalIdeal_iff_valuation_lt_one (R : Subalgebra k Ω) (h1 : ∀ f ∈ R, w f ≤ 1) (h2 : ∀ f ∈ R, w f = 1 → f⁻¹ ∈ R)
    [IsLocalRing R] (f : R) : f ∈ IsLocalRing.maximalIdeal R ↔ w (f : Ω) < 1 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_valuation_eq_one R h1 h2]
  exact ⟨fun h => lt_of_le_of_ne (h1 _ f.2) h, fun h => ne_of_lt h⟩

theorem mem_adjoin_union_iff_mem_adjoin (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) (κ : Subfield Ω) (S : Set Ω) {f : Ω} :
    f ∈ Algebra.adjoin k ((κ : Set Ω) ∪ S) ↔ f ∈ Algebra.adjoin κ S := by
  constructor
  · intro hf
    induction hf using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | hx
      · exact (Algebra.adjoin κ S).algebraMap_mem ⟨x, hx⟩
      · exact Algebra.subset_adjoin hx
    | algebraMap c => exact (Algebra.adjoin κ S).algebraMap_mem ⟨_, (bot_le : (⊥ : Subfield Ω) ≤ κ) (hk c)⟩
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  · intro hf
    induction hf using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin (Or.inr hx)
    | algebraMap c => exact Algebra.subset_adjoin (Or.inl c.2)
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy

variable {p : ℕ} [Fact p.Prime] [CharP Ω p]

instance instCharPSubalgebra (R : Subalgebra k Ω) : CharP R p := RingHom.charP (R.val : R →+* Ω) Subtype.val_injective p

theorem ringExpChar_eq : ringExpChar Ω = p := ringExpChar.eq Ω p

theorem frobenius_finite_of_isAffineModel {κ : Subfield Ω} {K : IntermediateField k Ω} {A : Subalgebra k Ω} (h : IsAffineModel κ w K A) :
    (frobenius κ p).Finite := by
  obtain ⟨_, hF⟩ := h.1.2.1
  have e := ringExpChar_eq (Ω := Ω) (p := p)
  convert hF using 2
  exact e.symm

variable {K : IntermediateField k Ω} (C : Chart w K)

theorem isLocalRing_chart_ring : IsLocalRing C.R := isLocalRing_of_valuation_le_one C.R (fun _ hf => C.valuation_le_one hf) (fun _ hf h => C.inv_mem hf h)

theorem mem_maximalIdeal_chart_ring_iff (f : C.R) : letI := isLocalRing_chart_ring C; f ∈ IsLocalRing.maximalIdeal C.R ↔ w (f : Ω) < 1 :=
  letI := isLocalRing_chart_ring C
  mem_maximalIdeal_iff_valuation_lt_one C.R (fun _ hf => C.valuation_le_one hf) (fun _ hf h => C.inv_mem hf h) f

theorem isFrobeniusFinite_chart_ring (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) : IsFrobeniusFinite p C.R := by
  classical
  obtain ⟨κ, B, hB, hR⟩ := C.exists_isAffineModel
  have hBR : B ≤ C.R := by rw [hR]; exact le_centerSubalgebra B
  obtain ⟨S, hS⟩ := hB.exists_finset_eq_adjoin
  let ι : κ →+* C.R := κ.subtype.codRestrict C.R.toSubring fun c => hBR (hB.ground_mem c c.2)
  letI : Algebra κ C.R := ι.toAlgebra
  have hSR : ∀ s ∈ S, s ∈ C.R := fun s hs => hBR (hS ▸ Algebra.subset_adjoin (Or.inr hs))
  let σ : Finset C.R := S.attach.image fun s => ⟨s.1, hSR s.1 s.2⟩
  have key : ∀ f (hf : f ∈ Algebra.adjoin κ (S : Set Ω)), ∃ g ∈ Algebra.adjoin κ (σ : Set C.R), (g : Ω) = f := by
    intro f hf
    induction hf using Algebra.adjoin_induction with
    | mem x hx => exact ⟨⟨x, hSR x hx⟩, Algebra.subset_adjoin (by
        simp only [σ, Finset.coe_image, Set.mem_image]; exact ⟨⟨x, hx⟩, by simp, rfl⟩), rfl⟩
    | algebraMap c => exact ⟨algebraMap κ C.R c, Subalgebra.algebraMap_mem _ c, rfl⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      exact ⟨a + b, add_mem ha hb, rfl⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      exact ⟨a * b, mul_mem ha hb, rfl⟩
  have : Algebra.EssFiniteType κ C.R := by
    refine (Algebra.essFiniteType_iff κ C.R).mpr ⟨σ, fun z => ?_⟩
    have hz : (z : Ω) ∈ centerSubalgebra w B := by rw [← hR]; exact z.2
    obtain ⟨g, hg, h, hh, hh1, hz'⟩ := mem_centerSubalgebra.1 hz
    rw [hS, mem_adjoin_union_iff_mem_adjoin hk] at hg hh
    obtain ⟨g', hg', rfl⟩ := key g hg
    obtain ⟨h', hh', rfl⟩ := key h hh
    have h0 : (h' : Ω) ≠ 0 := fun h0 => by rw [h0, map_zero] at hh1; exact zero_ne_one hh1
    refine ⟨h', hh', (isUnit_iff_valuation_eq_one C.R (fun _ hf => C.valuation_le_one hf) (fun _ hf h => C.inv_mem hf h) h').2 hh1, ?_⟩
    have : z * h' = g' := Subtype.ext (by show (z : Ω) * h' = g'; rw [hz', div_mul_cancel₀ _ h0])
    rw [this]
    exact hg'
  exact Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.FrobeniusFiniteEssFiniteType.frobenius_finite_of_essFiniteType κ C.R (frobenius_finite_of_isAffineModel hB)

def coordInRing (i : C.CoordinateIndex) : C.R := ⟨C.coordinates i, C.coordinates_mem i⟩

def paramInRing (j : Fin (C.r + C.c)) : C.R := ⟨C.params (finSumFinEquiv.symm j), (C.params_mem_and_valuation_lt_one _).1⟩

def paramIndex : Fin C.r ⊕ Fin C.c → C.CoordinateIndex := Sum.elim Sum.inl (fun j => Sum.inr (Sum.inl j))

theorem paramIndex_injective : Function.Injective (paramIndex C) := by
  rintro (a | a) (b | b) h <;> simp [paramIndex] at h ⊢ <;> exact h

theorem params_eq_coordinates_paramIndex (j : Fin C.r ⊕ Fin C.c) : C.params j = C.coordinates (paramIndex C j) := by rcases j with a | a <;> rfl

theorem span_paramInRing : letI := isLocalRing_chart_ring C; Ideal.span (Set.range (paramInRing C)) = IsLocalRing.maximalIdeal C.R := by
  letI := isLocalRing_chart_ring C
  have hz : ∀ i, C.params i ∈ C.R := fun i => (C.params_mem_and_valuation_lt_one i).1
  have hr : Set.range (paramInRing C) = Set.range fun i => (⟨C.params i, hz i⟩ : C.R) :=
    (finSumFinEquiv.symm.surjective.range_comp fun i => (⟨C.params i, hz i⟩ : C.R))
  rw [hr]
  ext f
  rw [mem_maximalIdeal_chart_ring_iff]
  exact ⟨fun h => ((memIdealSpan_iff_mem_span hz f).2 h).valuation_lt_one (fun _ hf => C.valuation_le_one hf) fun i => (C.params_mem_and_valuation_lt_one i).2,
    fun h => (memIdealSpan_iff_mem_span hz f).1 (C.memIdealSpan_params f.2 h)⟩

theorem coe_sum_pMonomial_mul_pow {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → C.R) (a : (ι → Fin p) → C.R) :
    ((∑ I, pMonomial p t I * a I ^ p : C.R) : Ω) = ∑ I, pMonomial p (fun i => (t i : Ω)) I * (a I : Ω) ^ p := by
  simp [pMonomial]

theorem exists_sum_pMonomial_coordInRing (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) (f : C.R) :
    ∃ a : (C.CoordinateIndex → Fin p) → C.R, f = ∑ I, pMonomial p (coordInRing C) I * a I ^ p := by
  letI := isLocalRing_chart_ring C
  let W : Fin C.s → C.R := fun l => ⟨C.W l, C.W_mem l⟩
  have hRS : ResiduePIndependence.IsResiduePSpanning p W := by
    intro f
    have h := C.res_pb f f.2
    rw [ringExpChar_eq (Ω := Ω) (p := p)] at h
    obtain ⟨g, hg, h⟩ := h
    refine ⟨fun I => ⟨g I, hg I⟩, ?_⟩
    rw [mem_maximalIdeal_chart_ring_iff, Subalgebra.coe_sub, coe_sum_pMonomial_mul_pow]
    exact h
  have hsp := ResiduePIndependence.exists_eq_sum_pMonomial_of_sub_mem_span_pow (isFrobeniusFinite_chart_ring C hk) (Sum.elim (paramInRing C) W) (paramInRing C)
    (fun j => span_paramInRing C ▸ Ideal.subset_span ⟨j, rfl⟩) (ResiduePIndependence.exists_sub_sum_pMonomial_sum_elim_mem_span_pow _ C.R (paramInRing C) (span_paramInRing C) W hRS)
  let e : C.CoordinateIndex ≃ Fin (C.r + C.c) ⊕ Fin C.s :=
    (Equiv.sumAssoc _ _ _).symm.trans (Equiv.sumCongr finSumFinEquiv (Equiv.refl _))
  have he : coordInRing C = Sum.elim (paramInRing C) W ∘ e := by
    funext i
    rcases i with i | i | i <;> apply Subtype.ext <;> simp [e, coordInRing, paramInRing, W, Chart.coordinates, Chart.params]
  have hsp0 : ∀ f : C.R, ∃ a : (Fin (C.r + C.c) ⊕ Fin C.s → Fin p) → C.R,
      f - ∑ I, pMonomial p (Sum.elim (paramInRing C) W) I * a I ^ p ∈ (⊥ : Ideal C.R) := fun f => by
    obtain ⟨a, ha⟩ := hsp f
    exact ⟨a, by rw [← ha, sub_self]; exact zero_mem _⟩
  obtain ⟨a, ha⟩ := ResiduePIndependence.exists_sub_sum_pMonomial_comp_equiv_mem e hsp0 f
  exact ⟨a, by rw [he]; exact sub_eq_zero.mp ((Submodule.mem_bot _).mp ha)⟩

theorem existsUnique_sum_pMonomial_coordinates (f : Ω) (hf : f ∈ K) : ∃! a : (C.CoordinateIndex → Fin p) → Ω, (∀ I, a I ∈ K) ∧ f = ∑ I, pMonomial p C.coordinates I * a I ^ p := by
  have h := C.pb f hf
  rw [ringExpChar_eq (Ω := Ω) (p := p)] at h
  exact h

def coordInField (i : C.CoordinateIndex) : K := ⟨C.coordinates i, C.mem_field_of_mem_ring (C.coordinates_mem i)⟩

theorem isPBasis_coordInField : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p (coordInField C) := by
  have hc : ∀ a : (C.CoordinateIndex → Fin p) → K, ((∑ I, pMonomial p (coordInField C) I * a I ^ p : K) : Ω) =
      ∑ I, pMonomial p C.coordinates I * (a I : Ω) ^ p := fun a => by simp [pMonomial, coordInField]
  intro f
  obtain ⟨a, ⟨ha, hf⟩, hu⟩ := existsUnique_sum_pMonomial_coordinates (p := p) C f f.2
  refine ⟨fun I => ⟨a I, ha I⟩, Subtype.ext (by rw [hc]; exact hf), fun b hb => ?_⟩
  have := hu (fun I => (b I : Ω)) ⟨fun I => (b I).2, by rw [← hc, ← hb]⟩
  funext I
  exact Subtype.ext (congrFun this I)

theorem isPBasis_coordInRing (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p (coordInRing C) := by
  refine ResiduePIndependence.isPBasis_of_isPIndependent_of_forall_exists_sum _ (fun a ha I => ?_) (exists_sum_pMonomial_coordInRing C hk)
  have h0 : (0 : Ω) = ∑ I, pMonomial p C.coordinates I * (a I : Ω) ^ p := by
    have := congrArg Subtype.val ha
    rw [coe_sum_pMonomial_mul_pow] at this
    exact this.symm
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have := (existsUnique_sum_pMonomial_coordinates (p := p) C 0 K.zero_mem).unique (y₁ := fun I => (a I : Ω)) (y₂ := fun _ => 0)
    ⟨fun I => C.mem_field_of_mem_ring (a I).2, h0⟩ ⟨fun _ => K.zero_mem, by simp [zero_pow hp0]⟩
  exact Subtype.ext (congrFun this I)

theorem pSpansWithin_ring_coordinates (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) : PSpansWithin p (C.R : Set Ω) C.coordinates := fun f hf => by
  obtain ⟨a, ha⟩ := exists_sum_pMonomial_coordInRing (p := p) C hk ⟨f, hf⟩
  refine ⟨fun I => a I, fun I => (a I).2, ?_⟩
  have := congrArg Subtype.val ha
  rwa [coe_sum_pMonomial_mul_pow] at this

def finIndexEquiv : Fin (C.r + C.c + C.s) ≃ C.CoordinateIndex :=
  (finSumFinEquiv.symm.trans (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _))).trans (Equiv.sumAssoc _ _ _)

theorem isPBasis_comp_equiv {R : Type u} [CommRing R] [CharP R p] {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    (e : ι ≃ ι') {t : ι' → R} (ht : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p t) : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPBasis p (t ∘ e) := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hi : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPIndependent p t := fun a ha I =>
    congrFun ((ht 0).unique (y₁ := a) (y₂ := fun _ => 0) ha.symm (by simp [zero_pow hp0])) I
  refine ResiduePIndependence.isPBasis_of_isPIndependent_of_forall_exists_sum _ (ResiduePIndependence.isPIndependent_comp_equiv e hi) fun f => ?_
  obtain ⟨a, ha⟩ := ResiduePIndependence.exists_sub_sum_pMonomial_comp_equiv_mem (J := (⊥ : Ideal R)) e (fun f => by
    obtain ⟨a, ha, -⟩ := ht f
    exact ⟨a, by rw [← ha, sub_self]; exact zero_mem _⟩) f
  exact ⟨a, sub_eq_zero.mp ((Submodule.mem_bot _).mp ha)⟩
end

theorem coordinatesPSpanAndPDegree_of_charP {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} (p : ℕ) [Fact p.Prime]
    [CharP Ω p] (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) : CoordinatesPSpanAndPDegree k Ω w := by
  intro K C
  unfold HasPDegree
  rw [ringExpChar_eq (Ω := Ω) (p := p)]
  exact ⟨pSpansWithin_ring_coordinates C hk, coordInField C ∘ finIndexEquiv C, isPBasis_comp_equiv _ (isPBasis_coordInField C)⟩

end Desingularization.LogResolution.ThickLocalUniformization.ChartProperties

end ChartRingCoordinates

open IntermediateField
open scoped NNReal
universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.ChartProperties
open Desingularization.LogResolution.ValuationCenters

section
open IsLocalRing MvPowerSeries Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness
namespace ChP

private theorem krull {S : Type u} [CommRing S] [IsNoetherianRing S] [IsLocalRing S] (I : Ideal S) (g : S)
    (h : ∀ N, ∃ a ∈ I, g - a ∈ maximalIdeal S ^ N) : g ∈ I := by
  have hb := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := S ⧸ I) (maximalIdeal S) Ideal.IsPrime.ne_top'
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← Submodule.mem_bot S, ← hb, Submodule.mem_iInf]
  intro N
  obtain ⟨a, ha, hg⟩ := h N
  have e : Ideal.Quotient.mk I g = (g - a) • (1 : S ⧸ I) := by
    rw [Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_eq, map_sub, Ideal.Quotient.eq_zero_iff_mem.2 ha, sub_zero]
  rw [e]
  exact Submodule.smul_mem_smul hg Submodule.mem_top

private theorem coeff_mono {κ ι : Type*} [CommRing κ] [DecidableEq ι] (f : MvPowerSeries ι κ) (a b : ι →₀ ℕ)
    (hd : b.degree = a.degree) : coeff a (f * monomial b 1) = if b = a then constantCoeff f else 0 := by
  rw [coeff_mul_monomial]
  by_cases hab : b = a
  · subst hab; simp
  · rw [if_neg hab]
    split_ifs with hle
    · exfalso
      apply hab
      have h1 : a = b + (a - b) := (add_tsub_cancel_of_le hle).symm
      have h2 : (a - b).degree = 0 := by
        have := congrArg Finsupp.degree h1
        rw [map_add] at this; omega
      rw [Finsupp.degree_eq_zero_iff] at h2
      rw [h1, h2, add_zero]
    · rfl

private theorem core {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] [CharP R p] [IsNoetherianRing R] [IsLocalRing R]
    {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι → R) (ht : IsPBasis p t) {d : ℕ} (e : Fin d → ι)
    (he : Function.Injective e) (hm : Ideal.span (Set.range (t ∘ e)) = maximalIdeal R) (J : Fin d → Prop) :
    (Ideal.span ((t ∘ e) '' {j | J j})).IsPrime ∧ ∀ i, ¬ J i → t (e i) ∉ Ideal.span ((t ∘ e) '' {j | J j}) := by
  classical
  obtain ⟨T, ⟨hT, hT0⟩, -⟩ := PBasisComponents.existsUniqueTaylorMap (p := p) R t ht
  let a : ι → ResidueField R := fun i => if ∃ j, J j ∧ e j = i then 0 else 1
  let φ : R →+* MvPowerSeries ι (ResidueField R) :=
    (rescale a).comp ((MvPowerSeries.map (residue R)).comp T)
  have hφ0 : ∀ g, constantCoeff (φ g) = residue R g := fun g => by
    rw [← coeff_zero_eq_constantCoeff_apply]
    show coeff 0 (rescale a (MvPowerSeries.map (residue R) (T g))) = _
    rw [coeff_rescale, coeff_map, coeff_zero_eq_constantCoeff_apply, hT0]; simp
  have hum : ∀ j, t (e j) ∈ maximalIdeal R := fun j => hm ▸ Ideal.subset_span ⟨j, rfl⟩
  have hφu : ∀ j, φ (t (e j)) = if J j then 0 else X (e j) := fun j => by
    have h1 : MvPowerSeries.map (residue R) (T (t (e j))) = X (e j) := by
      rw [hT, map_add, map_X]
      have : MvPowerSeries.map (σ := ι) (residue R) (algebraMap R (MvPowerSeries ι R) (t (e j))) = 0 := by
        show MvPowerSeries.map (residue R) (C (t (e j))) = 0
        rw [map_C, (residue_eq_zero_iff _).2 (hum j), map_zero]
      rw [this, zero_add]
    show rescale a (MvPowerSeries.map (residue R) (T (t (e j)))) = _
    rw [h1]
    ext n
    rw [coeff_rescale, coeff_X]
    by_cases hn : n = Finsupp.single (e j) 1
    · subst hn
      by_cases hj : J j
      · have : a (e j) = 0 := if_pos ⟨j, hj, rfl⟩
        simp [hj, this]
      · have : a (e j) = 1 := if_neg (by rintro ⟨j', hj', h⟩; exact hj (he h ▸ hj'))
        simp [hj, this, coeff_X]
    · by_cases hj : J j <;> simp [hn, hj, coeff_X]
  set I := Ideal.span ((t ∘ e) '' {j | J j}) with hI
  have hIφ : ∀ f ∈ I, φ f = 0 := fun f hf => by
    have : I ≤ RingHom.ker φ := Ideal.span_le.2 (by
      rintro _ ⟨j, hj, rfl⟩
      show φ (t (e j)) = 0
      rw [hφu, if_pos (show J j from hj)])
    exact this hf
  have hker : ∀ f, φ f = 0 → f ∈ I := fun f hf => by
    refine krull I f fun N => ?_
    induction N with
    | zero => exact ⟨0, I.zero_mem, by simp⟩
    | succ N ih =>
      obtain ⟨b, hb, hfb⟩ := ih
      rw [← hm] at hfb
      obtain ⟨G, hG, hev⟩ := PBasisComponents.exists_isHomogeneous_eval_eq_of_mem_span_pow (t ∘ e) N _ hfb
      have hdeg : ∀ α ∈ G.support, α.degree = N := fun α hα => by
        have := hG (MvPolynomial.mem_support_iff.1 hα)
        rw [← this, Finsupp.degree_eq_weight_one]; rfl
      let mo : (Fin d →₀ ℕ) → R := fun α => ∏ j, t (e j) ^ α j
      have hsum : f - b = ∑ α ∈ G.support, G.coeff α * mo α := by
        rw [← hev, MvPolynomial.eval_eq']; rfl
      let good : (Fin d →₀ ℕ) → Prop := fun α => ∀ j, J j → α j = 0
      have hmoI : ∀ α, ¬ good α → mo α ∈ I := fun α hα => by
        simp only [good, not_forall] at hα
        obtain ⟨j, hj, h0⟩ := hα
        show ∏ j, t (e j) ^ α j ∈ I
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
        exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ (Ideal.subset_span (show t (e j) ∈ (t ∘ e) '' {j | J j} from ⟨j, hj, rfl⟩)) _ (Nat.pos_of_ne_zero h0))
      have hφmo : ∀ α, good α → φ (mo α) = monomial (α.mapDomain e) 1 := fun α hα => by
        have h1 : φ (mo α) = ∏ j, (monomial (Finsupp.single (e j) (α j)) 1 : MvPowerSeries ι (ResidueField R)) := by
          simp only [mo, map_prod, map_pow, hφu]
          refine Finset.prod_congr rfl fun j _ => ?_
          by_cases hj : J j
          · simp [hj, hα j hj]
          · rw [if_neg hj, X_pow_eq]
        have h2 : ∀ s : Finset (Fin d), ∏ j ∈ s, (monomial (Finsupp.single (e j) (α j)) 1 : MvPowerSeries ι (ResidueField R)) =
            monomial (∑ j ∈ s, Finsupp.single (e j) (α j)) 1 := fun s => by
          induction s using Finset.induction_on with
          | empty => simp
          | insert j s hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, monomial_mul_monomial, one_mul]
        rw [h1, h2, Finsupp.mapDomain, Finsupp.sum_fintype _ _ (by simp)]
      have hdm : ∀ α : Fin d →₀ ℕ, (α.mapDomain e).degree = α.degree := fun α => by
        rw [Finsupp.mapDomain, Finsupp.sum, map_sum]
        simp only [Finsupp.degree_single]
        rfl
      have hcoef : ∀ α ∈ G.support, good α → G.coeff α ∈ maximalIdeal R := fun α hα hg => by
        have h0 : φ (f - b) = 0 := by rw [map_sub, hf, hIφ b hb, sub_zero]
        have h1 := congrArg (coeff (α.mapDomain e)) h0
        rw [hsum, map_sum, map_sum, map_zero, Finset.sum_eq_single α] at h1
        · rw [map_mul, hφmo α hg, coeff_mono _ _ _ rfl, if_pos rfl, hφ0] at h1
          exact (residue_eq_zero_iff _).1 h1
        · intro β hβ hne
          by_cases hgβ : good β
          · rw [map_mul, hφmo β hgβ, coeff_mono _ _ _ (by rw [hdm, hdm, hdeg β hβ, hdeg α hα]), if_neg]
            exact fun h => hne (Finsupp.mapDomain_injective he h)
          · rw [hIφ _ (I.mul_mem_left _ (hmoI β hgβ)), map_zero]
        · intro h; exact absurd hα h
      refine ⟨b + ∑ α ∈ G.support.filter (fun α => ¬ good α), G.coeff α * mo α,
        I.add_mem hb (I.sum_mem fun α hα => I.mul_mem_left _ (hmoI α (Finset.mem_filter.1 hα).2)), ?_⟩
      have hsplit : f - (b + ∑ α ∈ G.support.filter (fun α => ¬ good α), G.coeff α * mo α) =
          ∑ α ∈ G.support.filter good, G.coeff α * mo α := by
        rw [← sub_sub, hsum, ← Finset.sum_filter_add_sum_filter_not G.support good, add_sub_cancel_right]
      rw [hsplit, pow_succ']
      refine Ideal.sum_mem _ fun α hα => ?_
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hα
      refine Ideal.mul_mem_mul (hcoef α h1 h2) ?_
      rw [← hdeg α h1, Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
      exact Ideal.prod_mem_prod fun j _ => Ideal.pow_mem_pow (hum j) _
  have : IsDomain (MvPowerSeries ι (ResidueField R)) := NoZeroDivisors.to_isDomain _
  have hIk : I = RingHom.ker φ := le_antisymm hIφ hker
  refine ⟨hIk ▸ RingHom.ker_isPrime φ, fun i hi h => ?_⟩
  have := hIφ _ h
  rw [hφu, if_neg hi] at this
  have h1 := congrArg (coeff (Finsupp.single (e i) 1)) this
  simp [coeff_X] at h1

end ChP
end

theorem le_height_of_strictChain {R : Type*} [CommRing R] (N : ℕ) (I : Fin (N + 1) → Ideal R)
    (hp : ∀ j, (I j).IsPrime) (hs : ∀ j : Fin N, I j.castSucc < I j.succ) (Q : Ideal R) [Q.IsPrime]
    (hQ : I (Fin.last N) ≤ Q) : (N : ℕ∞) ≤ Q.height := by
  let l : LTSeries (PrimeSpectrum R) :=
    { length := N, toFun := fun j => ⟨I j, hp j⟩, step := fun j => hs j }
  have h := Order.length_le_height (p := l) (x := (⟨Q, inferInstance⟩ : PrimeSpectrum R)) hQ
  rw [show Q.height = _ from PrimeSpectrum.height_eq_orderHeight ⟨Q, inferInstance⟩]
  exact h

theorem coordinateIdealsPrime_of_charP {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} (p : ℕ) [Fact p.Prime]
    [CharP Ω p] (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) : CoordinateIdealsPrime k Ω w := by
  classical
  intro K C J
  have := isLocalRing_chart_ring C
  have := C.isNoetherianRing hk
  let e : Fin (C.r + C.c) → C.CoordinateIndex := paramIndex C ∘ finSumFinEquiv.symm
  have he : Function.Injective e := (paramIndex_injective C).comp finSumFinEquiv.symm.injective
  have hu : coordInRing C ∘ e = paramInRing C := by
    funext j; apply Subtype.ext; exact (params_eq_coordinates_paramIndex C _).symm
  obtain ⟨hP, hN⟩ := ChP.core (coordInRing C) (isPBasis_coordInRing (p := p) C hk) e he (by rw [hu]; exact span_paramInRing C)
    (fun j => finSumFinEquiv.symm j ∈ J)
  have hz : ∀ j : J, C.params j ∈ C.R := fun j => (C.params_mem_and_valuation_lt_one _).1
  have hset : (coordInRing C ∘ e) '' {j | finSumFinEquiv.symm j ∈ J} = Set.range fun j : J => (⟨C.params j, hz j⟩ : C.R) := by
    rw [hu]
    ext z
    constructor
    · rintro ⟨j, hj, rfl⟩; exact ⟨⟨_, hj⟩, rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨finSumFinEquiv j.1, by simpa using j.2, Subtype.ext (by simp [paramInRing])⟩
  rw [hset] at hP hN
  have hm : ∀ f : C.R, MemIdealSpan C.R (fun j : J => C.params j) f ↔ f ∈ Ideal.span (Set.range fun j : J => (⟨C.params j, hz j⟩ : C.R)) :=
    fun f => memIdealSpan_iff_mem_span (R := C.R) (z := fun j : J => C.params j) hz f
  refine ⟨fun f hf g hg h => ?_, fun i hi h => ?_⟩
  · exact (hP.mem_or_mem ((hm (⟨f, hf⟩ * ⟨g, hg⟩)).1 h)).imp (hm ⟨f, hf⟩).2 (hm ⟨g, hg⟩).2
  · refine hN (finSumFinEquiv i) (by simpa using hi) ?_
    have h' : coordInRing C (e (finSumFinEquiv i)) = ⟨C.params i, (C.params_mem_and_valuation_lt_one i).1⟩ := Subtype.ext (by simp [e, coordInRing, params_eq_coordinates_paramIndex])
    rw [h']
    exact (hm _).1 h

theorem chartRingIsRegularLocal_of_charP {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} (p : ℕ) [Fact p.Prime]
    [CharP Ω p] (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) : ChartRingIsRegularLocal k Ω w := by
  have hC : CoordinateIdealsPrime k Ω w := coordinateIdealsPrime_of_charP p hk
  classical
  intro K C
  have h1 : ∀ f ∈ C.R, w f ≤ 1 := fun f hf => C.valuation_le_one hf
  have h2 : ∀ f ∈ C.R, w f = 1 → f⁻¹ ∈ C.R := fun f hf h => C.inv_mem hf h
  have : IsLocalRing C.R := isLocalRing_of_valuation_le_one C.R h1 h2
  have : IsNoetherianRing C.R := C.isNoetherianRing hk
  have hmem := mem_maximalIdeal_iff_valuation_lt_one C.R h1 h2
  have hz : ∀ i, C.params i ∈ C.R := fun i => (C.params_mem_and_valuation_lt_one i).1
  have hzw : ∀ i, w (C.params i) < 1 := fun i => (C.params_mem_and_valuation_lt_one i).2
  let g : Fin C.r ⊕ Fin C.c → C.R := fun i => ⟨C.params i, hz i⟩
  have hspan : IsLocalRing.maximalIdeal C.R = Ideal.span (Set.range g) := by
    ext f
    rw [hmem]
    constructor
    · intro h
      exact (memIdealSpan_iff_mem_span hz f).1 (C.memIdealSpan_params f.2 h)
    · intro h
      exact ((memIdealSpan_iff_mem_span hz f).2 h).valuation_lt_one h1 hzw
  have hle : ((IsLocalRing.maximalIdeal C.R).spanFinrank : WithBot ℕ∞) ≤ ((C.r + C.c : ℕ) : WithBot ℕ∞) := by
    have a := Submodule.spanFinrank_span_le_ncard_of_finite (R := C.R) (Set.finite_range g)
    have b : (Set.range g).ncard ≤ C.r + C.c := by
      rw [← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image, Set.ncard_coe_finset]
      exact Finset.card_image_le.trans (by simp)
    rw [hspan]
    exact_mod_cast a.trans b
  have hge : ((C.r + C.c : ℕ) : WithBot ℕ∞) ≤ ringKrullDim C.R := by
    set n := C.r + C.c with hn
    let e : Fin n ≃ Fin C.r ⊕ Fin C.c := finSumFinEquiv.symm
    let J : Fin (n + 1) → Finset (Fin C.r ⊕ Fin C.c) := fun j =>
      (Finset.univ.filter (fun i : Fin n => i.val < j.val)).map e.toEmbedding
    have hJ : ∀ j a, a ∈ J j ↔ (e.symm a).val < j.val := by
      intro j a
      simp only [J, Finset.mem_map_equiv, Finset.mem_filter, Finset.mem_univ, true_and]
    let I : Fin (n + 1) → Ideal C.R := fun j =>
      Ideal.span (Set.range fun i : J j => (⟨C.params i, hz i⟩ : C.R))
    have hIm : ∀ j (f : C.R), f ∈ I j ↔ MemIdealSpan C.R (fun i : J j => C.params i) f := fun j f =>
      (memIdealSpan_iff_mem_span (R := C.R) (z := fun i : J j => C.params i) (fun i => hz i) f).symm
    have hI : ∀ j, (I j).IsPrime := by
      intro j
      refine { ne_top' := ?_, mem_or_mem' := ?_ }
      · intro htop
        have h1' : (1 : C.R) ∈ I j := htop ▸ Submodule.mem_top
        have h3 := MemIdealSpan.valuation_lt_one (z := fun i : J j => C.params i) h1 (fun i => hzw i) ((hIm j 1).1 h1')
        simp at h3
      · intro a b hab
        rw [hIm, hIm]
        exact (hC K C (J j)).1 a a.2 b b.2 ((hIm j _).1 hab)
    have hs : ∀ j : Fin n, I j.castSucc < I j.succ := by
      intro j
      rw [SetLike.lt_iff_le_and_exists]
      refine ⟨?_, ⟨C.params (e j), hz _⟩, ?_, ?_⟩
      · refine Ideal.span_le.2 (Set.range_subset_iff.2 fun i => Ideal.subset_span ⟨⟨i, ?_⟩, rfl⟩)
        have h4 := (hJ _ _).1 i.2
        rw [hJ]
        simp only [Fin.val_castSucc, Fin.val_succ] at h4 ⊢
        omega
      · exact Ideal.subset_span ⟨⟨e j, by rw [hJ]; simp⟩, rfl⟩
      · rw [hIm]
        refine (hC K C (J j.castSucc)).2 (e j) ?_
        rw [hJ]; simp
    have h5 := le_height_of_strictChain n I hI hs (I (Fin.last n)) le_rfl
    have h3 := Ideal.height_le_ringKrullDim_of_isPrime (I := I (Fin.last n))
    exact (WithBot.coe_le_coe.2 h5).trans h3
  have hdim : ringKrullDim C.R = ((C.r + C.c : ℕ) : WithBot ℕ∞) :=
    le_antisymm ((ringKrullDim_le_spanFinrank_maximalIdeal (R := C.R)).trans hle) hge
  exact ⟨IsRegularLocalRing.of_spanFinrank_maximalIdeal_le _ (hle.trans hge), hdim, hmem⟩

theorem chartRingIsIntegrallyClosed_of_charP {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} (p : ℕ) [Fact p.Prime]
    [CharP Ω p] (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) : ChartRingIsIntegrallyClosed k Ω w := by
  intro K C f hf hint
  obtain ⟨hreg, -⟩ := chartRingIsRegularLocal_of_charP p hk K C
  have hN : IsIntegrallyClosed C.R := Desingularization.LogResolution.SchemeModels.IsIntegrallyClosedOfIsRegular.isIntegrallyClosed_of_isRegularLocalRing C.R
  obtain ⟨g, hg, h, hh, h0, rfl⟩ := C.exists_eq_div hf
  let φ : FractionRing C.R →ₐ[C.R] Ω := IsFractionRing.liftAlgHom (g := Algebra.ofId C.R Ω) Subtype.val_injective
  have hφ : ∀ a : C.R, φ (algebraMap C.R _ a) = a := fun a => φ.commutes a
  let y : FractionRing C.R := algebraMap C.R _ ⟨g, hg⟩ / algebraMap C.R _ ⟨h, hh⟩
  have hy : φ y = g / h := by rw [map_div₀, hφ, hφ]
  have hyi : IsIntegral C.R y := (isIntegral_algHom_iff φ φ.toRingHom.injective).1 (hy ▸ hint)
  obtain ⟨a, ha⟩ := (isIntegrallyClosed_iff (FractionRing C.R)).1 hN hyi
  rw [← hy, ← ha, hφ]
  exact a.2

end Desingularization.LogResolution.ThickLocalUniformization.ChartProperties
