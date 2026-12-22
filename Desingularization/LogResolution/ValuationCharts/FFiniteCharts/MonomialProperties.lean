module

public import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.ChartRingPBasis
public import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.PrimeCoordinateIdeal
public import Desingularization.RegularLocalRing.IntegrallyClosedOfQuotient
public import Desingularization.LogResolution.FunctionFieldModels.FunctionFieldModelProperties
public import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.DualDerivations
public import Desingularization.LogResolution.ThickLocalUniformization.FGClosedUnderComponents
public import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.FieldCharts

@[expose] public section

section RegularChartRing

open IntermediateField
open scoped NNReal
universe u

namespace Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts
open Desingularization.LogResolution.ThickLocalUniformization
open Desingularization.LogResolution.LocalMonomialization

theorem le_height_of_chain {R : Type*} [CommRing R] (N : ℕ) (I : Fin (N + 1) → Ideal R)
    (hp : ∀ j, (I j).IsPrime) (hs : ∀ j : Fin N, I j.castSucc < I j.succ) (Q : Ideal R) [Q.IsPrime]
    (hQ : I (Fin.last N) ≤ Q) : (N : ℕ∞) ≤ Q.height := by
  let l : LTSeries (PrimeSpectrum R) :=
    { length := N, toFun := fun j => ⟨I j, hp j⟩, step := fun j => hs j }
  have := Order.length_le_height (p := l) (x := (⟨Q, inferInstance⟩ : PrimeSpectrum R)) hQ
  rw [show Q.height = _ from PrimeSpectrum.height_eq_orderHeight ⟨Q, inferInstance⟩]
  exact this

theorem coordIdealIsPrime_of_charP {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} (p : ℕ) [Fact p.Prime]
    [CharP Ω p] (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) : CoordIdealIsPrime k Ω w := by
  classical
  intro K C J
  have := isLocalRing_chartRing C
  have := C.isNoetherianRing_centerRing hk
  let e : Fin (C.r + C.c) → C.CoordinateIndex := paramToIdx C ∘ finSumFinEquiv.symm
  have he : Function.Injective e := (paramToIdx_injective C).comp finSumFinEquiv.symm.injective
  have hu : coordInRing C ∘ e = paramInRing C := by
    funext j; apply Subtype.ext; exact (params_eq_coords_paramToIdx C _).symm
  obtain ⟨hP, hN⟩ := ChartPrimeIdeals.isPrime_span_image_and_not_mem (coordInRing C) (isPBasis_coordInRing (p := p) C hk) e he (by rw [hu]; exact span_paramInRing C)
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
    have : coordInRing C (e (finSumFinEquiv i)) = ⟨C.params i, (C.params_mem_and_valuation_lt_one i).1⟩ := Subtype.ext (by simp [e, coordInRing, params_eq_coords_paramToIdx])
    rw [this]
    exact (hm _).1 h

theorem chartIsRegularLocal_of_charP {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} (p : ℕ) [Fact p.Prime]
    [CharP Ω p] (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) : ChartIsRegularLocal k Ω w := by
  have hC : CoordIdealIsPrime k Ω w := coordIdealIsPrime_of_charP p hk
  classical
  intro K C
  have h1 : ∀ f ∈ C.R, w f ≤ 1 := fun f hf => C.valuation_le_one hf
  have h2 : ∀ f ∈ C.R, w f = 1 → f⁻¹ ∈ C.R := fun f hf h => C.inv_mem hf h
  have : IsLocalRing C.R := isLocalRing_of_valuation_le_one C.R h1 h2
  have : IsNoetherianRing C.R := C.isNoetherianRing_centerRing hk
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
        have := MemIdealSpan.valuation_lt_one (z := fun i : J j => C.params i) h1 (fun i => hzw i) ((hIm j 1).1 h1')
        simp at this
      · intro a b hab
        rw [hIm, hIm]
        exact (hC K C (J j)).1 a a.2 b b.2 ((hIm j _).1 hab)
    have hs : ∀ j : Fin n, I j.castSucc < I j.succ := by
      intro j
      rw [SetLike.lt_iff_le_and_exists]
      refine ⟨?_, ⟨C.params (e j), hz _⟩, ?_, ?_⟩
      · refine Ideal.span_le.2 (Set.range_subset_iff.2 fun i => Ideal.subset_span ⟨⟨i, ?_⟩, rfl⟩)
        have := (hJ _ _).1 i.2
        rw [hJ]
        simp only [Fin.val_castSucc, Fin.val_succ] at this ⊢
        omega
      · exact Ideal.subset_span ⟨⟨e j, by rw [hJ]; simp⟩, rfl⟩
      · rw [hIm]
        refine (hC K C (J j.castSucc)).2 (e j) ?_
        rw [hJ]; simp
    have := le_height_of_chain n I hI hs (I (Fin.last n)) le_rfl
    have h3 := Ideal.height_le_ringKrullDim_of_isPrime (I := I (Fin.last n))
    exact (WithBot.coe_le_coe.2 this).trans h3
  have hdim : ringKrullDim C.R = ((C.r + C.c : ℕ) : WithBot ℕ∞) :=
    le_antisymm ((ringKrullDim_le_spanFinrank_maximalIdeal (R := C.R)).trans hle) hge
  exact ⟨IsRegularLocalRing.of_spanFinrank_maximalIdeal_le _ (hle.trans hge), hdim, hmem⟩

theorem chartIntegrallyClosed_of_charP {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} (p : ℕ) [Fact p.Prime]
    [CharP Ω p] (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) : ChartIntegrallyClosed k Ω w := by
  intro K C f hf hint
  obtain ⟨hreg, -⟩ := chartIsRegularLocal_of_charP p hk K C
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

end Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts

end RegularChartRing

section MonomialDenominators

open IntermediateField
open scoped NNReal
universe u

namespace Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts
open Desingularization.LogResolution.ThickLocalUniformization
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem isCenterOfFiniteType_of_hasMonomialDenominators (p : ℕ) [Fact p.Prime] [CharP Ω p] (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) (κ : Subfield Ω)
    {K : IntermediateField k Ω} (C : ValuationChart w K) (A : Subalgebra k Ω) (hA : IsAffineModel κ w K A) (hD : C.HasMonomialDenominators A) : C.IsCenterOfFiniteType κ := by
  classical
  have hκK : ∀ c ∈ κ, c ∈ K := fun c hc => hA.le_toSubalgebra (hA.ground_subset c hc)
  let ι : κ →+* K := κ.subtype.codRestrict K.toSubfield.toSubring fun c => hκK c c.2
  let _ : Algebra κ K := ι.toAlgebra
  let sub : ∀ B : Subalgebra k Ω, (∀ c ∈ κ, c ∈ B) → Subalgebra κ K := fun B hB =>
    { carrier := {f | (f : Ω) ∈ B}
      mul_mem' := fun ha hb => B.mul_mem ha hb
      add_mem' := fun ha hb => B.add_mem ha hb
      algebraMap_mem' := fun c => hB c c.2 }
  have up : ∀ (T : Set K) (f : K), f ∈ Algebra.adjoin κ T → (f : Ω) ∈ Algebra.adjoin κ ((fun g : K => (g : Ω)) '' T) := by
    intro T f hf
    induction hf using Algebra.adjoin_induction with
    | mem x hx => exact Algebra.subset_adjoin ⟨x, hx, rfl⟩
    | algebraMap c => exact Subalgebra.algebraMap_mem _ c
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  have down : ∀ (T : Set K) (f : Ω), f ∈ Algebra.adjoin κ ((fun g : K => (g : Ω)) '' T) →
      ∃ g ∈ Algebra.adjoin κ T, (g : Ω) = f := by
    intro T f hf
    induction hf using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨g, hg, rfl⟩ := hx; exact ⟨g, Algebra.subset_adjoin hg, rfl⟩
    | algebraMap c => exact ⟨algebraMap κ K c, Subalgebra.algebraMap_mem _ c, rfl⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, rfl⟩ := hy; exact ⟨a + b, add_mem ha hb, rfl⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a, ha, rfl⟩ := hx; obtain ⟨b, hb, rfl⟩ := hy; exact ⟨a * b, mul_mem ha hb, rfl⟩
  obtain ⟨S, hS⟩ := hA.exists_finset_eq_adjoin_union
  have hSA : ∀ s ∈ S, s ∈ A := fun s hs => hS ▸ Algebra.subset_adjoin (Or.inr hs)
  let σ : Finset K := S.attach.image fun s => ⟨s.1, hA.le_toSubalgebra (hSA s.1 s.2)⟩
  have hσ : (fun g : K => (g : Ω)) '' (σ : Set K) = S := by
    ext z
    simp only [σ, Finset.coe_image, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨s, -, rfl⟩, rfl⟩; exact s.2
    · intro hz; exact ⟨_, ⟨⟨z, hz⟩, by simp, rfl⟩, rfl⟩
  have hfg : (sub A hA.ground_subset).FG := ⟨σ, by
    ext f
    show _ ↔ (f : Ω) ∈ A
    rw [hS, mem_adjoin_union_iff_mem_adjoin hk, ← hσ]
    refine ⟨up _ f, fun h => ?_⟩
    obtain ⟨g, hg, e⟩ := down _ _ h
    exact (Subtype.ext e : g = f) ▸ hg⟩
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hκR : ∀ c ∈ κ, c ∈ C.R := fun c hc => hD.1 (hA.ground_subset c hc)
  obtain ⟨A', ⟨T, hT⟩, hAA', hA'R, -, -, hR⟩ := existsFGClosedUnderComponents p κ K (frobenius_finite_of_isAffineModel hA) (Desingularization.restrict w K) (coordInField C) C.r Sum.inl
    (sub A hA.ground_subset) (sub C.R hκR)
    (fun a ha I => congrFun (((isPBasis_coordInField (p := p) C) 0).unique (y₁ := a) (y₂ := fun _ => 0) ha.symm (by simp [zero_pow hp0])) I)
    (fun i => C.coords_mem i)
    (fun f hf => by
      obtain ⟨a, haR, ha⟩ := pSpansWithin_chartRing_coords (p := p) C hk f hf
      exact ⟨fun I => ⟨a I, C.mem_of_mem_centerRing (haR I)⟩, haR, Subtype.ext (by rw [ha]; simp [pMonomial, coordInField])⟩)
    (fun f hf => C.valuation_le_one hf) (fun f hf h => C.inv_mem hf h) (fun i => (C.x_mem i).2) hfg
    (fun f => by
      obtain ⟨g, hg, h, hh, e⟩ := (hA.2.2 f).1 f.2
      exact ⟨⟨g, hA.le_toSubalgebra hg⟩, hg, ⟨h, hA.le_toSubalgebra hh⟩, hh, Subtype.ext e⟩)
    (fun f hf => hD.1 hf)
    (fun f hf => by
      obtain ⟨b, hb, ⟨e, he, he1, α, hα⟩, hfb⟩ := hD.2 f hf
      refine ⟨⟨b, hA.le_toSubalgebra hb⟩, hb, ⟨⟨e, C.mem_of_mem_centerRing he⟩, he, he1, α, Subtype.ext ?_⟩, hfb⟩
      rw [show ((⟨b, hA.le_toSubalgebra hb⟩ : K) : Ω) = b from rfl, hα]
      show _ = K.val (⟨e, C.mem_of_mem_centerRing he⟩ * ∏ i, coordInField C (Sum.inl i) ^ α i)
      rw [map_mul, map_prod]
      simp only [map_zpow₀]
      rfl)
  let T' : Finset Ω := T.image fun g : K => (g : Ω)
  let B : Subalgebra k Ω := Algebra.adjoin k ((κ : Set Ω) ∪ T')
  have hB : ∀ f, f ∈ B ↔ ∃ g ∈ A', (g : Ω) = f := fun f => by
    rw [mem_adjoin_union_iff_mem_adjoin hk, ← hT, Finset.coe_image]
    exact ⟨down _ f, by rintro ⟨g, hg, rfl⟩; exact up _ g hg⟩
  have hBR : ∀ f ∈ B, f ∈ C.R := fun f hf => by
    obtain ⟨g, hg, rfl⟩ := (hB f).1 hf; exact hA'R hg
  refine ⟨B, ⟨⟨fun c hc => Algebra.subset_adjoin (Or.inl hc), hA.1.2.1, T', rfl⟩, fun f hf => C.valuation_le_one (hBR f hf),
    fun f => ⟨fun hf => ?_, ?_⟩⟩, ?_⟩
  · obtain ⟨g, hg, h, hh, e⟩ := (hA.2.2 f).1 hf
    exact ⟨g, (hB g).2 ⟨⟨g, hA.le_toSubalgebra hg⟩, hAA' hg, rfl⟩, h, (hB h).2 ⟨⟨h, hA.le_toSubalgebra hh⟩, hAA' hh, rfl⟩, e⟩
  · rintro ⟨g, hg, h, hh, rfl⟩
    exact div_mem (C.mem_of_mem_centerRing (hBR g hg)) (C.mem_of_mem_centerRing (hBR h hh))
  · ext f
    constructor
    · intro hf
      obtain ⟨g, hg, h, hh, h1, e⟩ := (hR ⟨f, C.mem_of_mem_centerRing hf⟩).1 hf
      exact ⟨g, (hB _).2 ⟨g, hg, rfl⟩, h, (hB _).2 ⟨h, hh, rfl⟩, h1, congrArg Subtype.val e⟩
    · rintro ⟨g, hg, h, hh, h1, rfl⟩
      rw [div_eq_mul_inv]
      exact mul_mem (hBR g hg) (C.inv_mem (hBR h hh) h1)

theorem chartGroundedOfDenOverOrLE_of_charP (p : ℕ) [Fact p.Prime] [CharP Ω p] (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) : ChartGroundedOfDenOverOrLE k Ω w := by
  intro κ K C
  refine ⟨fun A hA hD => isCenterOfFiniteType_of_hasMonomialDenominators p hk κ C A hA hD, ?_⟩
  rintro C₀ ⟨B, hB, hR⟩ hLE
  have hmem : ∀ f, f ∈ C₀.R ↔ ∃ g ∈ B, ∃ h ∈ B, w h = 1 ∧ f = g / h := fun f => by
    rw [← SetLike.mem_coe, hR]; rfl
  have hBR : B ≤ C.R := fun f hf => hLE.centerRing_le ((hmem f).2 ⟨f, hf, 1, one_mem _, map_one w, (div_one f).symm⟩)
  refine isCenterOfFiniteType_of_hasMonomialDenominators p hk κ C B hB ⟨hBR, fun f hf => ?_⟩
  obtain ⟨b, hb, hm, hfb⟩ := hLE.1.2 f hf
  obtain ⟨b₁, hb₁, h₁, hh₁, e₁, rfl⟩ := (hmem b).1 hb
  obtain ⟨g, hg, h, hh, e, hfb⟩ := (hmem _).1 hfb
  have n₁ : h₁ ≠ 0 := fun h0 => by rw [h0, map_zero] at e₁; exact zero_ne_one e₁
  have n : h ≠ 0 := fun h0 => by rw [h0, map_zero] at e; exact zero_ne_one e
  refine ⟨b₁ * h, mul_mem hb₁ hh, ?_, ?_⟩
  · have : b₁ * h = b₁ / h₁ * h₁ * h := by field_simp
    rw [this]
    exact (hm.mul (C.isMonomial_of_valuation_eq_one (hBR hh₁) e₁)).mul (C.isMonomial_of_valuation_eq_one (hBR hh) e)
  · have : f * (b₁ * h) = g * h₁ := by
      have h2 : f * (b₁ * h) = f * (b₁ / h₁) * h * h₁ := by field_simp
      rw [h2, hfb]; field_simp
    rw [this]; exact mul_mem hg hh₁

end Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts

end MonomialDenominators

section DominatedMonomials

section MonomialDivisibility

open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.CoordinateDivisibility
open Desingularization.LogResolution.ThickLocalUniformization
open Desingularization.LogResolution.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {K : IntermediateField k Ω} (C : ValuationChart w K)

def XDvdInRing (i : Fin C.r) (f : Ω) : Prop := ∃ a ∈ C.R, f = a * C.x i

theorem memIdealSpan_singleton_iff (i : Fin C.r) (f : Ω) :
    MemIdealSpan C.R (fun j : ({Sum.inl i} : Finset (Fin C.r ⊕ Fin C.c)) => C.params j) f ↔ XDvdInRing C i f := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    refine ⟨a ⟨Sum.inl i, Finset.mem_singleton_self _⟩, ha _, ?_⟩
    rw [Fintype.sum_eq_single ⟨Sum.inl i, Finset.mem_singleton_self _⟩
      (fun j hj => absurd (Subtype.ext (Finset.mem_singleton.1 j.2)) hj)]
    rfl
  · rintro ⟨a, ha, rfl⟩
    refine ⟨fun _ => a, fun _ => ha, ?_⟩
    rw [Fintype.sum_eq_single ⟨Sum.inl i, Finset.mem_singleton_self _⟩
      (fun j hj => absurd (Subtype.ext (Finset.mem_singleton.1 j.2)) hj)]
    rfl

theorem xDvdInRing_or_of_mul (hC : CoordIdealIsPrime k Ω w) {i : Fin C.r} {f g : Ω} (hf : f ∈ C.R) (hg : g ∈ C.R)
    (h : XDvdInRing C i (f * g)) : XDvdInRing C i f ∨ XDvdInRing C i g := by
  have := (hC K C {Sum.inl i}).1 f hf g hg
  rw [memIdealSpan_singleton_iff, memIdealSpan_singleton_iff, memIdealSpan_singleton_iff] at this
  exact this h

theorem not_xDvdInRing_of_ne (hC : CoordIdealIsPrime k Ω w) {i j : Fin C.r} (hij : j ≠ i) : ¬ XDvdInRing C i (C.x j) := by
  have := (hC K C {Sum.inl i}).2 (Sum.inl j) (by simpa using hij)
  rw [memIdealSpan_singleton_iff] at this
  exact this

theorem not_xDvdInRing_one (i : Fin C.r) : ¬ XDvdInRing C i 1 := by
  rintro ⟨a, ha, h⟩
  have h1 := congrArg w h
  rw [map_one, map_mul] at h1
  have hlt : w a * w (C.x i) < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_left (by simp) (C.valuation_le_one ha)) (C.x_mem i).2
  exact hlt.ne h1.symm

theorem xDvdInRing_mul_left {i : Fin C.r} {f : Ω} (g : Ω) (hg : g ∈ C.R) (h : XDvdInRing C i f) : XDvdInRing C i (g * f) := by
  obtain ⟨a, ha, rfl⟩ := h
  exact ⟨g * a, mul_mem hg ha, by ring⟩

theorem ne_zero_and_xDvdInRing_of_pow (hC : CoordIdealIsPrime k Ω w) {i j : Fin C.r} (n : ℕ) (h : XDvdInRing C i (C.x j ^ n)) :
    n ≠ 0 ∧ XDvdInRing C i (C.x j) := by
  induction n with
  | zero => rw [pow_zero] at h; exact absurd h (not_xDvdInRing_one C i)
  | succ n ih =>
    refine ⟨n.succ_ne_zero, ?_⟩
    rw [pow_succ] at h
    rcases xDvdInRing_or_of_mul C hC (pow_mem (C.x_mem j).1 n) (C.x_mem j).1 h with h | h
    · exact (ih h).2
    · exact h

theorem exists_xDvdInRing_of_prod (hC : CoordIdealIsPrime k Ω w) {i : Fin C.r} (s : Finset (Fin C.r)) (n : Fin C.r → ℕ)
    (h : XDvdInRing C i (∏ j ∈ s, C.x j ^ n j)) : ∃ j ∈ s, n j ≠ 0 ∧ XDvdInRing C i (C.x j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty] at h; exact absurd h (not_xDvdInRing_one C i)
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases xDvdInRing_or_of_mul C hC (pow_mem (C.x_mem a).1 _) (prod_mem fun j _ => pow_mem (C.x_mem j).1 _) h with h | h
    · exact ⟨a, Finset.mem_insert_self _ _, ne_zero_and_xDvdInRing_of_pow C hC _ h⟩
    · obtain ⟨j, hj, h'⟩ := ih h
      exact ⟨j, Finset.mem_insert_of_mem hj, h'⟩

theorem exponent_nonneg_of_prod_mem (hC : CoordIdealIsPrime k Ω w) (a : Fin C.r → ℤ) (h : (∏ i, C.x i ^ a i) ∈ C.R)
    (i : Fin C.r) : 0 ≤ a i := by
  by_contra hi
  replace hi := lt_of_not_ge hi
  have hpq : (∏ j, C.x j ^ a j) = (∏ j, C.x j ^ (a j).toNat) / ∏ j, C.x j ^ (-a j).toNat := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (C.monomialCoords_ne_zero j)]
    congr 1
    omega
  have hq0 : (∏ j, C.x j ^ (-a j).toNat) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (C.monomialCoords_ne_zero j)
  have hP : (∏ j, C.x j ^ (a j).toNat) = (∏ j, C.x j ^ a j) * ∏ j, C.x j ^ (-a j).toNat := by
    rw [hpq, div_mul_cancel₀ _ hq0]
  have hd : XDvdInRing C i (∏ j, C.x j ^ (a j).toNat) := by
    rw [hP]
    apply xDvdInRing_mul_left C _ h
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    obtain ⟨n, hn⟩ : ∃ n, (-a i).toNat = n + 1 := ⟨(-a i).toNat - 1, by omega⟩
    rw [hn]
    refine ⟨C.x i ^ n * ∏ j ∈ Finset.univ.erase i, C.x j ^ (-a j).toNat,
      mul_mem (pow_mem (C.x_mem i).1 _) (prod_mem fun j _ => pow_mem (C.x_mem j).1 _), ?_⟩
    ring
  obtain ⟨j, -, hj, hdj⟩ := exists_xDvdInRing_of_prod C hC _ _ hd
  by_cases hji : j = i
  · subst hji; omega
  · exact not_xDvdInRing_of_ne C hC hji hdj

theorem valuation_eq_one_of_mul {f g : Ω} (hf : f ∈ C.R) (hg : g ∈ C.R) (h : w (f * g) = 1) : w f = 1 := by
  rw [map_mul] at h
  refine le_antisymm (C.valuation_le_one hf) ?_
  rw [← h]
  exact mul_le_of_le_one_right (by simp) (C.valuation_le_one hg)

theorem ne_zero_of_valuation_eq_one {e : Ω} (he1 : w e = 1) : e ≠ 0 := fun h0 => by simp [h0] at he1

theorem isMonomial_of_mul_eq_unit_mul_prod (hC : CoordIdealIsPrime k Ω w) : ∀ (n : ℕ) (f g e : Ω) (a : Fin C.r → ℕ),
    f ∈ C.R → g ∈ C.R → e ∈ C.R → w e = 1 → ∑ i, a i = n → f * g = e * ∏ i, C.x i ^ a i →
    C.IsMonomial f := by
  intro n
  induction n with
  | zero =>
    intro f g e a hf hg he he1 hn h
    have ha : ∀ i, a i = 0 := fun i => (Finset.sum_eq_zero_iff.1 hn) i (Finset.mem_univ i)
    simp only [ha, pow_zero, Finset.prod_const_one, mul_one] at h
    exact C.isMonomial_of_valuation_eq_one hf (valuation_eq_one_of_mul C hf hg (by rw [h, he1]))
  | succ n ih =>
    intro f g e a hf hg he he1 hn h
    obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
      by_contra hc
      simp only [not_exists, not_not] at hc
      simp [hc] at hn
    classical
    let a' : Fin C.r → ℕ := a - Pi.single i 1
    have haa : a = a' + Pi.single i 1 := by
      funext j
      by_cases hj : j = i
      · subst hj; simp [a']; omega
      · simp [a', hj]
    have hsum : ∑ j, a' j = n := by
      have : ∑ j, a j = ∑ j, a' j + 1 := by
        conv_lhs => rw [haa]
        simp only [Pi.add_apply]
        rw [Finset.sum_add_distrib]
        simp
      omega
    have hprod : (∏ j, C.x j ^ a j) = (∏ j, C.x j ^ a' j) * C.x i := by
      conv_lhs => rw [haa]
      simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
      congr 1
      rw [Fintype.prod_eq_single i (fun j hj => by simp [hj])]
      simp
    rw [hprod, ← mul_assoc] at h
    have hR' : e * ∏ j, C.x j ^ a' j ∈ C.R := mul_mem he (prod_mem fun j _ => pow_mem (C.x_mem j).1 _)
    rcases xDvdInRing_or_of_mul C hC hf hg ⟨_, hR', h⟩ with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
    · have h' : b * g = e * ∏ j, C.x j ^ a' j := by
        apply mul_right_cancel₀ (C.monomialCoords_ne_zero i)
        rw [← h]; ring
      exact (ih b g e a' hb hg he he1 hsum h').mul (C.isMonomial_monomialCoords i)
    · have h' : f * b = e * ∏ j, C.x j ^ a' j := by
        apply mul_right_cancel₀ (C.monomialCoords_ne_zero i)
        rw [← h]; ring
      exact ih f b e a' hf hb he he1 hsum h'

theorem isMonomial_of_mul (hC : CoordIdealIsPrime k Ω w) {f g : Ω} (hf : f ∈ C.R) (hg : g ∈ C.R)
    (h : C.IsMonomial (f * g)) : C.IsMonomial f := by
  obtain ⟨e, he, he1, a, hfg⟩ := h
  have hmem : (∏ i, C.x i ^ a i) ∈ C.R := by
    rw [show (∏ i, C.x i ^ a i) = e⁻¹ * (f * g) by rw [hfg, inv_mul_cancel_left₀ (ne_zero_of_valuation_eq_one he1)]]
    exact mul_mem (C.inv_mem he he1) (mul_mem hf hg)
  have ha := exponent_nonneg_of_prod_mem C hC a hmem
  refine isMonomial_of_mul_eq_unit_mul_prod C hC _ f g e (fun i => (a i).toNat) hf hg he he1 rfl ?_
  rw [hfg]
  congr 1
  exact Finset.prod_congr rfl fun i _ => by rw [← zpow_natCast, Int.toNat_of_nonneg (ha i)]

theorem exists_prod_monomialCoords_pow_div_mem (hC : CoordIdealIsPrime k Ω w) {b : Ω} (hb : b ∈ C.R) (h : C.IsMonomial b) :
    ∃ N : ℕ, (∏ i, C.x i) ^ N / b ∈ C.R := by
  obtain ⟨e, he, he1, a, rfl⟩ := h
  have e0 := ne_zero_of_valuation_eq_one he1
  have hmem : (∏ i, C.x i ^ a i) ∈ C.R := by
    rw [show (∏ i, C.x i ^ a i) = e⁻¹ * (e * ∏ i, C.x i ^ a i) by rw [inv_mul_cancel_left₀ e0]]
    exact mul_mem (C.inv_mem he he1) hb
  have ha := exponent_nonneg_of_prod_mem C hC a hmem
  refine ⟨∑ i, (a i).toNat, ?_⟩
  have hle : ∀ i, (a i).toNat ≤ ∑ j, (a j).toNat :=
    fun i => Finset.single_le_sum (f := fun j => (a j).toNat) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  have hP : (∏ i, C.x i ^ a i) = ∏ i, C.x i ^ (a i).toNat :=
    Finset.prod_congr rfl fun i _ => by rw [← zpow_natCast, Int.toNat_of_nonneg (ha i)]
  have hM0 : (∏ i, C.x i ^ (a i).toNat) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (C.monomialCoords_ne_zero j)
  have hN : (∏ i, C.x i) ^ (∑ j, (a j).toNat) =
      (∏ i, C.x i ^ (∑ j, (a j).toNat - (a i).toNat)) * ∏ i, C.x i ^ (a i).toNat := by
    rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [← pow_add, Nat.sub_add_cancel (hle i)]
  rw [hP, hN, mul_comm e, mul_comm _ e, mul_div_mul_right _ _ hM0, div_eq_mul_inv]
  exact mul_mem (prod_mem fun i _ => pow_mem (C.x_mem i).1 _) (C.inv_mem he he1)

end Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.CoordinateDivisibility

end MonomialDivisibility

section DominatedMonomials

open IntermediateField Polynomial
open scoped NNReal

universe u

namespace Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.CoordinateDivisibility
open Desingularization.LogResolution.ThickLocalUniformization
open Desingularization.LogResolution.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {K : IntermediateField k Ω}

theorem laurentMonomial_sum {ι κ : Type} [Fintype ι] {u : ι → Ω} (hu : ∀ i, u i ≠ 0) (s : Finset κ)
    (A : κ → ι → ℤ) : laurentMonomial u (∑ j ∈ s, A j) = ∏ j ∈ s, laurentMonomial u (A j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [laurentMonomial_zero]
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, laurentMonomial_add hu, ih]

variable {C C' : ValuationChart w K}

theorem exists_unit_mul_laurentMonomial_of_isDominatedBy (hC : CoordIdealIsPrime k Ω w) (hLE : C.IsDominatedBy C') :
    ∃ (e : Fin C.r → Ω) (A : Fin C.r → Fin C'.r → ℤ), (∀ i, e i ∈ C'.R ∧ w (e i) = 1) ∧
      (∀ i j, 0 ≤ A i j) ∧ ∀ i, C.x i = e i * laurentMonomial C'.x (A i) := by
  choose e he he1 A hA using hLE.2
  refine ⟨e, A, fun i => ⟨he i, he1 i⟩, fun i j => exponent_nonneg_of_prod_mem C' hC (A i) ?_ j, hA⟩
  have : laurentMonomial C'.x (A i) = (e i)⁻¹ * C.x i := by
    rw [hA i, inv_mul_cancel_left₀ (ne_zero_of_valuation_eq_one (he1 i))]
    rfl
  show laurentMonomial C'.x (A i) ∈ C'.R
  rw [this]
  exact mul_mem (C'.inv_mem (he i) (he1 i)) (hLE.centerRing_le (C.x_mem i).1)

theorem inj {e : Fin C.r → Ω} {A : Fin C.r → Fin C'.r → ℤ} (he1 : ∀ i, w (e i) = 1)
    (hA : ∀ i, C.x i = e i * laurentMonomial C'.x (A i)) (v : Fin C.r → ℤ) (hv : ∀ j, ∑ i, v i * A i j = 0) :
    v = 0 := by
  apply C.valIndep.2
  have hx : ∀ i, w (C.x i) = w (laurentMonomial C'.x (A i)) := fun i => by rw [hA i, map_mul, he1 i, one_mul]
  have hsum : (∑ i, v i • A i) = 0 := by
    funext j
    simp [Finset.sum_apply, hv j]
  calc ∏ i, w (C.x i) ^ v i = ∏ i, w (laurentMonomial C'.x (A i)) ^ v i := by simp_rw [hx]
    _ = w (∏ i, laurentMonomial C'.x (A i) ^ v i) := by rw [map_prod]; simp [map_zpow₀]
    _ = w (laurentMonomial C'.x (∑ i, v i • A i)) := by
      congr 1
      rw [laurentMonomial_sum C'.monomialCoords_ne_zero]
      exact Finset.prod_congr rfl fun i _ => (laurentMonomial_zsmul _ _).symm
    _ = 1 := by rw [hsum, laurentMonomial_zero, map_one]

theorem exists_exponent_ne_zero {e : Fin C.r → Ω} {A : Fin C.r → Fin C'.r → ℤ} (he1 : ∀ i, w (e i) = 1)
    (hA : ∀ i, C.x i = e i * laurentMonomial C'.x (A i)) (j : Fin C'.r) : ∃ i, A i j ≠ 0 := by
  by_contra hc
  simp only [not_exists, not_not] at hc
  classical
  have hr : C.r = C'.r := by rw [C.r_eq, C'.r_eq]
  let M : Matrix (Fin C.r) (Fin C.r) ℤ := Matrix.of fun i l => A i (Fin.cast hr l)
  have hdet : M.det = 0 :=
    Matrix.det_eq_zero_of_column_eq_zero (Fin.cast hr.symm j) (fun i => by simp [M, hc i])
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hdet
  apply hv0
  apply inj he1 hA v
  intro l
  have := congrFun hv (Fin.cast hr.symm l)
  simpa [Matrix.vecMul, dotProduct, M] using this

theorem prod_div_prod_mem_of_isDominatedBy (hC : CoordIdealIsPrime k Ω w) (hLE : C.IsDominatedBy C') :
    (∏ i, C.x i) / ∏ j, C'.x j ∈ C'.R := by
  obtain ⟨e, A, he, hA0, hA⟩ := exists_unit_mul_laurentMonomial_of_isDominatedBy hC hLE
  obtain ⟨S, hSdef⟩ : ∃ S, S = ∑ i, A i := ⟨_, rfl⟩
  have hS : ∀ j, 1 ≤ S j := by
    intro j
    obtain ⟨i, hi⟩ := exists_exponent_ne_zero (fun i => (he i).2) hA j
    have h1 : A i j ≤ S j := by
      rw [hSdef, Finset.sum_apply]
      exact Finset.single_le_sum (f := fun i => A i j) (fun i _ => hA0 i j) (Finset.mem_univ i)
    have := hA0 i j
    omega
  have hprod : (∏ i, C.x i) = (∏ i, e i) * laurentMonomial C'.x S := by
    rw [hSdef, laurentMonomial_sum C'.monomialCoords_ne_zero, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => hA i
  have hx' : (∏ j, C'.x j) = laurentMonomial C'.x (fun _ => 1) := by simp [laurentMonomial]
  have hS' : laurentMonomial C'.x S = laurentMonomial C'.x (S - fun _ => 1) * laurentMonomial C'.x (fun _ => 1) := by
    rw [← laurentMonomial_add C'.monomialCoords_ne_zero, sub_add_cancel]
  rw [hprod, hx', hS', ← mul_assoc, mul_div_cancel_right₀ _ (laurentMonomial_ne_zero C'.monomialCoords_ne_zero _)]
  refine mul_mem (prod_mem fun i _ => (he i).1) (laurentMonomial_mem (fun j => (C'.x_mem j).1) fun j => ?_)
  have := hS j
  simp only [Pi.sub_apply]
  omega

theorem isMultipleOfFullMonomial_of_isDominatedBy (hC : CoordIdealIsPrime k Ω w) (hLE : C.IsDominatedBy C') {ψ : Ω} (h : C.IsMultipleOfFullMonomial ψ) : C'.IsMultipleOfFullMonomial ψ := by
  have hP : (∏ i, C.x i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => C.monomialCoords_ne_zero i
  have hP' : (∏ j, C'.x j) ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => C'.monomialCoords_ne_zero j
  have : ψ / ∏ j, C'.x j = ψ / (∏ i, C.x i) * ((∏ i, C.x i) / ∏ j, C'.x j) := by
    field_simp
  unfold ValuationChart.IsMultipleOfFullMonomial
  rw [this]
  exact mul_mem (hLE.centerRing_le h) (prod_div_prod_mem_of_isDominatedBy hC hLE)

theorem isAdaptedMonomial_of_isDominatedBy (hC : CoordIdealIsPrime k Ω w) (hLE : C.IsDominatedBy C') {ψ : Ω} (h : C.IsAdaptedMonomial ψ) : C'.IsAdaptedMonomial ψ :=
  ⟨hLE.isMonomial h.1, fun h1 => hLE.centerRing_le (h.2.1 h1), fun h1 => isMultipleOfFullMonomial_of_isDominatedBy hC hLE (h.2.2 h1)⟩

end Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.CoordinateDivisibility

namespace Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts
open Desingularization.LogResolution.ThickLocalUniformization
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.CoordinateDivisibility

theorem monomialProperties_of_coordIdealIsPrime {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
    (hC : CoordIdealIsPrime k Ω w) : MonomialProperties k Ω w := by
  intro K C
  exact ⟨fun a h i => exponent_nonneg_of_prod_mem C hC a h i, fun f hf g hg h => isMonomial_of_mul C hC hf hg h,
    fun b hb h => exists_prod_monomialCoords_pow_div_mem C hC hb h, fun C' hLE => ⟨fun ψ => isMultipleOfFullMonomial_of_isDominatedBy hC hLE, fun ψ => isAdaptedMonomial_of_isDominatedBy hC hLE⟩⟩

end Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts

end DominatedMonomials

end DominatedMonomials

open scoped NNReal
universe u

namespace Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts
open Desingularization.LogResolution.ThickLocalUniformization

theorem monomialProperties_of_charP {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} (p : ℕ) [Fact p.Prime]
    [CharP Ω p] (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) : MonomialProperties k Ω w :=
  monomialProperties_of_coordIdealIsPrime (coordIdealIsPrime_of_charP p hk)

end Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts
