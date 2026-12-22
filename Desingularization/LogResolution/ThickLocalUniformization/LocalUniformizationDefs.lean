module

public import Desingularization.LocalUniformization.ResolutionAndUniformization
public import Mathlib.Basic.NNReal.Basic
public import Desingularization.LogResolution.ThickLocalUniformization.ThickPBasisRing

@[expose] public section

section Chart

open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.ValuationCenters

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

def centerSet (B : Subalgebra k Ω) : Set Ω := {f | ∃ g ∈ B, ∃ h ∈ B, w h = 1 ∧ f = g / h}

def IsAffineModel (κ : Subfield Ω) (w : Valuation Ω ℝ≥0) (K : IntermediateField k Ω) (A : Subalgebra k Ω) : Prop :=
  ((∀ c ∈ κ, c ∈ A) ∧ (∃ _ : ExpChar κ (ringExpChar Ω), (frobenius κ (ringExpChar Ω)).Finite) ∧
      ∃ S : Finset Ω, A = Algebra.adjoin k ((κ : Set Ω) ∪ ↑S)) ∧
    (∀ f ∈ A, w f ≤ 1) ∧ ∀ f, f ∈ K ↔ ∃ g ∈ A, ∃ h ∈ A, f = g / h

structure Chart (K : IntermediateField k Ω) where
  r : ℕ
  c : ℕ
  s : ℕ
  x : Fin r → Ω
  y : Fin c → Ω
  W : Fin s → Ω
  R : Subalgebra k Ω
  aff : ∃ (κ : Subfield Ω) (B : Subalgebra k Ω), IsAffineModel κ w K B ∧ (R : Set Ω) = centerSet w B
  x_mem : ∀ i, x i ∈ R ∧ w (x i) < 1
  y_mem : ∀ j, y j ∈ R ∧ w (y j) < 1
  W_mem : ∀ l, W l ∈ R
  max_eq : ∀ f ∈ R, w f < 1 → ∃ (a : Fin r → Ω) (b : Fin c → Ω), (∀ i, a i ∈ R) ∧ (∀ j, b j ∈ R) ∧
    f = ∑ i, a i * x i + ∑ j, b j * y j
  valIndep : Desingularization.MultiplicativelyIndependentValues w x
  r_eq : r = Desingularization.rationalRank (Desingularization.restrict w K)
  res_pb : ∀ f ∈ R, ∃ g : (Fin s → Fin (ringExpChar Ω)) → Ω, (∀ I, g I ∈ R) ∧
    w (f - ∑ I, (∏ l, W l ^ (I l : ℕ)) * g I ^ ringExpChar Ω) < 1
  res_pind : ∀ g : (Fin s → Fin (ringExpChar Ω)) → Ω, (∀ I, g I ∈ R) →
    w (∑ I, (∏ l, W l ^ (I l : ℕ)) * g I ^ ringExpChar Ω) < 1 → ∀ I, w (g I) < 1
  res_int : ∀ f ∈ K, w f ≤ 1 → ∃ G : Polynomial Ω, G.Monic ∧ (∀ i, G.coeff i ∈ R) ∧ w (G.eval f) < 1
  pb : ∀ f ∈ K, ∃! a : (Fin r ⊕ Fin c ⊕ Fin s → Fin (ringExpChar Ω)) → Ω, (∀ I, a I ∈ K) ∧
    f = ∑ I, (∏ j, (Sum.elim x (Sum.elim y W) j) ^ (I j : ℕ)) * a I ^ ringExpChar Ω

namespace Chart
variable {w} {K K' : IntermediateField k Ω} (C : Chart w K)

abbrev CoordinateIndex : Type := Fin C.r ⊕ Fin C.c ⊕ Fin C.s

def coordinates : C.CoordinateIndex → Ω := Sum.elim C.x (Sum.elim C.y C.W)

end Chart

end Desingularization.LogResolution.ValuationCenters

end Chart

section ChartBasic

section EtaleChartDefs

open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.ValuationCenters

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

def centerSubalgebra (B : Subalgebra k Ω) : Subalgebra k Ω where
  carrier := centerSet w B
  mul_mem' := by
    rintro _ _ ⟨g, hg, h, hh, h1, rfl⟩ ⟨g', hg', h', hh', h1', rfl⟩
    exact ⟨g * g', mul_mem hg hg', h * h', mul_mem hh hh', by simp [h1, h1'], by rw [div_mul_div_comm]⟩
  add_mem' := by
    rintro _ _ ⟨g, hg, h, hh, h1, rfl⟩ ⟨g', hg', h', hh', h1', rfl⟩
    have h0 : h ≠ 0 := by rintro rfl; simp at h1
    have h0' : h' ≠ 0 := by rintro rfl; simp at h1'
    exact ⟨g * h' + h * g', add_mem (mul_mem hg hh') (mul_mem hh hg'), h * h', mul_mem hh hh',
      by simp [h1, h1'], by rw [div_add_div _ _ h0 h0']⟩
  algebraMap_mem' c := ⟨algebraMap k Ω c, B.algebraMap_mem c, 1, one_mem _, by simp, by simp⟩

def MemIdealSpan (R : Subalgebra k Ω) {ι : Type} [Fintype ι] (z : ι → Ω) (f : Ω) : Prop :=
  ∃ a : ι → Ω, (∀ i, a i ∈ R) ∧ f = ∑ i, a i * z i

noncomputable def laurentMonomial {ι : Type} [Fintype ι] (u : ι → Ω) (a : ι → ℤ) : Ω := ∏ i, u i ^ a i

namespace Chart
variable {w} {K K' : IntermediateField k Ω} (C : Chart w K)

def params : Fin C.r ⊕ Fin C.c → Ω := Sum.elim C.x C.y

end Chart
end Desingularization.LogResolution.ValuationCenters

end EtaleChartDefs

section CenterSubalgebra

open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.ValuationCenters

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
variable {κg : Subfield Ω}

theorem mem_centerSubalgebra {B : Subalgebra k Ω} {f : Ω} :
    f ∈ centerSubalgebra w B ↔ ∃ g ∈ B, ∃ h ∈ B, w h = 1 ∧ f = g / h := Iff.rfl

theorem coe_centerSubalgebra (B : Subalgebra k Ω) : (centerSubalgebra w B : Set Ω) = centerSet w B := rfl

theorem le_centerSubalgebra (B : Subalgebra k Ω) : B ≤ centerSubalgebra w B :=
  fun f hf => ⟨f, hf, 1, one_mem _, by simp, by simp⟩

theorem inv_mem_centerSubalgebra {B : Subalgebra k Ω} {e : Ω} (he : e ∈ centerSubalgebra w B) (h1 : w e = 1) :
    e⁻¹ ∈ centerSubalgebra w B := by
  obtain ⟨g, hg, h, hh, hh1, rfl⟩ := he
  have hg1 : w g = 1 := by rw [map_div₀, hh1, div_one] at h1; exact h1
  exact ⟨h, hh, g, hg, hg1, by rw [inv_div]⟩

theorem valuation_le_one_of_mem_centerSubalgebra {B : Subalgebra k Ω} (hB : ∀ f ∈ B, w f ≤ 1) : ∀ f ∈ centerSubalgebra w B, w f ≤ 1 := by
  rintro _ ⟨g, hg, h, hh, h1, rfl⟩
  rw [map_div₀, h1, div_one]
  exact hB g hg

theorem centerSubalgebra_le_field {B : Subalgebra k Ω} {K : IntermediateField k Ω} (h : B ≤ K.toSubalgebra) :
    centerSubalgebra w B ≤ K.toSubalgebra := by
  rintro _ ⟨g, hg, h', hh, _, rfl⟩
  exact K.div_mem (h hg) (h hh)

theorem IsAffineModel.le {K : IntermediateField k Ω} {A : Subalgebra k Ω} (h : IsAffineModel κg w K A) :
    A ≤ K.toSubalgebra :=
  fun f hf => (h.2.2 f).2 ⟨f, hf, 1, one_mem _, by simp⟩

theorem IsAffineModel.exists_finset_eq_adjoin {K : IntermediateField k Ω} {A : Subalgebra k Ω} (h : IsAffineModel κg w K A) :
    ∃ S : Finset Ω, A = Algebra.adjoin k ((κg : Set Ω) ∪ ↑S) :=
  h.1.2.2

theorem IsAffineModel.ground_mem {K : IntermediateField k Ω} {A : Subalgebra k Ω} (h : IsAffineModel κg w K A) :
    ∀ c ∈ κg, c ∈ A :=
  h.1.1

section
variable {R R' : Subalgebra k Ω} {ι : Type} [Fintype ι] {z : ι → Ω} {f g : Ω}

theorem MemIdealSpan.valuation_lt_one (hR : ∀ f ∈ R, w f ≤ 1) (hz : ∀ i, w (z i) < 1) (hf : MemIdealSpan R z f) :
    w f < 1 := by
  obtain ⟨a, ha, rfl⟩ := hf
  refine w.map_sum_lt one_ne_zero fun i _ => ?_
  rw [map_mul]
  calc w (a i) * w (z i) ≤ 1 * w (z i) :=
        mul_le_mul_of_nonneg_right (hR _ (ha i)) (by positivity)
    _ < 1 := by rw [one_mul]; exact hz i

theorem memIdealSpan_iff_mem_span (hz : ∀ i, z i ∈ R) (f : R) :
    MemIdealSpan R z f ↔ f ∈ Ideal.span (Set.range fun i => (⟨z i, hz i⟩ : R)) := by
  simp only [Ideal.span, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨a, ha, hf⟩
    exact ⟨fun i => ⟨a i, ha i⟩, Subtype.ext (by simp [hf])⟩
  · rintro ⟨c, hc⟩
    exact ⟨fun i => c i, fun i => (c i).2, by rw [← hc]; simp⟩

theorem memIdealSpan_sumElim_iff {r c : ℕ} {x : Fin r → Ω} {y : Fin c → Ω} : MemIdealSpan R (Sum.elim x y) f ↔
    ∃ (a : Fin r → Ω) (b : Fin c → Ω), (∀ i, a i ∈ R) ∧ (∀ j, b j ∈ R) ∧
      f = ∑ i, a i * x i + ∑ j, b j * y j := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a ∘ Sum.inl, a ∘ Sum.inr, fun i => ha _, fun j => ha _,
      by rw [Fintype.sum_sum_type]; rfl⟩
  · rintro ⟨a, b, ha, hb, rfl⟩
    exact ⟨Sum.elim a b, by rintro (i | j); exacts [ha i, hb j],
      by rw [Fintype.sum_sum_type]; simp⟩

end

section
variable {ι : Type} [Fintype ι] {u : ι → Ω}

theorem laurentMonomial_neg (a : ι → ℤ) : laurentMonomial u (-a) = (laurentMonomial u a)⁻¹ := by
  simp [laurentMonomial, zpow_neg, Finset.prod_inv_distrib]

end

end Desingularization.LogResolution.ValuationCenters

end CenterSubalgebra

open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.ValuationCenters

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

namespace Chart
variable {K K' : IntermediateField k Ω} (C : Chart w K) {A A' : Subalgebra k Ω} {f g : Ω}

theorem exists_isAffineModel : ∃ (κ : Subfield Ω) (B : Subalgebra k Ω), IsAffineModel κ w K B ∧ C.R = centerSubalgebra w B := by
  obtain ⟨κ, B, hB, h⟩ := C.aff
  exact ⟨κ, B, hB, SetLike.coe_injective (h.trans (coe_centerSubalgebra (w := w) B).symm)⟩

theorem valuation_le_one (hf : f ∈ C.R) : w f ≤ 1 := by
  obtain ⟨κ, B, hB, h⟩ := C.exists_isAffineModel
  rw [h] at hf
  exact valuation_le_one_of_mem_centerSubalgebra hB.2.1 f hf

theorem mem_field_of_mem_ring (hf : f ∈ C.R) : f ∈ K := by
  obtain ⟨κ, B, hB, h⟩ := C.exists_isAffineModel
  rw [h] at hf
  exact centerSubalgebra_le_field (fun g hg => (hB.2.2 g).2 ⟨g, hg, 1, one_mem _, by simp⟩) hf

theorem inv_mem (hf : f ∈ C.R) (h1 : w f = 1) : f⁻¹ ∈ C.R := by
  obtain ⟨κ, B, -, h⟩ := C.exists_isAffineModel
  rw [h] at hf ⊢
  exact inv_mem_centerSubalgebra hf h1

theorem exists_eq_div (hf : f ∈ K) : ∃ g ∈ C.R, ∃ h ∈ C.R, h ≠ 0 ∧ f = g / h := by
  obtain ⟨κ, B, hB, hR⟩ := C.exists_isAffineModel
  have hBR : B ≤ C.R := by rw [hR]; exact le_centerSubalgebra B
  obtain ⟨g, hg, h, hh, rfl⟩ := (hB.2.2 f).1 hf
  by_cases h0 : h = 0
  · exact ⟨0, C.R.zero_mem, 1, C.R.one_mem, one_ne_zero, by simp [h0]⟩
  · exact ⟨g, hBR hg, h, hBR hh, h0, rfl⟩

private lemma isNoetherianRing_subringClosure_range_union (A : Type u) [Field A] (ψ : A →+* Ω) (s : Finset Ω) :
    IsNoetherianRing (Subring.closure (Set.range ψ ∪ (s : Set Ω))) := by
  letI := ψ.toAlgebra
  have h : Subring.closure (Set.range ψ ∪ (s : Set Ω)) = (Algebra.adjoin A (s : Set Ω)).toSubring := by
    rw [Algebra.adjoin_eq_ring_closure]; rfl
  rw [h]
  have : Algebra.FiniteType A (Algebra.adjoin A (s : Set Ω)) :=
    Algebra.FiniteType.adjoin_of_finite s.finite_toSet
  exact Algebra.FiniteType.isNoetherianRing A (Algebra.adjoin A (s : Set Ω))

theorem isNoetherianRing (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) : IsNoetherianRing C.R := by
  obtain ⟨κ, B, hB, hR⟩ := C.exists_isAffineModel
  have hBR : B ≤ C.R := by rw [hR]; exact le_centerSubalgebra B
  obtain ⟨hκB, -, S, hS⟩ := hB.1
  have hcl : B.toSubring = Subring.closure (Set.range κ.subtype ∪ (S : Set Ω)) := by
    apply le_antisymm
    · rw [hS, Algebra.adjoin_eq_ring_closure]
      apply (Subring.closure_le).2
      rintro x (⟨c, rfl⟩ | hx | hx)
      · exact Subring.subset_closure (Or.inl ⟨⟨_, (bot_le : (⊥ : Subfield Ω) ≤ κ) (hk c)⟩, rfl⟩)
      · exact Subring.subset_closure (Or.inl ⟨⟨x, hx⟩, rfl⟩)
      · exact Subring.subset_closure (Or.inr hx)
    · apply (Subring.closure_le).2
      rintro x (⟨c, rfl⟩ | hx)
      · exact Subalgebra.mem_toSubring.2 (hκB c c.2)
      · show x ∈ B
        rw [hS]
        exact Algebra.subset_adjoin (Or.inr hx)
  have : IsNoetherianRing B := by
    have h := isNoetherianRing_subringClosure_range_union (↥κ) κ.subtype S
    rw [← hcl] at h
    exact h
  letI : Algebra B C.R := (Subalgebra.inclusion hBR).toRingHom.toAlgebra
  let M : Submonoid B :=
    { carrier := {h | w (h : Ω) = 1}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_ofPred_eq, Subalgebra.coe_mul, map_mul] at ha hb ⊢
        rw [ha, hb, one_mul]
      one_mem' := by simp }
  have : IsLocalization M C.R := by
    rw [isLocalization_iff]
    refine ⟨fun y => ?_, fun z => ?_, fun {x y} hxy => ⟨1, ?_⟩⟩
    · have hy : w ((y : B) : Ω) = 1 := y.2
      have h0 : ((y : B) : Ω) ≠ 0 := by intro h; rw [h] at hy; simp at hy
      refine isUnit_iff_exists_inv.2 ⟨⟨((y : B) : Ω)⁻¹, C.inv_mem (hBR (y : B).2) hy⟩, ?_⟩
      apply Subtype.ext
      change ((y : B) : Ω) * ((y : B) : Ω)⁻¹ = 1
      exact mul_inv_cancel₀ h0
    · have hz : (z : Ω) ∈ centerSubalgebra w B := by rw [← hR]; exact z.2
      obtain ⟨g, hg, h, hh, hh1, hz'⟩ := mem_centerSubalgebra.1 hz
      have h0 : h ≠ 0 := by intro h'; rw [h'] at hh1; simp at hh1
      refine ⟨(⟨g, hg⟩, ⟨⟨h, hh⟩, hh1⟩), Subtype.ext ?_⟩
      change (z : Ω) * h = g
      rw [hz', div_mul_cancel₀ _ h0]
    · have hxy' : ((algebraMap B C.R x : C.R) : Ω) = algebraMap B C.R y := congrArg Subtype.val hxy
      have hxy'' : x = y := Subtype.ext hxy'
      rw [hxy'']
  exact IsLocalization.isNoetherianRing M C.R inferInstance

theorem monomialParams_ne_zero (i : Fin C.r) : C.x i ≠ 0 := C.valIndep.1 i

theorem coordinates_mem (i : C.CoordinateIndex) : C.coordinates i ∈ C.R := by
  rcases i with i | i | i
  · exact (C.x_mem i).1
  · exact (C.y_mem i).1
  · exact C.W_mem i

theorem params_mem_and_valuation_lt_one (i : Fin C.r ⊕ Fin C.c) : C.params i ∈ C.R ∧ w (C.params i) < 1 := by
  rcases i with i | i
  · exact C.x_mem i
  · exact C.y_mem i

theorem memIdealSpan_params (hf : f ∈ C.R) (h1 : w f < 1) : MemIdealSpan C.R C.params f := by
  show MemIdealSpan C.R (Sum.elim C.x C.y) f
  exact memIdealSpan_sumElim_iff.2 (C.max_eq f hf h1)

end Chart

end Desingularization.LogResolution.ValuationCenters

end ChartBasic

open IntermediateField Polynomial
open scoped NNReal
universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.ChartProperties
open Desingularization.LogResolution.ValuationCenters

section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]

def HasPDegree (K : IntermediateField k Ω) (n : ℕ) : Prop := Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.HasPDegree (ringExpChar Ω) K n

end

variable (k : Type u) [Field k] (Ω : Type u) [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0)

def CoordinatesPSpanAndPDegree : Prop := ∀ (K : IntermediateField k Ω) (C : Chart w K),
  Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PSpansWithin (ringExpChar Ω) (C.R : Set Ω) C.coordinates ∧ HasPDegree K (C.r + C.c + C.s)
def CoordinateIdealsPrime : Prop := ∀ (K : IntermediateField k Ω) (C : Chart w K) (J : Finset (Fin C.r ⊕ Fin C.c)),
  (∀ f ∈ C.R, ∀ g ∈ C.R, MemIdealSpan C.R (fun j : J => C.params j) (f * g) →
    MemIdealSpan C.R (fun j : J => C.params j) f ∨ MemIdealSpan C.R (fun j : J => C.params j) g) ∧
  ∀ i ∉ J, ¬ MemIdealSpan C.R (fun j : J => C.params j) (C.params i)
def ChartRingIsIntegrallyClosed : Prop := ∀ (K : IntermediateField k Ω) (C : Chart w K), ∀ f ∈ K, IsIntegral C.R f → f ∈ C.R
def ChartRingIsRegularLocal : Prop := ∀ (K : IntermediateField k Ω) (C : Chart w K), ∃ _ : IsRegularLocalRing C.R,
  ringKrullDim C.R = (C.r + C.c : ℕ) ∧ ∀ f : C.R, f ∈ IsLocalRing.maximalIdeal C.R ↔ w f < 1

end Desingularization.LogResolution.ThickLocalUniformization.ChartProperties
