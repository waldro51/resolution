module

public import Desingularization.LogResolution.PurelyInseparableApproximation.EtalePresentation
public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure

@[expose] public section

section PPowerSubalgebra

universe u
namespace Desingularization.LogResolution.DeckTransformations.PPowerSubalgebra
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis
open scoped Pointwise

variable {p : ℕ} {B K : Type u} [Field B] [Field K] [Algebra B K] {m : ℕ}

def pPowerGenerators (p : ℕ) (y : Fin m → K) (R : Subalgebra B K) : Set K :=
  {x | ∃ (J : Fin m → Fin p) (r : K), r ∈ R ∧ x = evalMonomial y J * r ^ p}

noncomputable def pPowerSpan (p : ℕ) (y : Fin m → K) (R : Subalgebra B K) : Submodule B K :=
  Submodule.span B (pPowerGenerators p y R)

lemma evalMonomial_mul_evalMonomial [hp : Fact p.Prime] (y : Fin m → K) (J J' : Fin m → Fin p) :
    evalMonomial y J * evalMonomial y J' = evalMonomial y (fun i => ⟨((J i : ℕ) + J' i) % p, Nat.mod_lt _ hp.out.pos⟩) *
      (∏ i, y i ^ (((J i : ℕ) + J' i) / p)) ^ p := by
  simp only [evalMonomial, ← Finset.prod_mul_distrib, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← pow_add, ← pow_mul, ← pow_add, mul_comm _ p, Nat.mod_add_div]

lemma pPowerGenerators_mul_self_subset [hp : Fact p.Prime] (y : Fin m → K) (R : Subalgebra B K) (hy : ∀ i, y i ∈ R) :
    pPowerGenerators p y R * pPowerGenerators p y R ⊆ pPowerGenerators p y R := by
  rintro _ ⟨x, ⟨J, r, hr, rfl⟩, x', ⟨J', r', hr', rfl⟩, rfl⟩
  refine ⟨fun i => ⟨((J i : ℕ) + J' i) % p, Nat.mod_lt _ hp.out.pos⟩,
    r * r' * ∏ i, y i ^ (((J i : ℕ) + J' i) / p),
    R.mul_mem (R.mul_mem hr hr') (R.prod_mem fun i _ => R.pow_mem (hy i) _), ?_⟩
  show evalMonomial y J * r ^ p * (evalMonomial y J' * r' ^ p) = _
  have h := evalMonomial_mul_evalMonomial y J J'
  rw [mul_pow, mul_pow]
  linear_combination (r ^ p * r' ^ p) * h

lemma one_mem_pPowerSpan [hp : Fact p.Prime] (y : Fin m → K) (R : Subalgebra B K) : (1 : K) ∈ pPowerSpan p y R :=
  Submodule.subset_span ⟨fun _ => ⟨0, hp.out.pos⟩, 1, R.one_mem, by simp [evalMonomial]⟩

lemma mul_mem_pPowerSpan [Fact p.Prime] (y : Fin m → K) (R : Subalgebra B K) (hy : ∀ i, y i ∈ R)
    (a b : K) (ha : a ∈ pPowerSpan p y R) (hb : b ∈ pPowerSpan p y R) : a * b ∈ pPowerSpan p y R := by
  have h := Submodule.mul_mem_mul ha hb
  rw [pPowerSpan, Submodule.span_mul_span] at h
  exact Submodule.span_mono (pPowerGenerators_mul_self_subset y R hy) h

noncomputable def pPowerSubalgebra [Fact p.Prime] (y : Fin m → K) (R : Subalgebra B K) (hy : ∀ i, y i ∈ R) :
    Subalgebra B K :=
  (pPowerSpan p y R).toSubalgebra (one_mem_pPowerSpan y R) (fun a b => mul_mem_pPowerSpan y R hy a b)

lemma mem_pPowerSubalgebra_iff [Fact p.Prime] (y : Fin m → K) (R : Subalgebra B K) (hy : ∀ i, y i ∈ R) (x : K) :
    x ∈ pPowerSubalgebra (p := p) y R hy ↔ x ∈ pPowerSpan p y R := Iff.rfl

lemma pow_mem_pPowerSubalgebra [hp : Fact p.Prime] (y : Fin m → K) (R : Subalgebra B K) (hy : ∀ i, y i ∈ R)
    (r : K) (hr : r ∈ R) : r ^ p ∈ pPowerSubalgebra (p := p) y R hy :=
  Submodule.subset_span ⟨fun _ => ⟨0, hp.out.pos⟩, r, hr, by simp [evalMonomial]⟩

lemma generator_mem_pPowerSubalgebra [hp : Fact p.Prime] (y : Fin m → K) (R : Subalgebra B K) (hy : ∀ i, y i ∈ R)
    (l : Fin m) : y l ∈ pPowerSubalgebra (p := p) y R hy := by
  refine Submodule.subset_span ⟨fun i => if i = l then ⟨1, hp.out.one_lt⟩ else ⟨0, hp.out.pos⟩,
    1, R.one_mem, ?_⟩
  simp only [evalMonomial, one_pow, mul_one]
  rw [Finset.prod_eq_single l]
  · simp
  · intro i _ hi; simp [hi]
  · simp

lemma adjoin_le_pPowerSubalgebra [Fact p.Prime] (y : Fin m → K) (R : Subalgebra B K) (hy : ∀ i, y i ∈ R) :
    Algebra.adjoin B (Set.range y) ≤ pPowerSubalgebra (p := p) y R hy :=
  Algebra.adjoin_le (by rintro _ ⟨l, rfl⟩; exact generator_mem_pPowerSubalgebra y R hy l)

lemma inv_mem_pPowerSubalgebra [hp : Fact p.Prime] (y : Fin m → K) (R : Subalgebra B K) (hy : ∀ i, y i ∈ R)
    (b : K) (hb : b ∈ Algebra.adjoin B (Set.range y)) (hbR : b⁻¹ ∈ R) :
    b⁻¹ ∈ pPowerSubalgebra (p := p) y R hy := by
  by_cases h0 : b = 0
  · rw [h0, inv_zero]; exact Subalgebra.zero_mem _
  have e : b⁻¹ = b ^ (p - 1) * (b⁻¹) ^ p := by
    have : b ^ p = b ^ (p - 1) * b := by rw [← pow_succ, Nat.sub_add_cancel hp.out.pos]
    rw [inv_pow, this, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ h0), one_mul]
  rw [e]
  exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (adjoin_le_pPowerSubalgebra y R hy hb) _)
    (pow_mem_pPowerSubalgebra y R hy _ hbR)

end Desingularization.LogResolution.DeckTransformations.PPowerSubalgebra

end PPowerSubalgebra

section PPowerSubalgebraSeparable

universe u
namespace Desingularization.LogResolution.DeckTransformations.PPowerSubalgebra
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis IntermediateField

variable {p : ℕ} {B K : Type u} [Field B] [Field K] [Algebra B K] {m : ℕ}

lemma exists_finset_mem_pPowerSubalgebra_of_isSeparable [hp : Fact p.Prime] [CharP B p] (y : Fin m → K) (z : K)
    (hz : IsSeparable (IntermediateField.adjoin B (Set.range y)) z) :
    ∃ D : Finset K, (∀ d ∈ D, d ∈ Algebra.adjoin B (Set.range y)) ∧
      ∀ (R : Subalgebra B K) (hy : ∀ i, y i ∈ R), z ∈ R → (∀ d ∈ D, d⁻¹ ∈ R) →
        z ∈ pPowerSubalgebra (p := p) y R hy := by
  classical
  set L := IntermediateField.adjoin B (Set.range y)
  have : CharP L p := charP_of_injective_algebraMap (algebraMap B L).injective p
  have : ExpChar L p := ExpChar.prime hp.out
  have h1 : L⟮z⟯ = L⟮z ^ p⟯ :=
    IntermediateField.adjoin_simple_eq_adjoin_pow_expChar_of_isSeparable L K hz p
  have hzm : z ∈ L⟮z ^ p⟯ := h1 ▸ IntermediateField.mem_adjoin_simple_self L z
  have hint : IsAlgebraic L (z ^ p) := (hz.isIntegral.pow p).isAlgebraic
  rw [← IntermediateField.mem_toSubalgebra,
    IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint,
    Algebra.adjoin_singleton_eq_range_aeval] at hzm
  obtain ⟨q, hq⟩ := hzm
  have hc : ∀ i, ∃ a ∈ Algebra.adjoin B (Set.range y), ∃ b ∈ Algebra.adjoin B (Set.range y),
      ((q.coeff i : L) : K) = a / b := fun i =>
    IntermediateField.mem_adjoin_iff_div.mp (q.coeff i).2
  choose a ha b hb hab using hc
  refine ⟨(Finset.range (q.natDegree + 1)).image b, ?_, ?_⟩
  · intro d hd
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hd
    exact hb i
  · intro R hy hzR hD
    have hq' : z = ∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i • (z ^ p) ^ i := by
      rw [← Polynomial.aeval_eq_sum_range]
      exact hq.symm
    rw [hq']
    refine Subalgebra.sum_mem _ fun i hi => ?_
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply, hab i, div_eq_mul_inv]
    refine Subalgebra.mul_mem _ (Subalgebra.mul_mem _ (adjoin_le_pPowerSubalgebra y R hy (ha i))
      (inv_mem_pPowerSubalgebra y R hy _ (hb i) (hD _ (Finset.mem_image_of_mem b hi)))) ?_
    exact Subalgebra.pow_mem _ (pow_mem_pPowerSubalgebra y R hy z hzR) _

end Desingularization.LogResolution.DeckTransformations.PPowerSubalgebra

end PPowerSubalgebraSeparable

section EtalePresentation

universe u
namespace Desingularization.LogResolution.DeckTransformations
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.DeckTransformations.PPowerSubalgebra

theorem existsEtalePresentation {p : ℕ} [hp : Fact p.Prime] : ExistsEtalePresentation.{u} p := by
  intro B K _ _ _ _ _ m y S _ hsep
  classical
  obtain ⟨σ, hσ⟩ := (‹Algebra.EssFiniteType B K›).cond
  rw [Algebra.essFiniteType_cond_iff] at hσ
  have hA := fun z : K => exists_finset_mem_pPowerSubalgebra_of_isSeparable (p := p) y z (hsep z)
  choose D hD1 hD2 using hA
  set Z : Finset K := S ∪ σ
  set G : Finset K := Z ∪ Finset.univ.image y ∪ (Z.biUnion D).image (·⁻¹) with hG
  have hZG : ∀ z ∈ Z, z ∈ G := fun z hz => by simp [hG, hz]
  have hyG : ∀ l, y l ∈ G := fun l => by
    simp only [hG, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inl (Or.inr ⟨l, rfl⟩)
  have hDG : ∀ z ∈ Z, ∀ d ∈ D z, d⁻¹ ∈ G := fun z hz d hd => by
    simp only [hG, Finset.mem_union]
    exact Or.inr (Finset.mem_image_of_mem _ (Finset.mem_biUnion.mpr ⟨z, hz, hd⟩))
  refine ⟨G, fun s hs => hZG s (Finset.mem_union_left _ hs), hyG, ?_, ?_⟩
  · intro g
    obtain ⟨t, ht, htu, hgt⟩ := hσ g
    have hle : Algebra.adjoin B (σ : Set K) ≤ Algebra.adjoin B (G : Set K) :=
      Algebra.adjoin_mono fun x hx => hZG x (Finset.mem_union_right _ hx)
    exact ⟨t, htu.ne_zero, hle ht, hle hgt⟩
  · intro g hg
    set R := Algebra.adjoin B (G : Set K)
    have hyR : ∀ i, y i ∈ R := fun i => Algebra.subset_adjoin (hyG i)
    have hle : R ≤ pPowerSubalgebra (p := p) y R hyR := by
      refine Algebra.adjoin_le fun x hx => ?_
      simp only [hG, Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_image,
        Finset.mem_univ, true_and, Finset.mem_biUnion] at hx
      rcases hx with (hx | ⟨l, rfl⟩) | ⟨d, ⟨z, hz, hd⟩, rfl⟩
      · exact hD2 x R hyR (Algebra.subset_adjoin (hZG x hx))
          fun d hd => Algebra.subset_adjoin (hDG x hx d hd)
      · exact generator_mem_pPowerSubalgebra y R hyR l
      · exact inv_mem_pPowerSubalgebra y R hyR d (hD1 z d hd) (Algebra.subset_adjoin (hDG z hz d hd))
    obtain ⟨n, f, gg, hsum⟩ := Submodule.mem_span_set'.mp ((mem_pPowerSubalgebra_iff y R hyR g).mp (hle hg))
    choose J r hr hgr using fun i => (gg i).2
    refine ⟨n, f, J, r, hr, ?_⟩
    rw [← hsum]
    exact Finset.sum_congr rfl fun i _ => by rw [hgr i]

end Desingularization.LogResolution.DeckTransformations

end EtalePresentation
