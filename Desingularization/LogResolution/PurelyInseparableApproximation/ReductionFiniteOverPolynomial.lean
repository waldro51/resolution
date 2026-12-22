module

public import Desingularization.LogResolution.PurelyInseparableApproximation.TateSpanFiniteness
public import Desingularization.NoetherNormalization.IntegralElements
public import Desingularization.NoetherNormalization.NoetherNormalizationAdjoin
public import Desingularization.NoetherNormalization.SpanOfMulMem
public import Mathlib.RingTheory.MvPolynomial.Tower

@[expose] public section

section IntegralAdjoinAlgebraic

open Polynomial

universe u

namespace Desingularization.LogResolution.DeckTransformations.IntegralAdjoin

theorem isIntegral_adjoin_of_relation_algebraicClosure {k₀ κ : Type u} [Field k₀] [Field κ] [Algebra k₀ κ] {m : ℕ}
    (w : Fin m → MvPolynomial (Fin m) κ) (f : MvPolynomial (Fin m) κ) (n : ℕ)
    (c : Fin n → MvPolynomial (Fin m) (algebraicClosure k₀ κ))
    (h : f ^ n + ∑ i, MvPolynomial.aeval w (c i) * f ^ (i : ℕ) = 0) :
    IsIntegral (Algebra.adjoin k₀ (Set.range w)) f := by
  let K := algebraicClosure k₀ κ
  let U : Subalgebra k₀ (MvPolynomial (Fin m) κ) :=
    Algebra.adjoin k₀ (Set.range w ∪ Set.range (algebraMap K (MvPolynomial (Fin m) κ)))
  have hUmem : ∀ p : MvPolynomial (Fin m) K, MvPolynomial.aeval w p ∈ U := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [MvPolynomial.aeval_C]
      exact Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩)
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul, MvPolynomial.aeval_X]
      exact mul_mem hp (Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩))
  have hfU : IsIntegral U f := Desingularization.FiniteGeneration.NoetherNormalization.isIntegral_of_monic_eq_zero U f n _ (fun i => hUmem _) h
  refine Desingularization.FiniteGeneration.NoetherNormalization.isIntegral_trans _ U ?_ hfU
  intro u hu
  have hle : U ≤ (integralClosure (Algebra.adjoin k₀ (Set.range w)) _).restrictScalars k₀ := by
    rw [Algebra.adjoin_le_iff]
    rintro _ (⟨i, rfl⟩ | ⟨x, rfl⟩)
    · exact isIntegral_algebraMap
        (x := (⟨w i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : Algebra.adjoin k₀ (Set.range w)))
    · have h1 : IsIntegral k₀ (x : κ) := (mem_algebraicClosure_iff.1 x.2).isIntegral
      have h2 := h1.map (IsScalarTower.toAlgHom k₀ κ (MvPolynomial (Fin m) κ))
      have e : algebraMap K (MvPolynomial (Fin m) κ) x = algebraMap κ (MvPolynomial (Fin m) κ) x := rfl
      show IsIntegral _ (algebraMap K (MvPolynomial (Fin m) κ) x)
      rw [e]
      exact h2.tower_top
  exact hle hu

set_option maxHeartbeats 800000 in
theorem isIntegral_adjoin_of_isIntegral_of_isAlgebraic {k₀ κ : Type u} [Field k₀] [Field κ] [IsAlgClosed κ] [Algebra k₀ κ] {m : ℕ}
    (hF : Desingularization.LogResolution.DeckTransformations.LinearDisjointOfFreeOverAlgClosed.{u}) (w : Fin m → MvPolynomial (Fin m) κ) (hw : AlgebraicIndependent κ w)
    (f : MvPolynomial (Fin m) κ) (hint : IsIntegral (Algebra.adjoin κ (Set.range w)) f)
    (halg : IsAlgebraic (Algebra.adjoin k₀ (Set.range w)) f) :
    IsIntegral (Algebra.adjoin k₀ (Set.range w)) f := by
  classical
  let K := algebraicClosure k₀ κ
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed k₀
  let ι := algebraMap (MvPolynomial (Fin m) κ) (FractionRing (MvPolynomial (Fin m) κ))
  have hι : Function.Injective ι := IsFractionRing.injective _ _
  let w' : Fin m → FractionRing (MvPolynomial (Fin m) κ) := fun i => ι (w i)
  obtain ⟨n, a, ha, heq⟩ := Desingularization.FiniteGeneration.NoetherNormalization.exists_monic_eq_zero_of_isIntegral _ f hint
  have hc : ∀ i, ∃ c : MvPolynomial (Fin m) κ, MvPolynomial.aeval w c = a i := by
    intro i
    have := ha i
    rw [Algebra.adjoin_range_eq_range_aeval] at this
    exact this
  choose c hc using hc
  let L0 : IntermediateField K (FractionRing (MvPolynomial (Fin m) κ)) :=
    IntermediateField.adjoin K (Set.range w')
  let A : IntermediateField K (FractionRing (MvPolynomial (Fin m) κ)) :=
    (algebraicClosure L0 (FractionRing (MvPolynomial (Fin m) κ))).restrictScalars K
  let B : IntermediateField K (FractionRing (MvPolynomial (Fin m) κ)) :=
    (IsScalarTower.toAlgHom K κ (FractionRing (MvPolynomial (Fin m) κ))).fieldRange
  have hmemA : ∀ z, IsAlgebraic L0 z → z ∈ A := fun z hz =>
    (IntermediateField.mem_restrictScalars _).2 (mem_algebraicClosure_iff.2 hz)
  have hwA : ∀ i, w' i ∈ A := fun i => hmemA _ (by
    have : w' i = algebraMap L0 _ ⟨w' i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩ := rfl
    rw [this]; exact isAlgebraic_algebraMap _)
  have hT0L0 : ∀ r ∈ Algebra.adjoin k₀ (Set.range w), ι r ∈ L0 := by
    intro r hr
    induction hr using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
    | algebraMap x =>
      rw [show ι (algebraMap k₀ _ x) = algebraMap K _ (algebraMap k₀ K x) from
        (IsScalarTower.algebraMap_apply k₀ _ _ x).symm.trans
          (IsScalarTower.algebraMap_apply k₀ K _ x)]
      exact IntermediateField.algebraMap_mem _ _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  have hfA : ι f ∈ A := by
    apply hmemA
    let φ : Algebra.adjoin k₀ (Set.range w) →+* L0 :=
      { toFun := fun r => ⟨ι r, hT0L0 r r.2⟩, map_one' := by ext; simp,
        map_mul' := fun x y => by ext; simp, map_zero' := by ext; simp,
        map_add' := fun x y => by ext; simp }
    exact Desingularization.FiniteGeneration.NoetherNormalization.isAlgebraic_map_of_injective φ (fun x y h => Subtype.ext (hι (congrArg Subtype.val h))) ι
      (fun _ => rfl) halg
  have hB : AlgebraicIndependent B w' := by
    have hw' : AlgebraicIndependent κ w' :=
      hw.map' (f := IsScalarTower.toAlgHom κ _ (FractionRing (MvPolynomial (Fin m) κ))) hι
    let e := AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom K κ (FractionRing (MvPolynomial (Fin m) κ)))
    exact (algebraicIndependent_ringHom_iff_of_comp_eq e (RingHom.id _) Function.injective_id
      (RingHom.ext fun _ => rfl)).2 hw'
  have hLD : A.LinearDisjoint B := hF K _ A B m w' hwA hB (fun z hz =>
    mem_algebraicClosure_iff.1 ((IntermediateField.mem_restrictScalars _).1 hz))
  obtain ⟨π, hπ⟩ := Desingularization.FiniteGeneration.NoetherNormalization.exists_linearMap_apply_eq_one (K := K) (1 : B) one_ne_zero
  let mon : (Fin m →₀ ℕ) → FractionRing (MvPolynomial (Fin m) κ) := fun d => d.prod (fun j e => w' j ^ e)
  have hmon : ∀ d, mon d ∈ A := fun d => by
    unfold mon Finsupp.prod; exact prod_mem fun j _ => pow_mem (hwA j) _
  let bb : Fin n → (Fin m →₀ ℕ) → B := fun i d =>
    ⟨algebraMap κ _ ((c i).coeff d), ⟨(c i).coeff d, rfl⟩⟩
  let aa : Fin n → (Fin m →₀ ℕ) → A := fun i d =>
    ⟨mon d * ι f ^ (i : ℕ), mul_mem (hmon d) (pow_mem hfA _)⟩
  have hexp : ∀ p : MvPolynomial (Fin m) κ,
      ι (MvPolynomial.aeval w p) = ∑ d ∈ p.support, algebraMap κ _ (p.coeff d) * mon d := by
    intro p
    rw [← MvPolynomial.aeval_algebraMap_apply]
    conv_lhs => rw [p.as_sum]
    rw [map_sum]
    simp [MvPolynomial.aeval_monomial, mon, w', ι]
  have h0 : ((⟨ι f ^ n, pow_mem hfA n⟩ : A) : FractionRing (MvPolynomial (Fin m) κ)) *
      ((1 : B) : FractionRing (MvPolynomial (Fin m) κ)) + ∑ i ∈ Finset.univ, ∑ d ∈ (c i).support,
      (aa i d : FractionRing (MvPolynomial (Fin m) κ)) * (bb i d : FractionRing (MvPolynomial (Fin m) κ)) = 0 := by
    have := congrArg ι heq
    rw [map_add, map_sum, map_zero, map_pow] at this
    rw [← this]
    simp only [map_mul, ← hc, hexp, Finset.sum_mul, aa, bb, mul_one, map_pow, IntermediateField.coe_one]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun d _ => by ring
  have h1 := Desingularization.FiniteGeneration.NoetherNormalization.sum_smul_eq_zero_of_linearDisjoint A B hLD π _ 1 Finset.univ (fun i => (c i).support) aa bb h0
  let c' : Fin n → MvPolynomial (Fin m) K := fun i =>
    ∑ d ∈ (c i).support, MvPolynomial.monomial d (π (bb i d))
  have heq' : f ^ n + ∑ i, MvPolynomial.aeval w (c' i) * f ^ (i : ℕ) = 0 := by
    apply hι
    rw [map_zero, ← h1]
    simp only [map_add, map_sum, map_mul, map_pow, c', hπ, Algebra.smul_def,
      MvPolynomial.aeval_monomial, Finset.sum_mul, aa]
    simp only [map_one, one_mul]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun d _ => ?_)
    have e1 : ι (algebraMap K (MvPolynomial (Fin m) κ) (π (bb i d))) =
        algebraMap K (FractionRing (MvPolynomial (Fin m) κ)) (π (bb i d)) :=
      (IsScalarTower.algebraMap_apply K (MvPolynomial (Fin m) κ) _ _).symm
    have e2 : ι (d.prod fun j e => w j ^ e) = mon d := by
      simp only [mon, Finsupp.prod, map_prod, map_pow, w']
    rw [e1, e2, mul_assoc]
  exact isIntegral_adjoin_of_relation_algebraicClosure w f n c' heq'

end Desingularization.LogResolution.DeckTransformations.IntegralAdjoin

end IntegralAdjoinAlgebraic

section IntegralAevalSpan

open Polynomial

universe u

namespace Desingularization.LogResolution.DeckTransformations.IntegralAdjoin

set_option maxHeartbeats 800000 in
theorem exists_aeval_mul_mem_span_of_isIntegral {p : ℕ} {k₀ κ : Type u} [Field k₀] [CharP k₀ p] [Field κ] [Algebra k₀ κ] {m d : ℕ}
    (hN : Desingularization.LogResolution.DeckTransformations.NormalizationFiniteOfFFinite.{u} p) (hFF : Desingularization.LogResolution.DeckTransformations.IsFFinite p k₀) (R : Subalgebra k₀ (MvPolynomial (Fin m) κ))
    (w : Fin m → MvPolynomial (Fin m) κ) (hw : AlgebraicIndependent k₀ w)
    (e0 : Fin d → MvPolynomial (Fin m) κ) (he0 : ∀ i, e0 i ∈ R)
    (hrel : ∀ r ∈ R, ∃ (c0 : Algebra.adjoin k₀ (Set.range w)) (c : Fin d → Algebra.adjoin k₀ (Set.range w)),
      c0 ≠ 0 ∧ c0 • r = ∑ i, c i • e0 i)
    (hint : ∀ r ∈ R, IsIntegral (Algebra.adjoin k₀ (Set.range w)) r) :
    ∃ δ : MvPolynomial (Fin m) k₀, δ ≠ 0 ∧ ∀ r ∈ R,
      MvPolynomial.aeval w δ * r ∈ Submodule.span (Algebra.adjoin k₀ (Set.range w)) (Set.range e0) := by
  classical
  let ι := algebraMap (MvPolynomial (Fin m) κ) (FractionRing (MvPolynomial (Fin m) κ))
  have hι : Function.Injective ι := IsFractionRing.injective _ _
  let w' : Fin m → FractionRing (MvPolynomial (Fin m) κ) := fun i => ι (w i)
  let e' : Fin d → FractionRing (MvPolynomial (Fin m) κ) := fun i => ι (e0 i)
  let K0 : IntermediateField k₀ (FractionRing (MvPolynomial (Fin m) κ)) :=
    IntermediateField.adjoin k₀ (Set.range w')
  have hT0K0 : ∀ r ∈ Algebra.adjoin k₀ (Set.range w), ι r ∈ K0 := by
    intro r hr
    induction hr using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
    | algebraMap x =>
      rw [show ι (algebraMap k₀ _ x) = algebraMap k₀ _ x from
        (IsScalarTower.algebraMap_apply k₀ _ _ x).symm]
      exact IntermediateField.algebraMap_mem _ _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
  have hspan : ∀ r ∈ R, ι r ∈ Submodule.span K0 (Set.range e') := by
    intro r hr
    obtain ⟨c0, c, hc0, hc⟩ := hrel r hr
    have hne : ι c0 ≠ 0 := by
      intro h; apply hc0; exact Subtype.ext (hι (by rw [h]; simp))
    have h1 : ι c0 * ι r = ∑ i, ι (c i) * e' i := by
      have := congrArg ι hc
      simpa [Subalgebra.smul_def, map_sum, e'] using this
    have h2 : ι r = ∑ i, (ι (c i) / ι c0) * e' i := by
      calc ι r = (ι c0)⁻¹ * (ι c0 * ι r) := by field_simp
        _ = _ := by
          rw [h1, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by rw [div_eq_mul_inv]; ring
    rw [h2]
    refine Submodule.sum_mem _ fun i _ => ?_
    have hm : ι (c i) / ι c0 ∈ K0 := div_mem (hT0K0 _ (c i).2) (hT0K0 _ c0.2)
    have : (ι (c i) / ι c0) * e' i = (⟨_, hm⟩ : K0) • e' i := rfl
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let SR : Set (FractionRing (MvPolynomial (Fin m) κ)) := ι '' (R : Set (MvPolynomial (Fin m) κ))
  let φ : Algebra.adjoin k₀ (Set.range w) →+* K0 :=
    { toFun := fun t => ⟨ι t, hT0K0 t t.2⟩, map_one' := by ext; simp,
      map_mul' := fun x y => by ext; simp, map_zero' := by ext; simp,
      map_add' := fun x y => by ext; simp }
  have hintK0 : ∀ r ∈ R, IsIntegral K0 (ι r) := fun r hr =>
    Desingularization.FiniteGeneration.NoetherNormalization.isIntegral_map φ ι (fun _ => rfl) (hint r hr)
  have halgSR : ∀ z ∈ SR, IsAlgebraic K0 z := by
    rintro _ ⟨r, hr, rfl⟩; exact (hintK0 r hr).isAlgebraic
  let A : IntermediateField k₀ (FractionRing (MvPolynomial (Fin m) κ)) :=
    (IntermediateField.adjoin K0 SR).restrictScalars k₀
  have hAspan : ∀ a ∈ A, a ∈ Submodule.span K0 (Set.range e') := by
    intro a ha
    rw [IntermediateField.mem_restrictScalars, ← IntermediateField.mem_toSubalgebra,
      IntermediateField.adjoin_toSubalgebra_of_isAlgebraic halgSR, ← Subalgebra.mem_toSubmodule,
      Algebra.adjoin_eq_span] at ha
    refine Submodule.span_le.2 ?_ ha
    have hcl : Submonoid.closure SR ≤ R.toSubmonoid.map (ι : MvPolynomial (Fin m) κ →* _) := by
      rw [Submonoid.closure_le]
      rintro _ ⟨r, hr, rfl⟩
      exact ⟨r, hr, rfl⟩
    rintro z hz
    obtain ⟨r, hr, rfl⟩ := hcl hz
    exact hspan r hr
  have hwA : ∀ i, w' i ∈ A := fun i => by
    rw [IntermediateField.mem_restrictScalars]
    exact IntermediateField.algebraMap_mem (IntermediateField.adjoin K0 SR)
      (⟨w' i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩ : K0)
  have hRA : ∀ r ∈ R, ι r ∈ A := fun r hr => by
    rw [IntermediateField.mem_restrictScalars]
    exact IntermediateField.subset_adjoin _ _ ⟨r, hr, rfl⟩
  have hw' : AlgebraicIndependent k₀ w' :=
    hw.map' (f := IsScalarTower.toAlgHom k₀ _ (FractionRing (MvPolynomial (Fin m) κ))) hι
  obtain ⟨δ, c, hδ0, hδ⟩ := hN k₀ _ m d w' e' A hFF hw' hwA (fun i => hRA _ (he0 i)) hAspan
  refine ⟨δ, hδ0, fun r hr => ?_⟩
  obtain ⟨n, a, ha, heq⟩ := Desingularization.FiniteGeneration.NoetherNormalization.exists_monic_eq_zero_of_isIntegral _ r (hint r hr)
  have hf : ∀ i, ∃ f : MvPolynomial (Fin m) k₀, MvPolynomial.aeval w f = a i := by
    intro i
    have := ha i
    rw [Algebra.adjoin_range_eq_range_aeval] at this
    exact this
  choose f hf using hf
  have hA : ∀ q : MvPolynomial (Fin m) k₀, ι (MvPolynomial.aeval w q) = MvPolynomial.aeval w' q :=
    fun q => (MvPolynomial.aeval_algebraMap_apply (FractionRing (MvPolynomial (Fin m) κ)) w q).symm
  let N := Finset.univ.sup fun i => (f i).totalDegree
  have hdeg : ∀ i : Fin n, (f i).totalDegree ≤ (n - i) * N := by
    intro i
    have h1 : (f i).totalDegree ≤ N := Finset.le_sup (f := fun i => (f i).totalDegree) (Finset.mem_univ i)
    have h2 : 1 ≤ n - (i : ℕ) := by have := i.2; omega
    calc (f i).totalDegree ≤ N := h1
      _ = 1 * N := (one_mul N).symm
      _ ≤ (n - i) * N := Nat.mul_le_mul_right N h2
  have heqΩ : ι r ^ n + ∑ i, MvPolynomial.aeval w' (f i) * ι r ^ (i : ℕ) = 0 := by
    have := congrArg ι heq
    simp only [map_add, map_sum, map_mul, map_pow, map_zero, ← hf, hA] at this
    exact this
  obtain ⟨g, -, hg⟩ := hδ (ι r) (hRA r hr) N n f hdeg heqΩ
  have hP : MvPolynomial.aeval w δ * r = ∑ i, MvPolynomial.aeval w (g i) * e0 i := by
    apply hι
    simp only [map_mul, map_sum, hA]
    exact hg
  rw [hP]
  refine Submodule.sum_mem _ fun i _ => ?_
  have hm : MvPolynomial.aeval w (g i) ∈ Algebra.adjoin k₀ (Set.range w) := by
    rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨g i, rfl⟩
  have : MvPolynomial.aeval w (g i) * e0 i =
      (⟨_, hm⟩ : Algebra.adjoin k₀ (Set.range w)) • e0 i := rfl
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end Desingularization.LogResolution.DeckTransformations.IntegralAdjoin

end IntegralAevalSpan

universe u

namespace Desingularization.LogResolution.DeckTransformations
open Desingularization.LogResolution.DeckTransformations.IntegralAdjoin Desingularization.FiniteGeneration.NoetherNormalization

theorem reductionFiniteOverPolynomial_of_normalizationFinite {p : ℕ} [Fact p.Prime] (hF : LinearDisjointOfFreeOverAlgClosed.{u}) (hN : NormalizationFiniteOfFFinite.{u} p) : ReductionFiniteOverPolynomial.{u} p := by
  intro k₀ κ _ _ _ _ _ m M R x hFF hxR hfin H1 H2
  obtain ⟨w, hwx, hwk, hwκ, hfinw, -⟩ := Desingularization.FiniteGeneration.NoetherNormalization.exists_noetherNormalization_in_adjoin R x hxR hfin H2
  obtain ⟨D, hD⟩ := H1 w hwx hwk
  have hSR : Algebra.adjoin k₀ (Set.range x) ≤ R := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨a, rfl⟩
    exact hxR a
  have hwR : ∀ i, w i ∈ R := fun i => hSR (hwx i)
  have hint : ∀ r ∈ R, IsIntegral (Algebra.adjoin k₀ (Set.range w)) r := by
    intro r hr
    refine isIntegral_adjoin_of_isIntegral_of_isAlgebraic hF w hwκ r (IsIntegral.of_finite _ r) ?_
    by_contra htr
    have hind : AlgebraicIndependent k₀ (fun o : Option (Fin m) => o.elim r w) :=
      AlgebraicIndependent.option_iff.2 ⟨hwk, htr⟩
    have hmem : ∀ o : Option (Fin m), o.elim r w ∈ R := by
      rintro (_ | j)
      · exact hr
      · exact hwR j
    apply H2 (fun i => ⟨(finSuccEquiv m i).elim r w, hmem _⟩)
    exact AlgebraicIndependent.of_comp R.val (hind.comp _ (finSuccEquiv m).injective)
  obtain ⟨d, e, -, hrel⟩ := Desingularization.FiniteGeneration.NoetherNormalization.exists_linearIndependent_smul_mem_span (T := Algebra.adjoin k₀ (Set.range w))
    (R : Set (MvPolynomial (Fin m) κ)) D hD
  obtain ⟨δ, hδ0, hkey⟩ := exists_aeval_mul_mem_span_of_isIntegral hN hFF R w hwk (fun i => (e i : MvPolynomial (Fin m) κ))
    (fun i => (e i).2) hrel hint
  have hδm : MvPolynomial.aeval w δ ∈ Algebra.adjoin k₀ (Set.range w) := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨δ, rfl⟩
  have hδne : MvPolynomial.aeval w δ ≠ 0 := (map_ne_zero_iff _ hwk).2 hδ0
  obtain ⟨s, b, hb, hspan⟩ := Desingularization.FiniteGeneration.NoetherNormalization.exists_finset_span_of_mul_mem_span R w hwR _ _ hδm hδne hkey
  exact ⟨w, s, b, hwx, hwκ, hfinw, hb, hspan⟩

end Desingularization.LogResolution.DeckTransformations
