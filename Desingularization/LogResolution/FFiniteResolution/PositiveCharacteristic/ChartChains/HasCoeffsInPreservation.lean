module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.CellDecomposition
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure

@[expose] public section

section AlgebraicIndependentEval

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.CubeCoordinateDataExists
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k K K' Kc : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Field Kc] [Algebra k Kc]
  {ι : Type}

theorem injective_eval₂Hom_of_algebraicIndependent (i : K →ₐ[k] K') (v : ι → K') (hV : AlgebraicIndependent i.fieldRange v) :
    Function.Injective (MvPolynomial.eval₂Hom (i : K →+* K') v) := by
  let g : K →+* i.fieldRange :=
    { toFun := fun f => ⟨i f, (AlgHom.mem_fieldRange).2 ⟨f, rfl⟩⟩
      map_one' := Subtype.ext (map_one i)
      map_mul' := fun a b => Subtype.ext (map_mul i a b)
      map_zero' := Subtype.ext (map_zero i)
      map_add' := fun a b => Subtype.ext (map_add i a b) }
  have hg : Function.Injective g := fun a b h => i.toRingHom.injective (congrArg Subtype.val h)
  rw [injective_iff_map_eq_zero]
  intro P hP
  have h1 : MvPolynomial.aeval v (MvPolynomial.map g P) = 0 := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    exact hP
  have h2 := hV.eq_zero_of_aeval_eq_zero _ h1
  exact MvPolynomial.map_injective g hg (by rw [h2, map_zero])

theorem exists_mvPolynomial_eval₂_eq_of_mem_adjoin {x : K'} (i : K →ₐ[k] K') (v : ι → K') (hx : x ∈ Algebra.adjoin k (Set.range i ∪ Set.range v)) :
    ∃ P : MvPolynomial ι K, MvPolynomial.eval₂ (i : K →+* K') v P = x := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨f, rfl⟩ | ⟨a, rfl⟩
    · exact ⟨MvPolynomial.C f, by simp⟩
    · exact ⟨MvPolynomial.X a, by simp⟩
  | algebraMap c =>
    exact ⟨MvPolynomial.C (algebraMap k K c), by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, rfl⟩ := hx
    obtain ⟨Q, rfl⟩ := hy
    exact ⟨P + Q, by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨P, rfl⟩ := hx
    obtain ⟨Q, rfl⟩ := hy
    exact ⟨P * Q, by simp⟩

theorem exists_eq_eval₂_div_eval₂ (i : K →ₐ[k] K') (v : ι → K') (hV : IsPureTranscendentalBy i v) (x : K') : ∃ P Q : MvPolynomial ι K,
    x = MvPolynomial.eval₂ (i : K →+* K') v P / MvPolynomial.eval₂ (i : K →+* K') v Q := by
  have hx : x ∈ IntermediateField.adjoin k (Set.range i ∪ Set.range v) := by rw [hV.2]; trivial
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hx
  obtain ⟨P, rfl⟩ := exists_mvPolynomial_eval₂_eq_of_mem_adjoin i v hr
  obtain ⟨Q, rfl⟩ := exists_mvPolynomial_eval₂_eq_of_mem_adjoin i v hs
  exact ⟨P, Q, rfl⟩

theorem exists_algHom_apply_eq_of_isPureTranscendentalBy (ic : K →ₐ[k] Kc) (μ : ι → Kc) (i₁ : K →ₐ[k] K') (w : ι → K') (hc : IsPureTranscendentalBy ic μ)
    (hw : AlgebraicIndependent i₁.fieldRange w) :
    ∃ κ : Kc →ₐ[k] K', (∀ f, κ (ic f) = i₁ f) ∧ ∀ b, κ (μ b) = w b := by
  letI : Algebra (MvPolynomial ι K) Kc := (MvPolynomial.eval₂Hom (ic : K →+* Kc) μ).toAlgebra
  have hinj := injective_eval₂Hom_of_algebraicIndependent ic μ hc.1
  haveI : FaithfulSMul (MvPolynomial ι K) Kc := (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  haveI : IsFractionRing (MvPolynomial ι K) Kc := IsFractionRing.of_field _ Kc (fun z => by
    obtain ⟨P, Q, h⟩ := exists_eq_eval₂_div_eval₂ ic μ hc z
    exact ⟨P, Q, h⟩)
  have hg := injective_eval₂Hom_of_algebraicIndependent i₁ w hw
  let κ0 : Kc →+* K' := IsFractionRing.lift hg
  have hκ0 : ∀ P, κ0 (MvPolynomial.eval₂Hom (ic : K →+* Kc) μ P) = MvPolynomial.eval₂Hom (i₁ : K →+* K') w P :=
    fun P => IsFractionRing.lift_algebraMap hg P
  refine ⟨{ κ0 with commutes' := fun c => ?_ }, fun f => ?_, fun b => ?_⟩
  · have h1 := hκ0 (MvPolynomial.C (algebraMap k K c))
    simp only [MvPolynomial.eval₂Hom_C, RingHom.coe_coe, AlgHom.commutes] at h1
    exact h1
  · have h1 := hκ0 (MvPolynomial.C f)
    simp only [MvPolynomial.eval₂Hom_C, RingHom.coe_coe] at h1
    exact h1
  · have h1 := hκ0 (MvPolynomial.X b)
    simp only [MvPolynomial.eval₂Hom_X'] at h1
    exact h1
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.CubeCoordinateDataExists

end AlgebraicIndependentEval

section HomogeneousMonomials

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.CubeCoordinateDataExists
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
  {ι : Type} [Fintype ι] [DecidableEq ι] {j j' : ℕ}

def weight (σ : Fin j' ≃ Fin j ⊕ ι) (l : Fin j → ℤ) (e : ι → ℤ) : Fin j' → ℤ := fun b => Sum.elim l e (σ b)

theorem weight_add (σ : Fin j' ≃ Fin j ⊕ ι) (l l' : Fin j → ℤ) (e e' : ι → ℤ) :
    weight σ (l + l') (e + e') = weight σ l e + weight σ l' e' := by
  funext b
  simp only [weight, Pi.add_apply]
  rcases σ b with a | a <;> rfl

theorem eq_and_eq_of_weight_eq (σ : Fin j' ≃ Fin j ⊕ ι) {l l' : Fin j → ℤ} {e e' : ι → ℤ} (h : weight σ l e = weight σ l' e') :
    l = l' ∧ e = e' := by
  refine ⟨funext fun a => ?_, funext fun a => ?_⟩
  · simpa [weight] using congrFun h (σ.symm (Sum.inl a))
  · simpa [weight] using congrFun h (σ.symm (Sum.inr a))

theorem weight_zero (σ : Fin j' ≃ Fin j ⊕ ι) : weight σ 0 0 = 0 := by
  funext b
  simp only [weight, Pi.zero_apply]
  rcases σ b with a | a <;> rfl

theorem exists_weight_eq (σ : Fin j' ≃ Fin j ⊕ ι) (w : Fin j' → ℤ) : ∃ l e, weight σ l e = w :=
  ⟨fun a => w (σ.symm (Sum.inl a)), fun a => w (σ.symm (Sum.inr a)), by
    funext b
    simp only [weight]
    rcases h : σ b with a | a
    · simp only [Sum.elim_inl]; rw [← h, Equiv.symm_apply_apply]
    · simp only [Sum.elim_inr]; rw [← h, Equiv.symm_apply_apply]⟩

noncomputable def monomial (v : ι → K') (e : ι → ℤ) : K' := ∏ a, v a ^ e a

theorem monomial_add {v : ι → K'} (hv : ∀ a, v a ≠ 0) (e e' : ι → ℤ) : monomial v (e + e') = monomial v e * monomial v e' := by
  unfold monomial
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun a _ => ?_
  simp [zpow_add₀ (hv a)]

theorem monomial_zero (v : ι → K') : monomial v 0 = 1 := by simp [monomial]

theorem monomial_ne_zero {v : ι → K'} (hv : ∀ a, v a ≠ 0) (e : ι → ℤ) : monomial v e ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun a _ => zpow_ne_zero _ (hv a)

section
variable (G : TorusGrading k K j) (i : K →ₐ[k] K') (v : ι → K')

def IsWeightedSum (s : K') : Prop := ∃ (S : Finset ((Fin j → ℤ) × (ι → ℤ))) (c : (Fin j → ℤ) × (ι → ℤ) → K),
  (∀ p, c p ∈ G.pc p.1) ∧ (∀ p ∉ S, c p = 0) ∧ s = ∑ p ∈ S, i (c p) * monomial v p.2

def homogeneousMonomials : Set K' := {x | ∃ l e, ∃ f ∈ G.pc l, x = i f * monomial v e}

theorem isWeightedSum_of_mem_span {s : K'} (hs : s ∈ Submodule.span k (homogeneousMonomials G i v)) : IsWeightedSum G i v s := by
  classical
  induction hs using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, e, f, hf, rfl⟩ := hx
    refine ⟨{(l, e)}, fun p => if p = (l, e) then f else 0, fun p => ?_, fun p hp => ?_, ?_⟩
    · show (if p = (l, e) then f else 0) ∈ G.pc p.1
      split_ifs with h
      · subst h; exact hf
      · exact zero_mem _
    · simp only [Finset.mem_singleton] at hp; simp [hp]
    · simp
  | zero => exact ⟨∅, fun _ => 0, fun p => zero_mem _, fun _ _ => rfl, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨S, c, hc, hc0, rfl⟩ := hx
    obtain ⟨S', c', hc', hc0', rfl⟩ := hy
    refine ⟨S ∪ S', c + c', fun p => add_mem (hc p) (hc' p), fun p hp => ?_, ?_⟩
    · simp only [Finset.mem_union, not_or] at hp; simp [hc0 p hp.1, hc0' p hp.2]
    · simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
      congr 1
      · exact Finset.sum_subset Finset.subset_union_left fun p _ hp => by simp [hc0 p hp]
      · exact Finset.sum_subset Finset.subset_union_right fun p _ hp => by simp [hc0' p hp]
  | smul a x _ hx =>
    obtain ⟨S, c, hc, hc0, rfl⟩ := hx
    refine ⟨S, a • c, fun p => Submodule.smul_mem _ a (hc p), fun p hp => by simp [hc0 p hp], ?_⟩
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [Pi.smul_apply, map_smul, smul_mul_assoc]

theorem mul_mem_homogeneousMonomials (hv : ∀ a, v a ≠ 0) {x y : K'} (hx : x ∈ homogeneousMonomials G i v) (hy : y ∈ homogeneousMonomials G i v) : x * y ∈ homogeneousMonomials G i v := by
  obtain ⟨l, e, f, hf, rfl⟩ := hx
  obtain ⟨l', e', f', hf', rfl⟩ := hy
  refine ⟨l + l', e + e', f * f', G.mul _ _ _ _ hf hf', ?_⟩
  rw [map_mul, monomial_add hv]
  ring

theorem one_mem_homogeneousMonomials : (1 : K') ∈ homogeneousMonomials G i v := ⟨0, 0, 1, G.one, by simp [monomial_zero]⟩

theorem coe_adjoin_homogeneousMonomials_eq_span (hv : ∀ a, v a ≠ 0) :
    (Algebra.adjoin k (homogeneousMonomials G i v) : Set K') = Submodule.span k (homogeneousMonomials G i v) := by
  have h := Algebra.adjoin_eq_span_of_subset (R := k) (s := homogeneousMonomials G i v) (by
    intro x hx
    have hle : Submonoid.closure (homogeneousMonomials G i v) ≤
        { carrier := homogeneousMonomials G i v, mul_mem' := mul_mem_homogeneousMonomials G i v hv, one_mem' := one_mem_homogeneousMonomials G i v } :=
      Submonoid.closure_le.2 (fun y hy => hy)
    exact Submodule.subset_span (hle hx))
  rw [← h]
  rfl

theorem intermediateFieldAdjoin_homogeneousMonomials_eq_top (hv : ∀ a, v a ≠ 0) (hV : IsPureTranscendentalBy i v) :
    IntermediateField.adjoin k (homogeneousMonomials G i v) = ⊤ := by
  rw [eq_top_iff, ← hV.2, IntermediateField.adjoin_le_iff]
  have hpc : ∀ f ∈ ⨆ l, G.pc l, i f ∈ IntermediateField.adjoin k (homogeneousMonomials G i v) := by
    intro f hf
    refine Submodule.iSup_induction G.pc (motive := fun f => i f ∈ IntermediateField.adjoin k (homogeneousMonomials G i v)) hf ?_ ?_ ?_
    · intro l f hf; exact IntermediateField.subset_adjoin _ _ ⟨l, 0, f, hf, by simp [monomial_zero]⟩
    · simp
    · intro a b ha hb; simp only [map_add]; exact add_mem ha hb
  rintro x (⟨f, rfl⟩ | ⟨a, rfl⟩)
  · obtain ⟨a, ha, b, hb, -, rfl⟩ := G.frac f
    rw [map_div₀]
    exact div_mem (hpc a ha) (hpc b hb)
  · refine IntermediateField.subset_adjoin _ _ ⟨0, Pi.single a 1, 1, G.one, ?_⟩
    simp only [map_one, one_mul, monomial]
    rw [Finset.prod_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
    simp

theorem exists_eq_div_of_mem_span_homogeneousMonomials (hv : ∀ a, v a ≠ 0) (hV : IsPureTranscendentalBy i v) (x : K') :
    ∃ r ∈ Submodule.span k (homogeneousMonomials G i v), ∃ s ∈ Submodule.span k (homogeneousMonomials G i v), x = r / s := by
  have hx : x ∈ IntermediateField.adjoin k (homogeneousMonomials G i v) := by
    rw [intermediateFieldAdjoin_homogeneousMonomials_eq_top G i v hv hV]; trivial
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hx
  have e := coe_adjoin_homogeneousMonomials_eq_span G i v hv
  refine ⟨r, ?_, s, ?_, rfl⟩
  · rw [← SetLike.mem_coe, ← e]; exact hr
  · rw [← SetLike.mem_coe, ← e]; exact hs

end

def weightEquiv (σ : Fin j' ≃ Fin j ⊕ ι) : (Fin j → ℤ) × (ι → ℤ) ≃ (Fin j' → ℤ) where
  toFun p := weight σ p.1 p.2
  invFun w := (fun a => w (σ.symm (Sum.inl a)), fun a => w (σ.symm (Sum.inr a)))
  left_inv p := by
    ext a <;> simp [weight]
  right_inv w := by
    funext b; simp only [weight]; rcases h : σ b with a | a
    · simp only [Sum.elim_inl]; rw [← h, Equiv.symm_apply_apply]
    · simp only [Sum.elim_inr]; rw [← h, Equiv.symm_apply_apply]

theorem eq_of_sum_eq_of_mem_component_weight {G' : TorusGrading k K' j'} (σ : Fin j' ≃ Fin j ⊕ ι) (S : Finset ((Fin j → ℤ) × (ι → ℤ)))
    (f g : (Fin j → ℤ) × (ι → ℤ) → K') (hf : ∀ p, f p ∈ G'.pc (weight σ p.1 p.2)) (hg : ∀ p, g p ∈ G'.pc (weight σ p.1 p.2))
    (h : ∑ p ∈ S, f p = ∑ p ∈ S, g p) : ∀ p ∈ S, f p = g p := by
  have H := (iSupIndep_iff_finsetSum_eq_imp_eq G'.pc).1 G'.indep (S.map (weightEquiv σ).toEmbedding)
    (f ∘ (weightEquiv σ).symm) (g ∘ (weightEquiv σ).symm) (fun w _ => by
      have e : weight σ ((weightEquiv σ).symm w).1 ((weightEquiv σ).symm w).2 = w := (weightEquiv σ).apply_symm_apply w
      constructor
      · have := hf ((weightEquiv σ).symm w)
        rw [e] at this; exact this
      · have := hg ((weightEquiv σ).symm w)
        rw [e] at this; exact this) (by
      simp only [Finset.sum_map, Function.comp_apply, Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
      exact h)
  intro p hp
  have := H (weightEquiv σ p) (Finset.mem_map_of_mem _ hp)
  simpa using this
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.CubeCoordinateDataExists

end HomogeneousMonomials

section DegreeZeroComponent

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.CubeCoordinateDataExists
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
  {ι : Type} [Fintype ι] [DecidableEq ι] {j j' : ℕ}

theorem exists_eq_mul_monomial_of_mem_component (G : TorusGrading k K j) (G' : TorusGrading k K' j') (σ : Fin j' ≃ Fin j ⊕ ι) (i : K →ₐ[k] K') (v : ι → K')
    (hv : ∀ a, v a ≠ 0) (hV : IsPureTranscendentalBy i v)
    (hwt : ∀ l (e : ι → ℤ) f, f ∈ G.pc l → i f * ∏ a, v a ^ e a ∈ G'.pc (fun b => Sum.elim l e (σ b)))
    {x : K'} {w : Fin j' → ℤ} (hx : x ∈ G'.pc w) (hx0 : x ≠ 0) :
    ∃ l e g, g ∈ G.pc l ∧ x = i g * monomial v e ∧ weight σ l e = w := by
  classical
  have hw' : ∀ p : (Fin j → ℤ) × (ι → ℤ), ∀ f ∈ G.pc p.1, i f * monomial v p.2 ∈ G'.pc (weight σ p.1 p.2) :=
    fun p f hf => hwt p.1 p.2 f hf
  obtain ⟨l₀, e₀, hw⟩ := exists_weight_eq σ w
  subst hw
  obtain ⟨r, hr, s, hs, rfl⟩ := exists_eq_div_of_mem_span_homogeneousMonomials G i v hv hV x
  have hs0 : s ≠ 0 := by rintro rfl; simp at hx0
  obtain ⟨S, c, hc, hc0, rfl⟩ := isWeightedSum_of_mem_span G i v hs
  obtain ⟨S', c', hc', hc0', rfl⟩ := isWeightedSum_of_mem_span G i v hr
  set x := (∑ p ∈ S', i (c' p) * monomial v p.2) / ∑ p ∈ S, i (c p) * monomial v p.2 with hxdef
  set p₀ : (Fin j → ℤ) × (ι → ℤ) := (l₀, e₀)
  let f : (Fin j → ℤ) × (ι → ℤ) → K' := fun q => x * (i (c (q - p₀)) * monomial v (q - p₀).2)
  let g : (Fin j → ℤ) × (ι → ℤ) → K' := fun q => i (c' q) * monomial v q.2
  have hf : ∀ q, f q ∈ G'.pc (weight σ q.1 q.2) := by
    intro q
    have h1 := G'.mul _ _ _ _ hx (hw' (q - p₀) _ (hc (q - p₀)))
    have e : weight σ l₀ e₀ + weight σ (q - p₀).1 (q - p₀).2 = weight σ q.1 q.2 := by
      rw [← weight_add]; congr 1 <;> simp [p₀]
    rw [e] at h1; exact h1
  have hg : ∀ q, g q ∈ G'.pc (weight σ q.1 q.2) := fun q => hw' q _ (hc' q)
  let U := S.map (Equiv.addRight p₀).toEmbedding ∪ S'
  have hsum : ∑ q ∈ U, f q = ∑ q ∈ U, g q := by
    have h1 : ∑ q ∈ U, f q = ∑ q ∈ S.map (Equiv.addRight p₀).toEmbedding, f q := by
      refine (Finset.sum_subset Finset.subset_union_left fun q _ hq => ?_).symm
      have : q - p₀ ∉ S := by
        intro h; apply hq; refine Finset.mem_map.2 ⟨q - p₀, h, by simp⟩
      simp [f, hc0 _ this]
    have h2 : ∑ q ∈ U, g q = ∑ q ∈ S', g q :=
      (Finset.sum_subset Finset.subset_union_right fun q _ hq => by simp [g, hc0' q hq]).symm
    rw [h1, h2, Finset.sum_map]
    simp only [f, g, Equiv.coe_toEmbedding, Equiv.coe_addRight, add_sub_cancel_right]
    rw [← Finset.mul_sum, hxdef, div_mul_cancel₀ _ hs0]
  have heq := eq_of_sum_eq_of_mem_component_weight σ U f g hf hg hsum
  obtain ⟨p₁, hp₁, hc1⟩ : ∃ p₁ ∈ S, c p₁ ≠ 0 := by
    by_contra h; push Not at h; apply hs0
    exact Finset.sum_eq_zero fun p hp => by simp [h p hp]
  have hU : p₁ + p₀ ∈ U := Finset.mem_union_left _ (Finset.mem_map.2 ⟨p₁, hp₁, by simp⟩)
  have h := heq _ hU
  simp only [f, g, add_sub_cancel_right] at h
  have hm : monomial v (p₁ + p₀).2 = monomial v p₁.2 * monomial v e₀ := by
    rw [Prod.snd_add, monomial_add hv]
  refine ⟨l₀, e₀, c' (p₁ + p₀) * (c p₁)⁻¹, ?_, ?_, rfl⟩
  · have := G.mul _ _ _ _ (hc' (p₁ + p₀)) (G.inv _ _ (hc p₁))
    have e : (p₁ + p₀).1 + -p₁.1 = l₀ := by simp [p₀]
    rw [e] at this; exact this
  · have hi : i (c p₁) ≠ 0 := by simpa using hc1
    have hmo := monomial_ne_zero hv p₁.2
    rw [hm] at h
    clear_value x
    rw [map_mul, map_inv₀]
    apply mul_right_cancel₀ (mul_ne_zero hi hmo)
    rw [h]; field_simp

theorem exists_eq_of_mem_component_zero (G : TorusGrading k K j) (G' : TorusGrading k K' j') (σ : Fin j' ≃ Fin j ⊕ ι) (i : K →ₐ[k] K') (v : ι → K')
    (hv : ∀ a, v a ≠ 0) (hV : IsPureTranscendentalBy i v)
    (hwt : ∀ l (e : ι → ℤ) f, f ∈ G.pc l → i f * ∏ a, v a ^ e a ∈ G'.pc (fun b => Sum.elim l e (σ b)))
    {x : K'} (hx : x ∈ G'.pc 0) : ∃ g ∈ G.pc 0, x = i g := by
  by_cases hx0 : x = 0
  · exact ⟨0, zero_mem _, by simp [hx0]⟩
  obtain ⟨l, e, g, hg, rfl, hw⟩ := exists_eq_mul_monomial_of_mem_component G G' σ i v hv hV hwt hx hx0
  rw [← weight_zero σ] at hw
  obtain ⟨rfl, rfl⟩ := eq_and_eq_of_weight_eq σ hw
  exact ⟨g, hg, by simp [monomial_zero]⟩

theorem map_mem_component_zero (G : TorusGrading k K j) (G' : TorusGrading k K' j') (σ : Fin j' ≃ Fin j ⊕ ι) (i : K →ₐ[k] K') (v : ι → K')
    (hwt : ∀ l (e : ι → ℤ) f, f ∈ G.pc l → i f * ∏ a, v a ^ e a ∈ G'.pc (fun b => Sum.elim l e (σ b)))
    {g : K} (hg : g ∈ G.pc 0) : i g ∈ G'.pc 0 := by
  have := hwt 0 0 g hg
  have e : (fun b => Sum.elim (0 : Fin j → ℤ) (0 : ι → ℤ) (σ b)) = 0 := weight_zero σ
  rw [e] at this; simpa using this

theorem coe_component_zero_eq_image (G : TorusGrading k K j) (G' : TorusGrading k K' j') (σ : Fin j' ≃ Fin j ⊕ ι) (i : K →ₐ[k] K') (v : ι → K')
    (hv : ∀ a, v a ≠ 0) (hV : IsPureTranscendentalBy i v)
    (hwt : ∀ l (e : ι → ℤ) f, f ∈ G.pc l → i f * ∏ a, v a ^ e a ∈ G'.pc (fun b => Sum.elim l e (σ b))) :
    (G'.pc 0 : Set K') = i '' (G.pc 0 : Set K) := by
  ext x; constructor
  · intro hx; obtain ⟨g, hg, rfl⟩ := exists_eq_of_mem_component_zero G G' σ i v hv hV hwt hx; exact ⟨g, hg, rfl⟩
  · rintro ⟨g, hg, rfl⟩; exact map_mem_component_zero G G' σ i v hwt hg

theorem trdeg_adjoin_component_zero_eq_effectiveDimension (G : TorusGrading k K j) (G' : TorusGrading k K' j') (σ : Fin j' ≃ Fin j ⊕ ι) (i : K →ₐ[k] K') (v : ι → K')
    (hv : ∀ a, v a ≠ 0) (hV : IsPureTranscendentalBy i v)
    (hwt : ∀ l (e : ι → ℤ) f, f ∈ G.pc l → i f * ∏ a, v a ^ e a ∈ G'.pc (fun b => Sum.elim l e (σ b))) :
    Algebra.trdeg k (IntermediateField.adjoin k (G'.pc 0 : Set K')) = G.effectiveDimension := by
  have e1 : IntermediateField.adjoin k (G'.pc 0 : Set K') =
      (IntermediateField.adjoin k (G.pc 0 : Set K)).map i := by
    rw [IntermediateField.adjoin_map, coe_component_zero_eq_image G G' σ i v hv hV hwt]
  rw [e1, TorusGrading.effectiveDimension]
  exact (AlgEquiv.trdeg_eq (IntermediateField.equivMap _ i)).symm
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.CubeCoordinateDataExists

end DegreeZeroComponent

section GaussExtensionComp

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.CubeCoordinateDataExists
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k K K' Kc : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Field Kc] [Algebra k Kc]
  {ι ι' : Type}

theorem adjoin_fieldRange_range_eq_fieldRange (ic : K →ₐ[k] Kc) (μ : ι → Kc) (i₁ : K →ₐ[k] K') (κ : Kc →ₐ[k] K') (u : ι → K')
    (hc : IsPureTranscendentalBy ic μ) (hκ1 : ∀ f, κ (ic f) = i₁ f) (hκ2 : ∀ b, κ (μ b) = u b) :
    ((IntermediateField.adjoin i₁.fieldRange (Set.range u) : IntermediateField i₁.fieldRange K') : Set K') =
      (κ.fieldRange : Set K') := by
  apply le_antisymm
  · intro x hx
    have hx' : x ∈ (IntermediateField.adjoin i₁.fieldRange (Set.range u)).restrictScalars k := hx
    rw [IntermediateField.restrictScalars_adjoin] at hx'
    refine (IntermediateField.adjoin_le_iff.2 ?_) hx'
    rintro y (hy | ⟨b, rfl⟩)
    · obtain ⟨f, rfl⟩ := AlgHom.mem_fieldRange.1 hy
      exact ⟨ic f, hκ1 f⟩
    · exact ⟨μ b, hκ2 b⟩
  · rintro x ⟨y, rfl⟩
    have hy : y ∈ IntermediateField.adjoin k (Set.range ic ∪ Set.range μ) := by rw [hc.2]; trivial
    have h1 : κ y ∈ (IntermediateField.adjoin k (Set.range ic ∪ Set.range μ)).map κ := ⟨y, hy, rfl⟩
    rw [IntermediateField.adjoin_map] at h1
    have h2 : (IntermediateField.adjoin k (κ '' (Set.range ic ∪ Set.range μ))) ≤
        (IntermediateField.adjoin i₁.fieldRange (Set.range u)).restrictScalars k := by
      rw [IntermediateField.restrictScalars_adjoin, IntermediateField.adjoin_le_iff]
      rintro z ⟨z, (⟨f, rfl⟩ | ⟨b, rfl⟩), rfl⟩
      · refine IntermediateField.subset_adjoin _ _ (Or.inl ?_)
        rw [hκ1]; exact AlgHom.mem_fieldRange.2 ⟨f, rfl⟩
      · exact IntermediateField.subset_adjoin _ _ (Or.inr ⟨b, (hκ2 b).symm⟩)
    exact h2 h1

theorem isPureTranscendentalBy_of_sumElim (ic : K →ₐ[k] Kc) (μ : ι → Kc) (i₁ : K →ₐ[k] K') (κ : Kc →ₐ[k] K') (u : ι → K') (w : ι' → K')
    (hc : IsPureTranscendentalBy ic μ) (hκ1 : ∀ f, κ (ic f) = i₁ f) (hκ2 : ∀ b, κ (μ b) = u b) (hall : IsPureTranscendentalBy i₁ (Sum.elim w u)) :
    IsPureTranscendentalBy κ w := by
  constructor
  · have h1 := (AlgebraicIndependent.sumElim_iff.1 hall.1).2
    rw [← IntermediateField.algebraicIndependent_adjoin_iff] at h1
    have e := adjoin_fieldRange_range_eq_fieldRange ic μ i₁ κ u hc hκ1 hκ2
    let f : IntermediateField.adjoin i₁.fieldRange (Set.range u) →+* κ.fieldRange :=
      { toFun := fun x => ⟨x.1, by rw [← SetLike.mem_coe, ← e]; exact x.2⟩
        map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
    have hf : Function.Surjective f := fun y => ⟨⟨y.1, by rw [← SetLike.mem_coe, e]; exact y.2⟩, rfl⟩
    exact h1.ringHom_of_comp_eq f (RingHom.id K') hf Function.injective_id (by ext; rfl)
  · rw [eq_top_iff, ← hall.2, IntermediateField.adjoin_le_iff]
    rintro x (⟨f, rfl⟩ | ⟨a | b, rfl⟩)
    · exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨ic f, hκ1 f⟩)
    · exact IntermediateField.subset_adjoin _ _ (Or.inr ⟨a, rfl⟩)
    · exact IntermediateField.subset_adjoin _ _ (Or.inl ⟨μ b, hκ2 b⟩)

theorem isGaussExtension_of_isGaussExtension_comp (hGE : GaussExtensionProperties k) {ι ι' ι'' : Type} (e : ι ⊕ ι' ≃ ι'') (ic : K →ₐ[k] Kc) (μ : ι → Kc)
    (i₁ : K →ₐ[k] K') (κ : Kc →ₐ[k] K') (v : ι'' → K') (c : ι'' → ℝ) (η : SeminormPoint k K) (ζ : SeminormPoint k Kc) (η₁ : SeminormPoint k K')
    (hc : IsPureTranscendentalBy ic μ) (hκ1 : ∀ f, κ (ic f) = i₁ f) (hκ2 : ∀ b, κ (μ b) = v (e (.inl b)))
    (hw : IsPureTranscendentalBy κ (fun a => v (e (.inr a)))) (hpos : ∀ a, 0 < c a)
    (hζ : IsGaussExtension ic μ (fun b => c (e (.inl b))) η ζ) (h1 : IsGaussExtension i₁ v c η η₁) :
    IsGaussExtension κ (fun a => v (e (.inr a))) (fun a => c (e (.inr a))) ζ η₁ := by
  have H := (hGE.trans (i := ic) (i' := κ) (v := μ) (v' := fun a => v (e (.inr a))) (v'' := v) (c'' := c) e (η := η) (η' := ζ) (η'' := η₁)
    hc hw (fun a => (hκ2 a).symm) (fun a => rfl) hpos).2 hζ
  have hcomp : κ.comp ic = i₁ := AlgHom.ext hκ1
  rw [hcomp] at H
  exact H.2 h1

theorem isPureTranscendentalBy_comp_equiv {ι ι' : Type} (i : K →ₐ[k] K') (w : ι → K') (e : ι' ≃ ι) (hw : IsPureTranscendentalBy i w) :
    IsPureTranscendentalBy i (w ∘ e) := by
  refine ⟨(algebraicIndependent_equiv e).2 hw.1, ?_⟩
  rw [← hw.2]; congr 2; exact (e.surjective.range_comp w)
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.CubeCoordinateDataExists

end GaussExtensionComp

section LogRegularLocalRingAdjoin

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.CubeCoordinateDataExists
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k K' Kc : Type u} [Field k] [Field K'] [Algebra k K'] [Field Kc] [Algebra k Kc]

theorem exists_eq_castAdd_or_exists_eq_natAdd {m n : ℕ} (i : Fin (m + n)) : (∃ j, i = Fin.castAdd n j) ∨ ∃ j, i = Fin.natAdd m j := by
  by_cases h : i.val < m
  · left; exact ⟨⟨i.val, h⟩, Fin.ext rfl⟩
  · right; exact ⟨⟨i.val - m, by omega⟩, Fin.ext (by simp; omega)⟩

theorem exists_logRegularLocalRing_adjoin (hRS : RegularChartLogCoord k) {ζ : SeminormPoint k Kc} {η₁ : SeminormPoint k K'} (C : LogRegularLocalRing ζ) (κ : Kc →ₐ[k] K') {s : ℕ}
    (w : Fin s → K') (hV : IsPureTranscendentalBy κ w) (hR : IsRestriction κ η₁ ζ) (hu : ∀ a, IsUnitIn η₁.R (w a) ∧ η₁.v (w a) < 1) :
    ∃ (C' : LogRegularLocalRing η₁) (em : C.CoordinateIndex ↪ C'.CoordinateIndex) (nv : Fin s → C'.CoordinateIndex),
      IsLocalizationOf (Algebra.adjoin k (κ '' (C.R : Set Kc) ∪ Set.range w)) C'.R ∧
      (∀ a, C'.coord (em a) = κ (C.coord a) ∧ C'.isLogCoord (em a) = C.isLogCoord a) ∧
      (∀ b, C'.coord (nv b) = w b ∧ C'.isLogCoord (nv b) = true) ∧ Function.Injective nv ∧ (∀ a b, em a ≠ nv b) ∧
      (∀ l, (∃ a, l = em a) ∨ ∃ b, l = nv b) ∧ (∀ i, (∃ j, C'.x i = κ (C.x j)) ∨ ∃ b, C'.x i = w b) ∧
      ∏ i, C'.x i = κ (∏ i, C.x i) * ∏ b, w b ∧
      ∀ (a : Fin C.r → ℤ) (e : Fin s → ℤ), ∃ a' : Fin C'.r → ℤ,
        ∏ i, C'.x i ^ a' i = κ (∏ j, C.x j ^ a j) * ∏ b, w b ^ e b := by
  obtain ⟨C', hr, hc, hd, hloc, hx, hy, hW⟩ := hRS.adj C κ w hV hR hu
  let emf : C.CoordinateIndex → C'.CoordinateIndex := fun a => match a with
    | Sum.inl i => Sum.inl (Fin.cast hr.symm (Fin.castAdd s i))
    | Sum.inr (Sum.inl i) => Sum.inr (Sum.inl (Fin.cast hc.symm i))
    | Sum.inr (Sum.inr i) => Sum.inr (Sum.inr (Fin.cast hd.symm i))
  have hinj : Function.Injective emf := by
    rintro (a | a | a) (b | b | b) h <;> simp [emf] at h ⊢ <;> first | exact h | (ext; exact h) | omega
  let nv : Fin s → C'.CoordinateIndex := fun b => Sum.inl (Fin.cast hr.symm (Fin.natAdd C.r b))
  refine ⟨C', ⟨emf, hinj⟩, nv, hloc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (a | a | a)
    · refine ⟨?_, rfl⟩
      show C'.x _ = κ (C.x a)
      rw [hx]; simp
    · refine ⟨?_, rfl⟩
      show C'.y _ = κ (C.y a)
      rw [hy]; simp
    · refine ⟨?_, rfl⟩
      show C'.W _ = κ (C.W a)
      rw [hW]; simp
  · intro b
    refine ⟨?_, rfl⟩
    show C'.x _ = w b
    rw [hx]; simp
  · intro a b h
    simp only [nv, Sum.inl.injEq, Fin.cast_inj] at h
    exact (Fin.natAdd_inj _).1 h
  · rintro (a | a | a) b h <;> simp [emf, nv] at h
    have := congrArg Fin.val h; simp at this; omega
  · rintro (i | i | i)
    · rcases exists_eq_castAdd_or_exists_eq_natAdd (Fin.cast hr i) with ⟨j, hj⟩ | ⟨j, hj⟩
      · left; refine ⟨Sum.inl j, ?_⟩
        show Sum.inl i = Sum.inl (Fin.cast hr.symm (Fin.castAdd s j))
        rw [← hj]; simp
      · right; refine ⟨j, ?_⟩
        show Sum.inl i = Sum.inl (Fin.cast hr.symm (Fin.natAdd C.r j))
        rw [← hj]; simp
    · left; refine ⟨Sum.inr (Sum.inl (Fin.cast hc i)), ?_⟩
      show Sum.inr (Sum.inl i) = Sum.inr (Sum.inl (Fin.cast hc.symm (Fin.cast hc i)))
      simp
    · left; refine ⟨Sum.inr (Sum.inr (Fin.cast hd i)), ?_⟩
      show Sum.inr (Sum.inr i) = Sum.inr (Sum.inr (Fin.cast hd.symm (Fin.cast hd i)))
      simp
  · intro i
    rw [hx]
    rcases exists_eq_castAdd_or_exists_eq_natAdd (Fin.cast hr i) with ⟨j, hj⟩ | ⟨j, hj⟩
    · left; exact ⟨j, by rw [hj, Fin.append_left]⟩
    · right; exact ⟨j, by rw [hj, Fin.append_right]⟩
  · simp_rw [hx]
    rw [← (finCongr hr).symm.prod_comp, map_prod]
    simp only [finCongr_symm, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]
    rw [Fin.prod_univ_add]
    simp [Fin.append_left, Fin.append_right]
  · intro a e
    refine ⟨fun i => Fin.append a e (Fin.cast hr i), ?_⟩
    simp_rw [hx]
    rw [← (finCongr hr).symm.prod_comp, map_prod]
    simp only [finCongr_symm, finCongr_apply, Fin.cast_cast, Fin.cast_eq_self]
    rw [Fin.prod_univ_add]
    simp [Fin.append_left, Fin.append_right, map_zpow₀]
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.CubeCoordinateDataExists

end LogRegularLocalRingAdjoin

section UnitMultipleConstant

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.CubeCoordinateDataExists
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k K K' Kc : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Field Kc] [Algebra k Kc]
  {σ : Type}

theorem hasCoeffsIn_one (S : Subalgebra k K) : HasCoeffsIn (S : Set K) (1 : MvPowerSeries σ K) := by
  classical
  intro d
  rw [coeff_one]
  split_ifs
  · exact S.one_mem
  · exact S.zero_mem

theorem hasCoeffsIn_mul {S : Subalgebra k K} {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (S : Set K) F)
    (hG : HasCoeffsIn (S : Set K) G) : HasCoeffsIn (S : Set K) (F * G) := by
  classical
  intro d
  rw [coeff_mul]
  exact Subalgebra.sum_mem _ fun p _ => Subalgebra.mul_mem _ (hF _) (hG _)

theorem isUnitMultiple_of_eq_C {S : Subalgebra k K} {τ : PowerSeriesHom k K σ} {m : K} (h : τ m = C m) : IsUnitMultiple (S : Set K) τ m :=
  ⟨1, hasCoeffsIn_one S, by simp, by rw [h, mul_one]⟩

theorem isUnitMultiple_bot_of_eq_C {τ : PowerSeriesHom k K σ} {m : K} (h : τ m = C m) : IsUnitMultiple ((⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K) : Set K) τ m :=
  ⟨1, hasCoeffsIn_one _, by simp, by rw [h, mul_one]⟩

theorem isUnitMultiple_bot_of_eq_C_mul_one_add_X {τ : PowerSeriesHom k K Unit} {m : K} (h : τ m = C m * (1 + X ())) :
    IsUnitMultiple ((⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K) : Set K) τ m := by
  classical
  refine ⟨1 + X (), fun d => ?_, by simp, h⟩
  rw [map_add, coeff_one, coeff_X]
  refine (⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K).add_mem ?_ ?_ <;> split_ifs <;>
    first | exact (⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K).one_mem | exact (⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K).zero_mem

theorem isUnitMultiple_of_isUnitMultiple_bot {S : Subalgebra k K} {τ : K → MvPowerSeries σ K} {m : K}
    (h : IsUnitMultiple ((⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K) : Set K) τ m) : IsUnitMultiple (S : Set K) τ m := by
  obtain ⟨u, hu, hu1, hτ⟩ := h
  exact ⟨u, fun d => GlobalPresentations.mem_of_mem_primeSubfield_bot S (hu d), hu1, hτ⟩
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.CubeCoordinateDataExists

end UnitMultipleConstant

section CoordinateTranslationExtension

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.CubeCoordinateDataExists
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k K' Kc : Type u} [Field k] [Field K'] [Algebra k K'] [Field Kc] [Algebra k Kc] {σ : Type}

theorem apply_map_of_isExtensionFixing {ι : Type} {κ : Kc →ₐ[k] K'} {w : ι → K'} {αc : PowerSeriesHom k Kc σ} {α' : PowerSeriesHom k K' σ}
    (h : IsExtensionFixing κ w αc α') (f : Kc) : α' (κ f) = MvPowerSeries.map (κ : Kc →+* K') (αc f) := by
  ext d
  rw [coeff_map]
  exact h.1 f d

theorem exists_isCoordinateTranslation_extension (hGE : GaussExtensionProperties k) {ζ : SeminormPoint k Kc} {η₁ : SeminormPoint k K'} (Cr : LogRegularLocalRing ζ) (C' : LogRegularLocalRing η₁) (em : Cr.CoordinateIndex ↪ C'.CoordinateIndex)
    {s : ℕ} (nv : Fin s → C'.CoordinateIndex) (κ : Kc →ₐ[k] K') (w : Fin s → K') {ι' : Type} (w' : ι' → K') (hw' : IsPureTranscendentalBy κ w')
    (hww : ∀ b, ∃ a, w b = w' a) (hem : ∀ a, C'.coord (em a) = κ (Cr.coord a) ∧ C'.isLogCoord (em a) = Cr.isLogCoord a)
    (hnv : ∀ b, C'.coord (nv b) = w b) (hdis : ∀ a b, em a ≠ nv b) (hcov : ∀ l, (∃ a, l = em a) ∨ ∃ b, l = nv b)
    (l : Cr.CoordinateIndex) (αc : PowerSeriesHom k Kc Unit) (hax : Cr.IsCoordinateTranslation l αc) :
    ∃ α' : PowerSeriesHom k K' Unit, IsConstantCoeffSection α' ∧ IsExtensionFixing κ w' αc α' ∧ C'.IsCoordinateTranslation (em l) α' := by
  obtain ⟨α', hmove, hext⟩ := (hGE.extM hw').1 αc hax.1
  refine ⟨α', hmove, hext, hmove, fun i => ?_⟩
  rcases hcov i with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · rw [(hem a).1, apply_map_of_isExtensionFixing hext, hax.2 a, (hem a).2]
    by_cases h : a = l
    · subst h
      simp only [if_true]
      split_ifs <;> simp [map_mul, map_add]
    · rw [if_neg h, if_neg (fun h' => h (em.injective h'))]
      simp
  · obtain ⟨a, ha⟩ := hww b
    rw [hnv b, ha, hext.2 a, if_neg (fun h' => hdis l b h'.symm)]

theorem exists_isCoordinateTranslation_one_add_X (hB : PowerSeriesHomExtensionLaws k) {ζ : SeminormPoint k Kc} {η₁ : SeminormPoint k K'} (Cr : LogRegularLocalRing ζ) (C' : LogRegularLocalRing η₁) (em : Cr.CoordinateIndex ↪ C'.CoordinateIndex)
    {s : ℕ} (nv : Fin s → C'.CoordinateIndex) (κ : Kc →ₐ[k] K') (w : Fin s → K') (hV : IsPureTranscendentalBy κ w)
    (hem : ∀ a, C'.coord (em a) = κ (Cr.coord a)) (hnv : ∀ b, C'.coord (nv b) = w b ∧ C'.isLogCoord (nv b) = true)
    (hnvinj : Function.Injective nv) (hdis : ∀ a b, em a ≠ nv b) (hcov : ∀ l, (∃ a, l = em a) ∨ ∃ b, l = nv b)
    (b : Fin s) : ∃ τ : PowerSeriesHom k K' Unit, IsConstantCoeffSection τ ∧ (∀ f, τ (κ f) = C (κ f)) ∧
      (∀ a, τ (w a) = if a = b then C (w a) * (1 + X ()) else C (w a)) ∧ C'.IsCoordinateTranslation (nv b) τ := by
  classical
  let ψ : Kc →ₐ[(⊥ : Subfield k)] MvPowerSeries Unit K' :=
    (((Algebra.ofId K' (MvPowerSeries Unit K')).restrictScalars k).comp κ).restrictScalars (⊥ : Subfield k)
  have hψ : ∀ f, ψ f = C (κ f) := fun f => rfl
  obtain ⟨τ, hmove, hτ1, hτ2⟩ := hB.ext κ w ψ (fun a => if a = b then C (w a) * (1 + X ()) else C (w a)) hV.1 hV.2
    (fun f => by rw [hψ]; simp) (fun a => by split_ifs <;> simp)
  have h1 : ∀ f, τ (κ f) = C (κ f) := fun f => by rw [hτ1, hψ]
  refine ⟨τ, hmove, h1, hτ2, hmove, fun i => ?_⟩
  rcases hcov i with ⟨a, rfl⟩ | ⟨b', rfl⟩
  · rw [hem a, h1, if_neg (hdis a b)]
  · rw [(hnv b').1, hτ2, (hnv b').2]
    by_cases h : b' = b
    · subst h
      simp
    · rw [if_neg h, if_neg (fun h' => h (hnvinj h'))]
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.CubeCoordinateDataExists

end CoordinateTranslationExtension

section HasCoeffsInPreservation

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.CubeCoordinateDataExists
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type} {j : ℕ}

theorem hasCoeffsIn_C_mul_of_hasCoeffsIn_bot {S : Subalgebra k K} {m : K} {u : MvPowerSeries σ K} (hm : m ∈ S)
    (hu : HasCoeffsIn ((⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K) : Set K) u) : HasCoeffsIn (S : Set K) (C m * u) := by
  intro d
  rw [coeff_C_mul]
  exact S.mul_mem hm (GlobalPresentations.mem_of_mem_primeSubfield_bot S (hu d))

theorem hasCoeffsIn_apply_of_isUnitMultiple_bot {S : Subalgebra k K} {t : K → MvPowerSeries σ K} {m : K} (hm : m ∈ S)
    (h : IsUnitMultiple ((⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K) : Set K) t m) : HasCoeffsIn (S : Set K) (t m) := by
  obtain ⟨u, hu, -, hτ⟩ := h
  rw [hτ]
  exact hasCoeffsIn_C_mul_of_hasCoeffsIn_bot hm hu

theorem hasCoeffsIn_sum {S : Subalgebra k K} {ι : Type} (s : Finset ι) (F : ι → MvPowerSeries σ K)
    (h : ∀ i ∈ s, HasCoeffsIn (S : Set K) (F i)) : HasCoeffsIn (S : Set K) (∑ i ∈ s, F i) := by
  intro d
  rw [map_sum]
  exact Subalgebra.sum_mem _ fun i hi => h i hi d

theorem preserves_of_isUnitMultiple_of_isHomogeneous (hGrad : GradedSubalgebraProperties k) (G : TorusGrading k K j) (t : PowerSeriesHom k K σ)
    (hsc : ∀ f, Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous G f → IsUnitMultiple ((⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K) : Set K) t f) {A : Subalgebra k K} (hA : G.IsGradedSubalgebra A) :
    Preserves t A := by
  intro f hf
  obtain ⟨s, c, hc, rfl⟩ := hGrad.decomp hA hf
  rw [map_sum]
  exact hasCoeffsIn_sum s _ fun l _ => hasCoeffsIn_apply_of_isUnitMultiple_bot (hc l).2 (hsc _ ⟨l, (hc l).1⟩)

theorem preserves_of_mem_spec (hGrad : GradedSubalgebraProperties k) (hBase : SubalgebraSpecProperties k) (hKeep : PreservationProperties k) (G : TorusGrading k K j) (t : PowerSeriesHom k K σ)
    (hmove : IsConstantCoeffSection t) (hsc : ∀ f, Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous G f → IsUnitMultiple ((⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K) : Set K) t f) {A R : Subalgebra k K}
    (hA : G.IsGradedSubalgebra A) (hR : R ∈ spec A) : Preserves t R :=
  hKeep.kloc t hmove (preserves_of_isUnitMultiple_of_isHomogeneous hGrad G t hsc hA) (hBase.spec_iff.1 hR).2

theorem hasCoeffsIn_of_mul_eq (hA : PowerSeriesMapProperties k) {S : Subalgebra k K} {F G H : MvPowerSeries σ K} (hF : HasCoeffsIn (S : Set K) F)
    (hG : HasCoeffsIn (S : Set K) G) (hU : IsUnitIn S (constantCoeff G)) (h : H * G = F) : HasCoeffsIn (S : Set K) H := by
  obtain ⟨hinv, hmul⟩ := hA.coefIn_inv hG hU
  have hH : H = F * G⁻¹ := by rw [← h, mul_assoc, hmul, mul_one]
  rw [hH]
  exact hasCoeffsIn_mul hF hinv
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.CubeCoordinateDataExists

end HasCoeffsInPreservation
