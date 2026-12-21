module

public import Desingularization.LogResolution.HahnFieldEmbeddings.AdmissibleValueSubringInverse
public import Desingularization.LogResolution.HahnFieldEmbeddings.FinitenessOfHenselianPresentation
public import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HahnFieldEmbeddings.HenselPresentationOver

@[expose] public section

section SubringResidue

open MvPolynomial
open scoped NNReal

namespace Desingularization.LogResolution.AdditiveWords.HenselianValues
open Desingularization.LogResolution.AdditiveWords.LetterSetup Desingularization.AbsorbingWords.ContinuousExtensionToClosure Desingularization.LogResolution.AdditiveWords.ResidueClassMoves Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.HahnSeriesApproximation
universe u

def HenselFunctionValueMem : Prop := ∀ {k K κ : Type u} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k κ]
  {v' : Valuation K ℝ≥0} {n : ℕ} {v : AbsoluteValue K ℝ} [IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ)]
  (G : GaussPointContext k κ v v' n) (_ : PushedBall.IsFFiniteSubfield G.γg) (_ : G.γg.toSubring ≤ v'.integer)
    {σ : Type} [Fintype σ] {J : Ideal (MvPolynomial σ v'.integer)}
    {f : (MvPolynomial σ v'.integer →+* Desingularization.AbsorbingWords.RealHahnSeries κ) → Desingularization.AbsorbingWords.RealHahnSeries κ} {b : MvPolynomial σ v'.integer}
    (_ : PushedBall.IsPresentedFunctionWithResidue ((PushedBall.groundIn G.γg v'.integer).map C) J f b) (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (_ : ∀ r : v'.integer, Q r ∈ G.admissibleValueSubring)
    (_ : ∃ θ : ℝ, θ < 1 ∧ ∀ c ∈ G.γg, ‖Q c - G.P₀ c‖ ≤ θ) (s : σ → Desingularization.AbsorbingWords.RealHahnSeries κ) (_ : ∀ i, s i ∈ G.admissibleValueSubring)
    (_ : Desingularization.HenselianFunctions.IsAdmissible J (eval₂Hom (PushedBall.restrictPoint Q v'.integer) s)), f (eval₂Hom (PushedBall.restrictPoint Q v'.integer) s) ∈ G.admissibleValueSubring

variable {k K κ : Type u} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k κ]
  {v' : Valuation K ℝ≥0} {n : ℕ} {v : AbsoluteValue K ℝ}

namespace GaussPointContext
variable (G : GaussPointContext k κ v v' n)

def subringResidueIn : Subring (Desingularization.AbsorbingWords.RealHahnSeries κ) where
  carrier := {x | x ∈ G.admissibleValueSubring ∧ x.coeff 0 ∈ residueBound G.P₀ G.α₀}
  one_mem' := ⟨G.admissibleValueSubring.one_mem, by rw [coeff_zero_one]; exact one_mem _⟩
  zero_mem' := ⟨G.admissibleValueSubring.zero_mem, by rw [Desingularization.AbsorbingWords.RealHahnSeries.coeff_zero]; exact zero_mem _⟩
  add_mem' := fun {a b} ha hb => ⟨G.admissibleValueSubring.add_mem ha.1 hb.1, by
    rw [Desingularization.AbsorbingWords.RealHahnSeries.coeff_add]; exact add_mem ha.2 hb.2⟩
  mul_mem' := fun {a b} ha hb => ⟨G.admissibleValueSubring.mul_mem ha.1 hb.1, by
    rw [Desingularization.AbsorbingWords.GaussPointIsometries.coeff_zero_mul (G.norm_le_one_of_mem ha.1) (G.norm_le_one_of_mem hb.1)]; exact mul_mem ha.2 hb.2⟩
  neg_mem' := fun {a} ha => ⟨G.admissibleValueSubring.neg_mem ha.1, by
    rw [Desingularization.AbsorbingWords.RealHahnSeries.coeff_neg]; exact neg_mem ha.2⟩

theorem mem_subringResidueIn {x : Desingularization.AbsorbingWords.RealHahnSeries κ} : x ∈ G.subringResidueIn ↔ x ∈ G.admissibleValueSubring ∧ x.coeff 0 ∈ residueBound G.P₀ G.α₀ := Iff.rfl

theorem inv_mem_subringResidueIn {x : Desingularization.AbsorbingWords.RealHahnSeries κ} (hx : x ∈ G.subringResidueIn) (h1 : ‖x‖ = 1) : x⁻¹ ∈ G.subringResidueIn := by
  refine ⟨G.inv_mem_admissibleValueSubring hx.1 h1 hx.2, ?_⟩
  have hx0 : x ≠ 0 := by
    intro e
    rw [e, norm_zero] at h1
    exact zero_ne_one h1
  have hi : ‖x⁻¹‖ = 1 := by rw [norm_inv, h1, inv_one]
  have e : (x⁻¹).coeff 0 * x.coeff 0 = 1 := by
    rw [← Desingularization.AbsorbingWords.GaussPointIsometries.coeff_zero_mul hi.le h1.le, inv_mul_cancel₀ hx0, coeff_zero_one]
  rw [eq_inv_of_mul_eq_one_left e]
  exact (residueBound G.P₀ G.α₀).inv_mem hx.2

def IntegralValuesMem (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) : Prop := ∀ f, v f ≤ 1 → Q f ∈ G.admissibleValueSubring

def IsUniformlyLinkedOnGround (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) : Prop := ∃ θ : ℝ, θ < 1 ∧ ∀ c ∈ G.γg, ‖Q c - G.P₀ c‖ ≤ θ

include G in
theorem isIsometricPoint_of_mem_pointsOver {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v) : PushedBall.IsIsometricPoint v' Q := fun f => by
  ext
  simp only [coe_nnnorm]
  rw [hQ f, G.hv f]

include G in
theorem valuation_coe_integer_le_one (a : v'.integer) : v (a : K) ≤ 1 := by
  rw [G.hv]
  exact_mod_cast a.2

variable [IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ)]

theorem integralValuesMem_act (hM : HenselFunctionValueMem.{u}) (hγ : PushedBall.IsFFiniteSubfield G.γg) (hle : G.γg.toSubring ≤ v'.integer)
    (ρ : PushedBall.ParametrizedPointMap k v' (Desingularization.AbsorbingWords.RealHahnSeries κ) 1) (hρ : ρ.gr = G.γg) {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v)
    (hg : G.IntegralValuesMem Q) (hl : G.IsUniformlyLinkedOnGround Q) : G.IntegralValuesMem (ρ.act Q ![Desingularization.AbsorbingWords.RealHahnSeries.C G.t₀]) := by
  intro f hf
  by_cases f0 : f = 0
  · rw [f0, map_zero]
    exact G.admissibleValueSubring.zero_mem
  obtain ⟨c, -, g, hg', hact⟩ := ρ.hf f f0
  rw [hρ] at hg'
  rw [hact Q _ (G.isIsometricPoint_of_mem_pointsOver hQ) (fun i => by fin_cases i; exact Desingularization.AbsorbingWords.RealHahnSeries.norm_C_le_one _)]
  have h1 : ∀ a, ‖Desingularization.HenselianFunctions.evalPoint (PushedBall.restrictPoint Q v'.integer) ![Desingularization.AbsorbingWords.RealHahnSeries.C G.t₀] a‖ ≤ 1 := fun a =>
    norm_eval₂_le_one _ _ (fun r => by
      show ‖Q (r : K)‖ ≤ 1
      rw [hQ, G.hv]
      exact_mod_cast r.2) (fun i => by fin_cases i; exact Desingularization.AbsorbingWords.RealHahnSeries.norm_C_le_one _) a
  have hadm : Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v' v'.integer 1)
      (Desingularization.HenselianFunctions.evalPoint (PushedBall.restrictPoint Q v'.integer) ![Desingularization.AbsorbingWords.RealHahnSeries.C G.t₀]) := by
    refine ⟨h1, fun a ha => norm_lt_one_of_mem_span _ _ h1 ?_ a ha⟩
    rintro s ⟨r, hr, rfl⟩
    show ‖eval₂ (PushedBall.restrictPoint Q v'.integer) _ (C r)‖ < 1
    rw [eval₂_C]
    show ‖Q (r : K)‖ < 1
    rw [hQ, G.hv]
    exact_mod_cast hr
  exact G.admissibleValueSubring.mul_mem (hg f hf) (hM G hγ hle hg' Q (fun r => hg _ (G.valuation_coe_integer_le_one r)) hl _
    (fun i => by fin_cases i; exact G.C_lastConstant_mem) hadm)

theorem integralValuesMem_of_isTransformedEmbedding (hM : HenselFunctionValueMem.{u}) (hγ : PushedBall.IsFFiniteSubfield G.γg) (hle : G.γg.toSubring ≤ v'.integer)
    {E : Type u} [NormedField E] [IsUltrametricDist E] [Algebra k E] {N : ℕ}
    (T : Desingularization.AbsorbingWords.GaussFamily k E v N) (hH : T.HasHenselPresentationOver v' G.γg) (b : Bool) {Q Q' : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v)
    (hg : G.IntegralValuesMem Q) (hl : G.IsUniformlyLinkedOnGround Q) (hres : ∀ f, ‖Q f‖ ≤ 1 → (Q f).coeff 0 ∈ residueBound G.P₀ G.α₀) (e : Fin N → Fin n)
    (hmv : T.IsTransformedEmbedding b (fun i => Desingularization.AbsorbingWords.RealHahnSeries.C (G.α₀ (e i))) Q Q') : G.IntegralValuesMem Q' := by
  obtain ⟨j, hj1, hj2, hj3, hj4⟩ := hmv
  have hjQ : (j.comp T.ι : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) = Q := AlgHom.ext hj2
  have hja : (fun i => j (T.a i)) = fun i => Desingularization.AbsorbingWords.RealHahnSeries.C (G.α₀ (e i)) := funext hj3
  intro f hf
  have hx : ‖(if b then T.Φ else T.Φ.symm) (T.ι f)‖ ≤ 1 := by
    rw [GenericTupleMoves.norm_aut_or_symm_apply, T.norm_ι]
    exact hf
  obtain ⟨U, hU, hV⟩ := hH _ hx
  obtain ⟨g, ⟨a₀, hg'⟩, hval⟩ := hV κ j hj1
  rw [hjQ, hja] at hval
  have hQ' : ∀ f, ‖Q f‖ = v' f := fun f => (hQ f).trans (G.hv f)
  have hUn : ‖eval₂ (PushedBall.restrictPoint Q v'.integer) (fun i => Desingularization.AbsorbingWords.RealHahnSeries.C (G.α₀ (e i))) U‖ = 1 := by
    have hEq : eval₂ (PushedBall.restrictPoint Q v'.integer) (fun i => Desingularization.AbsorbingWords.RealHahnSeries.C (G.α₀ (e i))) U =
        j (eval₂ (PushedBall.restrictPoint T.ι v'.integer) T.a U) := by
      have e1 : (j : E →+* Desingularization.AbsorbingWords.RealHahnSeries κ).comp (PushedBall.restrictPoint T.ι v'.integer) = PushedBall.restrictPoint Q v'.integer :=
        RingHom.ext fun r => hj2 (r : K)
      have e2 : ((j : E →+* Desingularization.AbsorbingWords.RealHahnSeries κ) ∘ T.a) = fun i => Desingularization.AbsorbingWords.RealHahnSeries.C (G.α₀ (e i)) := hja
      have e3 := eval₂_comp_left (j : E →+* Desingularization.AbsorbingWords.RealHahnSeries κ) (PushedBall.restrictPoint T.ι v'.integer) T.a U
      rw [e1, e2] at e3
      exact e3.symm
    rw [hEq, hj1, hU]
  have hUm : eval₂ (PushedBall.restrictPoint Q v'.integer) (fun i => Desingularization.AbsorbingWords.RealHahnSeries.C (G.α₀ (e i))) U ∈ G.subringResidueIn := by
    have hc : ∀ r : v'.integer, PushedBall.restrictPoint Q v'.integer r ∈ G.subringResidueIn := fun r => by
      show Q (r : K) ∈ G.subringResidueIn
      refine G.mem_subringResidueIn.2 ⟨hg _ (G.valuation_coe_integer_le_one r), hres _ ?_⟩
      rw [hQ' (r : K)]
      exact_mod_cast r.2
    refine MvPolynomial.eval₂_mem (s := G.subringResidueIn) (fun m _ => hc _) fun i => G.mem_subringResidueIn.2 ⟨G.C_baseConstants_mem _, ?_⟩
    rw [Desingularization.AbsorbingWords.RealHahnSeries.coeff_C_zero]
    exact le_sup_right (a := Desingularization.AbsorbingWords.GaussPointIsometries.residueIntermediateField G.P₀) (IntermediateField.subset_adjoin k _ ⟨_, rfl⟩)
  rw [hj4, hval]
  have hadm := isAdmissible_pointAway (U := U) hQ' (fun i => Desingularization.AbsorbingWords.RealHahnSeries.norm_C_le_one (G.α₀ (e i))) hUn
  unfold pointAway at hadm ⊢
  refine hM G hγ hle hg' Q (fun r => hg _ (G.valuation_coe_integer_le_one r)) hl _ (fun o => ?_) hadm
  cases o with
  | none => exact (G.inv_mem_subringResidueIn hUm hUn).1
  | some i => exact G.C_baseConstants_mem _

end GaussPointContext

end Desingularization.LogResolution.AdditiveWords.HenselianValues

end SubringResidue

section MoveChains

open MvPolynomial
open scoped NNReal

namespace Desingularization.LogResolution.ThickLocalUniformization.MoveChains
open Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords Desingularization.LogResolution.AdditiveWords.HenselianValues
open Desingularization.LogResolution.AdditiveWords.LetterSetup Desingularization.AbsorbingWords.ContinuousExtensionToClosure Desingularization.LogResolution.AdditiveWords.ResidueClassMoves Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.HahnSeriesApproximation
universe u

section
variable {k K : Type*} [Field k] [Field K] [Algebra k K] {v : AbsoluteValue K ℝ} {N : ℕ}
  {E F : Type*} [NormedField E] [Algebra k E] [NormedField F] [Algebra k F]

theorem isTransformedEmbedding_symm (T : Desingularization.AbsorbingWords.GaussFamily k E v N) {b : Bool} {a : Fin N → F} {Q Q' : K →ₐ[k] F}
    (h : T.IsTransformedEmbedding b a Q Q') : T.IsTransformedEmbedding (!b) a Q' Q := by
  obtain ⟨j, h1, h2, h3, h4⟩ := h
  have hsa : ∀ i, T.Φ.symm (T.a i) = T.a i := fun i => by
    conv_lhs => rw [← T.Φ_a i]
    exact T.Φ.symm_apply_apply _
  cases b
  · refine ⟨j.comp (T.Φ.symm : E →ₐ[k] E), fun x => ?_, fun f => ?_, fun i => ?_, fun f => ?_⟩
    · show ‖j (T.Φ.symm x)‖ = ‖x‖
      rw [h1]
      have := T.norm_Φ (T.Φ.symm x)
      rwa [AlgEquiv.apply_symm_apply, eq_comm] at this
    · show j (T.Φ.symm (T.ι f)) = Q' f
      rw [h4]
      rfl
    · show j (T.Φ.symm (T.a i)) = a i
      rw [hsa, h3]
    · show Q f = j (T.Φ.symm ((if (!false) = true then T.Φ else T.Φ.symm) (T.ι f)))
      simp [h2]
  · refine ⟨j.comp (T.Φ : E →ₐ[k] E), fun x => ?_, fun f => ?_, fun i => ?_, fun f => ?_⟩
    · show ‖j (T.Φ x)‖ = ‖x‖
      rw [h1, T.norm_Φ]
    · show j (T.Φ (T.ι f)) = Q' f
      rw [h4]
      rfl
    · show j (T.Φ (T.a i)) = a i
      rw [T.Φ_a, h3]
    · show Q f = j (T.Φ ((if (!true) = true then T.Φ else T.Φ.symm) (T.ι f)))
      simp [h2]

theorem isTransformedEmbedding_comp_isometry (T : Desingularization.AbsorbingWords.GaussFamily k E v N) {b : Bool} {a : Fin N → F} {Q Q' : K →ₐ[k] F}
    (h : T.IsTransformedEmbedding b a Q Q') (γ : F ≃ₐ[k] F) (hγ : ∀ x, ‖γ x‖ = ‖x‖) (ha : ∀ i, γ (a i) = a i) :
    T.IsTransformedEmbedding b a ((γ : F →ₐ[k] F).comp Q) ((γ : F →ₐ[k] F).comp Q') := by
  obtain ⟨j, h1, h2, h3, h4⟩ := h
  refine ⟨(γ : F →ₐ[k] F).comp j, fun x => ?_, fun f => ?_, fun i => ?_, fun f => ?_⟩
  · show ‖γ (j x)‖ = ‖x‖
    rw [hγ, h1]
  · show γ (j (T.ι f)) = γ (Q f)
    rw [h2]
  · show γ (j (T.a i)) = a i
    rw [h3, ha]
  · show γ (Q' f) = γ (j _)
    rw [h4]

end

section
variable {k K κ : Type u} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k κ]
  {v : AbsoluteValue K ℝ} {I : Type*} {N : ℕ} {E : I → Type*} [∀ i, NormedField (E i)]
  [∀ i, Algebra k (E i)] (T : ∀ i, Desingularization.AbsorbingWords.GaussFamily k (E i) v N) (i₀ : I) {M : ℕ} (α₀ : Fin (M * N) → κ)
  (dv : Fin N → κ)

noncomputable def blockConstants (j : Fin M) : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ := fun m => Desingularization.AbsorbingWords.RealHahnSeries.C (α₀ (finProdFinEquiv (j, m)))

def IsLetterMove : ((I × Bool) × Fin M) ⊕ Bool → (K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) → (K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) → Prop
  | .inl ((i, b), j), Q, Q' => (T i).IsTransformedEmbedding b (blockConstants α₀ j) Q Q'
  | .inr b, Q, Q' => (T i₀).IsTransformedEmbedding b (fun m => Desingularization.AbsorbingWords.RealHahnSeries.C (dv m)) Q Q'

def MoveChain (OK : (K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) → Prop) :
    List (((I × Bool) × Fin M) ⊕ Bool) → (K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) → (K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) → Prop
  | [], Q, Q' => Q' = Q
  | x :: l, Q, Q' => ∃ Q₁, OK Q₁ ∧ IsLetterMove T i₀ α₀ dv x Q Q₁ ∧ MoveChain OK l Q₁ Q'

def invLetter : ((I × Bool) × Fin M) ⊕ Bool → ((I × Bool) × Fin M) ⊕ Bool
  | .inl ((i, b), j) => .inl ((i, !b), j)
  | .inr b => .inr (!b)

def invWord (l : List (((I × Bool) × Fin M) ⊕ Bool)) : List (((I × Bool) × Fin M) ⊕ Bool) :=
  (l.map invLetter).reverse

variable {T i₀ α₀ dv}

theorem isLetterMove_invLetter {x : ((I × Bool) × Fin M) ⊕ Bool} {Q Q' : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ}
    (h : IsLetterMove T i₀ α₀ dv x Q Q') : IsLetterMove T i₀ α₀ dv (invLetter x) Q' Q := by
  rcases x with ⟨⟨i, b⟩, j⟩ | b
  · exact isTransformedEmbedding_symm (T i) h
  · exact isTransformedEmbedding_symm (T i₀) h

theorem moveChain_append {OK : (K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) → Prop} (l₁ l₂ : List (((I × Bool) × Fin M) ⊕ Bool))
    (Q Q'' : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) : MoveChain T i₀ α₀ dv OK (l₁ ++ l₂) Q Q'' ↔
      ∃ Q', MoveChain T i₀ α₀ dv OK l₁ Q Q' ∧ MoveChain T i₀ α₀ dv OK l₂ Q' Q'' := by
  induction l₁ generalizing Q with
  | nil =>
    refine ⟨fun h => ⟨Q, rfl, h⟩, ?_⟩
    rintro ⟨Q', e, h⟩
    change Q' = Q at e
    subst e
    exact h
  | cons x l ih =>
    constructor
    · rintro ⟨Q₁, hOK, hs, hc⟩
      obtain ⟨Q', h1, h2⟩ := (ih Q₁).1 hc
      exact ⟨Q', ⟨Q₁, hOK, hs, h1⟩, h2⟩
    · rintro ⟨Q', ⟨Q₁, hOK, hs, h1⟩, h2⟩
      exact ⟨Q₁, hOK, hs, (ih Q₁).2 ⟨Q', h1, h2⟩⟩

theorem moveChain_invWord {OK : (K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) → Prop} :
    ∀ (l : List (((I × Bool) × Fin M) ⊕ Bool)) (Q Q' : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ), OK Q →
      MoveChain T i₀ α₀ dv OK l Q Q' → MoveChain T i₀ α₀ dv OK (invWord l) Q' Q
  | [], Q, Q', _, h => by rw [h]; rfl
  | x :: l, Q, Q', hQ, ⟨Q₁, hOK, hs, hc⟩ => by
    have ih := moveChain_invWord l Q₁ Q' hOK hc
    rw [invWord, List.map_cons, List.reverse_cons]
    exact (moveChain_append _ _ _ _).2 ⟨Q₁, ih, ⟨Q, hQ, isLetterMove_invLetter hs, rfl⟩⟩

theorem moveChain_map {OK : (K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) → Prop} (γ : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (hγ : ∀ x, ‖γ x‖ = ‖x‖)
    (hα : ∀ i, γ (Desingularization.AbsorbingWords.RealHahnSeries.C (α₀ i)) = Desingularization.AbsorbingWords.RealHahnSeries.C (α₀ i)) (hd : ∀ m, γ (Desingularization.AbsorbingWords.RealHahnSeries.C (dv m)) = Desingularization.AbsorbingWords.RealHahnSeries.C (dv m))
    (hOK : ∀ Q, OK Q → OK ((γ : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp Q)) :
    ∀ (l : List (((I × Bool) × Fin M) ⊕ Bool)) (Q Q' : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ),
      MoveChain T i₀ α₀ dv OK l Q Q' →
        MoveChain T i₀ α₀ dv OK l ((γ : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp Q) ((γ : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp Q')
  | [], Q, Q', h => by rw [h]; rfl
  | x :: l, Q, Q', ⟨Q₁, hOK₁, hs, hc⟩ => by
    refine ⟨_, hOK _ hOK₁, ?_, moveChain_map γ hγ hα hd hOK l Q₁ Q' hc⟩
    rcases x with ⟨⟨i, b⟩, j⟩ | b
    · exact isTransformedEmbedding_comp_isometry (T i) hs γ hγ fun m => hα _
    · exact isTransformedEmbedding_comp_isometry (T i₀) hs γ hγ hd

end

end Desingularization.LogResolution.ThickLocalUniformization.MoveChains

end MoveChains

section WordWeight

open MvPolynomial
open scoped NNReal

namespace Desingularization.LogResolution.ThickLocalUniformization.MoveChains
open Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords Desingularization.LogResolution.AdditiveWords.HenselianValues
open Desingularization.LogResolution.AdditiveWords.LetterSetup Desingularization.AbsorbingWords.ContinuousExtensionToClosure Desingularization.LogResolution.AdditiveWords.ResidueClassMoves Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.HahnSeriesApproximation
universe u

section
variable {k K κ : Type u} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k κ]
  {v : AbsoluteValue K ℝ} {v' : Valuation K ℝ≥0} {I : Type*} {N : ℕ} {E : I → Type u}
  [∀ i, NormedField (E i)] [∀ i, IsUltrametricDist (E i)] [∀ i, Algebra k (E i)]
  {T : ∀ i, Desingularization.AbsorbingWords.GaussFamily k (E i) v N} {i₀ : I} {M : ℕ} {dv : Fin N → κ}

def IsOverWithResidueIn (P₀ : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (α₀ : Fin (M * N) → κ) (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) : Prop :=
  Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v ∧ Desingularization.AbsorbingWords.residueFieldImage Q ⊆ (residueBound P₀ α₀ : Set κ)

variable (χ : I → (Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ) → Desingularization.AbsorbingWords.RealHahnSeries κ) (α₀ : Fin (M * N) → κ)

noncomputable def letterWeight (b : Bool) : ((I × Bool) × Fin M) ⊕ Bool → Desingularization.AbsorbingWords.RealHahnSeries κ
  | .inl ((i, b'), j) => if b' = b then χ i (blockConstants α₀ j) else 1
  | .inr _ => 1

noncomputable def wordWeight (b : Bool) (l : List (((I × Bool) × Fin M) ⊕ Bool)) : Desingularization.AbsorbingWords.RealHahnSeries κ :=
  (l.map (letterWeight χ α₀ b)).prod

theorem wordWeight_true_eq_false_of_isBalancedWord {sh : List (((I × Bool) × Fin M) ⊕ Bool)} (h : IsBalancedWord sh) :
    wordWeight χ α₀ true sh = wordWeight χ α₀ false sh := by
  have e : (sh.map (Sum.map (fun t : (I × Bool) × Fin M => ((t.1.1, !t.1.2), t.2)) id)).map
      (letterWeight χ α₀ true) = sh.map (letterWeight χ α₀ false) := by
    rw [List.map_map]
    refine List.map_congr_left fun x _ => ?_
    rcases x with ⟨⟨i, b⟩, j⟩ | b
    · cases b <;> rfl
    · rfl
  rw [wordWeight, wordWeight, ← e]
  exact ((h.map (letterWeight χ α₀ true)).prod_eq).symm

variable {χ α₀}

theorem moveChain_mul_wordWeight_eq {OK : (K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) → Prop} (hOK : ∀ Q, OK Q → Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v) {f : K}
    (hχ : ∀ i, ∀ Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v, ∀ a' Q', (T i).IsTransformedEmbedding true a' Q Q' → Q' f = Q f * χ i a')
    (hΦ : (T i₀).Φ ((T i₀).ι f) = (T i₀).ι f) :
    ∀ (l : List (((I × Bool) × Fin M) ⊕ Bool)) (Q Q' : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ), Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v →
      MoveChain T i₀ α₀ dv OK l Q Q' →
        Q' f * wordWeight χ α₀ false l = Q f * wordWeight χ α₀ true l ∧ (f ≠ 0 → wordWeight χ α₀ true l ≠ 0)
  | [], Q, Q', _, h => by
    rw [show Q' = Q from h]; simp [wordWeight]
  | x :: l, Q, Q', hQ, ⟨Q₁, hOK₁, hs, hc⟩ => by
    have hQ₁ := hOK _ hOK₁
    obtain ⟨ih1, ih2⟩ := moveChain_mul_wordWeight_eq hOK hχ hΦ l Q₁ Q' hQ₁ hc
    have hne : ∀ P ∈ Desingularization.AbsorbingWords.pointsOver k κ v, f ≠ 0 → P f ≠ 0 := fun P hP hf e => by
      have := hP f; rw [e, norm_zero] at this
      exact hf ((map_eq_zero v).1 this.symm)
    rcases x with ⟨⟨i, b⟩, j⟩ | b
    · cases b
      · have e := hχ i Q₁ hQ₁ _ _ (isTransformedEmbedding_symm (T i) hs)
        simp only [wordWeight, List.map_cons, List.prod_cons, letterWeight, if_true, if_false] at ih1 ih2 ⊢
        simp only [Bool.false_eq_true, if_false, one_mul] at ih2 ⊢
        refine ⟨?_, ih2⟩
        rw [e, mul_left_comm, ih1]; ring
      · have e := hχ i Q hQ _ _ hs
        simp only [wordWeight, List.map_cons, List.prod_cons, letterWeight] at ih1 ih2 ⊢
        simp only [Bool.true_eq_false, if_false, if_true, one_mul] at ih2 ⊢
        refine ⟨by rw [ih1, e]; ring, fun hf => mul_ne_zero ?_ (ih2 hf)⟩
        intro h0
        exact hne Q₁ hQ₁ hf (by rw [e, h0, mul_zero])
    · obtain ⟨jj, -, h2, -, h4⟩ := hs
      have hΦs : (T i₀).Φ.symm ((T i₀).ι f) = (T i₀).ι f := by
        conv_lhs => rw [← hΦ]
        exact (T i₀).Φ.symm_apply_apply _
      have e : Q₁ f = Q f := by
        rw [h4, ← h2]; cases b
        · simp only [Bool.false_eq_true, if_false]; rw [hΦs]
        · simp only [if_true]; rw [hΦ]
      simp only [wordWeight, List.map_cons, List.prod_cons, letterWeight, one_mul] at ih1 ih2 ⊢
      exact ⟨by rw [ih1, e], ih2⟩

end

end Desingularization.LogResolution.ThickLocalUniformization.MoveChains

end WordWeight

section GradedTrivialAutomorphism

open MvPolynomial
open scoped NNReal

namespace Desingularization.LogResolution.ThickLocalUniformization.MoveChains
open Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords Desingularization.LogResolution.AdditiveWords.HenselianValues
open Desingularization.LogResolution.AdditiveWords.LetterSetup Desingularization.AbsorbingWords.ContinuousExtensionToClosure Desingularization.LogResolution.AdditiveWords.ResidueClassMoves Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.HahnSeriesApproximation
universe u

theorem norm_sum_lt {F ι : Type*} [NormedField F] [IsUltrametricDist F] (s : Finset ι)
    (f : ι → F) {c : ℝ} (hc : 0 < c) (h : ∀ i ∈ s, ‖f i‖ < c) : ‖∑ i ∈ s, f i‖ < c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · exact h a (Finset.mem_insert_self a s)
    · exact ih fun i hi => h i (Finset.mem_insert_of_mem hi)

section
variable {k K κ : Type u} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k κ]

theorem norm_eval₂_sub_lt_of_sameGraded {m : ℕ} {P₀ W₀ : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} {c : Fin m → Desingularization.AbsorbingWords.RealHahnSeries κ} (hg : Desingularization.AbsorbingWords.IsGaussPoint P₀ c)
    (hs : Desingularization.AbsorbingWords.SameGraded P₀ W₀) {a : MvPolynomial (Fin m) K} (ha : a ≠ 0) :
    ‖eval₂ (W₀ : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ) c a - eval₂ (P₀ : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ) c a‖ <
      ‖eval₂ (P₀ : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ) c a‖ := by
  obtain ⟨d₀, hd₀⟩ := ne_zero_iff.1 ha
  have hpos : 0 < ‖eval₂ (P₀ : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ) c a‖ := by
    have h2 : 0 < ‖P₀ (a.coeff d₀)‖ := norm_pos_iff.2 ((map_ne_zero _).2 hd₀)
    exact h2.trans_le (hg.2 a d₀)
  have e : eval₂ (W₀ : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ) c a - eval₂ (P₀ : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ) c a =
      ∑ d ∈ a.support, (W₀ (a.coeff d) - P₀ (a.coeff d)) * ∏ i, c i ^ d i := by
    rw [Desingularization.AbsorbingWords.GaussPointIsometries.eval₂_eq_sum_coeff_mul_prod, Desingularization.AbsorbingWords.GaussPointIsometries.eval₂_eq_sum_coeff_mul_prod, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun d _ => by ring
  rw [e]
  refine norm_sum_lt _ _ hpos fun d hd => ?_
  rw [norm_mul]
  have h0 : a.coeff d ≠ 0 := mem_support_iff.1 hd
  have h1 := hs (a.coeff d) h0
  have h3 : ‖∏ i, c i ^ d i‖ ≤ 1 := Desingularization.AbsorbingWords.GaussPointIsometries.norm_prod_pow_le_one hg.1 d
  calc ‖W₀ (a.coeff d) - P₀ (a.coeff d)‖ * ‖∏ i, c i ^ d i‖ ≤ ‖W₀ (a.coeff d) - P₀ (a.coeff d)‖ :=
        mul_le_of_le_one_right (norm_nonneg _) h3
    _ < ‖P₀ (a.coeff d)‖ := h1
    _ ≤ _ := hg.2 a d

theorem exists_grTrivialAut_comp_eq [IsAlgClosed κ] {m : ℕ} {P₀ W₀ : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (w : Fin m → κ)
    (hg : Desingularization.AbsorbingWords.IsGaussPoint P₀ fun i => Desingularization.AbsorbingWords.RealHahnSeries.C (w i)) (hs : Desingularization.AbsorbingWords.SameGraded P₀ W₀) :
    ∃ γ : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ, γ ∈ Desingularization.AbsorbingWords.grTrivialAut k (Desingularization.AbsorbingWords.RealHahnSeries κ) ∧ (∀ f, γ (P₀ f) = W₀ f) ∧
      ∀ i, γ (Desingularization.AbsorbingWords.RealHahnSeries.C (w i)) = Desingularization.AbsorbingWords.RealHahnSeries.C (w i) := by
  have : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
  set c : Fin m → Desingularization.AbsorbingWords.RealHahnSeries κ := fun i => Desingularization.AbsorbingWords.RealHahnSeries.C (w i)
  let eP : MvPolynomial (Fin m) K →+* Desingularization.AbsorbingWords.RealHahnSeries κ := eval₂Hom (P₀ : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ) c
  let eW : MvPolynomial (Fin m) K →+* Desingularization.AbsorbingWords.RealHahnSeries κ := eval₂Hom (W₀ : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ) c
  have hcl : ∀ a, a ≠ 0 → ‖eW a - eP a‖ < ‖eP a‖ := fun a ha => norm_eval₂_sub_lt_of_sameGraded hg hs ha
  have hPi : Function.Injective eP := by
    rw [injective_iff_map_eq_zero]; intro a h; by_contra ha
    have := hcl a ha; rw [h, norm_zero] at this; exact (norm_nonneg _).not_gt this
  have hWi : Function.Injective eW := by
    rw [injective_iff_map_eq_zero]; intro a h; by_contra ha
    have := hcl a ha; rw [h, zero_sub, norm_neg] at this; exact lt_irrefl _ this
  let P₁ : FractionRing (MvPolynomial (Fin m) K) →+* Desingularization.AbsorbingWords.RealHahnSeries κ := IsFractionRing.lift hPi
  let W₁ : FractionRing (MvPolynomial (Fin m) K) →+* Desingularization.AbsorbingWords.RealHahnSeries κ := IsFractionRing.lift hWi
  let e : FractionRing (MvPolynomial (Fin m) K) ≃+* P₁.fieldRange :=
    RingEquiv.ofBijective P₁.rangeRestrictField P₁.rangeRestrictField_bijective
  let σ : P₁.fieldRange →+* Desingularization.AbsorbingWords.RealHahnSeries κ := W₁.comp e.symm.toRingHom
  have hσ : ∀ z, σ (e z) = W₁ z := fun z => congrArg W₁ (e.symm_apply_apply z)
  have hPW : ∀ z, z ≠ 0 → ‖W₁ z - P₁ z‖ < ‖P₁ z‖ := fun z hz => by
    obtain ⟨⟨a, b⟩, rfl⟩ :=
      IsLocalization.mk'_surjective (nonZeroDivisors (MvPolynomial (Fin m) K)) z
    have ha : a ≠ 0 := by rintro rfl; exact hz (IsLocalization.mk'_zero _)
    have hb : (b : MvPolynomial (Fin m) K) ≠ 0 := nonZeroDivisors.coe_ne_zero b
    simp only [P₁, W₁, IsFractionRing.lift_mk']
    exact norm_div_sub_div_lt_of_norm_sub_lt (hcl a ha) (hcl b hb)
  obtain ⟨ρ, h1, h2⟩ := Desingularization.AbsorbingWords.smallEmbeddingExtendsToRingEquiv (Desingularization.AbsorbingWords.RealHahnSeries κ) (Desingularization.AbsorbingWords.hahnSeriesSphericallyComplete κ) _ σ fun x hx => by
    obtain ⟨z, rfl⟩ := e.surjective x
    rw [hσ]
    have hz : z ≠ 0 := by rintro rfl; exact hx (map_zero e)
    exact hPW z hz
  have h3 : ∀ z, ρ (P₁ z) = W₁ z := fun z => (h2 (e z)).trans (hσ z)
  have hC : ∀ f : K, P₁ (algebraMap (MvPolynomial (Fin m) K) (FractionRing (MvPolynomial (Fin m) K))
      (MvPolynomial.C f)) = P₀ f ∧ W₁ (algebraMap (MvPolynomial (Fin m) K)
      (FractionRing (MvPolynomial (Fin m) K)) (MvPolynomial.C f)) = W₀ f := fun f => by
    refine ⟨?_, ?_⟩ <;> simp [P₁, W₁, eP, eW, IsFractionRing.lift_algebraMap]
  have hX : ∀ i, P₁ (algebraMap (MvPolynomial (Fin m) K) (FractionRing (MvPolynomial (Fin m) K))
      (X i)) = c i ∧ W₁ (algebraMap (MvPolynomial (Fin m) K)
      (FractionRing (MvPolynomial (Fin m) K)) (X i)) = c i := fun i => by
    refine ⟨?_, ?_⟩ <;> simp [P₁, W₁, eP, eW, IsFractionRing.lift_algebraMap]
  have hk : ∀ f, ρ (P₀ f) = W₀ f := fun f => by rw [← (hC f).1, h3, (hC f).2]
  let ρ' : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ := AlgEquiv.ofRingEquiv (f := ρ) fun a => by
    have := hk (algebraMap k K a); rwa [P₀.commutes, W₀.commutes] at this
  exact ⟨ρ', h1, hk, fun i => by
    show ρ (c i) = c i
    have := h3 (algebraMap (MvPolynomial (Fin m) K) (FractionRing (MvPolynomial (Fin m) K)) (X i))
    rwa [(hX i).1, (hX i).2] at this⟩

end

end Desingularization.LogResolution.ThickLocalUniformization.MoveChains

end GradedTrivialAutomorphism

section EndPoint

open MvPolynomial
open scoped NNReal

namespace Desingularization.LogResolution.ThickLocalUniformization.MoveChains
open Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords Desingularization.LogResolution.AdditiveWords.HenselianValues
open Desingularization.LogResolution.AdditiveWords.LetterSetup Desingularization.AbsorbingWords.ContinuousExtensionToClosure Desingularization.LogResolution.AdditiveWords.ResidueClassMoves Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.HahnSeriesApproximation
universe u

section
variable {k K κ : Type u} [Field k] [Field K] [Algebra k K] [Field κ] [Algebra k κ]
  {v : AbsoluteValue K ℝ} {N : ℕ} {U : MvPolynomial (Fin N) K}

def withEndPoint (B : LetterSetup.GaussBase k κ v U) (W : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (sg : Desingularization.AbsorbingWords.SameGraded B.P₀ W)
    (frac : ∀ z : K, ∃ a b : K, W a ∈ Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift U B.P₀ B.c₀ B.adm.evalAt_ne_zero) ∧
      W b ∈ Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift U B.P₀ B.c₀ B.adm.evalAt_ne_zero) ∧ b ≠ 0 ∧ z = a / b) : LetterSetup.GaussBase k κ v U :=
  { B with W₀ := W, sg := sg, frac := frac }

theorem pointOf_congr (B : LetterSetup.GaussBase k κ v U) {Q₁ Q₂ : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} {c₁ c₂ : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ} (hQ : Q₁ = Q₂)
    (hc : c₁ = c₂) (h₁ : IsAdmissible v U Q₁ c₁) (h₂ : IsAdmissible v U Q₂ c₂) : B.pointOf h₁ = B.pointOf h₂ := by
  subst hQ hc
  rfl

theorem ne_zero_of_gaussBase (B : LetterSetup.GaussBase k κ v U) : U ≠ 0 := by
  intro h
  have h1 : evalAt B.P₀ B.c₀ U = 0 := by
    have key : ∀ V : MvPolynomial (Fin N) K, V = 0 → evalAt B.P₀ B.c₀ V = 0 := fun V hV => by
      rw [hV, map_zero]
    exact key U h
  exact B.adm.evalAt_ne_zero h1

theorem endPoint_mem_closureSubring (B : LetterSetup.GaussBase k κ v U) (z : K) : B.W₀ z ∈ B.closureSubring := by
  have hinv : ∀ b, B.W₀ b ∈ B.closureSubring → B.W₀ b⁻¹ ∈ B.closureSubring := fun b hb => by
    by_cases b0 : b = 0
    · rw [b0, inv_zero, map_zero]
      exact B.closureSubring.zero_mem
    have hP0 : B.P₀ b ≠ 0 := (map_ne_zero _).2 b0
    have hW0 : B.W₀ b ≠ 0 := (map_ne_zero _).2 b0
    have hx : B.W₀ b * B.P₀ b⁻¹ ∈ B.closureSubring := B.closureSubring.mul_mem hb (apply_mem_rangeClosure B.adm _)
    have h1 : ‖1 - B.W₀ b * B.P₀ b⁻¹‖ < 1 := by
      have e : 1 - B.W₀ b * B.P₀ b⁻¹ = (B.P₀ b - B.W₀ b) * (B.P₀ b)⁻¹ := by
        rw [map_inv₀]
        field_simp
      rw [e, norm_mul, norm_inv, norm_sub_rev, ← div_eq_mul_inv,
        div_lt_one (norm_pos_iff.2 hP0)]
      exact B.sg b b0
    have hxi := Desingularization.AbsorbingWords.ContinuousExtensionToClosure.inv_mem_of_isClosed_of_norm_one_sub_lt (Desingularization.AbsorbingWords.ContinuousExtensionToClosure.isClosed_rangeClosure _) hx h1
    have e2 : B.W₀ b⁻¹ = B.P₀ b⁻¹ * (B.W₀ b * B.P₀ b⁻¹)⁻¹ := by
      simp only [map_inv₀]
      field_simp
    rw [e2]
    exact B.closureSubring.mul_mem (apply_mem_rangeClosure B.adm _) hxi
  obtain ⟨a, b, ha, hb, -, rfl⟩ := B.frac z
  rw [div_eq_mul_inv, map_mul]
  exact B.closureSubring.mul_mem ha (hinv b hb)

theorem isAdmissible_endPoint (B : LetterSetup.GaussBase k κ v U) : IsAdmissible v U B.W₀ B.c₀ := by
  refine ⟨fun f => (B.sg.norm_eq f).trans (B.adm.norm_Q f), B.adm.norm_c, ?_⟩
  have hU0 : U ≠ 0 := ne_zero_of_gaussBase B
  have hc := norm_eval₂_sub_lt_of_sameGraded B.gauss B.sg hU0
  rw [evalAt_eq_eval₂, ← B.adm.norm_U, evalAt_eq_eval₂]
  exact Desingularization.AbsorbingWords.HahnSeriesApproximation.norm_eq_of_norm_sub_lt hc

theorem evalAt_endPoint_mem (B : LetterSetup.GaussBase k κ v U) (q : MvPolynomial (Fin N) K) : evalAt B.W₀ B.c₀ q ∈ B.closureSubring := by
  rw [evalAt_eq_eval₂]
  exact MvPolynomial.eval₂_mem (s := B.closureSubring) (fun i _ => endPoint_mem_closureSubring B _) fun i => param_mem_rangeClosure B.adm i

theorem awayLift_endPoint_mem (B : LetterSetup.GaussBase k κ v U) (r : Localization.Away U) :
    awayLift U B.W₀ B.c₀ (isAdmissible_endPoint B).evalAt_ne_zero r ∈ B.closureSubring := by
  obtain ⟨p, n, e⟩ := exists_mul_pow_eq_algebraMap U r
  have h1 := awayLift_mul_pow_eq_evalAt U B.W₀ B.c₀ (isAdmissible_endPoint B).evalAt_ne_zero e
  have hU0 : U ≠ 0 := ne_zero_of_gaussBase B
  have hd := norm_eval₂_sub_lt_of_sameGraded B.gauss B.sg hU0
  rw [← evalAt_eq_eval₂, ← evalAt_eq_eval₂, B.adm.norm_U] at hd
  have hi : (evalAt B.P₀ B.c₀ U)⁻¹ ∈ B.closureSubring :=
    mem_rangeClosure_of_mul_pow_eq B.P₀ B.c₀ B.adm.evalAt_ne_zero 1 1 (by rw [pow_one, map_one, inv_mul_cancel₀ B.adm.evalAt_ne_zero])
  have hwi := Desingularization.AbsorbingWords.GenericFamilyEvaluation.inv_mem_of_norm_sub_lt B.closureSubring (Desingularization.AbsorbingWords.ContinuousExtensionToClosure.isClosed_rangeClosure _) (evalAt_endPoint_mem B U) hi B.adm.norm_U hd
  have e2 : awayLift U B.W₀ B.c₀ (isAdmissible_endPoint B).evalAt_ne_zero r = evalAt B.W₀ B.c₀ p * (evalAt B.W₀ B.c₀ U)⁻¹ ^ n := by
    rw [inv_pow, ← h1, mul_inv_cancel_right₀ (pow_ne_zero _ (isAdmissible_endPoint B).evalAt_ne_zero)]
  rw [e2]
  exact B.closureSubring.mul_mem (evalAt_endPoint_mem B p) (B.closureSubring.pow_mem hwi n)

theorem closureEval_endPoint_mem (B : LetterSetup.GaussBase k κ v U) (x : B.closureSubring) : closureEval B.adm B.gauss (isAdmissible_endPoint B) x ∈ B.closureSubring :=
  Desingularization.AbsorbingWords.ContinuousExtensionToClosure.extendToClosure_mem (Desingularization.AbsorbingWords.ContinuousExtensionToClosure.isClosed_rangeClosure _) _ (awayLift_endPoint_mem B) x

end

end Desingularization.LogResolution.ThickLocalUniformization.MoveChains

end EndPoint

section EvaluationAtBase

open MvPolynomial
open scoped NNReal

namespace Desingularization.LogResolution.ThickLocalUniformization.MoveChains
open Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords Desingularization.LogResolution.AdditiveWords.HenselianValues
open Desingularization.LogResolution.AdditiveWords.LetterSetup Desingularization.AbsorbingWords.ContinuousExtensionToClosure Desingularization.LogResolution.AdditiveWords.ResidueClassMoves Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.HahnSeriesApproximation
universe u

section
variable {k K κ : Type u} [Field k] [Field K] [Algebra k K] [Field κ] [Algebra k κ]
  {v : AbsoluteValue K ℝ} {N : ℕ} {U : MvPolynomial (Fin N) K}

noncomputable def evalAtBase (B : LetterSetup.GaussBase k κ v U) : MvPolynomial (Fin N) K →+* B.closureSubring :=
  eval₂Hom ((B.W₀ : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ).codRestrict B.closureSubring (endPoint_mem_closureSubring B)) fun i => ⟨B.c₀ i, param_mem_rangeClosure B.adm i⟩

theorem coe_evalAtBase (B : LetterSetup.GaussBase k κ v U) (q : MvPolynomial (Fin N) K) :
    (evalAtBase B q : Desingularization.AbsorbingWords.RealHahnSeries κ) = evalAt B.W₀ B.c₀ q := by
  have : B.closureSubring.subtype.comp (evalAtBase B) = evalAt B.W₀ B.c₀ :=
    MvPolynomial.ringHom_ext (fun a => by
        simp only [evalAtBase, RingHom.comp_apply, MvPolynomial.eval₂Hom_C, evalAt_C]; rfl)
      (fun i => by simp only [evalAtBase, RingHom.comp_apply, MvPolynomial.eval₂Hom_X', evalAt_X]; rfl)
  exact DFunLike.congr_fun this q

theorem closureEval_evalAtBase (B : LetterSetup.GaussBase k κ v U) {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} {c : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ}
    (h : IsAdmissible v U Q c) (q : MvPolynomial (Fin N) K) :
    closureEval B.adm B.gauss h (evalAtBase B q) = evalAt (B.pointOf h) c q := by
  have : (closureEval B.adm B.gauss h).comp (evalAtBase B) = evalAt (B.pointOf h) c :=
    MvPolynomial.ringHom_ext (fun a => by
        simp only [evalAtBase, RingHom.comp_apply, MvPolynomial.eval₂Hom_C, evalAt_C]
        rw [B.pointOf_eq_closureEval_of_mem h a (endPoint_mem_closureSubring B a)]; rfl)
      (fun i => by
        simp only [evalAtBase, RingHom.comp_apply, MvPolynomial.eval₂Hom_X', evalAt_X]
        exact closureEval_param_apply B.adm B.gauss h i)
  exact DFunLike.congr_fun this q

theorem closureEval_pointOf_eq (B : LetterSetup.GaussBase k κ v U) {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} {c : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ}
    (h : IsAdmissible v U Q c) (h' : IsAdmissible v U (B.pointOf h) c) (x : B.closureSubring) :
    closureEval B.adm B.gauss h' x = closureEval B.adm B.gauss h ⟨_, closureEval_endPoint_mem B x⟩ := by
  refine Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure_induction (p := fun x => closureEval B.adm B.gauss h' x = closureEval B.adm B.gauss h ⟨_, closureEval_endPoint_mem B x⟩)
    (isClosed_eq (continuous_closureEval _ _ h') ((continuous_closureEval _ _ h).comp
      ((continuous_closureEval _ _ (isAdmissible_endPoint B)).subtype_mk _))) (fun r => ?_) x
  rw [closureEval_awayLift]
  have hval : ∀ y : B.closureSubring, (y : Desingularization.AbsorbingWords.RealHahnSeries κ) = awayLift U B.W₀ B.c₀ (isAdmissible_endPoint B).evalAt_ne_zero r →
      closureEval B.adm B.gauss h y = awayLift U (B.pointOf h) c h'.evalAt_ne_zero r := fun y hy => by
    have key : ∀ (r' : Localization.Away U),
        closureEval B.adm B.gauss h ⟨_, awayLift_endPoint_mem B r'⟩ = awayLift U (B.pointOf h) c h'.evalAt_ne_zero r' := fun r' =>
      eq_awayLift_of_mul_pow_eq U (φ := fun r' => closureEval B.adm B.gauss h ⟨_, awayLift_endPoint_mem B r'⟩) (fun r' p n e => by
        have e1 : (⟨_, awayLift_endPoint_mem B r'⟩ : B.closureSubring) * evalAtBase B U ^ n = evalAtBase B p := Subtype.ext (by
          simp only [Subring.coe_mul, SubmonoidClass.coe_pow, coe_evalAtBase]
          exact awayLift_mul_pow_eq_evalAt U B.W₀ B.c₀ (isAdmissible_endPoint B).evalAt_ne_zero e)
        have e2 := congrArg (closureEval B.adm B.gauss h) e1
        rw [map_mul, map_pow, closureEval_evalAtBase, closureEval_evalAtBase] at e2
        exact e2) r'
    rw [← key r]; congr 1; exact Subtype.ext hy
  exact (hval _ (closureEval_awayLift B.adm B.gauss (isAdmissible_endPoint B) r)).symm

theorem pointOf_withEndPoint_pointOf (B : LetterSetup.GaussBase k κ v U) (W : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (sg : Desingularization.AbsorbingWords.SameGraded B.P₀ W)
    (frac : ∀ z : K, ∃ a b : K, W a ∈ Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift U B.P₀ B.c₀ B.adm.evalAt_ne_zero) ∧
      W b ∈ Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift U B.P₀ B.c₀ B.adm.evalAt_ne_zero) ∧ b ≠ 0 ∧ z = a / b)
    (hback : (withEndPoint B W sg frac).pointOf (isAdmissible_endPoint B) = B.P₀) {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} {c : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ}
    (h : IsAdmissible v U Q c) (h' : IsAdmissible v U (B.pointOf h) c) : (withEndPoint B W sg frac).pointOf h' = Q := by
  refine AlgHom.ext fun z => ?_
  have e1 := (withEndPoint B W sg frac).pointOf_eq_closureEval_of_mem h' z (endPoint_mem_closureSubring (withEndPoint B W sg frac) z)
  have e2 := (withEndPoint B W sg frac).pointOf_eq_closureEval_of_mem (isAdmissible_endPoint B) z (endPoint_mem_closureSubring (withEndPoint B W sg frac) z)
  rw [hback] at e2
  rw [e1]
  change closureEval B.adm B.gauss h' ⟨W z, _⟩ = Q z
  rw [closureEval_pointOf_eq B h h']
  have e3 : (⟨_, closureEval_endPoint_mem B ⟨W z, endPoint_mem_closureSubring (withEndPoint B W sg frac) z⟩⟩ : B.closureSubring) = ⟨B.P₀ z, apply_mem_rangeClosure B.adm z⟩ :=
    Subtype.ext e2.symm
  rw [e3, closureEval_algHom_apply]

theorem pointOf_endPoint_eq_basePoint_of_isometry (B : LetterSetup.GaussBase k κ v U) (W : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (sg : Desingularization.AbsorbingWords.SameGraded B.P₀ W)
    (frac : ∀ z : K, ∃ a b : K, W a ∈ Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift U B.P₀ B.c₀ B.adm.evalAt_ne_zero) ∧
      W b ∈ Desingularization.AbsorbingWords.ContinuousExtensionToClosure.rangeClosure (awayLift U B.P₀ B.c₀ B.adm.evalAt_ne_zero) ∧ b ≠ 0 ∧ z = a / b)
    (γ : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (hγ : ∀ x, ‖γ x‖ = ‖x‖) (hc : ∀ i, γ (B.c₀ i) = B.c₀ i)
    (hP : (γ : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp B.P₀ = B.W₀) (hW : (γ : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp W = B.P₀) :
    (withEndPoint B W sg frac).pointOf (isAdmissible_endPoint B) = B.P₀ ∧ B.pointOf (isAdmissible_endPoint (withEndPoint B W sg frac)) = B.P₀ := by
  have hγi : ∀ x, ‖γ.symm x‖ = ‖x‖ := fun x => by
    rw [← hγ (γ.symm x), AlgEquiv.apply_symm_apply]
  have hci : ∀ i, γ.symm (B.c₀ i) = B.c₀ i := fun i => by
    conv_lhs => rw [← hc i]
    exact γ.symm_apply_apply _
  have hPi : (γ.symm : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp B.W₀ = B.P₀ := by
    rw [← hP]; exact AlgHom.ext fun f => γ.symm_apply_apply _
  have hWi : (γ.symm : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp B.P₀ = W := by
    rw [← hW]; exact AlgHom.ext fun f => γ.symm_apply_apply _
  constructor
  · have h1 := (withEndPoint B W sg frac).comp_pointOf (withEndPoint B W sg frac).adm γ hγ
    rw [LetterSetup.GaussBase.pointOf_isAdmissible_eq_endPoint] at h1
    change (γ : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp W = _ at h1
    rw [hW] at h1
    have h2 : (withEndPoint B W sg frac).pointOf (isAdmissible_endPoint B) =
        (withEndPoint B W sg frac).pointOf (isAdmissible_comp_algEquiv γ hγ (withEndPoint B W sg frac).adm) :=
      pointOf_congr (withEndPoint B W sg frac) hP.symm (funext hc).symm _ _
    exact h2.trans h1.symm
  · have h1 := B.comp_pointOf B.adm γ.symm hγi
    rw [LetterSetup.GaussBase.pointOf_isAdmissible_eq_endPoint, hPi] at h1
    have h2 : B.pointOf (isAdmissible_endPoint (withEndPoint B W sg frac)) = B.pointOf (isAdmissible_comp_algEquiv γ.symm hγi B.adm) :=
      pointOf_congr B hWi.symm (funext hci).symm _ _
    exact h2.trans h1.symm

end

end Desingularization.LogResolution.ThickLocalUniformization.MoveChains

end EvaluationAtBase
