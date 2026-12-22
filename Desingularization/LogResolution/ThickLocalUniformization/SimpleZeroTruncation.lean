module

public import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.ImplicitPresentation
public import Desingularization.LogResolution.ThickLocalUniformization.FirstOrderExpansion
public import Desingularization.LogResolution.ThickLocalUniformization.SharpClosureValueDefs
public import Desingularization.LogResolution.ThickLocalUniformization.PowerSeriesTailBound
public import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.PowerSeriesSystem
public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Analysis.Normed.Field.Lemmas
public import Mathlib.RingTheory.MvPolynomial
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

section ImplicitPresentation

open MvPolynomial

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.CoefficientNormBounds
open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions

variable {κ : Type u} [Field κ] {A : Type u} [CommRing A] [Algebra κ A] {I : Ideal A}

noncomputable def seriesValue {F : Type u} [NormedField F] {α ρ : Type*} (n : ρ → ℕ) (arg : ∀ l, Fin (n l) → α)
    (φ : ∀ l, MvPowerSeries (Fin (n l)) κ) (π : A →+* F) (y : α → F) (l : ρ) : F :=
  ∑' d : Fin (n l) →₀ ℕ, π (algebraMap κ A (φ l d)) * ∏ i, y (arg l i) ^ d i

noncomputable def jacobian {α ρ : Type*} [Fintype ρ] [DecidableEq α] (n : ρ → ℕ) (arg : ∀ l, Fin (n l) → α)
    (φ : ∀ l, MvPowerSeries (Fin (n l)) κ) (G : α → MvPolynomial (α ⊕ ρ) A) (y₀ : α → A) : Matrix α α A :=
  Matrix.of fun j a =>
      aeval (Sum.elim y₀ fun l => algebraMap κ A (φ l 0)) (pderiv (Sum.inl a) (G j)) +
        ∑ l : ρ, aeval (Sum.elim y₀ fun l => algebraMap κ A (φ l 0)) (pderiv (Sum.inr l) (G j)) *
          ∑ i : Fin (n l), if arg l i = a then algebraMap κ A (φ l (Finsupp.single i 1)) else 0

theorem exists_implicitPresentation {F : Type u} [NormedField F] {α ρ : Type*} [Fintype α] [DecidableEq α] [Fintype ρ]
    [DecidableEq ρ]
    (n : ρ → ℕ) (arg : ∀ l, Fin (n l) → α) (φ : ∀ l, MvPowerSeries (Fin (n l)) κ)
    (G : α → MvPolynomial (α ⊕ ρ) A) (y₀ : α → A) (harg : ∀ l i, y₀ (arg l i) ∈ I)
    (hG : ∀ j, aeval (Sum.elim y₀ fun l => algebraMap κ A (φ l 0)) (G j) ∈ I)
    (hJ : ∃ u : A, u * (jacobian n arg φ G y₀).det - 1 ∈ I) :
    ∃ (P : ImplicitPresentation κ I) (e : α ≃ Fin P.m) (f : ρ ≃ Fin P.r), (∀ a, P.y₀ (e a) = y₀ a) ∧
      (∀ l, algebraMap κ A (P.φ (f l) 0) = algebraMap κ A (φ l 0)) ∧
      (∀ (π : A →+* F) (y : Fin P.m → F) l, P.seriesValue π y (f l) = seriesValue n arg φ π (y ∘ e) l) ∧
      ∀ (π : A →+* F) (y : Fin P.m → F), P.IsSolutionAt π y ↔
        (∀ j, eval₂ π (Sum.elim (y ∘ e) (seriesValue n arg φ π (y ∘ e))) (G j) = 0) ∧
          ∀ a, ‖y (e a) - π (y₀ a)‖ < 1 := by
  classical
  let e := Fintype.equivFin α
  let f := Fintype.equivFin ρ
  let σ : α ⊕ ρ → Fin (Fintype.card α) ⊕ Fin (Fintype.card ρ) := Sum.map e f
  have hσ : Function.Injective σ := Sum.map_injective.2 ⟨e.injective, f.injective⟩
  have hcomp : (Sum.elim (fun j => y₀ (e.symm j)) fun l => algebraMap κ A (φ (f.symm l) 0)) ∘ σ =
      Sum.elim y₀ fun l => algebraMap κ A (φ l 0) := by
    have key : ∀ x y : ρ, x = y → algebraMap κ A (φ x 0) = algebraMap κ A (φ y 0) := by
      rintro x _ rfl; rfl
    funext x
    rcases x with a | l
    · simp [σ]
    · simp only [σ, Function.comp, Sum.map_inr, Sum.elim_inr]
      exact key _ _ (by simp)
  let P : ImplicitPresentation κ I :=
    { m := Fintype.card α
      r := Fintype.card ρ
      n := fun l => n (f.symm l)
      arg := fun l i => e (arg (f.symm l) i)
      φ := fun l => φ (f.symm l)
      G := fun j => rename σ (G (e.symm j))
      y₀ := fun j => y₀ (e.symm j)
      harg := fun l i => by simpa using harg (f.symm l) i
      hG := fun j => by
        rw [aeval_rename, hcomp]
        exact hG _
      hJ := by
        obtain ⟨u, hu⟩ := hJ
        refine ⟨u, ?_⟩
        convert hu using 3
        rw [← Matrix.det_submatrix_equiv_self e.symm (jacobian n arg φ G y₀)]
        congr 1
        ext j a
        simp only [Matrix.of_apply, Matrix.submatrix_apply, jacobian]
        refine congrArg₂ (· + ·) ?_ ?_
        · have h1 : (Sum.inl a : Fin (Fintype.card α) ⊕ Fin (Fintype.card ρ)) = σ (Sum.inl (e.symm a)) := by
            simp [σ]
          rw [h1, pderiv_rename hσ, aeval_rename, hcomp]
        · conv_rhs => rw [← f.symm.sum_comp]
          refine Finset.sum_congr rfl fun l _ => ?_
          have h2 : (Sum.inr l : Fin (Fintype.card α) ⊕ Fin (Fintype.card ρ)) =
              σ (Sum.inr (f.symm l)) := by simp [σ]
          rw [h2, pderiv_rename hσ, aeval_rename, hcomp]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [← Equiv.eq_symm_apply] }
  have key : ∀ x y : ρ, x = y → algebraMap κ A (φ x 0) = algebraMap κ A (φ y 0) := by
    rintro x _ rfl; rfl
  refine ⟨P, e, f, fun a => by simp [P], fun l => key _ _ (by simp), fun π y l => ?_, fun π y => ?_⟩
  · show seriesValue n arg φ π (y ∘ e) (f.symm (f l)) = _
    rw [Equiv.symm_apply_apply]
  have hphi : ∀ l, P.seriesValue π y l = seriesValue n arg φ π (y ∘ e) (f.symm l) := fun l => rfl
  have hcomp2 : (Sum.elim y (P.seriesValue π y)) ∘ σ = Sum.elim (y ∘ e) (seriesValue n arg φ π (y ∘ e)) := by
    funext x
    rcases x with a | l
    · rfl
    · simp only [Function.comp, σ, Sum.map_inr, Sum.elim_inr, hphi, Equiv.symm_apply_apply]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun j => ?_, fun a => ?_⟩
    · have := h1 (e j)
      simp only [P] at this
      rwa [eval₂_rename, hcomp2, Equiv.symm_apply_apply] at this
    · have := h2 (e a)
      simpa [P] using this
  · rintro ⟨h1, h2⟩
    refine ⟨fun j => ?_, fun j => ?_⟩
    · show eval₂ π (Sum.elim y (P.seriesValue π y)) (rename σ (G (e.symm j))) = 0
      rw [eval₂_rename, hcomp2]
      exact h1 _
    · have := h2 (e.symm j)
      simpa [P] using this

end Desingularization.LogResolution.ThickLocalUniformization.CoefficientNormBounds

end ImplicitPresentation

section PresentedFunctionValues

open MvPolynomial

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.CoefficientNormBounds
open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions

variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]

theorem exists_map_subtype_eq_of_coeff_mem {τ : Type} (B : Subring Ω) (P : MvPolynomial τ Ω) (h : ∀ d, AddMonoidAlgebra.coeff P d ∈ B) :
    ∃ Q : MvPolynomial τ B, map B.subtype Q = P := by
  refine ⟨∑ d ∈ P.support, monomial d ⟨AddMonoidAlgebra.coeff P d, h d⟩, ?_⟩
  rw [map_sum]
  simp only [map_monomial, Subring.coe_subtype]
  exact (as_sum P).symm

theorem aeval_mem_of_forall_coeff_mem {τ A : Type*} [CommRing A] (I : Ideal A) (x : τ → A) (P : MvPolynomial τ A) (h : ∀ d, AddMonoidAlgebra.coeff P d ∈ I) :
    aeval x P ∈ I := by
  rw [as_sum P, map_sum]
  refine I.sum_mem fun d _ => ?_
  rw [aeval_monomial]
  exact I.mul_mem_right _ (h d)

theorem isAdmissible_subtype_normLtOneIdeal (B : Subring Ω) (hB : ∀ x ∈ B, ‖x‖ ≤ 1) : IsAdmissible (normLtOneIdeal B) B.subtype := by
  refine ⟨fun a => hB a a.2, fun a ha => ?_⟩
  refine Submodule.span_induction (p := fun (x : B) _ => ‖(x : Ω)‖ < 1) (fun x hx => hx) (by simp)
    (fun x y _ _ hx hy => ?_) (fun r x _ hx => ?_) ha
  · exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max (x : Ω) y) (max_lt hx hy)
  · show ‖(r : Ω) * x‖ < 1
    rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hB r r.2)) hx

theorem isPresentedFunctionValue_add_mul_of_solution (κ : Subfield Ω) (hsol : HasUniqueSolutions κ) (B : Subring Ω) [Algebra κ B]
    (hκ : ∀ c : κ, ((algebraMap κ B c : B) : Ω) = c) (hB : ∀ x ∈ B, ‖x‖ ≤ 1)
    {α ρ : Type} [Fintype α] [DecidableEq α] [Fintype ρ] [DecidableEq ρ]
    (n : ρ → ℕ) (arg : ∀ l, Fin (n l) → α) (φ : ∀ l, MvPowerSeries (Fin (n l)) κ)
    (E : α → MvPolynomial (α ⊕ ρ) Ω) (c Y : α → Ω) (ε : ℝ) (hε : ε < 1) (hE : ∀ j, CoeffNormLe ε (E j))
    (hEB : ∀ j d, AddMonoidAlgebra.coeff (E j) d ∈ B) (hcB : ∀ j, c j ∈ B) (harg : ∀ l i, ‖c (arg l i)‖ < 1)
    (hY : ∀ j, ‖Y j - c j‖ < 1)
    (hz : ∀ j, Y j - c j + eval (Sum.elim Y fun l => ∑' d : Fin (n l) →₀ ℕ, (φ l d : Ω) * ∏ i, Y (arg l i) ^ d i) (E j) = 0)
    (z₀ lam : Ω) (hz₀ : z₀ ∈ B) (hlam : lam ∈ B) (j₀ : α) (hj₀ : c j₀ = 0) : IsPresentedFunctionValue κ B (z₀ + lam * Y j₀) := by
  classical
  choose E' hE' using fun j => exists_map_subtype_eq_of_coeff_mem B (E j) (hEB j)
  let c' : α → B := fun j => ⟨c j, hcB j⟩
  let G : α → MvPolynomial (α ⊕ ρ) B := fun j => X (Sum.inl j) - C (c' j) + E' j
  have hCoeffMemNormLtOne : ∀ j d, AddMonoidAlgebra.coeff (E' j) d ∈ normLtOneIdeal B := fun j d => Ideal.subset_span (by
    have := hE j d
    rw [← hE' j, coeff_map] at this
    exact lt_of_le_of_lt this hε)
  have hdI : ∀ j x d, AddMonoidAlgebra.coeff (pderiv x (E' j)) d ∈ normLtOneIdeal B := fun j x d => by
    rw [coeff_pderiv]; exact Ideal.mul_mem_right _ _ (hCoeffMemNormLtOne j _)
  obtain ⟨P, e, f, h1, h2, h3, h4⟩ := exists_implicitPresentation (F := Ω) (I := normLtOneIdeal B) n arg φ G c'
    (fun l i => Ideal.subset_span (harg l i))
    (fun j => by
      simp only [G, map_add, map_sub, aeval_X, aeval_C, Sum.elim_inl, Algebra.algebraMap_self, RingHom.id_apply, sub_self,
        zero_add]
      exact aeval_mem_of_forall_coeff_mem _ _ _ (hCoeffMemNormLtOne j))
    ⟨1, by
      rw [one_mul, ← Ideal.Quotient.eq, RingHom.map_det, map_one]
      have : (Ideal.Quotient.mk (normLtOneIdeal B)).mapMatrix (jacobian n arg φ G c') = 1 := by
        ext j a
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, jacobian, Matrix.of_apply, G, map_add, map_sub, map_sum, map_mul,
          pderiv_C, map_zero, sub_zero]
        have z1 : ∀ x, Ideal.Quotient.mk (normLtOneIdeal B) (aeval (Sum.elim c' fun l => algebraMap κ B (φ l 0))
            (pderiv x (E' j))) = 0 := fun x => Ideal.Quotient.eq_zero_iff_mem.2 (aeval_mem_of_forall_coeff_mem _ _ _ (hdI j x))
        simp only [z1, pderiv_X, add_zero]
        by_cases hja : j = a
        · subst hja; simp
        · simp [hja, Matrix.one_apply, Pi.single_apply]
      rw [this, Matrix.det_one]⟩
  let zp : MvPolynomial (Fin P.m ⊕ Fin P.r) B := C ⟨z₀, hz₀⟩ + C ⟨lam, hlam⟩ * X (Sum.inl (e j₀))
  let F : (B →+* Ω) → Ω := fun π =>
    if h : ∃ y, P.IsSolutionAt π y then eval₂ π (Sum.elim h.choose (P.seriesValue π h.choose)) zp else 0
  have hF : ∀ π, IsAdmissible (normLtOneIdeal B) π → ∀ y, P.IsSolutionAt π y → F π = eval₂ π (Sum.elim y (P.seriesValue π y)) zp := by
    intro π hπ y hy
    have hex : ∃ y, P.IsSolutionAt π y := ⟨y, hy⟩
    have : hex.choose = y := (hsol B (normLtOneIdeal B) P π hπ).unique hex.choose_spec hy
    simp only [F, dif_pos hex, this]
  have hsolY : P.IsSolutionAt B.subtype (Y ∘ e.symm) := by
    rw [h4]
    have he : (Y ∘ e.symm) ∘ e = Y := by funext a; simp
    rw [he]
    refine ⟨fun j => ?_, fun a => by simpa using hY a⟩
    have hp : seriesValue n arg φ B.subtype Y = fun l => ∑' d : Fin (n l) →₀ ℕ, (φ l d : Ω) * ∏ i, Y (arg l i) ^ d i := by
      funext l; simp only [seriesValue, Subring.coe_subtype, hκ]
    rw [hp, ← hz j, ← hE' j, eval_map]
    simp [G, c']
  refine ⟨F, ⟨z₀, hz₀⟩, ⟨P, zp, ?_, hF⟩, ?_, ?_⟩
  · have : c' j₀ = 0 := Subtype.ext hj₀
    simp [zp, h1, this]
  · rw [hF _ (isAdmissible_subtype_normLtOneIdeal B hB) _ hsolY]; simp [zp]
  · have := hY j₀
    rw [hj₀, sub_zero] at this
    show ‖z₀ + lam * Y j₀ - z₀‖ < 1
    rw [add_sub_cancel_left, norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hB _ hlam)) this

end Desingularization.LogResolution.ThickLocalUniformization.CoefficientNormBounds

end PresentedFunctionValues

section TruncatedJacobian

open MvPolynomial Filter Topology

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.CoefficientNormBounds
open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions

variable {Ω : Type u} [NormedField Ω] {κ L : Subfield Ω}

noncomputable def mvPolynomialWithCoeffsIn (L : Subfield Ω) (τ : Type) : Subring (MvPolynomial τ Ω) := (map L.subtype : MvPolynomial τ L →+* _).range

theorem C_mem_mvPolynomialWithCoeffsIn {τ : Type} {x : Ω} (h : x ∈ L) : (C x : MvPolynomial τ Ω) ∈ mvPolynomialWithCoeffsIn L τ := ⟨C ⟨x, h⟩, by simp⟩
theorem X_mem_mvPolynomialWithCoeffsIn {τ : Type} (i : τ) : (X i : MvPolynomial τ Ω) ∈ mvPolynomialWithCoeffsIn L τ := ⟨X i, by simp⟩
theorem coeff_mem_of_mem_mvPolynomialWithCoeffsIn {τ : Type} {P : MvPolynomial τ Ω} (h : P ∈ mvPolynomialWithCoeffsIn L τ) (d) : AddMonoidAlgebra.coeff P d ∈ L := by
  obtain ⟨Q, rfl⟩ := h; rw [coeff_map]; exact (AddMonoidAlgebra.coeff Q d).2
theorem pderiv_mem_mvPolynomialWithCoeffsIn {τ : Type} {P : MvPolynomial τ Ω} (h : P ∈ mvPolynomialWithCoeffsIn L τ) (i : τ) : pderiv i P ∈ mvPolynomialWithCoeffsIn L τ := by
  obtain ⟨Q, rfl⟩ := h; exact ⟨pderiv i Q, (pderiv_map).symm⟩
theorem aeval_mem_mvPolynomialWithCoeffsIn {τ τ' : Type} {P : MvPolynomial τ Ω} (h : P ∈ mvPolynomialWithCoeffsIn L τ) (u : τ → MvPolynomial τ' Ω)
    (hu : ∀ i, u i ∈ mvPolynomialWithCoeffsIn L τ') : aeval u P ∈ mvPolynomialWithCoeffsIn L τ' := by
  obtain ⟨Q, rfl⟩ := h
  induction Q using MvPolynomial.induction_on with
  | C x => simpa using C_mem_mvPolynomialWithCoeffsIn x.2
  | add P Q hP hQ => simpa using add_mem hP hQ
  | mul_X P i hP => simpa using mul_mem hP (hu i)
theorem eval_mem_of_mem_mvPolynomialWithCoeffsIn {τ : Type} {P : MvPolynomial τ Ω} (h : P ∈ mvPolynomialWithCoeffsIn L τ) (v : τ → Ω) (hv : ∀ i, v i ∈ L) : eval v P ∈ L := by
  obtain ⟨Q, rfl⟩ := h
  induction Q using MvPolynomial.induction_on with
  | C x => simp
  | add P Q hP hQ => simpa using add_mem hP hQ
  | mul_X P i hP => simpa using mul_mem hP (hv i)
theorem chainRuleValue_mem {ι : Type} [Fintype ι] {m : ℕ} {P : MvPolynomial ι Ω} (h : P ∈ mvPolynomialWithCoeffsIn L ι) (v : ι → Ω) (hv : ∀ i, v i ∈ L)
    (ℓ : ι → Fin m → Ω) (hl : ∀ i a, ℓ i a ∈ L) (a : Fin m) : chainRuleValue v ℓ P a ∈ L :=
  sum_mem fun i _ => mul_mem (eval_mem_of_mem_mvPolynomialWithCoeffsIn (pderiv_mem_mvPolynomialWithCoeffsIn h i) v hv) (hl i a)

theorem det_mem_and_adjugate_mem {m : ℕ} (A : Matrix (Fin m) (Fin m) Ω) (h : ∀ i j, A i j ∈ L) :
    A.det ∈ L ∧ ∀ i j, A.adjugate i j ∈ L := by
  let A' : Matrix (Fin m) (Fin m) L := Matrix.of fun i j => ⟨A i j, h i j⟩
  have e : A = L.subtype.mapMatrix A' := by ext i j; rfl
  rw [e, ← RingHom.map_det, ← RingHom.map_adjugate]
  exact ⟨(A'.det).2, fun i j => (A'.adjugate i j).2⟩

variable (S : PowerSeriesSystem κ L)

noncomputable def truncatedSeries (M : ℕ) (l : Fin S.r) : MvPolynomial (Fin (S.n l)) Ω :=
  ∑ d ∈ box (S.n l) M, monomial d (S.φ l d : Ω)
noncomputable def mappedEquation (k : Fin S.m) : MvPolynomial (Fin S.m ⊕ Fin S.r) Ω := map L.subtype (S.G k)
noncomputable def truncatedValues (M : ℕ) (t : Fin S.m → Ω) : Fin S.m ⊕ Fin S.r → Ω :=
  Sum.elim t fun l => eval (t ∘ S.arg l) (truncatedSeries S M l)
noncomputable def truncatedLinearTerms (M : ℕ) (t : Fin S.m → Ω) : Fin S.m ⊕ Fin S.r → Fin S.m → Ω :=
  Sum.elim (fun i => Pi.single i 1) fun l => chainRuleValue (t ∘ S.arg l) (fun i => Pi.single (S.arg l i) 1) (truncatedSeries S M l)
noncomputable def truncatedJacobian (M : ℕ) (t : Fin S.m → Ω) : Matrix (Fin S.m) (Fin S.m) Ω :=
  Matrix.of fun k a => chainRuleValue (truncatedValues S M t) (truncatedLinearTerms S M t) (mappedEquation S k) a

theorem truncatedSeries_mem_mvPolynomialWithCoeffsIn (hκ : κ ≤ L) (M : ℕ) (l : Fin S.r) : truncatedSeries S M l ∈ mvPolynomialWithCoeffsIn L _ :=
  sum_mem fun d _ => ⟨monomial d ⟨_, hκ (S.φ l d).2⟩, by simp⟩
theorem mappedEquation_mem_mvPolynomialWithCoeffsIn (k : Fin S.m) : mappedEquation S k ∈ mvPolynomialWithCoeffsIn L _ := ⟨_, rfl⟩
theorem piSingle_one_apply_mem {m : ℕ} (i a : Fin m) : (Pi.single i (1 : Ω) : Fin m → Ω) a ∈ L := by
  rw [Pi.single_apply]; split_ifs
  · exact one_mem _
  · exact zero_mem _
theorem truncatedValues_mem (hκ : κ ≤ L) (M : ℕ) (t : Fin S.m → Ω) (ht : ∀ i, t i ∈ L) (x) : truncatedValues S M t x ∈ L := by
  rcases x with i | l
  · exact ht i
  · exact eval_mem_of_mem_mvPolynomialWithCoeffsIn (truncatedSeries_mem_mvPolynomialWithCoeffsIn S hκ M l) _ fun i => ht _
theorem truncatedJacobian_mem (hκ : κ ≤ L) (M : ℕ) (t : Fin S.m → Ω) (ht : ∀ i, t i ∈ L) (k a) : truncatedJacobian S M t k a ∈ L := by
  refine chainRuleValue_mem (mappedEquation_mem_mvPolynomialWithCoeffsIn S k) _ (truncatedValues_mem S hκ M t ht) _ (fun x a => ?_) a
  rcases x with i | l
  · exact piSingle_one_apply_mem i a
  · exact chainRuleValue_mem (truncatedSeries_mem_mvPolynomialWithCoeffsIn S hκ M l) _ (fun i => ht _) _ (fun i a => piSingle_one_apply_mem _ a) a

theorem continuous_eval_comp {τ X : Type*} [TopologicalSpace X] (P : MvPolynomial τ Ω) {f : X → τ → Ω} (hf : Continuous f) :
    Continuous fun x => eval (f x) P := (continuous_eval P).comp hf

theorem continuous_truncatedValues (M : ℕ) : Continuous (truncatedValues S M) := by
  refine continuous_pi fun x => ?_
  rcases x with i | l
  · exact continuous_apply i
  · exact continuous_eval_comp _ (continuous_pi fun i => continuous_apply _)

theorem continuous_truncatedJacobian (M : ℕ) : Continuous (truncatedJacobian S M) := by
  refine continuous_pi fun k => continuous_pi fun a => ?_
  show Continuous fun t => ∑ x, eval (truncatedValues S M t) (pderiv x (mappedEquation S k)) * truncatedLinearTerms S M t x a
  refine continuous_finsetSum _ fun x _ => (continuous_eval_comp _ (continuous_truncatedValues S M)).mul ?_
  rcases x with i | l
  · exact continuous_const
  · show Continuous fun t : Fin S.m → Ω => ∑ i, eval (t ∘ S.arg l) (pderiv i (truncatedSeries S M l)) *
      (Pi.single (S.arg l i) (1 : Ω) : Fin S.m → Ω) a
    exact continuous_finsetSum _ fun i _ =>
      (continuous_eval_comp _ (continuous_pi fun i => continuous_apply _)).mul continuous_const

theorem eval_truncatedSeries (M : ℕ) (l : Fin S.r) (z : Fin (S.n l) → Ω) :
    eval z (truncatedSeries S M l) = ∑ d ∈ box (S.n l) M, (S.φ l d : Ω) * ∏ i, z i ^ d i := by
  simp only [truncatedSeries, map_sum, eval_monomial]
  exact Finset.sum_congr rfl fun d _ => by rw [Finsupp.prod_fintype _ _ fun i => pow_zero _]

theorem eval_pderiv_truncatedSeries (M : ℕ) (l : Fin S.r) (z : Fin (S.n l) → Ω) (i : Fin (S.n l)) :
    eval z (pderiv i (truncatedSeries S M l)) = ∑ d ∈ box (S.n l) M,
      ((S.φ l d : Ω) * (d i : Ω)) * ∏ i', z i' ^ ((d - Finsupp.single i 1 : Fin (S.n l) →₀ ℕ) i') := by
  simp only [truncatedSeries, map_sum, pderiv_monomial, eval_monomial]
  exact Finset.sum_congr rfl fun d _ => by rw [Finsupp.prod_fintype _ _ fun i => pow_zero _]

variable [IsUltrametricDist Ω] [CompleteSpace Ω]

theorem tendsto_truncatedValues (hc : ∀ c : κ, ‖(c : Ω)‖ ≤ 1) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (y : Fin S.m → Ω)
    (hy : ∀ l i, ‖y (S.arg l i)‖ ≤ θ) :
    Tendsto (fun M => truncatedValues S M y) atTop (𝓝 (Sum.elim y (S.seriesValue y))) := by
  refine tendsto_pi_nhds.2 fun x => ?_
  rcases x with i | l
  · exact tendsto_const_nhds
  · simp only [truncatedValues, Sum.elim_inr, eval_truncatedSeries]
    exact (summable_mul_prod_pow_of_norm_le h0.le h1 (fun d => (S.φ l d : Ω)) (fun d => hc _) (y ∘ S.arg l) (hy l)).hasSum.comp (tendsto_box_atTop _)

theorem tendsto_truncatedJacobian (hc : ∀ c : κ, ‖(c : Ω)‖ ≤ 1) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (y : Fin S.m → Ω)
    (hy : ∀ l i, ‖y (S.arg l i)‖ ≤ θ) : Tendsto (fun M => truncatedJacobian S M y) atTop (𝓝 (S.jacobian y)) := by
  have hv := tendsto_truncatedValues S hc h0 h1 y hy
  have he : ∀ P : MvPolynomial (Fin S.m ⊕ Fin S.r) Ω, Tendsto (fun M => eval (truncatedValues S M y) P) atTop
      (𝓝 (eval (Sum.elim y (S.seriesValue y)) P)) := fun P => ((continuous_eval P).tendsto _).comp hv
  refine tendsto_pi_nhds.2 fun k => tendsto_pi_nhds.2 fun a => ?_
  simp only [truncatedJacobian, Matrix.of_apply, PowerSeriesSystem.jacobian, mappedEquation]
  conv => arg 1; ext M; rw [chainRuleValue, Fintype.sum_sum_type]
  simp only [pderiv_map, ← eval_map]
  refine Tendsto.add ?_ (tendsto_finsetSum _ fun l _ => (he _).mul ?_)
  · have : ∀ M, ∑ i : Fin S.m, eval (truncatedValues S M y) (map L.subtype (pderiv (Sum.inl i) (S.G k))) * truncatedLinearTerms S M y (Sum.inl i) a =
        eval (truncatedValues S M y) (map L.subtype (pderiv (Sum.inl a) (S.G k))) := fun M => by
      rw [Finset.sum_eq_single a]
      · simp [truncatedLinearTerms]
      · intro b _ hb; simp [truncatedLinearTerms, Pi.single_apply, hb.symm]
      · simp
    simp only [this]
    exact he _
  · simp only [truncatedLinearTerms, Sum.elim_inr, chainRuleValue]
    refine tendsto_finsetSum _ fun i _ => ?_
    by_cases h : S.arg l i = a
    · simp only [if_pos h, h, Pi.single_eq_same, mul_one, eval_pderiv_truncatedSeries]
      exact (summable_coeff_mul_prod_pow_sub_single h0 h1 (fun d => (S.φ l d : Ω)) (fun d => hc _) (y ∘ S.arg l) (hy l) i).hasSum.comp (tendsto_box_atTop _)
    · simp only [if_neg h, Pi.single_eq_of_ne' h, mul_zero]
      exact tendsto_const_nhds

end Desingularization.LogResolution.ThickLocalUniformization.CoefficientNormBounds

end TruncatedJacobian

open MvPolynomial Filter Topology

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.CoefficientNormBounds
open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions

variable {Ω : Type u} [NormedField Ω] {κ L : Subfield Ω}

theorem exists_pos_lt_one_forall_le_of_lt_one {ι : Type} [Fintype ι] (f : ι → ℝ) (hf : ∀ i, f i < 1) : ∃ R : ℝ, 0 < R ∧ R < 1 ∧ ∀ i, f i ≤ R := by
  have h1 : ∀ᶠ R in 𝓝[<] (1 : ℝ), ∀ i, f i ≤ R := eventually_all.2 fun i =>
    Filter.mem_of_superset (Ioo_mem_nhdsLT (hf i)) fun R hR => hR.1.le
  obtain ⟨R, hR, h0, h2⟩ := (h1.and (Ioo_mem_nhdsLT (zero_lt_one' ℝ))).exists
  exact ⟨R, h0, h2, hR⟩

theorem eval_aeval {τ τ' : Type} (x : τ' → Ω) (u : τ → MvPolynomial τ' Ω) (G : MvPolynomial τ Ω) :
    eval x (aeval u G) = eval (fun i => eval x (u i)) G := by
  induction G using MvPolynomial.induction_on with
  | C c => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | mul_X P i hP => simp only [map_mul, hP, aeval_X, eval_X]

theorem linearForm_piSingle_one {σ : Type} {m : ℕ} (W : Fin m → MvPolynomial σ Ω) (i : Fin m) : linearForm W (Pi.single i 1) = W i := by
  unfold linearForm
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hb; simp [Pi.single_apply, hb]
  · simp

theorem sum_C_adjugate_mul_linearForm {σ : Type} {m : ℕ} (W : Fin m → MvPolynomial σ Ω) (A : Matrix (Fin m) (Fin m) Ω) (j : Fin m) :
    ∑ k, C (A.adjugate j k) * linearForm W (A k) = C A.det * W j := by
  have h : ∀ a, ∑ k, A.adjugate j k * A k a = if j = a then A.det else 0 := fun a => by
    have := congrFun (congrFun (Matrix.adjugate_mul A) j) a
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  simp only [linearForm, Finset.mul_sum, ← mul_assoc, ← map_mul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, ← map_sum, h]
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb; simp [hb.symm]
  · simp

variable [IsUltrametricDist Ω] [CompleteSpace Ω]

theorem exists_truncation_approximating_isSimpleZero (S : PowerSeriesSystem κ L) (hc : ∀ c : κ, ‖(c : Ω)‖ ≤ 1) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (y : Fin S.m → Ω)
    (hy : S.IsSimpleZero y) (hθ : ∀ l i, ‖y (S.arg l i)‖ ≤ θ) {c β r : ℝ} (hβ : 0 < β) (hr : 0 < r) :
    ∃ (M : ℕ) (t : Fin S.m → Ω), (∀ i, t i ∈ L) ∧ c * θ ^ (M + 1) ≤ β ∧ (∀ k, ‖eval (truncatedValues S M t) (mappedEquation S k)‖ ≤ β) ∧
      ‖(S.jacobian y).det‖ / 2 ≤ ‖(truncatedJacobian S M t).det‖ ∧ ∀ i, ‖y i - t i‖ < r := by
  have hδ : 0 < ‖(S.jacobian y).det‖ := norm_pos_iff.2 hy.2.2.2
  have e1 : ∀ᶠ M : ℕ in atTop, c * θ ^ (M + 1) < β := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1).comp (tendsto_add_atTop_nat 1)).const_mul c
    rw [mul_zero] at this
    exact this.eventually (gt_mem_nhds hβ)
  have e2 : ∀ᶠ M : ℕ in atTop, ∀ k, ‖eval (truncatedValues S M y) (mappedEquation S k)‖ < β := eventually_all.2 fun k => by
    have := (((continuous_eval (mappedEquation S k)).tendsto _).comp (tendsto_truncatedValues S hc h0 h1 y hθ)).norm
    have hz : eval (Sum.elim y (S.seriesValue y)) (mappedEquation S k) = 0 := by rw [mappedEquation, eval_map]; exact hy.2.2.1 k
    rw [hz, norm_zero] at this
    exact this.eventually (gt_mem_nhds hβ)
  have e3 : ∀ᶠ M : ℕ in atTop, ‖(S.jacobian y).det‖ / 2 < ‖(truncatedJacobian S M y).det‖ := by
    have := (((continuous_id.matrix_det).tendsto _).comp (tendsto_truncatedJacobian S hc h0 h1 y hθ)).norm
    exact this.eventually (lt_mem_nhds (by simp only [id]; linarith))
  obtain ⟨M, a1, a2, a3⟩ := (e1.and (e2.and e3)).exists
  have f2 : ∀ᶠ t in 𝓝 y, ∀ k, ‖eval (truncatedValues S M t) (mappedEquation S k)‖ < β := eventually_all.2 fun k =>
    ((continuous_eval_comp (mappedEquation S k) (continuous_truncatedValues S M)).norm.tendsto y).eventually (gt_mem_nhds (a2 k))
  have f3 : ∀ᶠ t in 𝓝 y, ‖(S.jacobian y).det‖ / 2 < ‖(truncatedJacobian S M t).det‖ :=
    ((continuous_truncatedJacobian S M).matrix_det.norm.tendsto y).eventually (lt_mem_nhds a3)
  have f4 : ∀ᶠ t in 𝓝 y, ∀ i, ‖y i - t i‖ < r := eventually_all.2 fun i =>
    ((continuous_const.sub (continuous_apply i)).norm.tendsto y).eventually (gt_mem_nhds (by simpa using hr))
  have hcl : y ∈ closure (Set.pi Set.univ fun _ : Fin S.m => (L : Set Ω)) := mem_closure_pi.2 fun i _ => hy.1 i
  obtain ⟨t, ht, b2, b3, b4⟩ := ((mem_closure_iff_frequently.1 hcl).and_eventually (f2.and (f3.and f4))).exists
  exact ⟨M, t, fun i => ht i trivial, a1.le, fun k => (b2 k).le, b3.le, b4⟩

end Desingularization.LogResolution.ThickLocalUniformization.CoefficientNormBounds
