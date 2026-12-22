module

public import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.ImplicitPresentation

@[expose] public section

section PresentationExtension

open MvPolynomial

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.PolynomialPresentations
open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions

noncomputable section

variable {κ : Type u} [Field κ] {A : Type u} [CommRing A] [Algebra κ A] {I : Ideal A}

def emptyPresentation : ImplicitPresentation κ I where
  m := 0
  r := 0
  n := fun l => l.elim0
  arg := fun l => l.elim0
  φ := fun l => l.elim0
  G := fun j => j.elim0
  y₀ := fun j => j.elim0
  harg := fun l => l.elim0
  hG := fun j => j.elim0
  hJ := ⟨1, by simp⟩

structure PresentationExtension (P : ImplicitPresentation κ I) where
  m₂ : ℕ
  r₂ : ℕ
  n₂ : Fin r₂ → ℕ
  arg₂ : ∀ l, Fin (n₂ l) → Fin P.m ⊕ Fin m₂
  φ₂ : ∀ l, MvPowerSeries (Fin (n₂ l)) κ
  H : Fin m₂ → MvPolynomial ((Fin P.m ⊕ Fin m₂) ⊕ (Fin P.r ⊕ Fin r₂)) A
  w₀ : Fin m₂ → A

namespace PresentationExtension
variable {P : ImplicitPresentation κ I} (E : PresentationExtension P)

def seriesArity : Fin P.r ⊕ Fin E.r₂ → ℕ := Sum.elim P.n E.n₂

def seriesArgument : ∀ s, Fin (E.seriesArity s) → Fin P.m ⊕ Fin E.m₂ := fun s =>
  Sum.rec (motive := fun s => Fin (E.seriesArity s) → Fin P.m ⊕ Fin E.m₂) (fun l i => Sum.inl (P.arg l i)) E.arg₂ s

def series : ∀ s, MvPowerSeries (Fin (E.seriesArity s)) κ := fun s =>
  Sum.rec (motive := fun s => MvPowerSeries (Fin (E.seriesArity s)) κ) P.φ E.φ₂ s

def initialPoint : (Fin P.m ⊕ Fin E.m₂) ⊕ (Fin P.r ⊕ Fin E.r₂) → A :=
  Sum.elim (Sum.elim P.y₀ E.w₀) fun s => algebraMap κ A (E.series s 0)

def innerDerivative (s : Fin P.r ⊕ Fin E.r₂) (b : Fin P.m ⊕ Fin E.m₂) : A :=
  ∑ i : Fin (E.seriesArity s), if E.seriesArgument s i = b then algebraMap κ A (E.series s (Finsupp.single i 1)) else 0

def jacobianEntry (p : MvPolynomial ((Fin P.m ⊕ Fin E.m₂) ⊕ (Fin P.r ⊕ Fin E.r₂)) A) (b : Fin P.m ⊕ Fin E.m₂) : A :=
  aeval E.initialPoint (pderiv (Sum.inl b) p) + ∑ s, aeval E.initialPoint (pderiv (Sum.inr s) p) * E.innerDerivative s b

def equations : Fin P.m ⊕ Fin E.m₂ → MvPolynomial ((Fin P.m ⊕ Fin E.m₂) ⊕ (Fin P.r ⊕ Fin E.r₂)) A :=
  Sum.elim (fun j => rename (Sum.map Sum.inl Sum.inl) (P.G j)) E.H

abbrev unknownsEquiv : Fin P.m ⊕ Fin E.m₂ ≃ Fin (P.m + E.m₂) := finSumFinEquiv
abbrev seriesEquiv : Fin P.r ⊕ Fin E.r₂ ≃ Fin (P.r + E.r₂) := finSumFinEquiv

def variableReindex : (Fin P.m ⊕ Fin E.m₂) ⊕ (Fin P.r ⊕ Fin E.r₂) → Fin (P.m + E.m₂) ⊕ Fin (P.r + E.r₂) :=
  Sum.map E.unknownsEquiv E.seriesEquiv

theorem variableReindex_injective : Function.Injective E.variableReindex := Sum.map_injective.mpr ⟨E.unknownsEquiv.injective, E.seriesEquiv.injective⟩

def seriesArityReindexed (l : Fin (P.r + E.r₂)) : ℕ := E.seriesArity (E.seriesEquiv.symm l)
def seriesArgumentReindexed (l : Fin (P.r + E.r₂)) (i : Fin (E.seriesArityReindexed l)) : Fin (P.m + E.m₂) := E.unknownsEquiv (E.seriesArgument (E.seriesEquiv.symm l) i)
def seriesReindexed (l : Fin (P.r + E.r₂)) : MvPowerSeries (Fin (E.seriesArityReindexed l)) κ := E.series (E.seriesEquiv.symm l)
def equationsReindexed (j : Fin (P.m + E.m₂)) : MvPolynomial (Fin (P.m + E.m₂) ⊕ Fin (P.r + E.r₂)) A :=
  rename E.variableReindex (E.equations (E.unknownsEquiv.symm j))
def initialValueReindexed (j : Fin (P.m + E.m₂)) : A := Sum.elim P.y₀ E.w₀ (E.unknownsEquiv.symm j)

theorem initialValueReindexed_comp_variableReindex : (Sum.elim E.initialValueReindexed fun l => algebraMap κ A (E.seriesReindexed l 0)) ∘ E.variableReindex = E.initialPoint := by
  funext x
  rcases x with x | s
  · simp [variableReindex, initialValueReindexed, initialPoint]
  · show algebraMap κ A (E.series (E.seriesEquiv.symm (E.seriesEquiv s)) 0) = _
    rw [Equiv.symm_apply_apply]; rfl

theorem initialPoint_comp_inl : E.initialPoint ∘ Sum.map Sum.inl Sum.inl = Sum.elim P.y₀ fun l => algebraMap κ A (P.φ l 0) := by
  funext x; rcases x with x | s <;> rfl

theorem pderiv_rename_of_notMem_range {σ τ : Type*} [DecidableEq σ] [DecidableEq τ] (f : σ → τ) (v : τ) (hv : ∀ x, f x ≠ v) (p : MvPolynomial σ A) :
    pderiv v (rename f p) = 0 := by
  apply pderiv_eq_zero_of_notMem_vars
  intro h
  obtain ⟨x, -, hx⟩ := Finset.mem_image.mp (vars_rename f p h)
  exact hv x hx

theorem innerDerivative_inl_inl (l : Fin P.r) (a : Fin P.m) : E.innerDerivative (Sum.inl l) (Sum.inl a) =
    ∑ i : Fin (P.n l), if P.arg l i = a then algebraMap κ A (P.φ l (Finsupp.single i 1)) else 0 := by
  unfold innerDerivative
  refine Finset.sum_congr rfl fun i _ => ?_
  show (if (Sum.inl (P.arg l i) : Fin P.m ⊕ Fin E.m₂) = Sum.inl a then _ else _) = _
  simp only [Sum.inl.injEq]; rfl

theorem innerDerivative_inl_inr (l : Fin P.r) (a : Fin E.m₂) : E.innerDerivative (Sum.inl l) (Sum.inr a) = 0 := by
  simp only [innerDerivative]
  exact Finset.sum_eq_zero fun i _ => if_neg (by simp [seriesArgument])

theorem jacobianEntry_rename_inl (p : MvPolynomial (Fin P.m ⊕ Fin P.r) A) (a : Fin P.m) :
    E.jacobianEntry (rename (Sum.map Sum.inl Sum.inl) p) (Sum.inl a) =
      aeval (Sum.elim P.y₀ fun l => algebraMap κ A (P.φ l 0)) (pderiv (Sum.inl a) p) +
        ∑ l : Fin P.r, aeval (Sum.elim P.y₀ fun l => algebraMap κ A (P.φ l 0)) (pderiv (Sum.inr l) p) *
          ∑ i : Fin (P.n l), if P.arg l i = a then algebraMap κ A (P.φ l (Finsupp.single i 1)) else 0 := by
  have hinj : Function.Injective
      (Sum.map Sum.inl Sum.inl : Fin P.m ⊕ Fin P.r → (Fin P.m ⊕ Fin E.m₂) ⊕ (Fin P.r ⊕ Fin E.r₂)) :=
    Sum.map_injective.mpr ⟨Sum.inl_injective, Sum.inl_injective⟩
  simp only [jacobianEntry, Fintype.sum_sum_type]
  rw [show (Sum.inl (Sum.inl a) : (Fin P.m ⊕ Fin E.m₂) ⊕ (Fin P.r ⊕ Fin E.r₂)) =
    Sum.map Sum.inl Sum.inl (Sum.inl a) from rfl, pderiv_rename hinj, aeval_rename, initialPoint_comp_inl]
  have h2 : ∀ l : Fin E.r₂, pderiv (Sum.inr (Sum.inr l) : (Fin P.m ⊕ Fin E.m₂) ⊕ (Fin P.r ⊕ Fin E.r₂)) (rename (Sum.map Sum.inl Sum.inl) p) = 0 :=
    fun l => pderiv_rename_of_notMem_range _ _ (by rintro (x | x) <;> simp) p
  simp only [h2, map_zero, zero_mul, Finset.sum_const_zero, add_zero]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [show (Sum.inr (Sum.inl l) : (Fin P.m ⊕ Fin E.m₂) ⊕ (Fin P.r ⊕ Fin E.r₂)) =
    Sum.map Sum.inl Sum.inl (Sum.inr l) from rfl, pderiv_rename hinj, aeval_rename, initialPoint_comp_inl, innerDerivative_inl_inl]

theorem jacobianEntry_rename_inl_inr (p : MvPolynomial (Fin P.m ⊕ Fin P.r) A) (a : Fin E.m₂) :
    E.jacobianEntry (rename (Sum.map Sum.inl Sum.inl) p) (Sum.inr a) = 0 := by
  simp only [jacobianEntry, Fintype.sum_sum_type]
  rw [pderiv_rename_of_notMem_range _ _ (by rintro (x | x) <;> simp) p]
  have h2 : ∀ l : Fin E.r₂, pderiv (Sum.inr (Sum.inr l) : (Fin P.m ⊕ Fin E.m₂) ⊕ (Fin P.r ⊕ Fin E.r₂)) (rename (Sum.map Sum.inl Sum.inl) p) = 0 :=
    fun l => pderiv_rename_of_notMem_range _ _ (by rintro (x | x) <;> simp) p
  simp [h2, innerDerivative_inl_inr]

end PresentationExtension

namespace PresentationExtension
variable {P : ImplicitPresentation κ I} (E : PresentationExtension P)

theorem innerSumReindexed_eq_innerDerivative (l : Fin (P.r + E.r₂)) (b : Fin P.m ⊕ Fin E.m₂) :
    (∑ i : Fin (E.seriesArityReindexed l), if E.seriesArgumentReindexed l i = E.unknownsEquiv b then algebraMap κ A (E.seriesReindexed l (Finsupp.single i 1)) else 0) =
      E.innerDerivative (E.seriesEquiv.symm l) b := by
  unfold innerDerivative
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [seriesArgumentReindexed, EmbeddingLike.apply_eq_iff_eq]; rfl

theorem jacobianReindexed_apply_eq_jacobianEntry (x b : Fin P.m ⊕ Fin E.m₂) :
    aeval (Sum.elim E.initialValueReindexed fun l => algebraMap κ A (E.seriesReindexed l 0)) (pderiv (Sum.inl (E.unknownsEquiv b)) (E.equationsReindexed (E.unknownsEquiv x))) +
      ∑ l : Fin (P.r + E.r₂), aeval (Sum.elim E.initialValueReindexed fun l => algebraMap κ A (E.seriesReindexed l 0))
        (pderiv (Sum.inr l) (E.equationsReindexed (E.unknownsEquiv x))) *
        ∑ i : Fin (E.seriesArityReindexed l), (if E.seriesArgumentReindexed l i = E.unknownsEquiv b then algebraMap κ A (E.seriesReindexed l (Finsupp.single i 1)) else 0) =
    E.jacobianEntry (E.equations x) b := by
  simp only [equationsReindexed, Equiv.symm_apply_apply]
  rw [show (Sum.inl (E.unknownsEquiv b) : Fin (P.m + E.m₂) ⊕ Fin (P.r + E.r₂)) = E.variableReindex (Sum.inl b) from rfl,
    pderiv_rename E.variableReindex_injective, aeval_rename, initialValueReindexed_comp_variableReindex]
  unfold jacobianEntry
  congr 1
  refine (Fintype.sum_equiv E.seriesEquiv _ _ (fun s => ?_)).symm
  rw [show (Sum.inr (E.seriesEquiv s) : Fin (P.m + E.m₂) ⊕ Fin (P.r + E.r₂)) = E.variableReindex (Sum.inr s) from rfl,
    pderiv_rename E.variableReindex_injective, aeval_rename, initialValueReindexed_comp_variableReindex, innerSumReindexed_eq_innerDerivative, Equiv.symm_apply_apply]

theorem det_jacobian_eq_mul : (Matrix.of fun (j a : Fin (P.m + E.m₂)) =>
    aeval (Sum.elim E.initialValueReindexed fun l => algebraMap κ A (E.seriesReindexed l 0)) (pderiv (Sum.inl a) (E.equationsReindexed j)) +
      ∑ l : Fin (P.r + E.r₂), aeval (Sum.elim E.initialValueReindexed fun l => algebraMap κ A (E.seriesReindexed l 0))
        (pderiv (Sum.inr l) (E.equationsReindexed j)) *
        ∑ i : Fin (E.seriesArityReindexed l), if E.seriesArgumentReindexed l i = a then algebraMap κ A (E.seriesReindexed l (Finsupp.single i 1)) else 0).det =
    (Matrix.of fun (j a : Fin P.m) =>
      aeval (Sum.elim P.y₀ fun l => algebraMap κ A (P.φ l 0)) (pderiv (Sum.inl a) (P.G j)) +
        ∑ l : Fin P.r, aeval (Sum.elim P.y₀ fun l => algebraMap κ A (P.φ l 0)) (pderiv (Sum.inr l) (P.G j)) *
          ∑ i : Fin (P.n l), if P.arg l i = a then algebraMap κ A (P.φ l (Finsupp.single i 1)) else 0).det *
    (Matrix.of fun (j a : Fin E.m₂) => E.jacobianEntry (E.H j) (Sum.inr a)).det := by
  trans (Matrix.of fun x b => E.jacobianEntry (E.equations x) b).det
  · rw [← Matrix.det_reindex_self E.unknownsEquiv.symm]
    congr 1
    ext x b
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Matrix.of_apply]
    exact E.jacobianReindexed_apply_eq_jacobianEntry x b
  · set N := Matrix.of fun x b => E.jacobianEntry (E.equations x) b with hN
    have h12 : N.toBlocks₁₂ = 0 := by ext j a; exact E.jacobianEntry_rename_inl_inr (P.G j) a
    rw [← Matrix.fromBlocks_toBlocks N, h12, Matrix.det_fromBlocks_zero₁₂]
    congr 1
    congr 1
    ext j a; exact E.jacobianEntry_rename_inl (P.G j) a

theorem initialValue_seriesArgument_mem (harg₂ : ∀ l i, Sum.elim P.y₀ E.w₀ (E.arg₂ l i) ∈ I) :
    ∀ s i, Sum.elim P.y₀ E.w₀ (E.seriesArgument s i) ∈ I := by
  rintro (l | l) i
  · exact P.harg l i
  · exact harg₂ l i

@[reducible] def toPresentation (harg₂ : ∀ l i, Sum.elim P.y₀ E.w₀ (E.arg₂ l i) ∈ I) (hG₂ : ∀ j, aeval E.initialPoint (E.H j) ∈ I)
    (hJ₂ : ∃ u, u * (Matrix.of fun j a : Fin E.m₂ => E.jacobianEntry (E.H j) (Sum.inr a)).det - 1 ∈ I) : ImplicitPresentation κ I where
  m := P.m + E.m₂
  r := P.r + E.r₂
  n := E.seriesArityReindexed
  arg := E.seriesArgumentReindexed
  φ := E.seriesReindexed
  G := E.equationsReindexed
  y₀ := E.initialValueReindexed
  harg l i := by
    show Sum.elim P.y₀ E.w₀ (E.unknownsEquiv.symm (E.unknownsEquiv (E.seriesArgument (E.seriesEquiv.symm l) i))) ∈ I
    rw [Equiv.symm_apply_apply]
    exact E.initialValue_seriesArgument_mem harg₂ _ i
  hG j := by
    show aeval (Sum.elim E.initialValueReindexed fun l => algebraMap κ A (E.seriesReindexed l 0)) (rename E.variableReindex (E.equations (E.unknownsEquiv.symm j))) ∈ I
    rw [aeval_rename, initialValueReindexed_comp_variableReindex]
    generalize E.unknownsEquiv.symm j = x
    rcases x with j | j
    · show aeval E.initialPoint (rename (Sum.map Sum.inl Sum.inl) (P.G j)) ∈ I
      rw [aeval_rename, initialPoint_comp_inl]; exact P.hG j
    · exact hG₂ j
  hJ := by
    obtain ⟨u, hu⟩ := P.hJ
    obtain ⟨u₂, hu₂⟩ := hJ₂
    refine ⟨u * u₂, ?_⟩
    rw [E.det_jacobian_eq_mul]
    have h := add_mem (I.mul_mem_right (u₂ * (Matrix.of fun j a : Fin E.m₂ => E.jacobianEntry (E.H j) (Sum.inr a)).det) hu) hu₂
    convert h using 1
    ring
end PresentationExtension

end
end Desingularization.LogResolution.ThickLocalUniformization.PolynomialPresentations

end PresentationExtension

open MvPolynomial

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.PolynomialPresentations
open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {κ : Type u} [Field κ] {A : Type u} [CommRing A] [Algebra κ A] {I : Ideal A}

namespace PresentationExtension
variable {P : ImplicitPresentation κ I} (E : PresentationExtension P) {F : Type u} [NormedField F]

def seriesValue (π : A →+* F) (yS : Fin P.m ⊕ Fin E.m₂ → F) (s : Fin P.r ⊕ Fin E.r₂) : F :=
  ∑' d : Fin (E.seriesArity s) →₀ ℕ, π (algebraMap κ A (E.series s d)) * ∏ i, yS (E.seriesArgument s i) ^ d i

def variableValues (π : A →+* F) (yS : Fin P.m ⊕ Fin E.m₂ → F) : (Fin P.m ⊕ Fin E.m₂) ⊕ (Fin P.r ⊕ Fin E.r₂) → F :=
  Sum.elim yS (E.seriesValue π yS)

variable {harg₂ : ∀ l i, Sum.elim P.y₀ E.w₀ (E.arg₂ l i) ∈ I} {hG₂ : ∀ j, aeval E.initialPoint (E.H j) ∈ I}
  {hJ₂ : ∃ u, u * (Matrix.of fun j a : Fin E.m₂ => E.jacobianEntry (E.H j) (Sum.inr a)).det - 1 ∈ I}

theorem seriesValue_comp_variableReindex (π : A →+* F) (Y : Fin (P.m + E.m₂) → F) :
    Sum.elim Y ((E.toPresentation harg₂ hG₂ hJ₂).seriesValue π Y) ∘ E.variableReindex = E.variableValues π (Y ∘ E.unknownsEquiv) := by
  funext x
  rcases x with x | s
  · rfl
  · show E.seriesValue π (Y ∘ E.unknownsEquiv) (E.seriesEquiv.symm (E.seriesEquiv s)) = _
    rw [Equiv.symm_apply_apply]; rfl

theorem eval₂_rename_variableReindex (π : A →+* F) (Y : Fin (P.m + E.m₂) → F)
    (p : MvPolynomial ((Fin P.m ⊕ Fin E.m₂) ⊕ (Fin P.r ⊕ Fin E.r₂)) A) :
    eval₂ π (Sum.elim Y ((E.toPresentation harg₂ hG₂ hJ₂).seriesValue π Y)) (rename E.variableReindex p) = eval₂ π (E.variableValues π (Y ∘ E.unknownsEquiv)) p := by
  exact (eval₂_rename π E.variableReindex _ p).trans (congrArg (fun g => eval₂ π g p) (E.seriesValue_comp_variableReindex π Y))

theorem aeval_rename_variableReindex (p : MvPolynomial ((Fin P.m ⊕ Fin E.m₂) ⊕ (Fin P.r ⊕ Fin E.r₂)) A) :
    aeval (Sum.elim (E.toPresentation harg₂ hG₂ hJ₂).y₀ fun l => algebraMap κ A ((E.toPresentation harg₂ hG₂ hJ₂).φ l 0))
      (rename E.variableReindex p) = aeval E.initialPoint p := by
  exact (aeval_rename E.variableReindex _ p).trans (congrArg (fun g => aeval g p) E.initialValueReindexed_comp_variableReindex)

theorem eval₂_equations_eq_zero_and_norm_lt_one {π : A →+* F} {Y : Fin (P.m + E.m₂) → F} (h : (E.toPresentation harg₂ hG₂ hJ₂).IsSolutionAt π Y) :
    (∀ x, eval₂ π (E.variableValues π (Y ∘ E.unknownsEquiv)) (E.equations x) = 0) ∧
      ∀ x, ‖Y (E.unknownsEquiv x) - π (Sum.elim P.y₀ E.w₀ x)‖ < 1 := by
  refine ⟨fun x => ?_, fun x => ?_⟩
  · have := h.1 (E.unknownsEquiv x)
    have e : (E.toPresentation harg₂ hG₂ hJ₂).G (E.unknownsEquiv x) = rename E.variableReindex (E.equations x) := by
      show rename E.variableReindex (E.equations (E.unknownsEquiv.symm (E.unknownsEquiv x))) = _
      rw [Equiv.symm_apply_apply]
    rw [e] at this; exact (E.eval₂_rename_variableReindex π Y _).symm.trans this
  · have := h.2 (E.unknownsEquiv x)
    have e : (E.toPresentation harg₂ hG₂ hJ₂).y₀ (E.unknownsEquiv x) = Sum.elim P.y₀ E.w₀ x := by
      show Sum.elim P.y₀ E.w₀ (E.unknownsEquiv.symm (E.unknownsEquiv x)) = _
      rw [Equiv.symm_apply_apply]
    rw [e] at this; exact this

theorem variableValues_comp_inl (π : A →+* F) (yS : Fin P.m ⊕ Fin E.m₂ → F) :
    E.variableValues π yS ∘ Sum.map Sum.inl Sum.inl = Sum.elim (yS ∘ Sum.inl) (P.seriesValue π (yS ∘ Sum.inl)) := by
  funext x; rcases x with x | s <;> rfl

theorem isSolutionAt_of_toPresentation {π : A →+* F} {Y : Fin (P.m + E.m₂) → F} (h : (E.toPresentation harg₂ hG₂ hJ₂).IsSolutionAt π Y) :
    P.IsSolutionAt π (Y ∘ E.unknownsEquiv ∘ Sum.inl) := by
  refine ⟨fun j => ?_, fun a => (E.eval₂_equations_eq_zero_and_norm_lt_one h).2 (Sum.inl a)⟩
  have := (E.eval₂_equations_eq_zero_and_norm_lt_one h).1 (Sum.inl j)
  change eval₂ π (E.variableValues π (Y ∘ E.unknownsEquiv)) (rename (Sum.map Sum.inl Sum.inl) (P.G j)) = 0 at this
  rw [eval₂_rename, variableValues_comp_inl] at this; exact this

theorem eval₂_variableValues_rename_inl (π : A →+* F) (Y : Fin (P.m + E.m₂) → F) (z : MvPolynomial (Fin P.m ⊕ Fin P.r) A) :
    eval₂ π (E.variableValues π (Y ∘ E.unknownsEquiv)) (rename (Sum.map Sum.inl Sum.inl) z) =
      eval₂ π (Sum.elim (Y ∘ E.unknownsEquiv ∘ Sum.inl) (P.seriesValue π (Y ∘ E.unknownsEquiv ∘ Sum.inl))) z := by
  rw [eval₂_rename, variableValues_comp_inl]; rfl

theorem aeval_initialPoint_rename_inl (z : MvPolynomial (Fin P.m ⊕ Fin P.r) A) :
    aeval E.initialPoint (rename (Sum.map Sum.inl Sum.inl) z) = aeval (Sum.elim P.y₀ fun l => algebraMap κ A (P.φ l 0)) z := by
  rw [aeval_rename, initialPoint_comp_inl]
end PresentationExtension

namespace PresentationExtension

@[reducible] def append (P Q : ImplicitPresentation κ I) : PresentationExtension P where
  m₂ := Q.m
  r₂ := Q.r
  n₂ := Q.n
  arg₂ := fun l i => Sum.inr (Q.arg l i)
  φ₂ := Q.φ
  H := fun j => rename (Sum.map Sum.inr Sum.inr) (Q.G j)
  w₀ := Q.y₀

variable (P Q : ImplicitPresentation κ I)

theorem append_initialPoint_comp_inr : (append P Q).initialPoint ∘ Sum.map Sum.inr Sum.inr = Sum.elim Q.y₀ fun l => algebraMap κ A (Q.φ l 0) := by
  funext x; rcases x with x | s <;> rfl

theorem append_extraSeriesArgument_mem : ∀ l i, Sum.elim P.y₀ (append P Q).w₀ ((append P Q).arg₂ l i) ∈ I := fun l i => Q.harg l i

theorem aeval_append_extraEquations_mem : ∀ j, aeval (append P Q).initialPoint ((append P Q).H j) ∈ I := fun j => by
  show aeval (append P Q).initialPoint (rename (Sum.map Sum.inr Sum.inr) (Q.G j)) ∈ I
  rw [aeval_rename, append_initialPoint_comp_inr]; exact Q.hG j

theorem append_jacobianEntry_rename_inr (q : MvPolynomial (Fin Q.m ⊕ Fin Q.r) A) (a : Fin Q.m) :
    (append P Q).jacobianEntry (rename (Sum.map Sum.inr Sum.inr) q) (Sum.inr a) =
      aeval (Sum.elim Q.y₀ fun l => algebraMap κ A (Q.φ l 0)) (pderiv (Sum.inl a) q) +
        ∑ l : Fin Q.r, aeval (Sum.elim Q.y₀ fun l => algebraMap κ A (Q.φ l 0)) (pderiv (Sum.inr l) q) *
          ∑ i : Fin (Q.n l), if Q.arg l i = a then algebraMap κ A (Q.φ l (Finsupp.single i 1)) else 0 := by
  have hinj : Function.Injective (Sum.map Sum.inr Sum.inr :
      Fin Q.m ⊕ Fin Q.r → (Fin P.m ⊕ Fin Q.m) ⊕ (Fin P.r ⊕ Fin Q.r)) :=
    Sum.map_injective.mpr ⟨Sum.inr_injective, Sum.inr_injective⟩
  simp only [jacobianEntry, Fintype.sum_sum_type]
  rw [show (Sum.inl (Sum.inr a) : (Fin P.m ⊕ Fin Q.m) ⊕ (Fin P.r ⊕ Fin Q.r)) =
    Sum.map Sum.inr Sum.inr (Sum.inl a) from rfl, pderiv_rename hinj, aeval_rename]
  have h1 : ∀ l : Fin P.r, pderiv (Sum.inr (Sum.inl l) : (Fin P.m ⊕ Fin Q.m) ⊕ (Fin P.r ⊕ Fin Q.r))
      (rename (Sum.map Sum.inr Sum.inr) q) = 0 :=
    fun l => pderiv_rename_of_notMem_range _ _ (by rintro (x | x) <;> simp) q
  simp only [h1, map_zero, zero_mul, Finset.sum_const_zero, zero_add]
  change aeval ((append P Q).initialPoint ∘ Sum.map Sum.inr Sum.inr) _ + _ = _
  rw [append_initialPoint_comp_inr]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [show (Sum.inr (Sum.inr l) : (Fin P.m ⊕ Fin Q.m) ⊕ (Fin P.r ⊕ Fin Q.r)) =
    Sum.map Sum.inr Sum.inr (Sum.inr l) from rfl, pderiv_rename hinj, aeval_rename, append_initialPoint_comp_inr]
  congr 1
  unfold innerDerivative
  refine Finset.sum_congr rfl fun i _ => ?_
  show (if (Sum.inr (Q.arg l i) : Fin P.m ⊕ Fin Q.m) = Sum.inr a then _ else _) = _
  simp only [Sum.inr.injEq]; rfl

theorem append_exists_inv_det_jacobian_mod : ∃ u, u * (Matrix.of fun j a : Fin (append P Q).m₂ =>
    (append P Q).jacobianEntry ((append P Q).H j) (Sum.inr a)).det - 1 ∈ I := by
  obtain ⟨u, hu⟩ := Q.hJ
  refine ⟨u, ?_⟩
  convert hu using 4
  ext j a
  exact append_jacobianEntry_rename_inr P Q (Q.G j) a

theorem append_variableValues_comp_inr {F : Type u} [NormedField F] (π : A →+* F) (yS : Fin P.m ⊕ Fin Q.m → F) :
    (append P Q).variableValues π yS ∘ Sum.map Sum.inr Sum.inr = Sum.elim (yS ∘ Sum.inr) (Q.seriesValue π (yS ∘ Sum.inr)) := by
  funext x; rcases x with x | s <;> rfl

end PresentationExtension

section
variable {F : Type u} [NormedField F]

def IsGivenByPolynomial (P : ImplicitPresentation κ I) (z : MvPolynomial (Fin P.m ⊕ Fin P.r) A) (f : (A →+* F) → F) (a : A) : Prop :=
  aeval (Sum.elim P.y₀ fun l => algebraMap κ A (P.φ l 0)) z - a ∈ I ∧
    ∀ π, IsAdmissible I π → ∀ y, P.IsSolutionAt π y → f π = eval₂ π (Sum.elim y (P.seriesValue π y)) z

theorem exists_presentation_isGivenByPolynomial_of_pair (P Q : ImplicitPresentation κ I) : ∃ P' : ImplicitPresentation κ I,
    (∀ z (f : (A →+* F) → F) a, IsGivenByPolynomial P z f a → ∃ z', IsGivenByPolynomial P' z' f a) ∧
    ∀ z (f : (A →+* F) → F) a, IsGivenByPolynomial Q z f a → ∃ z', IsGivenByPolynomial P' z' f a := by
  set E := PresentationExtension.append P Q
  refine ⟨E.toPresentation (PresentationExtension.append_extraSeriesArgument_mem P Q) (PresentationExtension.aeval_append_extraEquations_mem P Q) (PresentationExtension.append_exists_inv_det_jacobian_mod P Q), ?_, ?_⟩
  · rintro zf f a ⟨hzf, hf⟩
    refine ⟨rename E.variableReindex (rename (Sum.map Sum.inl Sum.inl) zf), ?_, fun π hπ Y hY => ?_⟩
    · rw [E.aeval_rename_variableReindex, E.aeval_initialPoint_rename_inl]; exact hzf
    · rw [hf π hπ _ (E.isSolutionAt_of_toPresentation hY), E.eval₂_rename_variableReindex, E.eval₂_variableValues_rename_inl]
  · rintro zg g a ⟨hzg, hg⟩
    refine ⟨rename E.variableReindex (rename (Sum.map Sum.inr Sum.inr) zg), ?_, fun π hπ Y hY => ?_⟩
    · rw [E.aeval_rename_variableReindex, aeval_rename, PresentationExtension.append_initialPoint_comp_inr]; exact hzg
    · have hQ : Q.IsSolutionAt π (Y ∘ E.unknownsEquiv ∘ Sum.inr) := by
        refine ⟨fun j => ?_, fun a => (E.eval₂_equations_eq_zero_and_norm_lt_one hY).2 (Sum.inr a)⟩
        have := (E.eval₂_equations_eq_zero_and_norm_lt_one hY).1 (Sum.inr j)
        change eval₂ π (E.variableValues π (Y ∘ E.unknownsEquiv)) (rename (Sum.map Sum.inr Sum.inr) (Q.G j)) = 0 at this
        rw [eval₂_rename, PresentationExtension.append_variableValues_comp_inr] at this; exact this
      rw [hg π hπ _ hQ, E.eval₂_rename_variableReindex, eval₂_rename, PresentationExtension.append_variableValues_comp_inr]; rfl

theorem exists_common_presentation : ∀ (n : ℕ) (f : Fin n → (A →+* F) → F), (∀ i, IsHenselFunction κ I (f i)) →
    ∃ P : ImplicitPresentation κ I, ∀ i, ∃ z a, IsGivenByPolynomial P z (f i) a := by
  intro n
  induction n with
  | zero => intro f _; exact ⟨emptyPresentation, fun i => i.elim0⟩
  | succ n ih =>
    intro f hf
    obtain ⟨P, hP⟩ := ih (fun i => f i.succ) fun i => hf i.succ
    obtain ⟨a, Q, z, hz⟩ := hf 0
    obtain ⟨P', h1, h2⟩ := exists_presentation_isGivenByPolynomial_of_pair (F := F) P Q
    refine ⟨P', fun i => Fin.cases ?_ (fun i => ?_) i⟩
    · obtain ⟨z', h⟩ := h2 z (f 0) a hz
      exact ⟨z', a, h⟩
    · obtain ⟨z₁, a₁, h⟩ := hP i
      obtain ⟨z', h'⟩ := h1 z₁ _ a₁ h
      exact ⟨z', a₁, h'⟩

theorem isPresentedFunctionWithResidue_of_tsum (P : ImplicitPresentation κ I) {N : ℕ} (e : Fin N → Fin P.m) (he : ∀ i, P.y₀ (e i) ∈ I)
    (ψ : MvPowerSeries (Fin N) κ) (g : (A →+* F) → F)
    (hg : ∀ π, IsAdmissible I π → ∀ y, P.IsSolutionAt π y →
      g π = ∑' d : Fin N →₀ ℕ, π (algebraMap κ A (ψ d)) * ∏ i, y (e i) ^ d i) :
    IsPresentedFunctionWithResidue κ I g (algebraMap κ A (ψ 0)) := by
  let E : PresentationExtension P := ⟨0, 1, fun _ => N, fun _ i => Sum.inl (e i), fun _ => ψ, fun j => j.elim0, fun j => j.elim0⟩
  have h1 : ∀ l i, Sum.elim P.y₀ E.w₀ (E.arg₂ l i) ∈ I := fun _ i => he i
  have h2 : ∀ j, aeval E.initialPoint (E.H j) ∈ I := fun j => j.elim0
  have h3 : ∃ u, u * (Matrix.of fun j a : Fin E.m₂ => E.jacobianEntry (E.H j) (Sum.inr a)).det - 1 ∈ I :=
    ⟨1, by
      have : IsEmpty (Fin E.m₂) := inferInstanceAs (IsEmpty (Fin 0))
      simp [Matrix.det_isEmpty]⟩
  refine ⟨E.toPresentation h1 h2 h3, rename E.variableReindex (X (Sum.inr (Sum.inr (0 : Fin 1)))), ?_, fun π hπ Y hY => ?_⟩
  · rw [E.aeval_rename_variableReindex, aeval_X]
    show algebraMap κ A (ψ 0) - algebraMap κ A (ψ 0) ∈ I
    simp
  · rw [hg π hπ _ (E.isSolutionAt_of_toPresentation hY), E.eval₂_rename_variableReindex, eval₂_X]; rfl
end

end
end Desingularization.LogResolution.ThickLocalUniformization.PolynomialPresentations
