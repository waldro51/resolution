import Desingularization.LogResolution.AdditivePolynomials.CommutingUnitriangularMatrices

section UnitriangularStabilizerDensity

open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ProductExponentialBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

variable {κ : Type u} [Field κ]

lemma map_mem_span_image {m : ℕ} {R R' : Type*} [CommRing R] [CommRing R'] (ρ : R →+* R')
    (S : Set (MvPolynomial (Fin m) R)) (x : MvPolynomial (Fin m) R) (hx : x ∈ Submodule.span R S) :
    map ρ x ∈ Submodule.span R' (map ρ '' S) := by
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
  | zero => simp
  | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | smul r y _ hy =>
    rw [smul_eq_C_mul, map_mul, map_C, ← smul_eq_C_mul]; exact Submodule.smul_mem _ _ hy

lemma mem_span_map_C_of_forall_eval_mem_span {m n : ℕ} (J : Set (MvPolynomial (Fin m) κ)) (D : Set (Fin n → κ))
    (hD : ∀ Q : MvPolynomial (Fin n) κ, (∀ y ∈ D, eval y Q = 0) → Q = 0)
    (F : MvPolynomial (Fin m) (MvPolynomial (Fin n) κ))
    (hF : ∀ y ∈ D, map (eval y) F ∈ Submodule.span κ J) :
    F ∈ Submodule.span (MvPolynomial (Fin n) κ) (map (C : κ →+* MvPolynomial (Fin n) κ) '' J) := by
  classical
  set Φ := commAlgEquiv κ (Fin n) (Fin m)
  set G := Φ.symm F
  have hev : ∀ y : Fin n → κ, map (eval y) F = eval (fun j => C (y j)) G := by
    intro y
    have : (map (eval y)).comp (Φ : MvPolynomial (Fin n) (MvPolynomial (Fin m) κ) →+*
        MvPolynomial (Fin m) (MvPolynomial (Fin n) κ)) = eval (fun j => C (y j)) := by
      refine MvPolynomial.ringHom_ext (fun w => ?_) (fun j => ?_)
      · have e : (eval y).comp (C : κ →+* MvPolynomial (Fin n) κ) = RingHom.id κ :=
          RingHom.ext fun r => eval_C r
        simp [Φ, map_map, e, map_id]
      · simp [Φ]
    rw [show F = Φ G by simp [G], ← this]; rfl
  have hw : ∀ β, G.coeff β ∈ Submodule.span κ J := by
    intro β
    by_contra hβ
    obtain ⟨ℓ, hℓ, hker⟩ := Submodule.exists_le_ker_of_notMem hβ
    have hQ := hD (∑ u ∈ G.support, monomial u (ℓ (G.coeff u))) (fun y hy => by
      have := eval_sum_monomial_map_coeff ℓ G y
      simp only [MvPolynomial.algebraMap_eq] at this
      rw [this, ← hev y]
      exact hker (hF y hy))
    have hc := congrArg (coeff β) hQ
    rw [coeff_sum, coeff_zero] at hc
    by_cases hs : β ∈ G.support
    · rw [Finset.sum_eq_single β (fun b _ hb => by rw [coeff_monomial, if_neg hb])
        (fun h => absurd hs h), coeff_monomial, if_pos rfl] at hc
      exact hℓ hc
    · exact hℓ (by rw [MvPolynomial.notMem_support_iff.mp hs, map_zero])
  have hFG : F = Φ G := by simp [G]
  rw [hFG, G.as_sum, map_sum]
  refine Submodule.sum_mem _ fun β _ => ?_
  have hX : Φ (β.prod fun j e => X j ^ e) = C (β.prod fun j e => X j ^ e) := by
    rw [Finsupp.prod, Finsupp.prod, map_prod, map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [map_pow, map_pow]; simp only [Φ, commAlgEquiv_X]
  rw [monomial_eq, map_mul, hX]
  simp only [Φ, commAlgEquiv_C]
  rw [mul_comm, ← smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (map_mem_span_image C J _ (hw β))

lemma map_linearSubst {m : ℕ} {R R' : Type*} [CommRing R] [CommRing R'] (ρ : R →+* R')
    (g : Matrix (Fin m) (Fin m) R) (H : MvPolynomial (Fin m) R) :
    map ρ (linearSubst g H) = linearSubst (g.map ρ) (map ρ H) := by
  simp only [linearSubst, aeval_def, MvPolynomial.algebraMap_eq]
  rw [eval₂_comp_left, eval₂_map, map_comp_C]
  congr 1
  funext a
  simp [map_sum]

lemma memUnitriangularStabilizer_of_linearSubst_mem_spanMap {m : ℕ} {R : Type u} [CommRing R] (φ : κ →+* R) (J : Set (MvPolynomial (Fin m) κ))
    (g : Matrix (Fin m) (Fin m) R) (hUT : IsLowerUnitriangular g) (h : ∀ G₀ ∈ J, linearSubst g (map φ G₀) ∈ spanMap φ J) :
    MemUnitriangularStabilizer φ J g := by
  refine ⟨hUT, fun G hG => ?_⟩
  induction hG using Submodule.span_induction with
  | mem y hy => obtain ⟨G₀, hG₀, rfl⟩ := hy; exact h G₀ hG₀
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | smul r y _ hy => rw [map_smul]; exact Submodule.smul_mem _ _ hy

lemma memUnitriangularStabilizer_map {m : ℕ} {R R' : Type u} [CommRing R] [CommRing R'] (φ₀ : κ →+* R) (ρ : R →+* R')
    (J : Set (MvPolynomial (Fin m) κ)) (g : Matrix (Fin m) (Fin m) R) (hst : MemUnitriangularStabilizer φ₀ J g) :
    MemUnitriangularStabilizer (ρ.comp φ₀) J (g.map ρ) := by
  refine memUnitriangularStabilizer_of_linearSubst_mem_spanMap _ J _ ⟨fun a => by simp [hst.1.1 a], fun a l hal => by simp [hst.1.2 a l hal]⟩ ?_
  intro G₀ hG₀
  rw [← map_map, ← map_linearSubst]
  have h1 := hst.2 (map φ₀ G₀) (Submodule.subset_span ⟨G₀, hG₀, rfl⟩)
  have h2 := map_mem_span_image ρ _ _ h1
  unfold AlgClosedValuedFields.WoundFrames.spanMap
  rwa [Set.image_image, show (fun x => map ρ (map φ₀ x)) = map (ρ.comp φ₀) from
    funext fun x => map_map _ _ _] at h2

lemma memUnitriangularStabilizer_C_of_dense {m n : ℕ} (J : Set (MvPolynomial (Fin m) κ)) (D : Set (Fin n → κ))
    (hD : ∀ Q : MvPolynomial (Fin n) κ, (∀ y ∈ D, eval y Q = 0) → Q = 0)
    (f : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) κ))
    (h : ∀ y ∈ D, MemUnitriangularStabilizer (RingHom.id κ) J (f.map (eval y))) : MemUnitriangularStabilizer C J f := by
  have hid : ∀ y, (eval y).comp (C : κ →+* MvPolynomial (Fin n) κ) = RingHom.id κ := fun y =>
    RingHom.ext fun r => eval_C r
  refine memUnitriangularStabilizer_of_linearSubst_mem_spanMap _ J _ ⟨fun a => ?_, fun a l hal => ?_⟩ ?_
  · have := hD (f a a - 1) (fun y hy => by
      have := (h y hy).1.1 a; simp only [Matrix.map_apply] at this; simp [this])
    exact sub_eq_zero.mp this
  · exact hD _ (fun y hy => by have := (h y hy).1.2 a l hal; simpa using this)
  · intro G₀ hG₀
    refine mem_span_map_C_of_forall_eval_mem_span J D hD _ fun y hy => ?_
    rw [map_linearSubst, map_map, hid, map_id]
    have := (h y hy).2 G₀ (Submodule.subset_span ⟨G₀, hG₀, by simp [map_id]⟩)
    simpa [AlgClosedValuedFields.WoundFrames.spanMap, map_id] using this

end Desingularization.LogResolution.AnalyticFrames.ProductExponentialBasis

end UnitriangularStabilizerDensity

section UnitriangularStabilizerNotWound

open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ProductExponentialBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

variable {κ : Type u} [Field κ]

lemma not_isWound_of_memUnitriangularStabilizer_of_infinite {m n : ℕ} [Infinite κ] (J : Set (MvPolynomial (Fin m) κ))
    (f : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) κ)) (hst : MemUnitriangularStabilizer C J f)
    (h0 : f.map (eval 0) = 1) (hne : f ≠ 1) : ¬ IsWound J := by
  classical
  obtain ⟨a, l, hal⟩ : ∃ a l, f a l ≠ (1 : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) κ)) a l := by
    by_contra h; push_neg at h; exact hne (Matrix.ext h)
  obtain ⟨v, hv⟩ : ∃ v : Fin n → κ, eval v (f a l) ≠
      eval v ((1 : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) κ)) a l) := by
    by_contra h; push_neg at h; exact hal (MvPolynomial.funext h)
  set ι := algebraMap κ (SeparableClosure κ)
  let ρ : MvPolynomial (Fin n) κ →+* Polynomial (SeparableClosure κ) :=
    eval₂Hom (Polynomial.C.comp ι) (fun j => Polynomial.C (ι (v j)) * Polynomial.X)
  have hρC : ρ.comp C = Polynomial.C.comp ι := RingHom.ext fun r => by simp [ρ]
  have h0' : (Polynomial.constantCoeff).comp ρ = ι.comp (eval 0) := by
    refine MvPolynomial.ringHom_ext (fun r => by simp [ρ]) (fun j => by simp [ρ])
  have h1' : (Polynomial.evalRingHom 1).comp ρ = ι.comp (eval v) := by
    refine MvPolynomial.ringHom_ext (fun r => by simp [ρ]) (fun j => by simp [ρ])
  intro hw
  have hst' := memUnitriangularStabilizer_map C ρ J f hst
  rw [hρC] at hst'
  have hγ0 : (f.map ρ).map (fun q => q.coeff 0) = 1 := by
    ext a' l'
    have := congrArg (fun M => M a' l') h0
    simp only [Matrix.map_apply] at this ⊢
    rw [← Polynomial.constantCoeff_apply, ← RingHom.comp_apply, h0', RingHom.comp_apply, this]
    by_cases h : a' = l' <;> simp [Matrix.one_apply, h]
  have hγ := hw _ hst' hγ0
  have := congrArg (fun M => (M a l).eval 1) hγ
  simp only [Matrix.map_apply] at this
  rw [← Polynomial.coe_evalRingHom, ← RingHom.comp_apply, h1', RingHom.comp_apply] at this
  apply hv
  apply ι.injective
  rw [this]
  by_cases h : a = l <;> simp [Matrix.one_apply, h]

end Desingularization.LogResolution.AnalyticFrames.ProductExponentialBasis

end UnitriangularStabilizerNotWound

section UnitriangularIdempotent

open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.AnalyticFrames.ProductExponentialBasis

namespace ProductExponentialBasis

lemma eq_one_of_isLowerUnitriangular_of_eq_mul_self {m : ℕ} {R : Type*} [CommRing R] (x : Matrix (Fin m) (Fin m) R) (hx : IsLowerUnitriangular x)
    (h : x = x * x) : x = 1 := by
  have hdet : x.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular x (fun i j hij => hx.2 i j hij)]
    simp [hx.1]
  have hu : IsUnit x := (Matrix.isUnit_iff_isUnit_det x).mpr (by rw [hdet]; exact isUnit_one)
  exact (hu.mul_left_cancel (by rw [mul_one]; exact h)).symm

lemma additivePolyEval_zero (p : ℕ) [Fact p.Prime] {E : Type u} [Field E] {N : ℕ} (χ : Fin N → Polynomial E) :
    additivePolyEval p (R := E) χ 0 = 0 := by
  unfold additivePolyEval
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Polynomial.sum_def]
  refine Finset.sum_eq_zero fun n _ => ?_
  simp [zero_pow (pow_ne_zero n (Fact.out : p.Prime).ne_zero)]

end ProductExponentialBasis

end Desingularization.LogResolution.AnalyticFrames

end UnitriangularIdempotent
