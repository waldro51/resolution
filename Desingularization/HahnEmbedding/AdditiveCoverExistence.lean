module

public import Desingularization.HahnEmbedding.CharacterDegreeCondition
public import Desingularization.HahnEmbedding.GenericAdditiveFamily

@[expose] public section

section LinearizedPolynomial

open Set Polynomial

namespace Desingularization.AbsorbingWords
namespace AdditivePolynomialParametrization
universe v

section
variable {κ : Type v} [Field κ] [IsAlgClosed κ] (p : ℕ) [hp : Fact p.Prime] [CharP κ p]

noncomputable def linearizedPolynomial {R : Type*} [CommRing R] (a : R[X]) : R[X] :=
  ∑ k ∈ Finset.range (a.natDegree + 1), C (a.coeff k) * X ^ p ^ k

omit [IsAlgClosed κ] hp [CharP κ p] in
lemma eval₂_linearizedPolynomial {R : Type*} [CommRing R] (Φ : R →+* κ) (a : R[X]) (x : κ) :
    (linearizedPolynomial p a).eval₂ Φ x = additivePolyEval p (a.map Φ) x := by
  rw [linearizedPolynomial, eval₂_finsetSum, additivePolyEval, sum_over_range' _ (fun n => zero_mul _) (a.natDegree + 1)
    (lt_of_le_of_lt natDegree_map_le (Nat.lt_succ_self _))]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [coeff_map]

theorem exists_specialization_ringHom {K : Type v} [Field K] [Algebra K κ] (k₀ : Set K) (hk₀ : k₀.Infinite)
    {ι : Type} [Fintype ι] (y : ι → κ) (hy : AlgebraicIndependent K y)
    {I : Type} [Fintype I] (x : I → κ)
    (hx : ∀ a, ∃ j, x a ^ p ^ j ∈ IntermediateField.adjoin K (range y)) :
    ∃ (R : Type v) (_ : CommRing R) (ψ ψ' : R →+* κ) (ι₀ : K →+* R) (y' : ι → K),
      Function.Injective ψ ∧ (∀ c, ψ (ι₀ c) = algebraMap K κ c) ∧
      (∀ c, ψ' (ι₀ c) = algebraMap K κ c) ∧ (∀ i, y' i ∈ k₀) ∧
      (∀ i, ∃ r, ψ r = y i ∧ ψ' r = algebraMap K κ (y' i)) ∧ (∀ a, ∃ r, ψ r = x a) ∧
      ∀ r, ∃ j, ψ r ^ p ^ j ∈ IntermediateField.adjoin K (range y) := by
  classical
  have : ExpChar κ p := ExpChar.prime hp.out
  have : CharP K p := (algebraMap K κ).charP (algebraMap K κ).injective p
  have : ExpChar K p := ExpChar.prime hp.out
  choose jx hjx using hx
  set J := Finset.univ.sup jx
  have hxq : ∀ a, x a ^ p ^ J ∈ IntermediateField.adjoin K (range y) := by
    intro a
    have hle : jx a ≤ J := Finset.le_sup (Finset.mem_univ a)
    have : x a ^ p ^ J = (x a ^ p ^ jx a) ^ p ^ (J - jx a) := by
      rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' hle]
    rw [this]
    exact pow_mem (hjx a) _
  have hfg : ∀ a, ∃ f g : MvPolynomial ι K, MvPolynomial.aeval y g ≠ 0 ∧
      x a ^ p ^ J * MvPolynomial.aeval y g = MvPolynomial.aeval y f := by
    intro a
    obtain ⟨f, g, hfg⟩ := (IntermediateField.mem_adjoin_range_iff K y _).1 (hxq a)
    by_cases hg : MvPolynomial.aeval y g = 0
    · refine ⟨0, 1, by simp, ?_⟩
      rw [hfg, hg, div_zero]; simp
    · exact ⟨f, g, hg, by rw [hfg, div_mul_cancel₀ _ hg]⟩
  choose F Gd hGd hFG using hfg
  set g₀ := ∏ a, Gd a
  have hg₀ : MvPolynomial.aeval y g₀ ≠ 0 := by
    rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun a _ => hGd a
  have g₀ne : g₀ ≠ 0 := fun h => hg₀ (by rw [h, map_zero])
  obtain ⟨y', hy'k, hy'⟩ : ∃ y' : ι → K, (∀ i, y' i ∈ k₀) ∧ MvPolynomial.eval y' g₀ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact g₀ne (MvPolynomial.funext_set (fun _ => k₀) (fun _ => hk₀) fun z hz => by
      simpa using hcon z fun i => hz i (mem_univ i))
  have hGd' : ∀ a, MvPolynomial.eval y' (Gd a) ≠ 0 := by
    intro a
    rw [map_prod] at hy'
    exact Finset.prod_ne_zero_iff.1 hy' a (Finset.mem_univ a)
  let T : Submonoid (MvPolynomial ι K) :=
    { carrier := {g | MvPolynomial.eval y' g ≠ 0}
      mul_mem' := fun {a b} ha hb => by
        simp only [mem_ofPred_eq, map_mul] at ha hb ⊢; exact mul_ne_zero ha hb
      one_mem' := by simp }
  have hTy : ∀ t : T, MvPolynomial.aeval y (t : MvPolynomial ι K) ≠ 0 := by
    intro t h0
    have : (t : MvPolynomial ι K) = 0 := hy (h0.trans (map_zero _).symm)
    exact t.2 (by rw [this, map_zero])
  have hTy' : ∀ t : T, algebraMap K κ (MvPolynomial.eval y' (t : MvPolynomial ι K)) ≠ 0 :=
    fun t => (_root_.map_ne_zero _).2 t.2
  let R := Localization T
  let ψ₀ : R →+* κ := IsLocalization.lift (M := T) (S := R)
    (g := (MvPolynomial.aeval y : MvPolynomial ι K →ₐ[K] κ).toRingHom)
    fun t => isUnit_iff_ne_zero.2 (hTy t)
  let ψ₀' : R →+* κ := IsLocalization.lift (M := T) (S := R)
    (g := (algebraMap K κ).comp (MvPolynomial.eval y')) fun t => isUnit_iff_ne_zero.2 (hTy' t)
  have hTn : T ≤ nonZeroDivisors (MvPolynomial ι K) := fun t ht =>
    mem_nonZeroDivisors_of_ne_zero fun h0 => ht (by rw [h0, map_zero])
  have hψ₀ : Function.Injective ψ₀ := by
    refine (IsLocalization.lift_injective_iff _).2 fun a b => ⟨fun h => ?_, fun h => ?_⟩
    · rw [IsLocalization.injective R hTn h]
    · have : a = b := hy h
      rw [this]
  let Fr := iterateFrobeniusEquiv κ p J
  have hFr1 : ∀ w : κ, Fr.symm (w ^ p ^ J) = w := fun w =>
    Fr.symm_apply_eq.2 (by simp [Fr, iterateFrobenius_def])
  have hFr2 : ∀ w : κ, (Fr.symm w) ^ p ^ J = w := fun w => by
    have := Fr.apply_symm_apply w
    rwa [iterateFrobeniusEquiv_def] at this
  let ψ : R →+* κ := Fr.symm.toRingHom.comp ψ₀
  let ψ' : R →+* κ := Fr.symm.toRingHom.comp ψ₀'
  let ι₀ : K →+* R := (algebraMap (MvPolynomial ι K) R).comp
    (MvPolynomial.C.comp (iterateFrobenius K p J))
  refine ⟨R, inferInstance, ψ, ψ', ι₀, y', ?_, ?_, ?_, hy'k, ?_, ?_, ?_⟩
  · exact Fr.symm.injective.comp hψ₀
  · intro c
    simp [ψ, ψ₀, ι₀, IsLocalization.lift_eq, iterateFrobenius_def, hFr1]
  · intro c
    simp [ψ', ψ₀', ι₀, IsLocalization.lift_eq, iterateFrobenius_def, hFr1]
  · intro i
    refine ⟨algebraMap (MvPolynomial ι K) R (MvPolynomial.X i ^ p ^ J), ?_, ?_⟩
    · simp [ψ, ψ₀, IsLocalization.lift_eq, hFr1]
    · simp [ψ', ψ₀', IsLocalization.lift_eq, hFr1]
  · intro a
    refine ⟨IsLocalization.mk' R (F a) (⟨Gd a, hGd' a⟩ : T), ?_⟩
    have : ψ₀ (IsLocalization.mk' R (F a) (⟨Gd a, hGd' a⟩ : T)) = x a ^ p ^ J := by
      rw [IsLocalization.lift_mk'_spec]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [← hFG a, mul_comm]
    simp only [ψ, RingHom.comp_apply, this]
    exact hFr1 _
  · intro r
    refine ⟨J, ?_⟩
    obtain ⟨⟨f, t⟩, rfl⟩ := IsLocalization.mk'_surjective T r
    simp only [ψ, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, hFr2]
    have : ψ₀ (IsLocalization.mk' R f t) =
        MvPolynomial.aeval y f / MvPolynomial.aeval y (t : MvPolynomial ι K) := by
      rw [IsLocalization.lift_mk'_spec]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      rw [mul_div_cancel₀ _ (hTy t)]
    rw [this]
    exact (IntermediateField.mem_adjoin_range_iff K y _).2 ⟨f, t, rfl⟩

end

end AdditivePolynomialParametrization
end Desingularization.AbsorbingWords

end LinearizedPolynomial

section SpecializationInjectivity

open Set Polynomial Pointwise

namespace Desingularization.AbsorbingWords
namespace AdditivePolynomialParametrization
open Desingularization.AbsorbingWords.AlgebraicClosureMatroid
universe u v w

section
variable {L : Type u} {κ : Type v} [Field L] [Field κ] [Algebra L κ] [IsAlgClosed κ]

lemma mem_closure_of_pow_mem {S : Set κ} {x : κ} {n : ℕ} (hn : 0 < n)
    (h : x ^ n ∈ (AlgebraicIndependent.matroid L κ).closure S) :
    x ∈ (AlgebraicIndependent.matroid L κ).closure S := by
  rw [mem_closure_iff_isAlgebraic_adjoin] at h ⊢
  exact h.of_pow hn

lemma map_ne_zero_of_map_eq_inv {R : Type*} [CommRing R] {ψ ψ' : R →+* κ} (hψ : Function.Injective ψ) {a r : R}
    (ha : ψ a ≠ 0) (hr : ψ r = (ψ a)⁻¹) : ψ' a ≠ 0 := by
  have hmul : a * r = 1 := hψ (by rw [map_mul, hr, mul_inv_cancel₀ ha, map_one])
  have h1 : ψ' a * ψ' r = 1 := by rw [← map_mul, hmul, map_one]
  exact left_ne_zero_of_mul_eq_one h1

lemma exists_map_eq_of_coeff_mem_range {R : Type*} [CommRing R] (ψ : R →+* κ) (F : κ[X])
    (h : ∀ k, ∃ r, ψ r = F.coeff k) : ∃ F' : R[X], F'.map ψ = F := by
  have hl : F ∈ lifts ψ := (lifts_iff_coeff_lifts F).2 fun k => by
    obtain ⟨r, hr⟩ := h k
    exact ⟨r, hr⟩
  exact (mem_lifts F).1 hl

lemma eval₂RingHom_injective_of_not_mem_closure {R : Type*} [CommRing R] {ψ : R →+* κ} (hψ : Function.Injective ψ)
    {T : Set κ} (hT : ∀ r, ψ r ∈ (AlgebraicIndependent.matroid L κ).closure T) {t : κ}
    (ht : t ∉ (AlgebraicIndependent.matroid L κ).closure T) :
    Function.Injective (Polynomial.eval₂RingHom ψ t) := by
  refine (injective_iff_map_eq_zero _).2 fun F hF => ?_
  rw [Polynomial.coe_eval₂RingHom, eval₂_eq_eval_map] at hF
  have h0 := eq_zero_of_eval_eq_zero_of_not_mem_closure (F := F.map ψ) (fun k => by rw [coeff_map]; exact hT _) ht hF
  exact Polynomial.map_injective ψ hψ (by rw [h0, Polynomial.map_zero])

lemma aeval_mem_autClosure {N : ℕ} {T : Set κ} {x : Fin N → κ} (hx : range x ⊆ T)
    (f : MvPolynomial (Fin N) L) : MvPolynomial.aeval x f ∈ autClosure L T := by
  refine mem_autClosure.2 fun σ hσ => ?_
  have hc := AlgHom.congr_fun (MvPolynomial.comp_aeval (R := L) x (σ : κ →ₐ[L] κ)) f
  simp only [AlgHom.comp_apply] at hc
  change (σ : κ →ₐ[L] κ) _ = _
  rw [hc]
  have e : (fun i => (σ : κ →ₐ[L] κ) (x i)) = x := by
    funext i
    exact mem_fixingSubgroup_iff.1 hσ _ (hx ⟨i, rfl⟩)
  rw [e]

lemma det_mem_autClosure {e : ℕ} {T : Set κ} (A : Matrix (Fin e) (Fin e) κ)
    (hA : ∀ i l, A i l ∈ autClosure L T) : A.det ∈ autClosure L T := by
  refine mem_autClosure.2 fun σ hσ => ?_
  have hd := RingHom.map_det (σ : κ →+* κ) A
  simp only [RingHom.coe_coe] at hd
  rw [hd]
  congr 1
  ext i l
  exact mem_autClosure.1 (hA i l) σ hσ

lemma mem_closure_of_mem_adjoin_closureField {S T : Set κ} (hST : S ⊆ T) {ι : Type*} {y : ι → κ} (hy : range y ⊆ T)
    {z : κ} (hz : z ∈ IntermediateField.adjoin (closureField L S) (range y)) :
    z ∈ (AlgebraicIndependent.matroid L κ).closure T := by
  have hClosureFieldMono : closureField L S ≤ closureField L T := fun z hz =>
    mem_closureField.2 ((AlgebraicIndependent.matroid L κ).closure_subset_closure hST
      (mem_closureField.1 hz))
  have hle : IntermediateField.adjoin (closureField L S) (range y) ≤
      IntermediateField.extendScalars hClosureFieldMono := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨q, rfl⟩
    rw [SetLike.mem_coe, IntermediateField.mem_extendScalars]
    exact mem_closureField.2 (subset_closure_of_subset rfl subset_rfl (hy ⟨q, rfl⟩))
  have h1 : z ∈ IntermediateField.extendScalars hClosureFieldMono := hle hz
  rw [IntermediateField.mem_extendScalars] at h1
  exact mem_closureField.1 h1

end

end AdditivePolynomialParametrization
end Desingularization.AbsorbingWords

end SpecializationInjectivity

section SpecializedWordProduct

open Set Polynomial Pointwise

namespace Desingularization.AbsorbingWords
namespace AdditivePolynomialParametrization
open Desingularization.AbsorbingWords.AlgebraicClosureMatroid Desingularization.AbsorbingWords.ConnectedSubgroups
universe u v w

variable {L : Type u} {κ : Type v} [Field L] [Field κ] [Algebra L κ] [IsAlgClosed κ]
  {p : ℕ} [hp : Fact p.Prime] [CharP κ p]
variable {G : Type w} [Group G] [MulDistribMulAction (κ ≃ₐ[L] κ) G] {N : ℕ}
variable {h : (Fin N → κ) → κ → G} {u : MvPolynomial (Fin N) L}

lemma additivePolyEval_eq_wordProduct_of_specialization (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ) (H : GenericAdditiveFamily h u)
    {e : ℕ} {R : Type v} [CommRing R] {ψ ψ' : R →+* κ} {K : IntermediateField L κ}
    {ι₀ : K →+* R} (hψ : Function.Injective ψ) (h0 : ∀ c, ψ (ι₀ c) = algebraMap K κ c)
    (h0' : ∀ c, ψ' (ι₀ c) = algebraMap K κ c) {T : Set κ}
    (fT : (AlgebraicIndependent.matroid L κ).IsRkFinite T)
    (hrg : ∀ r, ψ r ∈ (AlgebraicIndependent.matroid L κ).closure T)
    {a : Fin N → κ} (haK : ∀ n, a n ∈ K) {β β' : Fin e → Fin N → κ} {Y : Fin e → Fin N → R}
    (hY : ∀ l n, ψ (Y l n) = β l n) (hY' : ∀ l n, ψ' (Y l n) = β' l n)
    (hUa : MvPolynomial.aeval a u ≠ 0) (hUβ : ∀ l, MvPolynomial.aeval (β l) u ≠ 0)
    (hUβ' : ∀ l, MvPolynomial.aeval (β' l) u ≠ 0)
    {Pt : R[X]} {Qt : Fin e → R[X]} (hpar : IsPolynomialParametrization p (h a) (wordProduct h β) (Pt.map ψ) fun l => (Qt l).map ψ)
    (t' : κ) : h a (additivePolyEval p (Pt.map ψ') t') = wordProduct h β' fun l => additivePolyEval p ((Qt l).map ψ') t' := by
  obtain ⟨t, ht⟩ := exists_notMem_closure hinf fT
  let Ψ := Polynomial.eval₂RingHom ψ t
  let Ψ' := Polynomial.eval₂RingHom ψ' t'
  have hΨ : Function.Injective Ψ := eval₂RingHom_injective_of_not_mem_closure hψ hrg ht
  let ι₀L : L →+* R[X] := C.comp (ι₀.comp (algebraMap L K))
  have hL : ∀ (Φ : R →+* κ), (∀ c, Φ (ι₀ c) = algebraMap K κ c) → ∀ (s : κ) (c : L),
      Polynomial.eval₂RingHom Φ s (ι₀L c) = algebraMap L κ c := by
    intro Φ hΦ s c
    show Polynomial.eval₂ Φ s (C (ι₀ (algebraMap L K c))) = _
    rw [eval₂_C, hΦ, ← IsScalarTower.algebraMap_apply]
  let xt : (Fin (e + 1) × Fin N) ⊕ Fin (e + 1) → R[X] :=
    Sum.elim (fun q => (Fin.cons (C (ι₀ ⟨a q.2, haK q.2⟩)) (fun l => C (Y l q.2)) :
      Fin (e + 1) → R[X]) q.1)
      (Fin.cons (linearizedPolynomial p Pt) (fun l => -linearizedPolynomial p (Qt l)) : Fin (e + 1) → R[X])
  have e1 : ∀ (Φ : R →+* κ) (s : κ) (γ : Fin e → Fin N → κ), (∀ c, Φ (ι₀ c) = algebraMap K κ c) →
      (∀ l n, Φ (Y l n) = γ l n) →
      affinePoint (Fin.cons a γ : Fin (e + 1) → Fin N → κ)
        (Fin.cons (additivePolyEval p (Pt.map Φ) s) (fun l => -additivePolyEval p ((Qt l).map Φ) s) : Fin (e + 1) → κ) =
        fun z => Polynomial.eval₂RingHom Φ s (xt z) := by
    intro Φ s γ hΦ hγ
    funext z
    rcases z with ⟨j, n⟩ | j
    · cases j using Fin.cases with
      | zero => simp [affinePoint, xt, hΦ]
      | succ l => simp [affinePoint, xt, hγ]
    · cases j using Fin.cases with
      | zero => simp [affinePoint, xt, eval₂_linearizedPolynomial]
      | succ l => simp [affinePoint, xt, eval₂_linearizedPolynomial]
  have hU1 : ∀ (γ : Fin e → Fin N → κ), (∀ l, MvPolynomial.aeval (γ l) u ≠ 0) →
      ∀ j, MvPolynomial.aeval ((Fin.cons a γ : Fin (e + 1) → Fin N → κ) j) u ≠ 0 := by
    intro γ hγ j
    cases j using Fin.cases with
    | zero => simpa using hUa
    | succ l => simpa using hγ l
  have hw : wordProduct h (Fin.cons a β : Fin (e + 1) → Fin N → κ)
      (Fin.cons (additivePolyEval p (Pt.map ψ) t) (fun l => -additivePolyEval p ((Qt l).map ψ) t) : Fin (e + 1) → κ) = 1 := by
    rw [wordProduct_succ, Fin.cons_zero, Fin.tail_cons, Fin.tail_cons, Fin.cons_zero,
      show (fun l => -additivePolyEval p ((Qt l).map ψ) t) = -(fun l => additivePolyEval p ((Qt l).map ψ) t) from rfl,
      (isAdditiveToMul_wordProduct_of_aeval_ne_zero hinf H hUβ).map_neg, ← hpar.2 t, mul_inv_cancel]
  have := H.spec (e + 1) (fun _ => 1) _ (Fin.cons a β' : Fin (e + 1) → Fin N → κ) _
    (Fin.cons (additivePolyEval p (Pt.map ψ') t') (fun l => -additivePolyEval p ((Qt l).map ψ') t') : Fin (e + 1) → κ)
    (hU1 β hUβ) (hU1 β' hUβ') (fun f hf => by
      rw [e1 ψ t β h0 hY] at hf
      rw [e1 ψ' t' β' h0' hY']
      exact aeval_eq_zero_of_injective_specialization Ψ Ψ' ι₀L hΨ (hL ψ h0 t) (hL ψ' h0' t') xt f hf) hw
  change wordProduct h _ _ = 1 at this
  rw [wordProduct_succ, Fin.cons_zero, Fin.tail_cons, Fin.tail_cons, Fin.cons_zero,
    show (fun l => -additivePolyEval p ((Qt l).map ψ') t') = -(fun l => additivePolyEval p ((Qt l).map ψ') t') from rfl,
    (isAdditiveToMul_wordProduct_of_aeval_ne_zero hinf H hUβ').map_neg, mul_inv_eq_one] at this
  exact this

end AdditivePolynomialParametrization
end Desingularization.AbsorbingWords

end SpecializedWordProduct

section SpecializedParametrization

open Set Polynomial Pointwise

namespace Desingularization.AbsorbingWords
namespace AdditivePolynomialParametrization
open Desingularization.AbsorbingWords.AlgebraicClosureMatroid Desingularization.AbsorbingWords.ConnectedSubgroups
universe u v w

variable {L : Type u} {κ : Type v} [Field L] [Field κ] [Algebra L κ] [IsAlgClosed κ]
  {p : ℕ} [hp : Fact p.Prime] [CharP κ p]
variable {G : Type w} [Group G] [MulDistribMulAction (κ ≃ₐ[L] κ) G] {N : ℕ}
variable {h : (Fin N → κ) → κ → G} {u : MvPolynomial (Fin N) L}

theorem exists_specialized_parametrization_det_ne_zero (hinf : ¬ (AlgebraicIndependent.matroid L κ).IsRkFinite univ) (H : GenericAdditiveFamily h u)
    {n : ℕ} (hF : HasBoundedRankSupport (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) G n) {e : ℕ}
    (he : ∀ β : Fin e → Fin N → κ, IsJointlyGeneric L ∅ β → (e : ℕ∞) ≤ infSupRelRank (κ ≃ₐ[L] κ)
      (AlgebraicIndependent.matroid L κ) (subgroupOfImage h β))
    (hL1 : ∀ (α : Fin N → κ) (β : Fin e → Fin N → κ),
      IsJointlyGeneric L ∅ (Fin.cons α β : Fin (e + 1) → Fin N → κ) → ∀ s, ∃ z, wordProduct h β z = h α s)
    (k : Type u) [Field k] [Infinite k] [Algebra k L] {α β : Fin e → Fin N → κ}
    (hab : IsJointlyGeneric L ∅ (fun x : Fin e ⊕ Fin e => Sum.elim α β x)) :
    ∃ (a : Fin e → Fin N → k) (P' : Fin e → κ[X]) (Q' : Fin e → Fin e → κ[X]),
      (∀ l, MvPolynomial.aeval (fun n => algebraMap L κ (algebraMap k L (a l n))) u ≠ 0) ∧
      (∀ i, IsPolynomialParametrization p (h (α i)) (wordProduct h fun l n => algebraMap L κ (algebraMap k L (a l n)))
        (P' i) (Q' i)) ∧
      (∀ i l, (Q' i l).natDegree ≤ (P' i).natDegree) ∧
      (Matrix.of fun i l => (Q' i l).coeff (P' i).natDegree).det ≠ 0 := by
  classical
  obtain ⟨P, Q, hPQ, hdeg, hdet⟩ := exists_isPolynomialParametrization_det_ne_zero hinf H hF he hL1 (p := p) hab
  set Sα := range fun x : Fin e × Fin N => α x.1 x.2
  set y : Fin e × Fin N → κ := fun x => β x.1 x.2
  set T := Sα ∪ range y
  have fSα : (AlgebraicIndependent.matroid L κ).IsRkFinite Sα := isRkFinite_range_family α
  have fT : (AlgebraicIndependent.matroid L κ).IsRkFinite T := fSα.union (isRkFinite_range_of_finite y)
  set K := closureField L Sα
  have hy : AlgebraicIndependent K y := by
    have hr : range (fun x : (Fin e ⊕ Fin e) × Fin N => Sum.elim α β x.1 x.2) = Sα ∪ range y := by
      ext z; constructor
      · rintro ⟨⟨j | j, n⟩, rfl⟩
        · exact Or.inl ⟨(j, n), rfl⟩
        · exact Or.inr ⟨(j, n), rfl⟩
      · rintro (⟨⟨j, n⟩, rfl⟩ | ⟨⟨j, n⟩, rfl⟩)
        · exact ⟨(Sum.inl j, n), rfl⟩
        · exact ⟨(Sum.inr j, n), rfl⟩
    have := (isGenericTuple_and_of_union_range isRkFinite_empty hr (by simp [Fintype.card_prod, Fintype.card_sum]; ring) hab).2
    rw [empty_union] at this
    exact this.algebraicIndependent fSα
  have hUα : ∀ i, MvPolynomial.aeval (α i) u ≠ 0 := fun i => hab.aeval_ne_zero H isRkFinite_empty (Sum.inl i)
  have hUβ : ∀ l, MvPolynomial.aeval (β l) u ≠ 0 := fun l => hab.aeval_ne_zero H isRkFinite_empty (Sum.inr l)
  have hTα : ∀ i, range (α i) ∪ range (fun x : Fin e × Fin N => β x.1 x.2) ⊆ T := fun i =>
    union_subset_union_left _ (by rintro _ ⟨n, rfl⟩; exact ⟨(i, n), rfl⟩)
  have hPF : ∀ i k, (P i).coeff k ∈ autClosure L T := fun i k => autClosure_mono (hTα i) ((hPQ i).2.1 k)
  have hQF : ∀ i l k, (Q i l).coeff k ∈ autClosure L T := fun i l k => autClosure_mono (hTα i) ((hPQ i).2.2 l k)
  set D := Finset.univ.sup fun i => (P i).natDegree
  have hD : ∀ i, (P i).natDegree ≤ D := fun i =>
    Finset.le_sup (f := fun i => (P i).natDegree) (Finset.mem_univ i)
  set A := Matrix.of fun i l => (Q i l).coeff (P i).natDegree
  let I := (Fin e × Fin (D + 1)) ⊕ (Fin e × Fin e × Fin (D + 1)) ⊕ Fin e ⊕ Unit ⊕ Fin e
  let x : I → κ := Sum.elim (fun q => (P q.1).coeff q.2)
    (Sum.elim (fun q => (Q q.1 q.2.1).coeff q.2.2)
      (Sum.elim (fun i => ((P i).leadingCoeff)⁻¹)
        (Sum.elim (fun _ => A.det⁻¹) (fun l => (MvPolynomial.aeval (β l) u)⁻¹))))
  have hxF : ∀ c, x c ∈ autClosure L T := by
    rintro (⟨i, k⟩ | ⟨i, l, k⟩ | i | ⟨⟩ | l)
    · exact hPF i k
    · exact hQF i l k
    · exact inv_mem (hPF i _)
    · exact inv_mem (det_mem_autClosure A fun i l => hQF i l _)
    · exact inv_mem (aeval_mem_autClosure (by rintro _ ⟨n, rfl⟩; exact Or.inr ⟨(l, n), rfl⟩) u)
  have hadj : ∀ z, z ∈ IntermediateField.adjoin L T → z ∈ IntermediateField.adjoin K (range y) := by
    have : IntermediateField.adjoin L T ≤
        (IntermediateField.adjoin K (range y)).restrictScalars L := by
      rw [IntermediateField.adjoin_le_iff]
      rintro z (hz | hz)
      · exact IntermediateField.algebraMap_mem _ (⟨z, mem_closureField.2 (subset_closure_of_subset rfl subset_rfl hz)⟩ : K)
      · exact IntermediateField.subset_adjoin K _ hz
    exact fun z hz => this hz
  have hx : ∀ c, ∃ j, x c ^ p ^ j ∈ IntermediateField.adjoin K (range y) := fun c => by
    obtain ⟨j, hj⟩ := (mem_autClosure_iff_exists_pow_mem_adjoin p).1 (hxF c)
    exact ⟨j, hadj _ hj⟩
  let ιk : k →+* K := (algebraMap L K).comp (algebraMap k L)
  have hk₀ : (range ιk).Infinite := Set.infinite_range_of_injective ιk.injective
  obtain ⟨R, _, ψ, ψ', ι₀, y', hψ, h0, h0', hy'k, hY, hX, hrg⟩ :=
    exists_specialization_ringHom p (range ιk) hk₀ y hy x hx
  choose a ha using hy'k
  choose Y hY1 hY2 using hY
  choose rx hrx using hX
  refine ⟨fun l n => a (l, n), ?_⟩
  set β'' : Fin e → Fin N → κ := fun l n => algebraMap L κ (algebraMap k L (a (l, n)))
  have hβ'' : ∀ l n, algebraMap K κ (y' (l, n)) = β'' l n := by
    intro l n
    rw [← ha (l, n), RingHom.comp_apply, ← IsScalarTower.algebraMap_apply]
  have hrgT : ∀ r, ψ r ∈ (AlgebraicIndependent.matroid L κ).closure T := by
    intro r
    obtain ⟨j, hj⟩ := hrg r
    exact mem_closure_of_pow_mem (pow_pos hp.out.pos j) (mem_closure_of_mem_adjoin_closureField subset_union_left subset_union_right hj)
  have hcP : ∀ i k, ∃ r, ψ r = (P i).coeff k := by
    intro i k
    by_cases hk : k ≤ D
    · exact ⟨rx (Sum.inl (i, ⟨k, Nat.lt_succ_of_le hk⟩)), hrx _⟩
    · exact ⟨0, by rw [map_zero, coeff_eq_zero_of_natDegree_lt (by have := hD i; omega)]⟩
  have hcQ : ∀ i l k, ∃ r, ψ r = (Q i l).coeff k := by
    intro i l k
    by_cases hk : k ≤ D
    · exact ⟨rx (Sum.inr (Sum.inl (i, l, ⟨k, Nat.lt_succ_of_le hk⟩))), hrx _⟩
    · exact ⟨0, by
        rw [map_zero, coeff_eq_zero_of_natDegree_lt (by have := hD i; have := hdeg i l; omega)]⟩
  choose Pt hPt using fun i => exists_map_eq_of_coeff_mem_range ψ (P i) (hcP i)
  choose Qt hQt using fun i l => exists_map_eq_of_coeff_mem_range ψ (Q i l) (hcQ i l)
  have ndPt : ∀ i, (Pt i).natDegree = (P i).natDegree := fun i => by
    rw [← hPt i, natDegree_map_eq_of_injective hψ]
  have ndQt : ∀ i l, (Qt i l).natDegree = (Q i l).natDegree := fun i l => by
    rw [← hQt i l, natDegree_map_eq_of_injective hψ]
  have lcP : ∀ i, ψ' (Pt i).leadingCoeff ≠ 0 := by
    intro i
    have e1 : ψ (Pt i).leadingCoeff = (P i).leadingCoeff := by
      rw [← leadingCoeff_map_of_injective hψ, hPt i]
    refine map_ne_zero_of_map_eq_inv hψ (r := rx (Sum.inr (Sum.inr (Sum.inl i)))) ?_ ?_
    · rw [e1]; exact leadingCoeff_ne_zero.2 (hPQ i).1.1
    · rw [hrx, e1]; rfl
  set P' : Fin e → κ[X] := fun i => (Pt i).map ψ'
  set Q' : Fin e → Fin e → κ[X] := fun i l => (Qt i l).map ψ'
  have ndP' : ∀ i, (P' i).natDegree = (P i).natDegree := fun i => by
    rw [natDegree_map_of_leadingCoeff_ne_zero ψ' (lcP i), ndPt]
  have P'0 : ∀ i, P' i ≠ 0 := fun i => leadingCoeff_ne_zero.1 (by
    rw [leadingCoeff_map_of_leadingCoeff_ne_zero ψ' (lcP i)]; exact lcP i)
  have hdeg' : ∀ i l, (Q' i l).natDegree ≤ (P' i).natDegree := fun i l =>
    natDegree_map_le.trans (by rw [ndQt, ndP']; exact hdeg i l)
  set At := Matrix.of fun i l => (Qt i l).coeff (Pt i).natDegree
  have hAt : ψ.mapMatrix At = A := by
    ext i l
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, At, A]
    rw [ndPt, ← coeff_map, hQt i l]
  have hdetAt : ψ At.det = A.det := by rw [RingHom.map_det, hAt]
  have hdet' : ψ' At.det ≠ 0 :=
    map_ne_zero_of_map_eq_inv hψ (r := rx (Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))))
      (by rw [hdetAt]; exact hdet) (by rw [hrx, hdetAt]; rfl)
  have hA' : (Matrix.of fun i l => (Q' i l).coeff (P' i).natDegree) = ψ'.mapMatrix At := by
    ext i l
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, At, Q']
    rw [ndP', ← ndPt, coeff_map]
  have ev : ∀ (Φ : R →+* κ), (∀ c, Φ (ι₀ c) = algebraMap K κ c) → ∀ (z : Fin N → R),
      Φ (MvPolynomial.eval₂ (ι₀.comp (algebraMap L K)) z u) =
        MvPolynomial.aeval (fun i => Φ (z i)) u := by
    intro Φ hΦ z
    rw [MvPolynomial.eval₂_comp_left, MvPolynomial.aeval_def]
    congr 1
    exact RingHom.ext fun c => by
      simp only [RingHom.comp_apply, hΦ, ← IsScalarTower.algebraMap_apply]
  have hU'' : ∀ l, MvPolynomial.aeval (fun n => β'' l n) u ≠ 0 := by
    intro l
    have e1 := ev ψ h0 (fun n => Y (l, n))
    have e2 := ev ψ' h0' (fun n => Y (l, n))
    simp only [hY1, hY2, hβ''] at e1 e2
    rw [← e2]
    refine map_ne_zero_of_map_eq_inv hψ (r := rx (Sum.inr (Sum.inr (Sum.inr (Sum.inr l))))) ?_ ?_
    · rw [e1]; exact hUβ l
    · rw [hrx, e1]; rfl
  have hαK : ∀ i n, α i n ∈ K := fun i n => mem_closureField.2 (subset_closure_of_subset rfl subset_rfl ⟨(i, n), rfl⟩)
  refine ⟨P', Q', hU'', fun i => ⟨P'0 i, fun t' => ?_⟩, hdeg', by rw [hA', ← RingHom.map_det]; exact hdet'⟩
  have hpar : IsPolynomialParametrization p (h (α i)) (wordProduct h β) ((Pt i).map ψ) fun l => (Qt i l).map ψ := by
    have : (fun l => (Qt i l).map ψ) = Q i := funext (hQt i)
    rw [hPt i, this]; exact (hPQ i).1
  exact additivePolyEval_eq_wordProduct_of_specialization hinf H hψ h0 h0' fT hrgT (hαK i) (β := β) (β' := β'')
    (Y := fun l n => Y (l, n)) (fun l n => hY1 (l, n)) (fun l n => (hY2 (l, n)).trans (hβ'' l n))
    (hUα i) hUβ hU'' hpar t'

end AdditivePolynomialParametrization
end Desingularization.AbsorbingWords

end SpecializedParametrization

section AdditiveCoverExistence

open Set Polynomial Pointwise

namespace Desingularization.AbsorbingWords
open Desingularization.AbsorbingWords.AdditivePolynomialParametrization Desingularization.AbsorbingWords.AlgebraicClosureMatroid Desingularization.AbsorbingWords.ConnectedSubgroups
universe u v w

theorem existsAdditiveCover : ExistsAdditiveCover.{u, v, w} := by
  intro k L κ _ _ _ _ _ _ _ p _ _ hinf G _ _ n hF N h u hu0 heqv hgen hspec
  have H : GenericAdditiveFamily h u := ⟨hu0, heqv, hgen, hspec⟩
  have hG := algebraicMatroidGeometry L κ hinf
  obtain ⟨e, he1, he, hL1⟩ := exists_genericFrameLength hinf H hF
  obtain ⟨y, hy⟩ := exists_isGenericTuple hinf isRkFinite_empty ((Fin e ⊕ Fin e) × Fin N)
  set γ : Fin e ⊕ Fin e → Fin N → κ := fun j i => y (j, i)
  set α : Fin e → Fin N → κ := fun i => γ (Sum.inl i)
  set β : Fin e → Fin N → κ := fun i => γ (Sum.inr i)
  have hγ : IsJointlyGeneric L ∅ (fun x : Fin e ⊕ Fin e => Sum.elim α β x) := by
    have : (fun x : Fin e ⊕ Fin e => Sum.elim α β x) = γ := by
      funext x; cases x <;> rfl
    rw [this]; exact hy
  obtain ⟨a, P', Q', hUa, hpar, hdeg, hdet⟩ := exists_specialized_parametrization_det_ne_zero (p := p) hinf H hF he hL1 k hγ
  refine ⟨e, a, he1, hUa, ?_⟩
  set β'' : Fin e → Fin N → κ := fun l n => algebraMap L κ (algebraMap k L (a l n))
  change IsAdditiveCover p L h (wordProduct h β'')
  have hadd : IsAdditiveToMul (wordProduct h β'') := isAdditiveToMul_wordProduct_of_aeval_ne_zero hinf H hUa
  have heqvΘ : ∀ (σ : κ ≃ₐ[L] κ) z, σ • wordProduct h β'' z = wordProduct h β'' fun i => σ (z i) := by
    intro σ z
    refine wordProduct_smul_of_mem_fixingSubgroup H hUa (mem_fixingSubgroup_iff.2 ?_) z
    rintro _ ⟨q, rfl⟩
    exact σ.commutes _
  have hβJG : IsJointlyGeneric L ∅ β := hγ.comp_of_injective isRkFinite_empty Sum.inr_injective
  have hαJG : IsJointlyGeneric L ∅ α := hγ.comp_of_injective isRkFinite_empty Sum.inl_injective
  have hUα : ∀ i, MvPolynomial.aeval (α i) u ≠ 0 := hαJG.aeval_ne_zero H isRkFinite_empty
  have hA : subgroupOfImage h β = genericValuesSubgroup L h := subgroupOfImage_eq_genericValuesSubgroup hinf H hL1 hβJG
  have hconn'' := isConnected_subgroupOfImage hinf H hUa
  have hconnA := isConnected_subgroupOfImage hinf H (hβJG.aeval_ne_zero H isRkFinite_empty)
  have hdimA := he β hβJG
  have hdim'' : infSupRelRank (κ ≃ₐ[L] κ) (AlgebraicIndependent.matroid L κ) (subgroupOfImage h β'') ≤ e := by
    rw [subgroupOfImage_eq_range hadd, MonoidHom.range_eq_map]
    have := (isConnected_top (ι := Fin e) hinf).dim_map_le hG hasBoundedRankSupport_pi hF
      isRkFinite_empty (wordProductHom β'' hadd) (fun σ _ x => (heqvΘ σ x.toAdd).symm)
    rw [dim_top_pi p hinf, Fintype.card_fin] at this
    exact this
  have i0 : Fin e := ⟨0, he1⟩
  have hle : subgroupOfImage h β ≤ subgroupOfImage h β'' := by
    rw [hA]
    refine (Subgroup.closure_le _).2 ?_
    rintro _ ⟨γ₀, s, hγ₀, rfl⟩
    have hα0 : IsGenericTuple L ∅ (α i0) := isGenericTuple_iff_isGenericTupleOver.2 (hαJG.isGenericTupleOver_empty isRkFinite_empty i0)
    obtain ⟨σ, -, hσ⟩ := exists_mem_fixingSubgroup_map_eq_of_isGenericTuple isRkFinite_empty hα0 (isGenericTuple_iff_isGenericTupleOver.2 hγ₀)
    obtain ⟨t, ht⟩ := additivePolyEval_surjective p (hpar i0).1 (σ.symm s)
    rw [SetLike.mem_coe, mem_subgroupOfImage hadd]
    refine ⟨fun l => σ (additivePolyEval p (Q' i0 l) t), ?_⟩
    rw [← heqvΘ, ← (hpar i0).2 t, ht, H.eqv σ (α i0) _ (hUα i0), σ.apply_symm_apply]
    congr 1
    funext n
    exact hσ n
  have heqA : subgroupOfImage h β = subgroupOfImage h β'' := (dim_le_dim_and_eq_of_le hG hF hconn'' hconnA hle).2 (hdim''.trans hdimA)
  have hker' : ∀ z, wordProduct h β'' z = 1 → ∀ i, z i ∈ (AlgebraicIndependent.matroid L κ).closure ∅ := by
    intro z hz i
    have := mem_closure_of_wordProduct_eq_one hinf H hF hUa (heqA ▸ hdimA) hz i
    refine Matroid.closure_subset_closure_of_subset_closure ?_ this
    rintro _ ⟨q, rfl⟩
    exact TwistedCharacterCombination.mem_closure_of_isAlgebraic (isAlgebraic_algebraMap _)
  have hr : ∀ γ₀, IsGenericTupleOver L ∅ γ₀ → ∀ s, ∃ z, wordProduct h β'' z = h γ₀ s := by
    intro γ₀ hγ₀ s
    have : h γ₀ s ∈ subgroupOfImage h β'' := by
      rw [← heqA, hA]
      exact Subgroup.subset_closure ⟨γ₀, s, hγ₀, rfl⟩
    exact (mem_subgroupOfImage hadd).1 this
  refine ⟨hadd, ?_, ?_, characterDegreeCondition_of_det_ne_zero hinf H hadd heqvΘ hker' hr hαJG hpar hdeg hdet⟩
  · ext x
    rw [Set.mem_range, SetLike.mem_coe, ← hA, heqA, mem_subgroupOfImage hadd]
  · intro z hz i
    have := hker' z hz i
    rw [mem_closure_iff_isAlgebraic_adjoin, Algebra.adjoin_empty] at this
    exact Subalgebra.isAlgebraic_of_isAlgebraic_bot this

end Desingularization.AbsorbingWords

end AdditiveCoverExistence
