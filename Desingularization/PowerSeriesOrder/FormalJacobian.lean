module

public import Desingularization.CompleteValuedFields.TruncBoxSeries
public import Mathlib.Algebra.CharP.Algebra
public import Desingularization.CompleteValuedFields.SupNormEvalTsum
public import Desingularization.HahnEmbedding.LeadingTermGraph

@[expose] public section

section SpansOverPthPowers

open MvPowerSeries

universe u
namespace Desingularization.FiniteGeneration.FormalPartialDerivatives
open Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

def SpansOverPthPowers (p : ℕ) {E : Type*} [CommRing E] {τ : Type} [Fintype τ] [DecidableEq τ] (u : τ → E) : Prop :=
  ∀ x : E, ∃ a : (τ → Fin p) → E, x = ∑ I, (∏ m, u m ^ (I m : ℕ)) * a I ^ p

variable {p : ℕ} [hp : Fact p.Prime]

section
variable {E : Type*} [CommRing E] {τ : Type} [Fintype τ] [DecidableEq τ] {σ : Type} {R : Type u} [NormedField R]

lemma hasOrderAtLeast_one_of_constantCoeff_eq_zero {g : MvPowerSeries σ R} (h : constantCoeff g = 0) : HasOrderAtLeast 1 g := by
  intro J hJ
  have hJ0 : J = 0 := by
    rw [Nat.lt_one_iff, Finsupp.degree_eq_zero_iff] at hJ
    exact hJ
  subst hJ0
  simpa using h

theorem ringHom_ext_of_spansOverPthPowers [IsUltrametricDist R] [CharP R p] {u : τ → E} (hu : SpansOverPthPowers p u) (F₁ F₂ : E →+* MvPowerSeries σ R)
    (h0 : ∀ x, constantCoeff (F₁ x) = constantCoeff (F₂ x)) (hu' : ∀ m, F₁ (u m) = F₂ (u m)) :
    F₁ = F₂ := by
  classical
  have : CharP (MvPowerSeries σ R) p :=
    charP_of_injective_algebraMap (algebraMap R (MvPowerSeries σ R)).injective p
  have hmon : ∀ I : τ → Fin p, F₁ (∏ m, u m ^ (I m : ℕ)) = F₂ (∏ m, u m ^ (I m : ℕ)) := by
    intro I
    simp only [map_prod, map_pow, hu']
  have key : ∀ N x, HasOrderAtLeast (p ^ N) (F₁ x - F₂ x) := by
    intro N
    induction N with
    | zero =>
      intro x
      rw [pow_zero]
      exact hasOrderAtLeast_one_of_constantCoeff_eq_zero (by rw [map_sub, h0, sub_self])
    | succ N ih =>
      intro x
      obtain ⟨a, rfl⟩ := hu x
      have hx : F₁ (∑ I, (∏ m, u m ^ (I m : ℕ)) * a I ^ p) - F₂ (∑ I, (∏ m, u m ^ (I m : ℕ)) * a I ^ p)
          = ∑ I, F₂ (∏ m, u m ^ (I m : ℕ)) * (F₁ (a I) - F₂ (a I)) ^ p := by
        rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [map_mul, map_mul, hmon, map_pow, map_pow, sub_pow_char, mul_sub]
      rw [hx]
      intro J hJ
      rw [map_sum]
      refine Finset.sum_eq_zero fun I _ => ?_
      have h2 := HasOrderAtLeast.mul_left (HasOrderAtLeast.pow (ih (a I)) p) (F₂ (∏ m, u m ^ (I m : ℕ)))
      rw [← pow_succ] at h2
      exact h2 J hJ
  refine RingHom.ext fun x => MvPowerSeries.ext fun J => ?_
  have h3 := key J.degree x J (Nat.lt_pow_self hp.out.one_lt)
  rwa [map_sub, sub_eq_zero] at h3

lemma spansOverPthPowers_empty_of_perfect (h : ∀ x : E, ∃ y, y ^ p = x) : SpansOverPthPowers p (Fin.elim0 : Fin 0 → E) := by
  intro x
  obtain ⟨y, hy⟩ := h x
  refine ⟨fun _ => y, ?_⟩
  simp [hy]

theorem ringHom_ext_of_perfect [IsUltrametricDist R] [CharP R p] (h : ∀ x : E, ∃ y, y ^ p = x) (F₁ F₂ : E →+* MvPowerSeries σ R)
    (h0 : ∀ x, constantCoeff (F₁ x) = constantCoeff (F₂ x)) : F₁ = F₂ :=
  ringHom_ext_of_spansOverPthPowers (p := p) (spansOverPthPowers_empty_of_perfect h) F₁ F₂ h0 fun m => m.elim0

theorem derivation_eq_zero_of_spansOverPthPowers {R' : Type*} [CommRing R'] {u : τ → E} (hu : SpansOverPthPowers p u) (f : E →+* R') (e : E → R')
    (hadd : ∀ x y, e (x + y) = e x + e y) (hmul : ∀ x y, e (x * y) = f x * e y + f y * e x)
    (hu0 : ∀ m, e (u m) = 0) (hp0 : ∀ y, e (y ^ p) = 0) (x : E) : e x = 0 := by
  have h1 : e 1 = 0 := by
    have h := hmul 1 1
    rw [mul_one, map_one, one_mul] at h
    simpa using h
  let eA : E →+ R' := AddMonoidHom.mk' e hadd
  have hpow : ∀ m (k : ℕ), e (u m ^ k) = 0 := by
    intro m k
    induction k with
    | zero =>
      rw [pow_zero]
      exact h1
    | succ k ih =>
      rw [pow_succ, hmul, ih, hu0]
      ring
  have hmon : ∀ I : τ → Fin p, e (∏ m, u m ^ (I m : ℕ)) = 0 := by
    intro I
    refine Finset.prod_induction _ (fun y => e y = 0) (fun a b ha hb => ?_) h1
      (fun m _ => hpow m _)
    rw [hmul, ha, hb]
    ring
  obtain ⟨a, rfl⟩ := hu x
  change eA _ = 0
  rw [map_sum]
  refine Finset.sum_eq_zero fun I _ => ?_
  change e _ = 0
  rw [hmul, hmon, hp0]
  ring
end

end Desingularization.FiniteGeneration.FormalPartialDerivatives

end SpansOverPthPowers

section IsometricTranslate

open MvPowerSeries

universe u
namespace Desingularization.FiniteGeneration.FormalPartialDerivatives
open Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

variable {p : ℕ} [hp : Fact p.Prime]

lemma norm_eq_of_norm_sub_lt {Q : Type u} [NormedField Q] [IsUltrametricDist Q] (g : Q → Q)
    (hg : ∀ x : Q, x ≠ 0 → ‖g x - x‖ < ‖x‖) (h0 : g 0 = 0) (x : Q) : ‖g x‖ = ‖x‖ := by
  by_cases hx : x = 0
  · rw [hx, h0]
  have h := hg x hx
  apply le_antisymm
  · have := IsUltrametricDist.norm_add_le_max x (g x - x)
    rw [add_sub_cancel] at this
    exact this.trans (max_le le_rfl h.le)
  · by_contra hlt
    push Not at hlt
    have := IsUltrametricDist.norm_add_le_max (g x) (x - g x)
    rw [add_sub_cancel, norm_sub_rev] at this
    rcases le_max_iff.1 this with h' | h'
    · exact absurd hlt (not_lt.2 h')
    · exact absurd h (not_lt.2 h')

lemma constantCoeff_comp {j : ℕ} {Q : Type u} [NormedField Q] (τ : Fin j → PolydiscSeries j Q) (f : PolydiscSeries j Q) :
    constantCoeff (comp τ f) = evalTsum (fun m => constantCoeff (τ m)) f := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_comp, evalTsum]
  congr 1
  funext I
  congr 1
  rw [monomialSubst, coeff_zero_eq_constantCoeff_apply, Finsupp.prod, map_prod, Finsupp.prod]
  simp only [map_pow]

lemma constantCoeff_comp_translateSubst {j : ℕ} {Q : Type u} [NormedField Q] [IsUltrametricDist Q] (a : Fin j → Q)
    (f : PolydiscSeries j Q) : constantCoeff (comp (translateSubst a) f) = evalTsum a f := by
  rw [constantCoeff_comp]
  congr 1
  funext m
  simp [translateSubst]

section
variable {P Q : Type u} [NormedField P] [IsUltrametricDist P] [NormedField Q] [IsUltrametricDist Q]
  {j : ℕ} (K' : Subfield P) (u : Fin j → K') (tay' : K' →+* PolydiscSeries j P)

theorem exists_isometry_comp_translateSubst_eq_map [CharP Q p] [IsAlgClosed Q] (hQs : Desingularization.AbsorbingWords.SphericallyComplete Q) (hu : SpansOverPthPowers p u)
    (hc : ∀ x, constantCoeff (tay' x) = x) (hu' : ∀ m, tay' (u m) = C (u m : P) + X m)
    (hle : ∀ x I, ‖coeff I (tay' x)‖ ≤ ‖(x : P)‖) (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖)
    (a : Fin j → Q) (ha : InOpenUnitPolydisc a) :
    ∃ g : Q ≃+* Q, (∀ x, ‖g x‖ = ‖x‖) ∧
      ∀ x : K', comp (translateSubst a) (map i (tay' x)) = map (g : Q →+* Q) (map i (tay' x)) := by
  have := completeSpace_of_sphericallyComplete hQs
  obtain ⟨ρ, h0, h1, hra⟩ := exists_lt_one_forall_norm_le ha
  have hB : ∀ x, HasBoundedCoeffs (map i (tay' x)) := fun x =>
    ⟨‖(x : P)‖, fun I => by rw [coeff_map, hi]; exact hle x I⟩
  let T : K' →+* boundedSeries (Fin j) Q := ((map i).comp tay').codRestrict (boundedSeries (Fin j) Q) hB
  let φ : K' →+* Q := (evalAlgHom a ha).toRingHom.comp T
  have hφ : ∀ x, φ x = evalTsum a (map i (tay' x)) := fun x => rfl
  have hclose : ∀ x : K', x ≠ 0 → ‖φ x - i x‖ < ‖(x : P)‖ := by
    intro x hx
    have hx' : (x : P) ≠ 0 := by simpa using hx
    rw [hφ, ← evalTsum_C a (i x), ← evalTsum_sub ha (hB x) (hasBoundedCoeffs_C _)]
    have hF : IsCoeffBoundedPow ρ ‖(x : P)‖ 1 (map i (tay' x) - C (i x)) := by
      intro J
      by_cases hJ : J = 0
      · subst hJ
        rw [map_sub, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
          constantCoeff_C, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
          coeff_zero_eq_constantCoeff_apply, hc, sub_self, norm_zero]
        exact mul_nonneg (norm_nonneg _) (pow_nonneg h0 _)
      · have hd : 1 - J.degree = 0 := by
          have : J.degree ≠ 0 := fun h => hJ ((Finsupp.degree_eq_zero_iff J).1 h)
          omega
        rw [hd, pow_zero, mul_one, map_sub, coeff_map, coeff_C, if_neg hJ, sub_zero, hi]
        exact hle x J
    refine (norm_evalTsum_le_of_isCoeffBoundedPow h0 h1.le hra (norm_nonneg _) hF).trans_lt ?_
    rw [pow_one]
    exact mul_lt_of_lt_one_right (norm_pos_iff.2 hx') h1
  let f := i.comp K'.subtype
  let e := f.rangeRestrictFieldEquiv
  let σ : f.fieldRange →+* Q := φ.comp e.symm.toRingHom
  have he : ∀ x : K', ((e x : f.fieldRange) : Q) = i x := fun x => rfl
  have hσ : ∀ x : K', σ (e x) = φ x := fun x => by
    show φ (e.symm (e x)) = φ x
    rw [RingEquiv.symm_apply_apply]
  obtain ⟨g, hg, hgL⟩ := Desingularization.AbsorbingWords.smallEmbeddingExtendsToRingEquiv Q hQs f.fieldRange σ (by
    intro y hy
    obtain ⟨x, rfl⟩ := e.surjective y
    have hx : x ≠ 0 := fun h => hy (by rw [h, map_zero])
    rw [hσ, he, hi]
    exact hclose x hx)
  have hgi : ∀ x : K', g (i x) = φ x := fun x => by
    have := hgL (e x)
    rw [he, hσ] at this
    exact this
  refine ⟨g, norm_eq_of_norm_sub_lt g hg (map_zero g), fun x => ?_⟩
  let F₁ : K' →+* PolydiscSeries j Q := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.substAlgHom (isAdmissibleSubst_translateSubst h1.le hra) h0 h1).toRingHom.comp T
  let F₂ : K' →+* PolydiscSeries j Q := ((map (g : Q →+* Q)).comp (map i)).comp tay'
  have hF : F₁ = F₂ := by
    refine ringHom_ext_of_spansOverPthPowers (p := p) hu F₁ F₂ (fun y => ?_) (fun m => ?_)
    · show constantCoeff (comp (translateSubst a) (map i (tay' y))) =
        constantCoeff (map (g : Q →+* Q) (map i (tay' y)))
      rw [constantCoeff_comp_translateSubst, ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_map,
        coeff_zero_eq_constantCoeff_apply, hc]
      exact (hgi y).symm
    · show comp (translateSubst a) (map i (tay' (u m))) = map (g : Q →+* Q) (map i (tay' (u m)))
      rw [hu', map_add, map_add, map_C, map_C, map_X, map_X,
        comp_add (isAdmissibleSubst_translateSubst h1.le hra) h0 h1 (hasBoundedCoeffs_C _) (hasBoundedCoeffs_X m), comp_C, comp_X]
      have hgu : g (i (u m)) = i (u m) + a m := by
        rw [hgi, hφ, hu', map_add, map_C, map_X, evalTsum_add ha (hasBoundedCoeffs_C _) (hasBoundedCoeffs_X m), evalTsum_C,
          evalTsum_X]
      rw [RingHom.coe_coe, hgu, translateSubst, map_add]
      abel
  exact congrArg (fun F : K' →+* PolydiscSeries j Q => F x) hF
end

end Desingularization.FiniteGeneration.FormalPartialDerivatives

end IsometricTranslate

section FormalJacobian

open MvPowerSeries

universe u
namespace Desingularization.FiniteGeneration.FormalPartialDerivatives
open Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

variable {p : ℕ} [hp : Fact p.Prime]

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j : ℕ}

lemma evalTsum_zero (g : PolydiscSeries j P) : evalTsum (fun _ => (0 : P)) g = constantCoeff g := by
  have h := constantCoeff_comp (fun m => (X m : PolydiscSeries j P)) g
  rw [comp_X_self] at h
  simpa using h.symm

lemma coeff_single_eq_constantCoeff_formalPartialDeriv (b : Fin j) (h : PolydiscSeries j P) :
    coeff (Finsupp.single b 1) h = constantCoeff (formalPartialDeriv b h) := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_formalPartialDeriv]; simp

lemma formalPartialDeriv_mul (b : Fin j) (f g : PolydiscSeries j P) : formalPartialDeriv b (f * g) = f * formalPartialDeriv b g + g * formalPartialDeriv b f := by
  rw [formalPartialDeriv_eq_pderiv, formalPartialDeriv_eq_pderiv, formalPartialDeriv_eq_pderiv, Derivation.leibniz, smul_eq_mul, smul_eq_mul]

lemma formalPartialDeriv_pow_char [CharP P p] (b : Fin j) (f : PolydiscSeries j P) : formalPartialDeriv b (f ^ p) = 0 := by
  have : CharP (PolydiscSeries j P) p :=
    charP_of_injective_algebraMap (algebraMap P (PolydiscSeries j P)).injective p
  rw [formalPartialDeriv_eq_pderiv, Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]

variable (K' : Subfield P) (u : Fin j → K') (tay' : K' →+* PolydiscSeries j P)

theorem formalPartialDeriv_taylor [CharP P p] (hu : SpansOverPthPowers p u) (h5 : ∀ x I, coeff I (tay' x) ∈ K')
    (hc : ∀ x, constantCoeff (tay' x) = x) (hu' : ∀ m, tay' (u m) = C (u m : P) + X m)
    (b : Fin j) (x : K') :
    formalPartialDeriv b (tay' x) = tay' ⟨coeff (Finsupp.single b 1) (tay' x), h5 x _⟩ := by
  refine sub_eq_zero.1 (derivation_eq_zero_of_spansOverPthPowers (p := p) hu tay'
    (fun x => formalPartialDeriv b (tay' x) - tay' ⟨coeff (Finsupp.single b 1) (tay' x), h5 x _⟩)
    (fun x y => ?_) (fun x y => ?_) (fun m => ?_) (fun y => ?_) x)
  · have e : (⟨coeff (Finsupp.single b 1) (tay' (x + y)), h5 _ _⟩ : K') =
        ⟨coeff (Finsupp.single b 1) (tay' x), h5 _ _⟩ + ⟨coeff (Finsupp.single b 1) (tay' y), h5 _ _⟩ :=
      Subtype.ext (by simp [map_add])
    rw [e, map_add, map_add, formalPartialDeriv_add]; abel
  · have e : (⟨coeff (Finsupp.single b 1) (tay' (x * y)), h5 _ _⟩ : K') =
        x * ⟨coeff (Finsupp.single b 1) (tay' y), h5 _ _⟩ + y * ⟨coeff (Finsupp.single b 1) (tay' x), h5 _ _⟩ := by
      apply Subtype.ext
      simp only [Subfield.coe_add, Subfield.coe_mul]
      rw [map_mul, coeff_single_eq_constantCoeff_formalPartialDeriv, formalPartialDeriv_mul, map_add, map_mul, map_mul, ← coeff_single_eq_constantCoeff_formalPartialDeriv,
        ← coeff_single_eq_constantCoeff_formalPartialDeriv, hc, hc]
    rw [e, map_add, map_mul, map_mul, map_mul, formalPartialDeriv_mul]; ring
  · classical
    by_cases h : b = m
    · subst h
      have e : (⟨coeff (Finsupp.single b 1) (tay' (u b)), h5 _ _⟩ : K') = 1 :=
        Subtype.ext (by simp [hu', coeff_C, coeff_X])
      rw [e, map_one, hu', formalPartialDeriv_add, formalPartialDeriv_eq_pderiv, formalPartialDeriv_eq_pderiv, pderiv_C, pderiv_X_self, zero_add, sub_self]
    · have e : (⟨coeff (Finsupp.single b 1) (tay' (u m)), h5 _ _⟩ : K') = 0 := by
        apply Subtype.ext
        have hne : Finsupp.single b 1 ≠ Finsupp.single m 1 := fun h' =>
          h (Finsupp.single_left_injective one_ne_zero h')
        simp [hu', coeff_C, coeff_X, hne]
      rw [e, map_zero, hu', formalPartialDeriv_add, formalPartialDeriv_eq_pderiv, formalPartialDeriv_eq_pderiv, pderiv_C, pderiv_X_of_ne (Ne.symm h), add_zero,
        sub_zero]
  · have e : (⟨coeff (Finsupp.single b 1) (tay' (y ^ p)), h5 _ _⟩ : K') = 0 := by
      apply Subtype.ext
      show coeff (Finsupp.single b 1) (tay' (y ^ p)) = 0
      rw [map_pow, coeff_single_eq_constantCoeff_formalPartialDeriv, formalPartialDeriv_pow_char, map_zero]
    rw [e, map_zero, sub_zero, map_pow, formalPartialDeriv_pow_char]

theorem jacobian_taylor_eq_taylor_det [CharP P p] (hu : SpansOverPthPowers p u) (h5 : ∀ x I, coeff I (tay' x) ∈ K')
    (hc : ∀ x, constantCoeff (tay' x) = x) (hu' : ∀ m, tay' (u m) = C (u m : P) + X m)
    (xs : Fin j → K') :
    jacobian (fun m => tay' (xs m)) =
      tay' (Matrix.det (Matrix.of fun a b => (⟨coeff (Finsupp.single b 1) (tay' (xs a)), h5 _ _⟩ : K'))) := by
  rw [RingHom.map_det, jacobian]
  congr 1
  refine Matrix.ext fun a b => ?_
  simp only [Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply]
  exact formalPartialDeriv_taylor (p := p) K' u tay' hu h5 hc hu' b (xs a)

theorem hasConstantNorm_jacobian_of_constantCoeff_ne_zero [CharP P p] (hu : SpansOverPthPowers p u) (h5 : ∀ x I, coeff I (tay' x) ∈ K')
    (hc : ∀ x, constantCoeff (tay' x) = x) (hu' : ∀ m, tay' (u m) = C (u m : P) + X m)
    (hle : ∀ x I, ‖coeff I (tay' x)‖ ≤ ‖(x : P)‖) (xs : Fin j → K')
    (h0 : constantCoeff (jacobian fun m => tay' (xs m)) ≠ 0) : HasConstantNorm (jacobian fun m => tay' (xs m)) := by
  rw [jacobian_taylor_eq_taylor_det (p := p) K' u tay' hu h5 hc hu' xs] at h0 ⊢
  refine ⟨h0, fun I => ?_⟩
  rw [hc]; exact hle _ I
end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {j : ℕ}

theorem constantCoeff_jacobian_subst {w f : Fin j → PolydiscSeries j P} (hw : ∀ m, HasIntegralCoeffs (w m) ∧ constantCoeff (w m) = 0)
    (hf : ∀ m, HasBoundedCoeffs (f m)) :
    constantCoeff (jacobian fun a => subst w (f a)) = constantCoeff (jacobian f) * constantCoeff (jacobian w) := by
  have hA : IsAdmissibleSubst 0 w := fun m => ⟨(hw m).1, by rw [(hw m).2, norm_zero]⟩
  have hcs : ∀ a, subst w (f a) = comp w (f a) := fun a =>
    (comp_eq_subst (fun m => (hw m).2) _).symm
  have hc0 : ∀ g, constantCoeff (comp w g) = constantCoeff g := by
    intro g; rw [constantCoeff_comp]; simp only [(hw _).2]; exact evalTsum_zero g
  simp only [jacobian, hcs]
  rw [RingHom.map_det, RingHom.map_det, RingHom.map_det, ← Matrix.det_mul]
  congr 1
  refine Matrix.ext fun a b => ?_
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.mul_apply,
    formalPartialDeriv_comp hA le_rfl zero_lt_one (hf a) b, map_sum, map_mul, hc0]
end

end Desingularization.FiniteGeneration.FormalPartialDerivatives

end FormalJacobian
