module

public import Desingularization.LogResolution.OrthonormalFrames.PFiniteValuedFrame
public import Desingularization.LogResolution.SphericallyCompleteFields.ResidueFieldCardinality
public import Desingularization.LogResolution.IsometricExtensions.FormalInverseSubst
public import Desingularization.LogResolution.ContractionFlows.GoodFiberSystems

@[expose] public section

section DerivationAlong

open MvPowerSeries

namespace Desingularization.LogResolution.ArtinSchreierFlows.BaseCoordinateDerivation

section
variable {F Q : Type*} [CommRing F] [CommRing Q]

structure IsDerivationAlong (σ : F →+* Q) (D : F → Q) : Prop where
  add : ∀ x y, D (x + y) = D x + D y
  mul : ∀ x y, D (x * y) = σ x * D y + D x * σ y

variable {σ : F →+* Q} {D : F → Q}

lemma IsDerivationAlong.map_zero (h : IsDerivationAlong σ D) : D 0 = 0 := by
  have := h.add 0 0; rw [add_zero] at this; linear_combination -this

lemma IsDerivationAlong.map_one_eq_zero (h : IsDerivationAlong σ D) : D 1 = 0 := by
  have := h.mul 1 1; rw [mul_one, map_one, one_mul, mul_one] at this; linear_combination -this

lemma IsDerivationAlong.map_sum (h : IsDerivationAlong σ D) {ι : Type*} (s : Finset ι) (f : ι → F) :
    D (∑ i ∈ s, f i) = ∑ i ∈ s, D (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.map_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, h.add, ih]

lemma IsDerivationAlong.map_pow (h : IsDerivationAlong σ D) (x : F) : ∀ n : ℕ, D (x ^ n) = (n : Q) * σ x ^ (n - 1) * D x
  | 0 => by simp [h.map_one_eq_zero]
  | n + 1 => by
    rw [pow_succ, h.mul, IsDerivationAlong.map_pow h x n, _root_.map_pow]
    rcases n with _ | n
    · simp
    · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      rw [pow_succ]; ring

lemma IsDerivationAlong.map_pow_char_eq_zero (p : ℕ) [CharP Q p] (h : IsDerivationAlong σ D) (x : F) : D (x ^ p) = 0 := by
  rw [h.map_pow, CharP.cast_eq_zero, zero_mul, zero_mul]

lemma IsDerivationAlong.map_prod (h : IsDerivationAlong σ D) {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → F) :
    D (∏ i ∈ s, f i) = ∑ i ∈ s, D (f i) * ∏ j ∈ s.erase i, σ (f j) := by
  induction s using Finset.induction_on with
  | empty => simp [h.map_one_eq_zero]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, h.mul, ih, Finset.sum_insert ha, Finset.erase_insert ha, _root_.map_prod,
      Finset.mul_sum, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hia : i ≠ a := fun e => ha (e ▸ hi)
    rw [Finset.erase_insert_of_ne hia.symm, Finset.prod_insert (fun e => ha (Finset.mem_of_mem_erase e))]
    ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def monomialPartialDeriv (u : ι → F) (I : ι → ℕ) (i : ι) : F :=
  (I i : F) * u i ^ (I i - 1) * ∏ m ∈ Finset.univ.erase i, u m ^ I m

lemma IsDerivationAlong.map_monomial (h : IsDerivationAlong σ D) (u : ι → F) (I : ι → ℕ) :
    D (∏ m, u m ^ I m) = ∑ i, σ (monomialPartialDeriv u I i) * D (u i) := by
  rw [h.map_prod]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h.map_pow, monomialPartialDeriv, map_mul, map_mul, _root_.map_prod, map_natCast, _root_.map_pow]
  simp only [_root_.map_pow]
  ring

noncomputable def expansionCoeff (p : ℕ) (u : ι → F) (a : (ι → Fin p) → F) (i : ι) : F :=
  ∑ I, a I ^ p * monomialPartialDeriv u (fun m => (I m : ℕ)) i

lemma IsDerivationAlong.map_eq_sum_expansionCoeff (p : ℕ) [CharP Q p] (h : IsDerivationAlong σ D) (u : ι → F) (a : (ι → Fin p) → F) (x : F)
    (hx : x = ∑ I, (∏ m, u m ^ (I m : ℕ)) * a I ^ p) :
    D x = ∑ i, σ (expansionCoeff p u a i) * D (u i) := by
  rw [hx, h.map_sum]
  simp_rw [h.mul, h.map_pow_char_eq_zero p, mul_zero, zero_add, h.map_monomial, expansionCoeff, _root_.map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun I _ => ?_
  rw [map_mul]; ring

end
end Desingularization.LogResolution.ArtinSchreierFlows.BaseCoordinateDerivation

namespace Desingularization.LogResolution.ArtinSchreierFlows.BaseCoordinateDerivation

section
variable {F : Type*} [Field F] {Q : Type*} [CommRing Q] {τ : Type*}

lemma eq_zero_of_mulVec_eq_zero {r : ℕ} (A : Matrix (Fin r) (Fin r) Q) (hA : IsUnit A.det)
    (v : Fin r → Q) (h : A.mulVec v = 0) : v = 0 := by
  have := congrArg (A⁻¹.mulVec) h
  rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hA, Matrix.one_mulVec,
    Matrix.mulVec_zero] at this

lemma degree_lt_of_add_eq {I J J' : τ →₀ ℕ} (h : J + J' = I) (hJ' : J' ≠ 0) :
    J.degree < I.degree := by
  have h1 : I.degree = J.degree + J'.degree := by rw [← h, map_add]
  have h2 : J'.degree ≠ 0 := fun e => hJ' ((Finsupp.degree_eq_zero_iff J').1 e)
  omega

theorem ringHom_eq_of_det_ne_zero (p : ℕ) [CharP Q p] (σ : F →+* Q) {r : ℕ} (u : Fin r → F)
    (hu : ∀ x, ∃ a : (Fin r → Fin p) → F, x = ∑ I, (∏ m, u m ^ (I m : ℕ)) * a I ^ p)
    (t : Fin r → F) (M : Matrix (Fin r) (Fin r) F) (hM : M.det ≠ 0)
    (hD : ∀ D, IsDerivationAlong σ D → ∀ a, D (t a) = ∑ i, σ (M a i) * D (u i))
    (φ₁ φ₂ : F →+* MvPowerSeries τ Q) (h₁ : ∀ x, constantCoeff (φ₁ x) = σ x)
    (h₂ : ∀ x, constantCoeff (φ₂ x) = σ x) (ht : ∀ a, φ₁ (t a) = φ₂ (t a)) : φ₁ = φ₂ := by
  classical
  have key : ∀ d (I : τ →₀ ℕ), I.degree = d → ∀ x, coeff I (φ₁ x) = coeff I (φ₂ x) := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
    intro I hI x
    by_cases hI0 : I = 0
    · subst hI0; rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, h₁, h₂]
    set D : F → Q := fun x => coeff I (φ₁ x) - coeff I (φ₂ x) with hDdef
    have hDerivationAlong : IsDerivationAlong σ D := by
      refine ⟨fun x y => by simp only [hDdef, map_add]; ring, fun x y => ?_⟩
      simp only [hDdef, map_mul, coeff_mul]
      rw [← Finset.sum_sub_distrib]
      rw [Finset.sum_eq_add_of_mem (0, I) (I, 0) (by simp) (by simp)
        (by intro e; exact hI0 (congrArg Prod.fst e).symm)]
      · simp only [coeff_zero_eq_constantCoeff_apply, h₁, h₂]; ring
      · rintro ⟨J, J'⟩ hc ⟨h1, h2⟩
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hc
        have hJ : J ≠ 0 := by
          rintro rfl; apply h1; simp only [zero_add] at hc; rw [hc]
        have hJ' : J' ≠ 0 := by
          rintro rfl; apply h2; simp only [add_zero] at hc; rw [hc]
        have e1 := ih _ (hI ▸ degree_lt_of_add_eq hc hJ') J rfl x
        have e2 := ih _ (hI ▸ degree_lt_of_add_eq ((add_comm J' J).trans hc) hJ) J' rfl y
        simp only [e1, e2, sub_self]
    have hDt : ∀ a, D (t a) = 0 := fun a => by simp [hDdef, ht a]
    have hU : IsUnit (M.map σ).det := by
      have : (M.map σ).det = σ M.det := by rw [RingHom.map_det]; rfl
      rw [this]; exact (isUnit_iff_ne_zero.2 hM).map σ
    have hv : (M.map σ).mulVec (fun i => D (u i)) = 0 := by
      ext a
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply]
      rw [← hD D hDerivationAlong a, hDt a]
    have hu0 : ∀ i, D (u i) = 0 := fun i => congrFun (eq_zero_of_mulVec_eq_zero _ hU _ hv) i
    obtain ⟨a, ha⟩ := hu x
    have := hDerivationAlong.map_eq_sum_expansionCoeff p u a x ha
    simp only [hu0, mul_zero, Finset.sum_const_zero] at this
    simpa [hDdef, sub_eq_zero] using this
  ext x I
  exact key _ I rfl x

theorem eq_C_constantCoeff_of_forall_exists_pow_eq (p : ℕ) [Fact p.Prime] {A R : Type*} [CommRing A] [CommRing R] [CharP R p]
    (φ : A →+* MvPowerSeries τ R) (x : A) (hx : ∀ N : ℕ, ∃ y, y ^ p ^ N = x) :
    φ x = C (constantCoeff (φ x)) := by
  classical
  have : CharP (MvPowerSeries τ R) p :=
    charP_of_injective_ringHom (f := (C : R →+* MvPowerSeries τ R)) C_injective p
  ext I
  by_cases hI : I = 0
  · subst hI; simp [coeff_zero_eq_constantCoeff_apply]
  rw [coeff_C, if_neg hI]
  obtain ⟨N, hN⟩ : ∃ N, I.degree < p ^ N := ⟨I.degree, Nat.lt_pow_self (Fact.out : p.Prime).one_lt⟩
  obtain ⟨y, rfl⟩ := hx N
  set g := φ y - C (constantCoeff (φ y)) with hgdef
  have hg : constantCoeff g = 0 := by simp [g]
  have : φ (y ^ p ^ N) = C (constantCoeff (φ y) ^ p ^ N) + g ^ p ^ N := by
    rw [map_pow, map_pow, ← add_pow_char_pow]; congr 1; simp [g]
  rw [this, map_add, coeff_C, if_neg hI, zero_add]
  apply coeff_of_lt_order
  refine lt_of_lt_of_le ?_ (le_order_pow_of_constantCoeff_eq_zero _ hg)
  exact_mod_cast hN

end
end Desingularization.LogResolution.ArtinSchreierFlows.BaseCoordinateDerivation

end DerivationAlong

section CoeffFieldEmbeddingSeries

section BaseCoordDerivative

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.BaseCoordinateDerivation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.FiberSystems.VirtualCoordinateFiberSystem

lemma sum_eq_sum_castLE_of_eq_zero {R : Type*} [AddCommMonoid R] {m n : ℕ} (h : m ≤ n) (f : Fin n → R)
    (hf : ∀ c : Fin n, m ≤ (c : ℕ) → f c = 0) : ∑ c, f c = ∑ a : Fin m, f (Fin.castLE h a) := by
  classical
  calc ∑ c, f c = ∑ c ∈ Finset.univ.map (Fin.castLEEmb h), f c := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun c _ hc => hf c ?_).symm
        by_contra hlt
        exact hc (Finset.mem_map.2 ⟨⟨c, by omega⟩, Finset.mem_univ _, Fin.ext (by simp)⟩)
    _ = ∑ a : Fin m, f (Fin.castLE h a) := Finset.sum_map _ _ _

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}

lemma castLE_mem_baseField (Y : DescentLevel p η t (j + 1) hj .flat) (a : Fin (j + 1)) : t (Fin.castLE hj a) ∈ Y.T.B₀ := by
  rw [Y.B₀_eq]
  exact IntermediateField.subset_adjoin _ _ ⟨Fin.castLE hj a, by simpa using a.2, rfl⟩

noncomputable def imageGenerators (Y : DescentLevel p η t (j + 1) hj .flat) (a : Fin (j + 1)) : Y.T.K' :=
  ⟨η (t (Fin.castLE hj a)), Y.T.B₀_le _ (castLE_mem_baseField Y a)⟩

noncomputable def baseCoordDeriv (Y : DescentLevel p η t (j + 1) hj .flat) (l : Fin (j + 1)) (x : Y.T.K') : P :=
  coeff (Finsupp.single l 1) (Y.tay' x)

lemma isDerivationAlong_baseCoordDeriv (Y : DescentLevel p η t (j + 1) hj .flat) (l : Fin (j + 1)) : IsDerivationAlong Y.T.K'.subtype (baseCoordDeriv Y l) := by
  refine ⟨fun x y => by simp [baseCoordDeriv], fun x y => ?_⟩
  rw [baseCoordDeriv, map_mul, coeff_single_one_mul, Y.tay'_c, Y.tay'_c]; rfl

lemma baseCoordDeriv_baseCoords (Y : DescentLevel p η t (j + 1) hj .flat) (l i : Fin (j + 1)) :
    baseCoordDeriv Y l (Y.T.u i) = if i = l then 1 else 0 := by
  rw [baseCoordDeriv, Y.tay'_u, map_add, coeff_C, if_neg (Finsupp.single_ne_zero.2 one_ne_zero), zero_add,
    coeff_X]
  by_cases h : i = l
  · subst h; simp
  · rw [if_neg h, if_neg]; intro e; exact h (Finsupp.single_left_injective one_ne_zero e).symm

lemma coeff_seriesEmbedding_eq_sum_baseCoordDeriv (Y : DescentLevel p η t (j + 1) hj .flat) (a : Fin (j + 1)) (b : Fin n) :
    coeff (Finsupp.single b 1) (Y.T.Φ (t (Fin.castLE hj a))) =
      ∑ i, baseCoordDeriv Y i (imageGenerators Y a) * coeff (Finsupp.single (Sum.inl b) 1) (Y.T.st i) := by
  have h1 : ∀ m : Fin n, HasOrderAtLeast 1 (X (Sum.inl m) : MvPowerSeries (Fin n ⊕ Fin 0) P) := fun m => hasOrderAtLeast_one_X _
  have h2 : ∀ i, HasOrderAtLeast 1 (Y.T.st i) := fun i => hasOrderAtLeast_one_iff.2 (by
    rw [Y.T.st_eq, map_sub, Y.T.constantCoeff_taylor, constantCoeff_C, sub_self])
  have e1 := coeff_single_one_subst h1 (Y.T.Φ (t (Fin.castLE hj a))) (Sum.inl b)
  rw [← Y.T.taylor_map_eq_subst] at e1
  have e2 := Y.tay'_eq (imageGenerators Y a)
  have e3 : Y.T.taylor ⟨η (t (Fin.castLE hj a)), Y.T.L_le _⟩ = Y.T.taylor ⟨(imageGenerators Y a : P), Y.T.le₂ (imageGenerators Y a).2⟩ := rfl
  rw [e3, e2, coeff_single_one_subst h2] at e1
  rw [Finset.sum_eq_single b] at e1
  · rw [coeff_X, if_pos rfl, mul_one] at e1
    rw [← e1]; rfl
  · intro c _ hc
    rw [coeff_X, if_neg, mul_zero]
    intro e; exact hc (Sum.inl_injective (Finsupp.single_left_injective one_ne_zero e)).symm
  · simp

theorem det_baseCoordDeriv_imageGenerators_ne_zero (hVC : VirtualCoordinatesIsFiberSystem k p) (hsep : IsSeparatingBasis k t) (Y : DescentLevel p η t (j + 1) hj .flat) :
    (Matrix.of fun a l => baseCoordDeriv Y l (imageGenerators Y a)).det ≠ 0 := by
  classical
  intro h0
  obtain ⟨y, hy, hyD⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  have het := ((hVC K P n η Y.T.Φ Y.T.vc (Desingularization.LogResolution.AdditivePolynomials.NormResidueFieldCardinal.cardLtResidueField_range Y)).1 t hsep).et
  apply het
  refine Matrix.exists_vecMul_eq_zero_iff.1 ⟨fun c => if h : (c : ℕ) < j + 1 then y ⟨c, h⟩ else 0, ?_, ?_⟩
  · intro e; apply hy; funext a
    have := congrFun e (Fin.castLE hj a)
    simp only [Pi.zero_apply, Fin.val_castLE, a.2, ↓reduceDIte, Fin.eta] at this
    exact this
  · funext b
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply]
    rw [sum_eq_sum_castLE_of_eq_zero hj _ (fun c hc => by rw [dif_neg (by omega), zero_mul])]
    simp only [Fin.val_castLE, Fin.is_lt, dif_pos, Fin.eta, coeff_seriesEmbedding_eq_sum_baseCoordDeriv, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    have := congrFun hyD i
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply] at this
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul, this, zero_mul]
end
end Desingularization.LogResolution.ArtinSchreierFlows.BaseCoordinateDerivation

namespace Desingularization.LogResolution.ArtinSchreierFlows.BaseCoordinateDerivation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.FiberSystems.VirtualCoordinateFiberSystem

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}

noncomputable def derivMatrix (Y : DescentLevel p η t (j + 1) hj .flat) : Matrix (Fin (j + 1)) (Fin (j + 1)) Y.T.K' :=
  Matrix.of fun a i => expansionCoeff p Y.T.u (Classical.choose (Y.T.opb.1 (imageGenerators Y a))) i

lemma apply_imageGenerators_eq_sum_derivMatrix (Y : DescentLevel p η t (j + 1) hj .flat) {Q : Type*} [CommRing Q] [CharP Q p]
    (σ : Y.T.K' →+* Q) (D : Y.T.K' → Q) (hD : IsDerivationAlong σ D) (a : Fin (j + 1)) :
    D (imageGenerators Y a) = ∑ i, σ (derivMatrix Y a i) * D (Y.T.u i) :=
  hD.map_eq_sum_expansionCoeff p Y.T.u _ _ (Classical.choose_spec (Y.T.opb.1 (imageGenerators Y a)))

theorem det_derivMatrix_ne_zero [CharP k p] (hVC : VirtualCoordinatesIsFiberSystem k p) (hsep : IsSeparatingBasis k t) (Y : DescentLevel p η t (j + 1) hj .flat) :
    (derivMatrix Y).det ≠ 0 := by
  classical
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  intro h0
  apply det_baseCoordDeriv_imageGenerators_ne_zero hVC hsep Y
  have e : (Matrix.of fun a l => baseCoordDeriv Y l (imageGenerators Y a)) = (derivMatrix Y).map Y.T.K'.subtype := by
    ext a l
    rw [Matrix.of_apply, apply_imageGenerators_eq_sum_derivMatrix Y _ _ (isDerivationAlong_baseCoordDeriv Y l) a]
    simp only [baseCoordDeriv_baseCoords, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Matrix.map_apply]
  have := RingHom.map_det Y.T.K'.subtype (derivMatrix Y)
  rw [RingHom.mapMatrix_apply, h0, map_zero] at this
  rw [e, ← this]
end
end Desingularization.LogResolution.ArtinSchreierFlows.BaseCoordinateDerivation

end BaseCoordDerivative

section CoeffFieldEmbeddingSeries

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.BaseCoordinateDerivation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.FiberSystems.VirtualCoordinateFiberSystem Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

lemma constantCoeff_subst_of_constantCoeff_eq_zero {α γ : Type} {R : Type*} [CommRing R] [Finite α] {a : α → MvPowerSeries γ R}
    (ha : ∀ i, constantCoeff (a i) = 0) (f : MvPowerSeries α R) :
    constantCoeff (subst a f) = constantCoeff f := by
  have hs : HasSubst a := hasSubst_of_constantCoeff_zero ha
  have h0 : constantCoeff (subst a (f - C (constantCoeff f))) = 0 :=
    constantCoeff_subst_eq_zero hs ha (by simp)
  have e : subst a (f - C (constantCoeff f)) = subst a f - C (constantCoeff f) := by
    rw [← coe_substAlgHom hs, map_sub, coe_substAlgHom, subst_C]
  rw [e, map_sub, constantCoeff_C, sub_eq_zero] at h0
  exact h0

lemma hasBoundedCoeffs_of_norm_coeff_le {E : Type*} [NormedField E] (f : PowerSeries E) {B : ℝ}
    (h : ∀ n, ‖PowerSeries.coeff n f‖ ≤ B) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f := by
  refine ⟨B, fun I => ?_⟩
  have : I = Finsupp.single () (I ()) := Finsupp.ext fun u => by cases u; simp
  rw [this]; exact h _

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : DescentLevel p η t (j + 1) hj .flat} {W : LineFlow Y} (Z : FlowStartData W)

lemma embedding_ambientField_mem_imageAmbientField (x : Y.T.KK) : Z.E.i (x : P) ∈ Z.N₀ := by
  rw [Z.N₀_eq]; exact Subfield.mem_map.2 ⟨x, x.2, rfl⟩

lemma embedding_coeffField_mem_imageAmbientField (x : Y.T.K') : Z.E.i (x : P) ∈ Z.N₀ := embedding_ambientField_mem_imageAmbientField Z ⟨x, Y.T.le₂ x.2⟩

lemma imageAmbientField_le_ambientField : Z.N₀ ≤ Z.N := fun c hc => by
  have h1 := Z.Z.mem ⟨PowerSeries.C ⟨c, hc⟩, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _⟩
  rwa [Z.Z.cst ⟨c, hc⟩ _ rfl] at h1

noncomputable def kappaBoundedSeries (x : Y.T.K') : {f : PowerSeries Z.N₀ // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} :=
  ⟨PowerSeries.mk fun m => ⟨(-1) ^ m * Z.E.i ((PowerSeries.coeff m (W.ψ x) : Y.T.K') : P),
    Z.N₀.mul_mem (Z.N₀.pow_mem (Z.N₀.neg_mem Z.N₀.one_mem) _) (embedding_coeffField_mem_imageAmbientField Z _)⟩,
    hasBoundedCoeffs_of_norm_coeff_le _ (B := ‖x‖) fun m => by
      rw [PowerSeries.coeff_mk]
      show ‖(-1) ^ m * Z.E.i ((PowerSeries.coeff m (W.ψ x) : Y.T.K') : P)‖ ≤ ‖x‖
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Z.E.iso]
      exact W.le x m⟩

lemma coeffFieldEmbedding_eq_eval_kappaBoundedSeries (x : Y.T.K') : Z.κ x = Z.Z.ζ (kappaBoundedSeries Z x) :=
  Z.κ_eq x _ fun m => by simp [kappaBoundedSeries]

lemma coeffFieldEmbedding_mem_ambientField (x : Y.T.K') : Z.κ x ∈ Z.N := by rw [coeffFieldEmbedding_eq_eval_kappaBoundedSeries]; exact Z.Z.mem _

lemma coeffFieldEmbedding_eq_embedding_of_flowHom_eq_C (x : Y.T.K') (hx : W.ψ x = PowerSeries.C x) : Z.κ x = Z.E.i (x : P) := by
  rw [Z.κ_eq x ⟨PowerSeries.C ⟨Z.E.i (x : P), embedding_coeffField_mem_imageAmbientField Z x⟩, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _⟩]
  · exact Z.Z.cst ⟨Z.E.i (x : P), embedding_coeffField_mem_imageAmbientField Z x⟩ ⟨PowerSeries.C ⟨Z.E.i (x : P), embedding_coeffField_mem_imageAmbientField Z x⟩, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _⟩ rfl
  · intro m
    rw [hx, PowerSeries.coeff_C, PowerSeries.coeff_C]
    split_ifs with h
    · subst h; simp
    · simp
end
end Desingularization.LogResolution.ArtinSchreierFlows.BaseCoordinateDerivation

namespace Desingularization.LogResolution.ArtinSchreierFlows.BaseCoordinateDerivation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.FiberSystems.VirtualCoordinateFiberSystem Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : DescentLevel p η t (j + 1) hj .flat} {W : LineFlow Y} (Z : FlowStartData W)

lemma coeffFieldEmbedding_eq_sub_slope_mul_of_eq_lastCoord (x : Y.T.K') (hx : (x : P) = η (lastCoord t hj)) :
    Z.κ x = Z.E.i (x : P) - Z.E.i (W.lam : P) * (Z.b₀ : Z.E.Q) := by
  have hmv := W.mv x hx
  set a : Z.N₀ := ⟨Z.E.i (x : P), embedding_coeffField_mem_imageAmbientField Z x⟩ with ha
  set c : Z.N₀ := ⟨-Z.E.i (W.lam : P), Z.N₀.neg_mem (embedding_coeffField_mem_imageAmbientField Z _)⟩ with hc
  let fa : {f : PowerSeries Z.N₀ // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} := ⟨PowerSeries.C a, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _⟩
  let fc : {f : PowerSeries Z.N₀ // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} := ⟨PowerSeries.C c, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _⟩
  let fX : {f : PowerSeries Z.N₀ // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} := ⟨PowerSeries.X, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X ()⟩
  let fcX : {f : PowerSeries Z.N₀ // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} :=
    ⟨PowerSeries.C c * PowerSeries.X, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul fc.2 fX.2⟩
  let f : {f : PowerSeries Z.N₀ // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} :=
    ⟨PowerSeries.C a + PowerSeries.C c * PowerSeries.X, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_add fa.2 fcX.2⟩
  have e1 : Z.κ x = Z.Z.ζ f := by
    refine Z.κ_eq x f fun m => ?_
    rw [hmv]
    rcases m with _ | _ | m <;>
      simp [f, a, c, PowerSeries.coeff_C, PowerSeries.coeff_X, PowerSeries.coeff_C_mul]
  rw [e1, Z.Z.add fa fcX f rfl, Z.Z.mul fc fX fcX rfl, Z.Z.cst a fa rfl, Z.Z.cst c fc rfl,
    Z.b₀_eq fX rfl]
  simp only [a, c]; ring

lemma subst_taylor_eq_subst_map_seriesEmbedding {m : ℕ} (l : Fin n ⊕ Fin 1 → MvPowerSeries (Fin m) Z.E.Q)
    (hl : ∀ a, constantCoeff (l a) = 0) (h : K) (x : Z.N) (hx : (x : Z.E.Q) = Z.E.i (η h)) :
    subst l (Z.taylor x) = subst (fun b => l (Sum.inl b)) (map (Z.E.i : P →+* Z.E.Q) (Y.T.Φ h)) := by
  have hB : HasSubst (fun b : Fin n => (X (Sum.inl b) : MvPowerSeries (Fin n ⊕ Fin 0) P)) :=
    hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X _
  have hB' : HasSubst (fun b : Fin n => (X (Sum.inl b) : MvPowerSeries (Fin n ⊕ Fin 0) Z.E.Q)) :=
    hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X _
  have hC : HasSubst (fun b : Fin n => (X (Sum.inl b) : MvPowerSeries (Fin n ⊕ Fin 1) Z.E.Q)) :=
    hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X _
  have hA : HasSubst (Sum.elim (fun b : Fin n => (X (Sum.inl b) : MvPowerSeries (Fin n ⊕ Fin 1) Z.E.Q))
      Fin.elim0) :=
    hasSubst_of_constantCoeff_zero fun a => by
      cases a with
      | inl b => simp
      | inr b => exact b.elim0
  have hL : HasSubst l := hasSubst_of_constantCoeff_zero hl
  rw [Z.tay₀ ⟨η h, Y.T.L_le h⟩ x hx, Y.T.taylor_map_eq_subst h, map_subst hB]
  simp only [map_X]
  rw [subst_comp_subst_apply hB' hA]
  have e : (fun b : Fin n => subst (Sum.elim (fun b : Fin n =>
      (X (Sum.inl b) : MvPowerSeries (Fin n ⊕ Fin 1) Z.E.Q)) Fin.elim0)
      (X (Sum.inl b) : MvPowerSeries (Fin n ⊕ Fin 0) Z.E.Q)) = fun b => X (Sum.inl b) :=
    funext fun b => by rw [subst_X hA]; rfl
  rw [e, subst_comp_subst_apply hC hL]
  congr 1; funext b; rw [subst_X hL]
end
end Desingularization.LogResolution.ArtinSchreierFlows.BaseCoordinateDerivation

end CoeffFieldEmbeddingSeries

end CoeffFieldEmbeddingSeries

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.FiberSystems.VirtualCoordinateFiberSystem Desingularization.LogResolution.ArtinSchreierFlows.BaseCoordinateDerivation

theorem existsLiftOfCentred {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hCL : ContractionDisplacementIntegral k p) (hVC : VirtualCoordinatesIsFiberSystem k p) : ExistsLiftOfCentred k p := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hη hF hsj Y hsF heF hkap W Z m Ψ hΨ
  have hsepK : IsSeparatingBasis k t := Desingularization.LogResolution.FrameConstructions.PFiniteValuedField.isSeparatingBasis hF
  classical
  have hQp : CharP Z.E.Q p := charP_of_injective_algebraMap (algebraMap k Z.E.Q).injective p
  have hfib := (hVC K P n η Y.T.Φ Y.T.vc (Desingularization.LogResolution.AdditivePolynomials.NormResidueFieldCardinal.cardLtResidueField_range Y)).1 t hsepK
  have hΨb : IsContractingPolydisc (⊥ : IntermediateField k K) (Z.E.i.comp η) Ψ :=
    ⟨hΨ.const, hΨ.contr, fun b hb => hΨ.cst b ((bot_le : (⊥ : IntermediateField k K) ≤ baseSubfield k t j) hb)⟩
  obtain ⟨τ, hτ0, hτ⟩ := hfib.univ Z.E.Q Z.E.i Z.E.iso (Fin m) Ψ hΨb
  set s0 := lastCoord t hj with hs0
  set lamQ : Z.E.Q := Z.E.i (W.lam : P) with hlamQ
  set dsp : MvPowerSeries (Fin m) Z.E.Q := lamQ⁻¹ • (Ψ s0 - C (Z.E.i (η s0))) with hdsp
  set l : Fin n ⊕ Fin 1 → MvPowerSeries (Fin m) Z.E.Q := Sum.elim τ fun _ => dsp with hl
  have hc0 : ∀ h, constantCoeff (Ψ h) = Z.E.i (η h) := fun h => hΨ.const h
  have hdsp0 : constantCoeff dsp = 0 := by
    rw [hdsp, smul_eq_C_mul, map_mul, map_sub, hc0]; simp
  have hl0 : ∀ a, constantCoeff (l a) = 0 := by
    rintro (b | b)
    · exact (hτ0 b).2
    · exact hdsp0
  have hL : HasSubst l := hasSubst_of_constantCoeff_zero hl0
  have hsM : s0 ∈ Y.S.M := Y.S.base_mem ⟨Fin.castLE hj (Fin.last j), by simp⟩
  have hint : CoeffNormLeOne dsp := by
    have hctr : IsContractingPolydisc ((baseSubfield k t j).comap Y.S.M.val) ((Z.E.i.comp η).comp Y.S.M.val)
        (Ψ.comp Y.S.M.val) :=
      ⟨fun h => hΨ.const h, fun h I => hΨ.contr h I,
        fun b hb => hΨ.cst b hb⟩
    have := hCL K P v G η n t s e' j hj hη hF hsj Y hsF heF hkap W Z.E (Fin m) (Ψ.comp Y.S.M.val) ⟨s0, hsM⟩ rfl hctr
    have e : normalizedDisplacement (Ψ.comp Y.S.M.val) ⟨s0, hsM⟩ (Z.E.i (W.lam : P)) = dsp := by
      simp only [normalizedDisplacement, AlgHom.comp_apply, IntermediateField.val_mk]
      rw [hc0]
    rwa [e] at this
  have hP2 : ∀ (h : K) (x : Z.N), (x : Z.E.Q) = Z.E.i (η h) → subst l (Z.taylor x) = Ψ h := by
    intro h x hx
    rw [subst_taylor_eq_subst_map_seriesEmbedding Z l hl0 h x hx, hτ h]; rfl
  refine ⟨l, fun a => ?_, hP2, ?_, fun a => rfl⟩
  · rcases a with b | b
    · exact hτ0 b
    · exact ⟨hint, hdsp0⟩
  let R : Z.N →+* MvPowerSeries (Fin m) Z.E.Q := (substAlgHom hL).toRingHom.comp Z.taylor
  have hR : ∀ x, R x = subst l (Z.taylor x) := fun x => by
    simp only [R, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom]
  have hRc : ∀ x, constantCoeff (R x) = x := fun x => by rw [hR, constantCoeff_subst_of_constantCoeff_eq_zero hl0, Z.constantCoeff_taylor]
  let κN : Y.T.K' →+* Z.N := Z.κ.codRestrict Z.N (coeffFieldEmbedding_mem_ambientField Z)
  have hκN : ∀ g, (κN g : Z.E.Q) = Z.κ g := fun g => rfl
  have hlam0 : lamQ ≠ 0 := by
    intro h0
    have h1 := Z.E.iso (W.lam : P)
    rw [← hlamQ, h0, norm_zero] at h1
    exact W.lam_mem.2 (Subtype.ext (norm_eq_zero.1 h1.symm))
  have hRlam : ∀ c : Z.N, (c : Z.E.Q) = lamQ → R c = C lamQ := by
    intro c hc
    have hroot : ∀ N : ℕ, ∃ y ∈ Y.T.P₀, y ^ p ^ N = (W.lam : P) := by
      intro N
      induction N with
      | zero => exact ⟨_, W.lam_mem.1, by simp⟩
      | succ N ih =>
        obtain ⟨y, hy, hyN⟩ := ih
        obtain ⟨z, hz, hzp⟩ := Y.T.P₀_perf y hy
        exact ⟨z, hz, by rw [pow_succ', pow_mul, hzp, hyN]⟩
    rw [eq_C_constantCoeff_of_forall_exists_pow_eq p R c (fun N => ?_), hRc, hc]
    obtain ⟨y, hy, hyN⟩ := hroot N
    refine ⟨⟨Z.E.i y, imageAmbientField_le_ambientField Z (embedding_ambientField_mem_imageAmbientField Z ⟨y, Y.T.le₂ (Y.T.le₁ hy)⟩)⟩, Subtype.ext ?_⟩
    rw [SubmonoidClass.coe_pow]
    show Z.E.i y ^ p ^ N = (c : Z.E.Q)
    rw [← map_pow, hyN, hc]
  have hRb : R Z.b₀ = C (Z.b₀ : Z.E.Q) + dsp := by
    rw [hR, ← Z.ε_eq.2 0, Z.taylor_ambientCoords, ← coe_substAlgHom hL, map_add, coe_substAlgHom, subst_C,
      subst_X hL]
    rfl
  have ht : ∀ a, (R.comp κN) (imageGenerators Y a) =
      ((C : Z.E.Q →+* MvPowerSeries (Fin m) Z.E.Q).comp Z.κ) (imageGenerators Y a) := by
    intro a
    simp only [RingHom.comp_apply]
    by_cases ha : (a : ℕ) < j
    · have hB : t (Fin.castLE hj a) ∈ baseSubfield k t j :=
        IntermediateField.subset_adjoin _ _ ⟨Fin.castLE hj a, by simpa using ha, rfl⟩
      have hk := coeffFieldEmbedding_eq_embedding_of_flowHom_eq_C Z (imageGenerators Y a) (W.apply_eq_C_of_base (imageGenerators Y a) _ hB rfl)
      rw [hR, hP2 (t (Fin.castLE hj a)) (κN (imageGenerators Y a)) (by rw [hκN, hk]; rfl), hΨ.cst _ hB, hk]
      rfl
    · have hal : a = Fin.last j := Fin.ext (by simp; omega)
      subst hal
      have hk := coeffFieldEmbedding_eq_sub_slope_mul_of_eq_lastCoord Z (imageGenerators Y (Fin.last j)) rfl
      have htt : ((imageGenerators Y (Fin.last j) : Y.T.K') : P) = η s0 := rfl
      rw [htt] at hk
      set e : Z.N := ⟨Z.E.i (η s0), imageAmbientField_le_ambientField Z (embedding_ambientField_mem_imageAmbientField Z ⟨η s0, Y.T.L_le s0⟩)⟩ with he
      set c : Z.N := ⟨lamQ, imageAmbientField_le_ambientField Z (embedding_coeffField_mem_imageAmbientField Z W.lam)⟩ with hc
      have hsplit : κN (imageGenerators Y (Fin.last j)) = e - c * Z.b₀ := Subtype.ext (by rw [hκN, hk]; rfl)
      rw [hsplit, map_sub, map_mul, hR e, hP2 s0 e rfl, hRlam c rfl, hRb, hk, hdsp, smul_eq_C_mul]
      have hinv : (C lamQ : MvPowerSeries (Fin m) Z.E.Q) * C lamQ⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hlam0, map_one]
      rw [map_sub (C : Z.E.Q →+* MvPowerSeries (Fin m) Z.E.Q), map_mul C]
      linear_combination (-(Ψ s0 - C (Z.E.i (η s0)))) * hinv
  have key := ringHom_eq_of_det_ne_zero p Z.κ Y.T.u Y.T.opb.1 (imageGenerators Y) (derivMatrix Y) (det_derivMatrix_ne_zero hVC hsepK Y)
    (fun D hD a => apply_imageGenerators_eq_sum_derivMatrix Y Z.κ D hD a) (R.comp κN) ((C : Z.E.Q →+* _).comp Z.κ)
    (fun x => hRc _) (fun x => by simp) ht
  intro g x hx
  have hxe : x = κN g := Subtype.ext hx
  rw [← hR, hxe]
  have := congrArg (fun φ : Y.T.K' →+* MvPowerSeries (Fin m) Z.E.Q => φ g) key
  simpa [hκN] using this
end Desingularization.LogResolution.ArtinSchreierFlows
