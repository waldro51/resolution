module

public import Desingularization.CompleteValuedFields.DifferenceSystem
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

section LowerTriangularTransition

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents

section
variable {n : ℕ} {K : Type u} [Field K]

def IsLowerTriangular (A : Matrix (Fin n) (Fin n) K) : Prop := ∀ a c, a < c → A a c = 0

lemma blockTriangular_of_isLowerTriangular {A : Matrix (Fin n) (Fin n) K} (h : IsLowerTriangular A) : A.BlockTriangular OrderDual.toDual :=
  fun i j hij => h i j hij

lemma isLowerTriangular_mul {A B : Matrix (Fin n) (Fin n) K} (hA : IsLowerTriangular A) (hB : IsLowerTriangular B) : IsLowerTriangular (A * B) :=
  fun a c hac => (blockTriangular_of_isLowerTriangular hA).mul (blockTriangular_of_isLowerTriangular hB) hac

lemma isLowerTriangular_inv {A : Matrix (Fin n) (Fin n) K} (hA : IsLowerTriangular A) (hd : A.det ≠ 0) : IsLowerTriangular A⁻¹ := by
  haveI := A.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr hd)
  exact fun a c hac => Matrix.blockTriangular_inv_of_blockTriangular (blockTriangular_of_isLowerTriangular hA) hac

lemma mul_diag_of_isLowerTriangular {A B : Matrix (Fin n) (Fin n) K} (hA : IsLowerTriangular A) (hB : IsLowerTriangular B) (a : Fin n) :
    (A * B) a a = A a a * B a a := by
  rw [Matrix.mul_apply, Finset.sum_eq_single a]
  · intro l _ hl
    rcases lt_or_gt_of_ne hl with h | h
    · rw [hB l a h, mul_zero]
    · rw [hA a l h, zero_mul]
  · intro h; exact absurd (Finset.mem_univ a) h

lemma inv_diag_mul_diag_of_isLowerTriangular {A : Matrix (Fin n) (Fin n) K} (hA : IsLowerTriangular A) (hd : A.det ≠ 0) (a : Fin n) :
    A⁻¹ a a * A a a = 1 := by
  rw [← mul_diag_of_isLowerTriangular (isLowerTriangular_inv hA hd) hA, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),
    Matrix.one_apply_eq]

lemma inv_map_of_det_ne_zero {K' : Type u} [Field K'] (f : K →+* K') {A : Matrix (Fin n) (Fin n) K}
    (hd : A.det ≠ 0) : (A.map f)⁻¹ = A⁻¹.map f := by
  apply Matrix.inv_eq_right_inv
  rw [← Matrix.map_mul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),
    Matrix.map_one _ f.map_zero f.map_one]

end

section
open Desingularization.NonarchimedeanAnalysis.Polydisc
variable {p j : ℕ} {P : Type u} [NormedField P] (G : GaussField p j P) (β : Fin j → G.O) {m₀ r : ℕ}
  (M : Matrix (Fin m₀) (Fin m₀) G.E) (b : Fin r → G.E) (s : ℝ)

def HasPowerBoundedTransition {H : Type u} [NormedField H] (S T : G.E →+* H) : Prop :=
  ∀ a c : Fin m₀, ‖(M.map T * (M.map S)⁻¹) a c‖ ≤ s ^ ((a : ℤ) - (c : ℤ))

def IsAdmissiblePair {H : Type u} [NormedField H] (S T : G.E →+* H) : Prop :=
  AgreeOnBase G β S T ∧ (∃ d : ℝ, 0 ≤ d ∧ d < 1 ∧ ∀ x, ‖T x - S x‖ ≤ d * ‖x‖) ∧
    (∀ i, S (b i) = T (b i)) ∧ HasPowerBoundedTransition G M s S T ∧ HasPowerBoundedTransition G M s T S

variable {G β M b s}

lemma isAdmissiblePair_symm {H : Type u} [NormedField H] {S T : G.E →+* H} (h : IsAdmissiblePair G β M b s S T) :
    IsAdmissiblePair G β M b s T S := by
  obtain ⟨⟨hn, hP, hβ⟩, ⟨d, hd0, hd1, hd⟩, hb, h1, h2⟩ := h
  refine ⟨⟨fun x => (hn x).symm, fun c => (hP c).symm, fun m => (hβ m).symm⟩,
    ⟨d, hd0, hd1, fun x => by rw [norm_sub_rev]; exact hd x⟩, fun i => (hb i).symm, h2, h1⟩

lemma hasPowerBoundedTransition_trans {H : Type u} [NormedField H] [IsUltrametricDist H] (hM : M.det ≠ 0) (hs : 0 < s)
    {S T U : G.E →+* H} (h1 : HasPowerBoundedTransition G M s S T) (h2 : HasPowerBoundedTransition G M s T U) : HasPowerBoundedTransition G M s S U := by
  intro a c
  have hT : (M.map T).det ≠ 0 := by
    rw [show (M.map T).det = T M.det from (RingHom.map_det T M).symm]; exact (map_ne_zero T).mpr hM
  have e : M.map U * (M.map S)⁻¹ = (M.map U * (M.map T)⁻¹) * (M.map T * (M.map S)⁻¹) := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (M.map T)⁻¹, Matrix.nonsing_inv_mul _
      (isUnit_iff_ne_zero.mpr hT), Matrix.one_mul]
  rw [e, Matrix.mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun l _ => ?_
  rw [norm_mul]
  calc _ ≤ s ^ ((a : ℤ) - l) * s ^ ((l : ℤ) - c) :=
        mul_le_mul (h2 a l) (h1 l c) (norm_nonneg _) (by positivity)
    _ = s ^ ((a : ℤ) - c) := by rw [← zpow_add₀ hs.ne']; ring_nf

lemma isAdmissiblePair_trans {H : Type u} [NormedField H] [IsUltrametricDist H] (hM : M.det ≠ 0) (hs : 0 < s)
    {S T U : G.E →+* H} (h1 : IsAdmissiblePair G β M b s S T) (h2 : IsAdmissiblePair G β M b s T U) : IsAdmissiblePair G β M b s S U := by
  obtain ⟨⟨hn, hP, hβ⟩, ⟨d, hd0, hd1, hd⟩, hb, n1, n1'⟩ := h1
  obtain ⟨⟨hn', hP', hβ'⟩, ⟨d', hd0', hd1', hd'⟩, hb', n2, n2'⟩ := h2
  refine ⟨⟨fun x => ⟨(hn x).1, (hn' x).2⟩, fun c => (hP c).trans (hP' c),
    fun m => (hβ m).trans (hβ' m)⟩, ⟨max d d', le_max_of_le_left hd0, max_lt hd1 hd1', fun x => ?_⟩,
    fun i => (hb i).trans (hb' i), hasPowerBoundedTransition_trans hM hs n1 n2, hasPowerBoundedTransition_trans hM hs n2' n1'⟩
  have e : U x - S x = (U x - T x) + (T x - S x) := by ring
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · exact (hd' x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  · exact (hd x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

lemma hasPowerBoundedTransition_comp_isometry {H H' : Type u} [NormedField H] [NormedField H'] (σ : H →+* H')
    (hσ : ∀ x, ‖σ x‖ = ‖x‖) (hM : M.det ≠ 0) {S T : G.E →+* H} (h : HasPowerBoundedTransition G M s S T) :
    HasPowerBoundedTransition G M s (σ.comp S) (σ.comp T) := by
  intro a c
  have hS : (M.map S).det ≠ 0 := by
    rw [show (M.map S).det = S M.det from (RingHom.map_det S M).symm]; exact (map_ne_zero S).mpr hM
  have e1 : ∀ R : G.E →+* H, M.map (σ.comp R) = (M.map R).map σ := fun R => by
    rw [Matrix.map_map]; rfl
  rw [e1, e1, inv_map_of_det_ne_zero σ hS, ← Matrix.map_mul, Matrix.map_apply, hσ]
  exact h a c

lemma isAdmissiblePair_comp_isometry {H H' : Type u} [NormedField H] [NormedField H'] (σ : H →+* H')
    (hσ : ∀ x, ‖σ x‖ = ‖x‖) (hM : M.det ≠ 0) {S T : G.E →+* H} (h : IsAdmissiblePair G β M b s S T) :
    IsAdmissiblePair G β M b s (σ.comp S) (σ.comp T) := by
  obtain ⟨⟨hn, hP, hβ⟩, ⟨d, hd0, hd1, hd⟩, hb, n1, n1'⟩ := h
  refine ⟨⟨fun x => ⟨by simp [hσ, (hn x).1], by simp [hσ, (hn x).2]⟩, fun c => by simp [hP c],
    fun m => by simp [hβ m]⟩, ⟨d, hd0, hd1, fun x => ?_⟩, fun i => by simp [hb i],
    hasPowerBoundedTransition_comp_isometry σ hσ hM n1, hasPowerBoundedTransition_comp_isometry σ hσ hM n1'⟩
  simp only [RingHom.comp_apply, ← map_sub, hσ]; exact hd x

lemma matrixDistanceLE_of_isAdmissiblePair {H : Type u} [NormedField H] {S T : G.E →+* H} (h : IsAdmissiblePair G β M b s S T) (hs : 1 ≤ s) :
    MatrixDistanceLE G M S T (s ^ m₀) := by
  have key : ∀ a c : Fin m₀, s ^ ((a : ℤ) - (c : ℤ)) ≤ s ^ m₀ := fun a c => by
    rw [← zpow_natCast]
    exact zpow_le_zpow_right₀ hs (by have := c.2; have := a.2; omega)
  exact ⟨one_le_pow₀ hs, fun a c => ⟨(h.2.2.2.1 a c).trans (key a c), (h.2.2.2.2 a c).trans (key a c)⟩⟩

lemma norm_mul_inv_le_pow_of_isLowerTriangular {H : Type u} [NormedField H] {A B : Matrix (Fin m₀) (Fin m₀) H} (hA : IsLowerTriangular A)
    (hB : IsLowerTriangular B) (hBd : B.det ≠ 0) (hdiag : ∀ a, A a a = B a a) {c : ℝ} (hc : ∀ a c', ‖(A * B⁻¹) a c'‖ ≤ c)
    (hcs : c ≤ s) (hs : 1 ≤ s) : ∀ a c' : Fin m₀, ‖(A * B⁻¹) a c'‖ ≤ s ^ ((a : ℤ) - (c' : ℤ)) := by
  intro a c'
  rcases lt_trichotomy a c' with h | h | h
  · rw [isLowerTriangular_mul hA (isLowerTriangular_inv hB hBd) a c' h, norm_zero]; positivity
  · subst h
    rw [mul_diag_of_isLowerTriangular hA (isLowerTriangular_inv hB hBd), hdiag, mul_comm, inv_diag_mul_diag_of_isLowerTriangular hB hBd, norm_one, sub_self,
      zpow_zero]
  · refine (hc a c').trans (hcs.trans ?_)
    calc s = s ^ (1 : ℤ) := (zpow_one s).symm
      _ ≤ _ := zpow_le_zpow_right₀ hs (by have : (c' : ℕ) < a := h; omega)

variable (k : Type u) [Field k] [Algebra k P]

end

end Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents

end LowerTriangularTransition

section SubfieldAdjoin

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents

def subfieldAdjoin {E H : Type u} [Field E] [Field H] (S : E →+* H) {n : ℕ} (z : Fin n → H) : Subfield H :=
  Subfield.closure (Set.range S ∪ Set.range z)

section
variable {E : Type u} [NontriviallyNormedField E] [CompleteSpace E] [IsUltrametricDist E]
  {H : Type u} [NormedField H] [IsUltrametricDist H] (S : E →+* H) (hS : ∀ x, ‖S x‖ = ‖x‖)
  {n : ℕ} (z : Fin n → H)

include hS

lemma isClosed_and_isIntegral_subfieldAdjoin (hz : ∀ m, @IsIntegral E H _ _ S.toAlgebra (z m)) :
    IsClosed (subfieldAdjoin S z : Set H) ∧ ∀ y ∈ subfieldAdjoin S z, @IsIntegral E H _ _ S.toAlgebra y := by
  letI : Algebra E H := S.toAlgebra
  letI : NormedAlgebra E H :=
    { norm_smul_le := fun r x => by
        rw [Algebra.smul_def, norm_mul]; exact le_of_eq (by rw [RingHom.algebraMap_toAlgebra, hS]) }
  set K := IntermediateField.adjoin E (Set.range z)
  have hK : (K.toSubfield : Set H) = subfieldAdjoin S z := rfl
  have hint : ∀ x ∈ Set.range z, IsIntegral E x := by rintro _ ⟨m, rfl⟩; exact hz m
  haveI : FiniteDimensional E K := IntermediateField.finiteDimensional_adjoin hint
  haveI : Algebra.IsAlgebraic E K := IntermediateField.isAlgebraic_adjoin hint
  letI : NormedSpace E K :=
    { norm_smul_le := fun r x => by
        show ‖((r • x : K) : H)‖ ≤ ‖r‖ * ‖(x : H)‖
        rw [IntermediateField.coe_smul, Algebra.smul_def, norm_mul]
        exact le_of_eq (by rw [RingHom.algebraMap_toAlgebra, hS]) }
  haveI : CompleteSpace K := FiniteDimensional.complete E K
  refine ⟨?_, fun y hy => ?_⟩
  · rw [← hK]
    exact (completeSpace_coe_iff_isComplete.mp (by assumption)).isClosed
  · have := (Algebra.IsAlgebraic.isAlgebraic (R := E) (⟨y, hy⟩ : K)).isIntegral
    exact this.map (IsScalarTower.toAlgHom E K H)

lemma exists_isometric_lift_subfieldAdjoin {Q : Type u} [NormedField Q] [IsAlgClosed Q] (ξ : E →+* Q) (hξ : ∀ x, ‖ξ x‖ = ‖x‖)
    (hz : ∀ m, @IsIntegral E H _ _ S.toAlgebra (z m)) :
    ∃ σ : subfieldAdjoin S z →+* Q, (∀ y, ‖σ y‖ = ‖(y : H)‖) ∧
      ∀ x, σ ⟨S x, Subfield.subset_closure (Or.inl ⟨x, rfl⟩)⟩ = ξ x := by
  letI : Algebra E H := S.toAlgebra
  letI : Algebra E Q := ξ.toAlgebra
  set K := IntermediateField.adjoin E (Set.range z)
  have hint : ∀ x ∈ Set.range z, IsIntegral E x := by rintro _ ⟨m, rfl⟩; exact hz m
  haveI : Algebra.IsAlgebraic E K := IntermediateField.isAlgebraic_adjoin hint
  let σ₀ : K →ₐ[E] Q := IsAlgClosed.lift
  refine ⟨(σ₀ : K →+* Q), fun y => ?_, fun x => ?_⟩
  · let y' : K := ⟨y.1, y.2⟩
    show ‖σ₀ y'‖ = ‖(y' : H)‖
    have hy : IsIntegral E y' := (Algebra.IsAlgebraic.isAlgebraic (R := E) y').isIntegral
    have h1 : minpoly E (σ₀ y') = minpoly E (y' : H) := by
      rw [minpoly.algHom_eq σ₀ σ₀.toRingHom.injective, IntermediateField.minpoly_eq]
    exact norm_eq_of_minpoly_eq (K := E) (fun c => by rw [RingHom.algebraMap_toAlgebra, hS])
      (fun c => by rw [RingHom.algebraMap_toAlgebra, hξ]) _ _
      (hy.map (IsScalarTower.toAlgHom E K H)) h1
  · exact σ₀.commutes x

end

lemma isOrthonormalPBasis_map_isometry {K₁ K₂ : Type u} [NormedField K₁] [NormedField K₂] {p j : ℕ} (e : K₁ ≃+* K₂)
    (he : ∀ x, ‖e x‖ = ‖x‖) {u : Fin j → K₁} (hu : IsOrthonormalPBasis p u) : IsOrthonormalPBasis p fun m => e (u m) := by
  refine ⟨fun x => ?_, fun a J => ?_⟩
  · obtain ⟨a, ha⟩ := hu.1 (e.symm x)
    refine ⟨fun I => e (a I), ?_⟩
    have := congrArg e ha
    rw [e.apply_symm_apply] at this
    rw [this, map_sum]; simp [map_mul, map_prod, map_pow]
  · have h := hu.2 (fun I => e.symm (a I)) J
    have e1 : ∑ I, (∏ m, e (u m) ^ (I m : ℕ)) * a I ^ p =
        e (∑ I, (∏ m, u m ^ (I m : ℕ)) * e.symm (a I) ^ p) := by
      simp [map_sum, map_mul, map_prod, map_pow]
    refine ⟨?_, fun m => by rw [he]; exact h.2 m⟩
    rw [e1, he]
    have := h.1
    rwa [← he (e.symm (a J)), e.apply_symm_apply] at this

end Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents

end SubfieldAdjoin

section CloseIsometricHoms

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents

section
open Desingularization.NonarchimedeanAnalysis.Polydisc
variable {p j : ℕ} {P : Type u} [NormedField P] {G : GaussField p j P} {β : Fin j → G.O} {m₀ r : ℕ}
  {M : Matrix (Fin m₀) (Fin m₀) G.E} {b : Fin r → G.E} {s : ℝ}

lemma isAdmissiblePair_of_comp_isometry {H H' : Type u} [NormedField H] [NormedField H'] (σ : H →+* H')
    (hσ : ∀ x, ‖σ x‖ = ‖x‖) (hM : M.det ≠ 0) {S T : G.E →+* H}
    (h : IsAdmissiblePair G β M b s (σ.comp S) (σ.comp T)) : IsAdmissiblePair G β M b s S T := by
  obtain ⟨⟨hn, hP, hβ⟩, ⟨d, hd0, hd1, hd⟩, hb, n1, n1'⟩ := h
  have nbc : ∀ {S T : G.E →+* H}, HasPowerBoundedTransition G M s (σ.comp S) (σ.comp T) → HasPowerBoundedTransition G M s S T := by
    intro S T h a c
    have hS : (M.map S).det ≠ 0 := by
      rw [show (M.map S).det = S M.det from (RingHom.map_det S M).symm]
      exact (map_ne_zero S).mpr hM
    have e1 : ∀ R : G.E →+* H, M.map (σ.comp R) = (M.map R).map σ := fun R => by
      rw [Matrix.map_map]; rfl
    have := h a c
    rwa [e1, e1, inv_map_of_det_ne_zero σ hS, ← Matrix.map_mul, Matrix.map_apply, hσ] at this
  refine ⟨⟨fun x => ⟨?_, ?_⟩, fun c => σ.injective (hP c), fun m => σ.injective (hβ m)⟩,
    ⟨d, hd0, hd1, fun x => ?_⟩, fun i => σ.injective (hb i), nbc n1, nbc n1'⟩
  · have := (hn x).1; simpa [hσ] using this
  · have := (hn x).2; simpa [hσ] using this
  · have := hd x; simpa [← map_sub, hσ] using this

end

section
open Desingularization.NonarchimedeanAnalysis.Polydisc
variable {p j : ℕ} [Fact p.Prime] {P : Type u} [NormedField P] [IsUltrametricDist P] [CharP P p]
  [PerfectRing P p] {G : GaussField p j P} (β : Fin j → G.O)
  {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q]
  {S : G.E →+* Q} (hS : ∀ x, ‖S x‖ = ‖x‖)
include hS

lemma zero_differenceSystem_of_close (π : G.E) (hπ0 : 0 < ‖π‖) (T : G.E →+* Q) (hT : ∀ x, ‖T x‖ ≤ ‖x‖) {d : ℝ}
    (hd0 : 0 ≤ d) (hd1 : d < 1) (hd : ∀ x, ‖T x - S x‖ ≤ d * ‖x‖)
    (hβ : ∀ i, T (G.ψ (β i)) = S (G.ψ (β i)))
    (hr : ∀ m, ‖T (G.ψ (G.u m)) - S (G.ψ (G.u m))‖ ≤ ‖π‖) :
    (∀ m, ‖(T (G.ψ (G.u m)) - S (G.ψ (G.u m))) / S π‖ ≤ 1) ∧
    ∀ i, evalTsum (fun m => (T (G.ψ (G.u m)) - S (G.ψ (G.u m))) / S π)
      (map S (differenceSystem G β π i)) = 0 := by
  have := charP_field G
  have hSπ : S π ≠ 0 := by rw [← norm_pos_iff, hS]; exact hπ0
  refine ⟨fun m => ?_, fun i => ?_⟩
  · rw [norm_div, hS]; exact (div_le_one hπ0).mpr (hr m)
  obtain ⟨ha, hTe⟩ := exists_eq_taylorPointHom G.norm_coeff_taylor_le hS G.constantCoeff_taylor G.opb G.taylor_coordinate T hT hd0 hd1 hd
  have hpt : (fun m => S π * ((T (G.ψ (G.u m)) - S (G.ψ (G.u m))) / S π)) =
      fun m => T (G.ψ (G.u m)) - S (G.ψ (G.u m)) := by
    funext m; field_simp
  have hz : ∀ m, ‖S π * ((T (G.ψ (G.u m)) - S (G.ψ (G.u m))) / S π)‖ < 1 := by
    intro m; have := congrFun hpt m; rw [this]; exact ha m
  rw [evalTsum_map_differenceSystem β hS π hz i, taylorPointHom_apply, hpt, ← taylorPointHom_apply G.norm_coeff_taylor_le hS ha, ← hTe, hβ, sub_self]

lemma finite_setOf_close_isometric_homs (hFZ : FiniteSeparableCommonZeros.{u}) (hj : HasConstantNorm (jacobian fun m => (β m : MvPowerSeries (Fin j) P)))
    (π : G.E) (hπ0 : 0 < ‖π‖) (hπ1 : ‖π‖ < 1) :
    {T : G.E →+* Q | (∀ x, ‖T x‖ = ‖x‖) ∧ (∃ d : ℝ, 0 ≤ d ∧ d < 1 ∧ ∀ x, ‖T x - S x‖ ≤ d * ‖x‖) ∧
      (∀ i, T (G.ψ (β i)) = S (G.ψ (β i))) ∧
      ∀ m, ‖T (G.ψ (G.u m)) - S (G.ψ (G.u m))‖ ≤ ‖π‖}.Finite := by
  have := charP_field G
  have hSπ : S π ≠ 0 := by rw [← norm_pos_iff, hS]; exact hπ0
  let f : (G.E →+* Q) → Fin j → Q := fun T m => (T (G.ψ (G.u m)) - S (G.ψ (G.u m))) / S π
  refine Set.Finite.of_finite_image (f := f) ((zeros_differenceSystem_finite_and_isSeparable β hS hFZ hj π hπ0 hπ1).1.subset ?_) ?_
  · rintro _ ⟨T, ⟨hT, ⟨d, hd0, hd1, hd⟩, hβ, hr⟩, rfl⟩
    exact zero_differenceSystem_of_close β hS π hπ0 T (fun x => (hT x).le) hd0 hd1 hd hβ hr
  · rintro T ⟨hT, ⟨d, hd0, hd1, hd⟩, -, -⟩ T' ⟨hT', ⟨d', hd0', hd1', hd'⟩, -, -⟩ hf
    have hu : ∀ m, T (G.ψ (G.u m)) = T' (G.ψ (G.u m)) := fun m => by
      have := congrFun hf m
      simp only [f] at this
      rw [div_left_inj' hSπ] at this
      exact sub_left_injective this
    refine eq_of_norm_sub_le_of_eq_on_basis G.opb T T' (fun x => (hT x).le) (le_max_of_le_left hd0) (max_lt hd1 hd1')
      (fun x => ?_) hu
    have e : T x - T' x = (T x - S x) - (T' x - S x) := by ring
    rw [e]
    exact (norm_sub_le_max _ _).trans (max_le ((hd x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (norm_nonneg _))) ((hd' x).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))))

end

end Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents

end CloseIsometricHoms

section ScaledDifference

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents

section
open Desingularization.NonarchimedeanAnalysis.Polydisc
variable {p j : ℕ} [Fact p.Prime] {P : Type u} [NormedField P] [IsUltrametricDist P] [CharP P p]
  [PerfectRing P p] {G : GaussField p j P} (β : Fin j → G.O)
  {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q] [IsAlgClosed Q]

noncomputable def scaledDifference (S T : G.E →+* Q) (π : G.E) : Fin j → Q :=
  fun m => (T (G.ψ (G.u m)) - S (G.ψ (G.u m))) / S π

lemma apply_mem_subfieldAdjoin (S T : G.E →+* Q) (π : G.E) (x : G.E) : S x ∈ subfieldAdjoin S (scaledDifference S T π) :=
  Subfield.subset_closure (Or.inl ⟨x, rfl⟩)

lemma apply_coordinate_eq_add_scaledDifference {S T : G.E →+* Q} {π : G.E} (hSπ : S π ≠ 0) (m : Fin j) :
    T (G.ψ (G.u m)) = S (G.ψ (G.u m)) + S π * scaledDifference S T π m := by
  simp only [scaledDifference]
  field_simp
  ring

lemma isClosed_and_isOrthonormalPBasis_subfieldAdjoin (hFB : OrthoPBasisPreservedBySeparableAdjoin.{u} p) (hFZ : FiniteSeparableCommonZeros.{u})
    (hj : HasConstantNorm (jacobian fun m => (β m : MvPowerSeries (Fin j) P)))
    {S T : G.E →+* Q} (hS : ∀ x, ‖S x‖ = ‖x‖) (hT : ∀ x, ‖T x‖ = ‖x‖) {d : ℝ} (hd0 : 0 ≤ d)
    (hd1 : d < 1) (hd : ∀ x, ‖T x - S x‖ ≤ d * ‖x‖) (hβ : ∀ i, T (G.ψ (β i)) = S (G.ψ (β i)))
    (π : G.E) (hπ0 : 0 < ‖π‖) (hπ1 : ‖π‖ < 1)
    (hr : ∀ m, ‖T (G.ψ (G.u m)) - S (G.ψ (G.u m))‖ ≤ ‖π‖)
    (hmin : ∀ (hTL : ∀ x, T x ∈ subfieldAdjoin S (scaledDifference S T π)) (σ : subfieldAdjoin S (scaledDifference S T π) →+* Q),
      (∀ y, ‖σ y‖ = ‖(y : Q)‖) → (∀ x, σ ⟨S x, apply_mem_subfieldAdjoin S T π x⟩ = S x) →
      (∀ m, ‖σ ⟨T (G.ψ (G.u m)), hTL _⟩ - T (G.ψ (G.u m))‖ < ‖π‖) →
      ∀ m, σ ⟨T (G.ψ (G.u m)), hTL _⟩ = T (G.ψ (G.u m))) :
    ∃ hTL : ∀ x, T x ∈ subfieldAdjoin S (scaledDifference S T π), IsClosed (subfieldAdjoin S (scaledDifference S T π) : Set Q) ∧
      IsOrthonormalPBasis p fun m => (⟨S (G.ψ (G.u m)), apply_mem_subfieldAdjoin S T π _⟩ : subfieldAdjoin S (scaledDifference S T π)) := by
  have := charP_field G
  have hSπ : S π ≠ 0 := by
    rw [← norm_pos_iff, hS]
    exact hπ0
  letI nnf : NontriviallyNormedField G.E :=
    NontriviallyNormedField.ofNormNeOne ⟨π, norm_pos_iff.mp hπ0, hπ1.ne⟩
  letI : Algebra G.E Q := S.toAlgebra
  set z := scaledDifference S T π with hz
  have hzz := zero_differenceSystem_of_close β hS π hπ0 T (fun x => (hT x).le) hd0 hd1 hd hβ hr
  have hsep : ∀ m, @IsSeparable G.E Q _ _ S.toAlgebra (z m) :=
    (zeros_differenceSystem_finite_and_isSeparable β hS hFZ hj π hπ0 hπ1).2 _ hzz.1 hzz.2
  have hint : ∀ m, @IsIntegral G.E Q _ _ S.toAlgebra (z m) := fun m => (hsep m).isIntegral
  obtain ⟨hcl, hintL⟩ := isClosed_and_isIntegral_subfieldAdjoin S hS z hint
  have hTu : ∀ m, T (G.ψ (G.u m)) ∈ subfieldAdjoin S z := fun m => by
    rw [apply_coordinate_eq_add_scaledDifference (T := T) hSπ m]
    exact Subfield.add_mem _ (apply_mem_subfieldAdjoin S T π _)
      (Subfield.mul_mem _ (apply_mem_subfieldAdjoin S T π _) (Subfield.subset_closure (Or.inr ⟨m, rfl⟩)))
  have hTL : ∀ x, T x ∈ subfieldAdjoin S z := fun x =>
    mem_of_isClosed_of_norm_sub_le G.opb T S (fun x => (hT x).le) hd0 hd1 hd (subfieldAdjoin S z) hcl (apply_mem_subfieldAdjoin S T π) hTu x
  refine ⟨hTL, hcl, ?_⟩
  letI : NormedAlgebra G.E Q :=
    { norm_smul_le := fun r x => by
        rw [Algebra.smul_def, norm_mul]
        exact le_of_eq (by rw [RingHom.algebraMap_toAlgebra, hS]) }
  have hg : ∀ g : Q ≃ₐ[G.E] Q, (∀ m, ‖g (z m) - z m‖ < 1) → ∀ m, g (z m) = z m := by
    intro g hgz
    let σ : subfieldAdjoin S z →+* Q := (g : Q →+* Q).comp (subfieldAdjoin S z).subtype
    have hσ : ∀ y, ‖σ y‖ = ‖(y : Q)‖ := fun y =>
      norm_eq_of_minpoly_eq (K := G.E) (fun c => hS c) (fun c => hS c) (y : Q) (g y)
        (hintL y y.2) (minpoly.algEquiv_eq g (y : Q))
    have hσS : ∀ x, σ ⟨S x, apply_mem_subfieldAdjoin S T π x⟩ = S x := fun x => g.commutes x
    have hgS : ∀ x, g (S x) = S x := fun x => g.commutes x
    have hσT : ∀ m, σ ⟨T (G.ψ (G.u m)), hTL _⟩ = S (G.ψ (G.u m)) + S π * g (z m) := fun m => by
      show g (T (G.ψ (G.u m))) = _
      rw [apply_coordinate_eq_add_scaledDifference (T := T) hSπ m, map_add, map_mul, hgS, hgS]
    have key := hmin hTL σ hσ hσS (fun m => by
      rw [hσT, apply_coordinate_eq_add_scaledDifference (T := T) hSπ m]
      have e : S (G.ψ (G.u m)) + S π * g (z m) - (S (G.ψ (G.u m)) + S π * z m) =
        S π * (g (z m) - z m) := by ring
      rw [e, norm_mul, hS]
      calc ‖π‖ * ‖g (z m) - z m‖ < ‖π‖ * 1 := mul_lt_mul_of_pos_left (hgz m) hπ0
        _ = ‖π‖ := mul_one _)
    intro m
    have := key m
    rw [hσT, apply_coordinate_eq_add_scaledDifference (T := T) hSπ m] at this
    have h2 : S π * g (z m) = S π * z m := add_left_cancel this
    exact mul_left_cancel₀ hSπ h2
  have hFB' := hFB G.E Q j j (fun m => G.ψ (G.u m)) z G.opb (fun m => ⟨hsep m, hzz.1 m⟩) hg
  let e : IntermediateField.adjoin G.E (Set.range z) ≃+* subfieldAdjoin S z :=
    { toFun := fun y => ⟨y.1, y.2⟩
      invFun := fun y => ⟨y.1, y.2⟩
      left_inv := fun y => rfl
      right_inv := fun y => rfl
      map_mul' := fun x y => rfl
      map_add' := fun x y => rfl }
  have he : ∀ x, ‖e x‖ = ‖x‖ := fun x => rfl
  have h := isOrthonormalPBasis_map_isometry e he hFB'
  have hfun : (fun m => e (algebraMap G.E (IntermediateField.adjoin G.E (Set.range z)) (G.ψ (G.u m)))) =
      fun m => (⟨S (G.ψ (G.u m)), apply_mem_subfieldAdjoin S T π _⟩ : subfieldAdjoin S z) := by
    funext m
    apply Subtype.ext
    rfl
  rw [hfun] at h
  exact h

end

end Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents

end ScaledDifference
