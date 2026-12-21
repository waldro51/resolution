import Desingularization.LogResolution.OrthonormalPBasis.SectionMatrix

section MultiplicativityDefect

open MvPolynomial Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.AdditiveSplitting

section
variable {κ : Type u} [Field κ] {m : ℕ}

noncomputable def multiplicativityDefect {R : Type u} [CommRing R] [Algebra κ R] (g g' : Matrix (Fin m) (Fin m) R)
    (P : MvPolynomial (Fin m × Fin m) κ) : R :=
  aeval (entries (g * g')) P - aeval (entries g) P - aeval (entries g') P

theorem map_multiplicativityDefect {B R : Type u} [CommRing B] [Algebra κ B] [CommRing R] [Algebra κ R]
    (φ : B →ₐ[κ] R) (g g' : Matrix (Fin m) (Fin m) B) (P : MvPolynomial (Fin m × Fin m) κ) :
    φ (multiplicativityDefect g g' P) = multiplicativityDefect (g.map φ) (g'.map φ) P := by
  simp only [multiplicativityDefect, map_sub, ← aeval_entries_map, Matrix.map_mul]

theorem multiplicativityDefect_one_eq_zero {R : Type u} [CommRing R] [Algebra κ R] (P : MvPolynomial (Fin m × Fin m) κ)
    (h : aeval (entries (1 : Matrix (Fin m) (Fin m) R)) P = 0) : multiplicativityDefect (1 : Matrix (Fin m) (Fin m) R) 1 P = 0 := by
  simp [multiplicativityDefect, h]

theorem constantCoeff_eq_aeval_zero {σ : Type} (P : MvPolynomial σ κ) :
    constantCoeff P = aeval (0 : σ → κ) P := by
  have h : eval (0 : σ → κ) P = constantCoeff P := by rw [eval_zero]
  rw [← h, ← coe_aeval_eq_eval]; rfl

variable {p : ℕ} {n : ℕ} (T : UnipotentCoordinateTower κ m (1 + n)) {r e' : ℕ} (T₁ : UnipotentCoordinateTower κ m (r + e'))
  (hsub : ∀ (R : Type u) [CommRing R] [Algebra κ R] (g : Matrix (Fin m) (Fin m) R),
    g ∈ T₁.points R ↔ g ∈ T.points R ∧ aeval (entries g) (T.ξ (firstIndex n)) = 0)
  (hch : ∀ l, T₁.IsCharacter (T₁.ξ (Fin.castAdd e' l)))
  (c : MvPolynomial (Fin m × Fin m) κ) (hc : T.IsCharacter c) (d : Fin r → ℕ) (α : Fin r → ℕ → κ)
  (hc1 : ∀ (R : Type u) [CommRing R] [Algebra κ R], ∀ g ∈ T₁.points R,
    aeval (entries g) c = evalAdditivePolynomial p d α fun l => aeval (entries g) (T₁.ξ (Fin.castAdd e' l)))

noncomputable def subTowerCoordinates (l : Fin r) : MvPolynomial (Fin m × Fin m) κ :=
  aeval (entries (genericNormalizedMatrix T)) (T₁.ξ (Fin.castAdd e' l))

theorem aeval_entries_subTowerCoordinates {R : Type u} [CommRing R] [Algebra κ R] (g : Matrix (Fin m) (Fin m) R) (l : Fin r) :
    aeval (entries g) (subTowerCoordinates T T₁ l) = aeval (entries (normalizedMatrix T g)) (T₁.ξ (Fin.castAdd e' l)) := aeval_entries_aeval_genericNormalizedMatrix T g _

include hsub hc hc1 in
theorem aeval_entries_eq_charOnSection_add_evalAdditivePolynomial {R : Type u} [CommRing R] [Algebra κ R] {g : Matrix (Fin m) (Fin m) R} (hg : g ∈ T.points R) :
    aeval (entries g) c = Polynomial.aeval (aeval (entries g) (T.ξ (firstIndex n))) (charOnSection T c) +
      evalAdditivePolynomial p d α (fun l => aeval (entries g) (subTowerCoordinates T T₁ l)) := by
  have hm := normalizedMatrix_mem_points_and_coord_eq_zero T hg
  have h1 : normalizedMatrix T g ∈ T₁.points R := (hsub R _).2 hm
  conv_lhs => rw [eq_sectionMatrix_mul_normalizedMatrix T g]
  rw [hc R _ (sectionMatrix_mem_points T _) _ hm.1, aeval_entries_sectionMatrix_eq_charOnSection, hc1 R _ h1]
  simp only [aeval_entries_subTowerCoordinates]

include hsub hc hc1 in
theorem evalAdditivePolynomial_multiplicativityDefect (hp : p.Prime) [CharP κ p] {R : Type u} [CommRing R] [Algebra κ R]
    {g g' : Matrix (Fin m) (Fin m) R} (hg : g ∈ T.points R) (hg' : g' ∈ T.points R) :
    evalAdditivePolynomial p d α (fun l => multiplicativityDefect g g' (subTowerCoordinates T T₁ l)) =
      Polynomial.aeval (aeval (entries g) (T.ξ (firstIndex n))) (charOnSection T c) +
        Polynomial.aeval (aeval (entries g') (T.ξ (firstIndex n))) (charOnSection T c) -
        Polynomial.aeval (aeval (entries g) (T.ξ (firstIndex n)) + aeval (entries g') (T.ξ (firstIndex n))) (charOnSection T c) := by
  have hf : (fun l => multiplicativityDefect g g' (subTowerCoordinates T T₁ l)) = (fun l => aeval (entries (g * g')) (subTowerCoordinates T T₁ l)) -
      (fun l => aeval (entries g) (subTowerCoordinates T T₁ l)) - (fun l => aeval (entries g') (subTowerCoordinates T T₁ l)) := rfl
  rw [hf, evalAdditivePolynomial_sub hp, evalAdditivePolynomial_sub hp]
  have a1 := aeval_entries_eq_charOnSection_add_evalAdditivePolynomial T T₁ hsub c hc d α hc1 (mul_mem T hg hg')
  have a2 := aeval_entries_eq_charOnSection_add_evalAdditivePolynomial T T₁ hsub c hc d α hc1 hg
  have a3 := aeval_entries_eq_charOnSection_add_evalAdditivePolynomial T T₁ hsub c hc d α hc1 hg'
  have a4 := hc R g hg g' hg'
  rw [coord_firstIndex_mul T hg hg'] at a1
  linear_combination a2 + a3 + a4 - a1

end

section
variable {κ : Type u} [Field κ] {m : ℕ}
variable {p : ℕ} {n : ℕ} (T : UnipotentCoordinateTower κ m (1 + n)) {r e' : ℕ} (T₁ : UnipotentCoordinateTower κ m (r + e'))
  (hsub : ∀ (R : Type u) [CommRing R] [Algebra κ R] (g : Matrix (Fin m) (Fin m) R),
    g ∈ T₁.points R ↔ g ∈ T.points R ∧ aeval (entries g) (T.ξ (firstIndex n)) = 0)
  (hch : ∀ l, T₁.IsCharacter (T₁.ξ (Fin.castAdd e' l)))
  (c : MvPolynomial (Fin m × Fin m) κ) (hc : T.IsCharacter c) (d : Fin r → ℕ) (α : Fin r → ℕ → κ)
  (hc1 : ∀ (R : Type u) [CommRing R] [Algebra κ R], ∀ g ∈ T₁.points R,
    aeval (entries g) c = evalAdditivePolynomial p d α fun l => aeval (entries g) (T₁.ξ (Fin.castAdd e' l)))

include hsub hc hc1 in
theorem multiplicativityDefect_generic_eq_sectionMatrix (hp : p.Prime) [CharP κ p] (hPA : PolyMapToAnisotropicKernelEqZero.{u} p) (han : IsAnisotropicPrincipalPart p d α) (l : Fin r) :
    multiplicativityDefect (T.S.map (aeval fun i => (X (Sum.inl i) : MvPolynomial (Fin (1 + n) ⊕ Fin (1 + n)) κ)))
      (T.S.map (aeval fun i => (X (Sum.inr i) : MvPolynomial (Fin (1 + n) ⊕ Fin (1 + n)) κ)))
      (subTowerCoordinates T T₁ l) =
    multiplicativityDefect (sectionMatrix T (X (Sum.inl (firstIndex n)) : MvPolynomial (Fin (1 + n) ⊕ Fin (1 + n)) κ))
      (sectionMatrix T (X (Sum.inr (firstIndex n)) : MvPolynomial (Fin (1 + n) ⊕ Fin (1 + n)) κ)) (subTowerCoordinates T T₁ l) := by
  have hD := hPA κ r d α han (Fin (1 + n) ⊕ Fin (1 + n))
    (fun l => multiplicativityDefect (T.S.map (aeval fun i => (X (Sum.inl i) : MvPolynomial (Fin (1 + n) ⊕ Fin (1 + n)) κ)))
      (T.S.map (aeval fun i => (X (Sum.inr i) : MvPolynomial (Fin (1 + n) ⊕ Fin (1 + n)) κ)))
      (subTowerCoordinates T T₁ l) -
    multiplicativityDefect (sectionMatrix T (X (Sum.inl (firstIndex n)) : MvPolynomial (Fin (1 + n) ⊕ Fin (1 + n)) κ))
      (sectionMatrix T (X (Sum.inr (firstIndex n)) : MvPolynomial (Fin (1 + n) ⊕ Fin (1 + n)) κ)) (subTowerCoordinates T T₁ l)) ?_ ?_
  · exact sub_eq_zero.mp (congrFun hD l)
  · rw [show ∀ (a b : Fin r → MvPolynomial (Fin (1 + n) ⊕ Fin (1 + n)) κ),
        (fun l => a l - b l) = a - b from fun _ _ => rfl, evalAdditivePolynomial_sub hp,
      evalAdditivePolynomial_multiplicativityDefect T T₁ hsub c hc d α hc1 hp (matrix_map_aeval_mem_points T _) (matrix_map_aeval_mem_points T _),
      evalAdditivePolynomial_multiplicativityDefect T T₁ hsub c hc d α hc1 hp (sectionMatrix_mem_points T _) (sectionMatrix_mem_points T _)]
    simp only [aeval_entries_matrix_map_aeval_coord, coord_firstIndex_sectionMatrix, sub_self]
  · intro l
    rw [constantCoeff_eq_aeval_zero, map_sub, map_multiplicativityDefect, map_multiplicativityDefect, map_map_aeval, map_map_aeval, sectionMatrix_map,
      sectionMatrix_map]
    simp only [aeval_X, Pi.zero_apply]
    rw [sectionMatrix_zero, show (aeval fun _ : Fin (1 + n) => (0 : κ)) = aeval (0 : Fin (1 + n) → κ) from rfl,
      matrix_map_aeval_zero T κ, sub_self]

include hsub hc hc1 in
theorem multiplicativityDefect_eq_sectionMatrix (hp : p.Prime) [CharP κ p] (hPA : PolyMapToAnisotropicKernelEqZero.{u} p) (han : IsAnisotropicPrincipalPart p d α) {R : Type u}
    [CommRing R] [Algebra κ R] {g g' : Matrix (Fin m) (Fin m) R} (hg : g ∈ T.points R)
    (hg' : g' ∈ T.points R) (l : Fin r) :
    multiplicativityDefect g g' (subTowerCoordinates T T₁ l) = multiplicativityDefect (sectionMatrix T (aeval (entries g) (T.ξ (firstIndex n)))) (sectionMatrix T (aeval (entries g') (T.ξ (firstIndex n))))
      (subTowerCoordinates T T₁ l) := by
  have h := congrArg (aeval (Sum.elim (fun i => aeval (entries g) (T.ξ i)) (fun i => aeval (entries g') (T.ξ i))))
    (multiplicativityDefect_generic_eq_sectionMatrix T T₁ hsub c hc d α hc1 hp hPA han l)
  rw [map_multiplicativityDefect, map_multiplicativityDefect, map_map_aeval, map_map_aeval, sectionMatrix_map, sectionMatrix_map] at h
  simp only [aeval_X, Sum.elim_inl, Sum.elim_inr] at h
  rw [← eq_matrix_map_aeval_coord_of_mem_points T hg, ← eq_matrix_map_aeval_coord_of_mem_points T hg'] at h
  exact h

include hsub hch hc hc1 in
theorem exists_multiplicativityDefect_sectionMatrix_eq (hp : p.Prime) [CharP κ p] (hCL : CoboundaryOfAnisotropicImageCoboundary.{u} p) (han : IsAnisotropicPrincipalPart p d α) :
    ∃ e : Fin r → Polynomial κ, (∀ l, (e l).coeff 0 = 0) ∧ ∀ l,
      multiplicativityDefect (sectionMatrix T (X 0 : MvPolynomial (Fin 2) κ)) (sectionMatrix T (X 1 : MvPolynomial (Fin 2) κ)) (subTowerCoordinates T T₁ l) =
        Polynomial.aeval (X 0 + X 1 : MvPolynomial (Fin 2) κ) (e l) -
          Polynomial.aeval (X 0 : MvPolynomial (Fin 2) κ) (e l) -
          Polynomial.aeval (X 1 : MvPolynomial (Fin 2) κ) (e l) := by
  have h1 : evalAdditivePolynomial p d α (fun l => multiplicativityDefect (sectionMatrix T (X 0 : MvPolynomial (Fin 2) κ))
      (sectionMatrix T (X 1 : MvPolynomial (Fin 2) κ)) (subTowerCoordinates T T₁ l)) =
      Polynomial.aeval (X 0 + X 1 : MvPolynomial (Fin 2) κ) (-charOnSection T c) -
        Polynomial.aeval (X 0 : MvPolynomial (Fin 2) κ) (-charOnSection T c) -
        Polynomial.aeval (X 1 : MvPolynomial (Fin 2) κ) (-charOnSection T c) := by
    rw [evalAdditivePolynomial_multiplicativityDefect T T₁ hsub c hc d α hc1 hp (sectionMatrix_mem_points T _) (sectionMatrix_mem_points T _), coord_firstIndex_sectionMatrix, coord_firstIndex_sectionMatrix]
    simp only [map_neg]; ring
  have h2 : ∀ l, constantCoeff (multiplicativityDefect (sectionMatrix T (X 0 : MvPolynomial (Fin 2) κ))
      (sectionMatrix T (X 1 : MvPolynomial (Fin 2) κ)) (subTowerCoordinates T T₁ l)) = 0 := by
    intro l
    rw [constantCoeff_eq_aeval_zero, map_multiplicativityDefect, sectionMatrix_map, sectionMatrix_map]
    simp only [aeval_X, Pi.zero_apply]
    rw [sectionMatrix_zero]
    apply multiplicativityDefect_one_eq_zero
    rw [aeval_entries_subTowerCoordinates, normalizedMatrix_eq_self_of_coord_eq_zero T (aeval_entries_one_eq_zero_of_isCharacter T (isCharacter_coord_firstIndex T) κ)]
    exact aeval_entries_one_eq_zero_of_isCharacter T₁ (hch l) κ
  exact hCL κ r d α han _ (-charOnSection T c) h1 h2

end

end Desingularization.LogResolution.AdditivePolynomials.AdditiveSplitting

end MultiplicativityDefect

section ShiftedCharacterSection

open MvPolynomial Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.AdditiveSplitting

section
variable {κ : Type u} [Field κ] {m : ℕ}
variable {p : ℕ} {n : ℕ} (T : UnipotentCoordinateTower κ m (1 + n)) {r e' : ℕ} (T₁ : UnipotentCoordinateTower κ m (r + e'))
  (hsub : ∀ (R : Type u) [CommRing R] [Algebra κ R] (g : Matrix (Fin m) (Fin m) R),
    g ∈ T₁.points R ↔ g ∈ T.points R ∧ aeval (entries g) (T.ξ (firstIndex n)) = 0)
  (c : MvPolynomial (Fin m × Fin m) κ) (hc : T.IsCharacter c) (d : Fin r → ℕ) (α : Fin r → ℕ → κ)
  (hc1 : ∀ (R : Type u) [CommRing R] [Algebra κ R], ∀ g ∈ T₁.points R,
    aeval (entries g) c = evalAdditivePolynomial p d α fun l => aeval (entries g) (T₁.ξ (Fin.castAdd e' l)))
  (hp : p.Prime) [CharP κ p] (hPA : PolyMapToAnisotropicKernelEqZero.{u} p) (han : IsAnisotropicPrincipalPart p d α)
  (e : Fin r → Polynomial κ)
  (he : ∀ l, multiplicativityDefect (sectionMatrix T (X 0 : MvPolynomial (Fin 2) κ)) (sectionMatrix T (X 1 : MvPolynomial (Fin 2) κ)) (subTowerCoordinates T T₁ l) =
        Polynomial.aeval (X 0 + X 1 : MvPolynomial (Fin 2) κ) (e l) -
          Polynomial.aeval (X 0 : MvPolynomial (Fin 2) κ) (e l) -
          Polynomial.aeval (X 1 : MvPolynomial (Fin 2) κ) (e l))

include hsub hc hc1 hp hPA han he in
theorem multiplicativityDefect_subTowerCoordinates_of_mem_points {R : Type u} [CommRing R] [Algebra κ R] {g g' : Matrix (Fin m) (Fin m) R}
    (hg : g ∈ T.points R) (hg' : g' ∈ T.points R) (l : Fin r) :
    multiplicativityDefect g g' (subTowerCoordinates T T₁ l) =
      Polynomial.aeval (aeval (entries g) (T.ξ (firstIndex n)) + aeval (entries g') (T.ξ (firstIndex n))) (e l) -
        Polynomial.aeval (aeval (entries g) (T.ξ (firstIndex n))) (e l) -
        Polynomial.aeval (aeval (entries g') (T.ξ (firstIndex n))) (e l) := by
  rw [multiplicativityDefect_eq_sectionMatrix T T₁ hsub c hc d α hc1 hp hPA han hg hg' l]
  have h := congrArg (MvPolynomial.aeval ![aeval (entries g) (T.ξ (firstIndex n)), aeval (entries g') (T.ξ (firstIndex n))])
    (he l)
  rw [map_multiplicativityDefect, sectionMatrix_map, sectionMatrix_map, map_sub, map_sub, ← Polynomial.aeval_algHom_apply,
    ← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply] at h
  simp only [map_add, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at h
  exact h

noncomputable def shiftedSubTowerCoordinates (l : Fin r) : MvPolynomial (Fin m × Fin m) κ :=
  subTowerCoordinates T T₁ l - Polynomial.aeval (T.ξ (firstIndex n)) (e l)

theorem aeval_entries_shiftedSubTowerCoordinates {R : Type u} [CommRing R] [Algebra κ R] (g : Matrix (Fin m) (Fin m) R) (l : Fin r) :
    aeval (entries g) (shiftedSubTowerCoordinates T T₁ e l) =
      aeval (entries g) (subTowerCoordinates T T₁ l) - Polynomial.aeval (aeval (entries g) (T.ξ (firstIndex n))) (e l) := by
  rw [shiftedSubTowerCoordinates, map_sub, ← Polynomial.aeval_algHom_apply]

include hsub hc hc1 hp hPA han he in
theorem isCharacter_shiftedSubTowerCoordinates (l : Fin r) : T.IsCharacter (shiftedSubTowerCoordinates T T₁ e l) := by
  intro R _ _ g hg g' hg'
  rw [aeval_entries_shiftedSubTowerCoordinates, aeval_entries_shiftedSubTowerCoordinates, aeval_entries_shiftedSubTowerCoordinates, coord_firstIndex_mul T hg hg']
  have := multiplicativityDefect_subTowerCoordinates_of_mem_points T T₁ hsub c hc d α hc1 hp hPA han e he hg hg' l
  unfold multiplicativityDefect at this
  linear_combination this

noncomputable def shiftedCharOnSection : Polynomial κ :=
  charOnSection T c + ∑ l, ∑ i ∈ Finset.range (d l + 1), Polynomial.C (α l i) * (e l) ^ p ^ i

theorem aeval_shiftedCharOnSection {R : Type u} [CommRing R] [Algebra κ R] (t : R) :
    Polynomial.aeval t (shiftedCharOnSection T c d α (p := p) e) =
      Polynomial.aeval t (charOnSection T c) + evalAdditivePolynomial p d α (fun l => Polynomial.aeval t (e l)) := by
  simp only [shiftedCharOnSection, evalAdditivePolynomial, map_add, map_sum, map_mul, map_pow, Polynomial.aeval_C]

include hsub hc hc1 hp in
theorem aeval_entries_eq_shiftedCharOnSection_add {R : Type u} [CommRing R] [Algebra κ R] {g : Matrix (Fin m) (Fin m) R}
    (hg : g ∈ T.points R) :
    aeval (entries g) c = Polynomial.aeval (aeval (entries g) (T.ξ (firstIndex n))) (shiftedCharOnSection T c d α (p := p) e) +
      evalAdditivePolynomial p d α (fun l => aeval (entries g) (shiftedSubTowerCoordinates T T₁ e l)) := by
  have h2 : (fun l => aeval (entries g) (subTowerCoordinates T T₁ l)) = (fun l => aeval (entries g) (shiftedSubTowerCoordinates T T₁ e l)) +
      (fun l => Polynomial.aeval (aeval (entries g) (T.ξ (firstIndex n))) (e l)) := by
    funext l; simp [aeval_entries_shiftedSubTowerCoordinates]
  rw [aeval_entries_eq_charOnSection_add_evalAdditivePolynomial T T₁ hsub c hc d α hc1 hg, h2, evalAdditivePolynomial_add hp, aeval_shiftedCharOnSection]
  ring

include hsub hc hc1 hp hPA han he in
theorem aeval_add_shiftedCharOnSection : Polynomial.aeval (X 0 + X 1 : MvPolynomial (Fin 2) κ) (shiftedCharOnSection T c d α (p := p) e) =
    Polynomial.aeval (X 0 : MvPolynomial (Fin 2) κ) (shiftedCharOnSection T c d α (p := p) e) +
      Polynomial.aeval (X 1 : MvPolynomial (Fin 2) κ) (shiftedCharOnSection T c d α (p := p) e) := by
  have hA := sectionMatrix_mem_points T (X 0 : MvPolynomial (Fin 2) κ)
  have hB := sectionMatrix_mem_points T (X 1 : MvPolynomial (Fin 2) κ)
  have a1 := aeval_entries_eq_shiftedCharOnSection_add T T₁ hsub c hc d α hc1 hp e (mul_mem T hA hB)
  have a2 := aeval_entries_eq_shiftedCharOnSection_add T T₁ hsub c hc d α hc1 hp e hA
  have a3 := aeval_entries_eq_shiftedCharOnSection_add T T₁ hsub c hc d α hc1 hp e hB
  have a4 := hc _ _ hA _ hB
  have a5 : evalAdditivePolynomial p d α (fun l => aeval (entries (sectionMatrix T (X 0 : MvPolynomial (Fin 2) κ) *
      sectionMatrix T (X 1 : MvPolynomial (Fin 2) κ))) (shiftedSubTowerCoordinates T T₁ e l)) =
      evalAdditivePolynomial p d α (fun l => aeval (entries (sectionMatrix T (X 0 : MvPolynomial (Fin 2) κ))) (shiftedSubTowerCoordinates T T₁ e l)) +
      evalAdditivePolynomial p d α (fun l => aeval (entries (sectionMatrix T (X 1 : MvPolynomial (Fin 2) κ))) (shiftedSubTowerCoordinates T T₁ e l)) := by
    rw [← evalAdditivePolynomial_add hp]
    congr 1
    funext l
    exact isCharacter_shiftedSubTowerCoordinates T T₁ hsub c hc d α hc1 hp hPA han e he l _ _ hA _ hB
  rw [coord_firstIndex_mul T hA hB, coord_firstIndex_sectionMatrix, coord_firstIndex_sectionMatrix] at a1
  rw [coord_firstIndex_sectionMatrix] at a2 a3
  linear_combination a2 + a3 + a4 - a1 - a5

end

end Desingularization.LogResolution.AdditivePolynomials.AdditiveSplitting

end ShiftedCharacterSection

section CombinedCharacters

open MvPolynomial Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.AdditiveSplitting

section
variable {κ : Type u} [Field κ] {m : ℕ}
variable {p : ℕ} {n : ℕ} (T : UnipotentCoordinateTower κ m (1 + n)) {r e' : ℕ} (T₁ : UnipotentCoordinateTower κ m (r + e'))
  (hsub : ∀ (R : Type u) [CommRing R] [Algebra κ R] (g : Matrix (Fin m) (Fin m) R),
    g ∈ T₁.points R ↔ g ∈ T.points R ∧ aeval (entries g) (T.ξ (firstIndex n)) = 0)
  (c : MvPolynomial (Fin m × Fin m) κ) (hc : T.IsCharacter c) (d : Fin r → ℕ) (α : Fin r → ℕ → κ)
  (hc1 : ∀ (R : Type u) [CommRing R] [Algebra κ R], ∀ g ∈ T₁.points R,
    aeval (entries g) c = evalAdditivePolynomial p d α fun l => aeval (entries g) (T₁.ξ (Fin.castAdd e' l)))
  (hp : p.Prime) [CharP κ p] (hPA : PolyMapToAnisotropicKernelEqZero.{u} p) (han : IsAnisotropicPrincipalPart p d α)
  (e : Fin r → Polynomial κ) (he0 : ∀ l, (e l).coeff 0 = 0)
  (he : ∀ l, multiplicativityDefect (sectionMatrix T (X 0 : MvPolynomial (Fin 2) κ)) (sectionMatrix T (X 1 : MvPolynomial (Fin 2) κ)) (subTowerCoordinates T T₁ l) =
        Polynomial.aeval (X 0 + X 1 : MvPolynomial (Fin 2) κ) (e l) -
          Polynomial.aeval (X 0 : MvPolynomial (Fin 2) κ) (e l) -
          Polynomial.aeval (X 1 : MvPolynomial (Fin 2) κ) (e l))

noncomputable def combinedCharacters : Fin (r + 1) → MvPolynomial (Fin m × Fin m) κ :=
  Fin.cons (T.ξ (firstIndex n)) (shiftedSubTowerCoordinates T T₁ e)

noncomputable def combinedDegrees : Fin (r + 1) → ℕ := Fin.cons (shiftedCharOnSection T c d α (p := p) e).natDegree d

noncomputable def combinedCoeffs : Fin (r + 1) → ℕ → κ :=
  Fin.cons (fun i => (shiftedCharOnSection T c d α (p := p) e).coeff (p ^ i)) α

include hsub hc hc1 hp hPA han he in
theorem isCharacter_combinedCharacters (l : Fin (r + 1)) : T.IsCharacter (combinedCharacters T T₁ e l) := by
  refine Fin.cases ?_ (fun l => ?_) l
  · simp only [combinedCharacters, Fin.cons_zero]; exact isCharacter_coord_firstIndex T
  · simp only [combinedCharacters, Fin.cons_succ]; exact isCharacter_shiftedSubTowerCoordinates T T₁ hsub c hc d α hc1 hp hPA han e he l

include hsub hc hc1 hp hPA han he in
theorem aeval_entries_eq_evalAdditivePolynomial_combinedCharacters {R : Type u} [CommRing R] [Algebra κ R] {g : Matrix (Fin m) (Fin m) R}
    (hg : g ∈ T.points R) :
    aeval (entries g) c = evalAdditivePolynomial p (combinedDegrees T c d α (p := p) e) (combinedCoeffs T c d α (p := p) e)
      (fun l => aeval (entries g) (combinedCharacters T T₁ e l)) := by
  rw [aeval_entries_eq_shiftedCharOnSection_add T T₁ hsub c hc d α hc1 hp e hg,
    aeval_eq_sum_coeff_pow_of_additive hp _ (aeval_add_shiftedCharOnSection T T₁ hsub c hc d α hc1 hp hPA han e he)]
  simp only [evalAdditivePolynomial, Fin.sum_univ_succ, combinedDegrees, combinedCoeffs, combinedCharacters, Fin.cons_zero, Fin.cons_succ]

theorem aeval_zero_eq_zero_of_coeff_zero_eq_zero {R : Type u} [CommRing R] [Algebra κ R] (l : Fin r) (he0 : ∀ l, (e l).coeff 0 = 0) :
    Polynomial.aeval (0 : R) (e l) = 0 := by
  rw [Polynomial.aeval_def, Polynomial.eval₂_at_zero, he0, map_zero]

noncomputable def subTowerComplementCoordinates (j : Fin e') : MvPolynomial (Fin m × Fin m) κ :=
  aeval (entries (genericNormalizedMatrix T)) (T₁.ξ (Fin.natAdd r j))

theorem aeval_entries_subTowerComplementCoordinates {R : Type u} [CommRing R] [Algebra κ R] (g : Matrix (Fin m) (Fin m) R) (j : Fin e') :
    aeval (entries g) (subTowerComplementCoordinates T T₁ j) = aeval (entries (normalizedMatrix T g)) (T₁.ξ (Fin.natAdd r j)) := aeval_entries_aeval_genericNormalizedMatrix T g _

noncomputable def combinedPoint {R : Type u} [CommRing R] [Algebra κ R] (v : Fin (r + 1) → R) (w : Fin e' → R) :
    Matrix (Fin m) (Fin m) R :=
  sectionMatrix T (v 0) * T₁.S.map (aeval (Fin.append (fun l => v l.succ + Polynomial.aeval (v 0) (e l)) w))

include hsub in
theorem combinedPoint_mem_points {R : Type u} [CommRing R] [Algebra κ R] (v : Fin (r + 1) → R) (w : Fin e' → R) :
    combinedPoint T T₁ e v w ∈ T.points R :=
  mul_mem T (sectionMatrix_mem_points T _) ((hsub R _).1 (matrix_map_aeval_mem_points T₁ _)).1

include hsub in
theorem aeval_entries_combinedPoint {R : Type u} [CommRing R] [Algebra κ R] (v : Fin (r + 1) → R) (w : Fin e' → R) :
    (∀ i, aeval (entries (combinedPoint T T₁ e v w)) (combinedCharacters T T₁ e i) = v i) ∧
      ∀ j, aeval (entries (combinedPoint T T₁ e v w)) (subTowerComplementCoordinates T T₁ j) = w j := by
  have hk := (hsub R _).1 (matrix_map_aeval_mem_points T₁
    (Fin.append (fun l => v l.succ + Polynomial.aeval (v 0) (e l)) w))
  obtain ⟨h1, h2⟩ := normalizedMatrix_sectionMatrix_mul T (v 0) hk.1 hk.2
  refine ⟨fun i => ?_, fun j => ?_⟩
  · refine Fin.cases ?_ (fun l => ?_) i
    · simp only [combinedCharacters, Fin.cons_zero]; exact h1
    · simp only [combinedCharacters, Fin.cons_succ]
      rw [aeval_entries_shiftedSubTowerCoordinates, aeval_entries_subTowerCoordinates, combinedPoint, h1, h2, aeval_entries_matrix_map_aeval_coord, Fin.append_left]
      ring
  · rw [aeval_entries_subTowerComplementCoordinates, combinedPoint, h2, aeval_entries_matrix_map_aeval_coord, Fin.append_right]

include hsub in
theorem eq_combinedPoint_of_mem_points {R : Type u} [CommRing R] [Algebra κ R] {g : Matrix (Fin m) (Fin m) R}
    (hg : g ∈ T.points R) :
    g = combinedPoint T T₁ e (fun i => aeval (entries g) (combinedCharacters T T₁ e i)) (fun j => aeval (entries g) (subTowerComplementCoordinates T T₁ j)) := by
  have h1 : normalizedMatrix T g ∈ T₁.points R := (hsub R _).2 (normalizedMatrix_mem_points_and_coord_eq_zero T hg)
  conv_lhs => rw [eq_sectionMatrix_mul_normalizedMatrix T g, eq_matrix_map_aeval_coord_of_mem_points T₁ h1]
  rw [combinedPoint]
  simp only [combinedCharacters, Fin.cons_zero, Fin.cons_succ]
  congr 3
  congr 1
  funext i
  refine Fin.addCases (fun l => ?_) (fun j => ?_) i
  · rw [Fin.append_left, aeval_entries_shiftedSubTowerCoordinates, aeval_entries_subTowerCoordinates]; ring
  · rw [Fin.append_right, aeval_entries_subTowerComplementCoordinates]

end

end Desingularization.LogResolution.AdditivePolynomials.AdditiveSplitting

end CombinedCharacters

section CombinedParametrization

open MvPolynomial Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.AdditiveSplitting

section
variable {κ : Type u} [Field κ] {m : ℕ}
variable {n : ℕ} (T : UnipotentCoordinateTower κ m (1 + n)) {r e' : ℕ} (T₁ : UnipotentCoordinateTower κ m (r + e'))
  (hsub : ∀ (R : Type u) [CommRing R] [Algebra κ R] (g : Matrix (Fin m) (Fin m) R),
    g ∈ T₁.points R ↔ g ∈ T.points R ∧ aeval (entries g) (T.ξ (firstIndex n)) = 0)
  (e : Fin r → Polynomial κ)

theorem map_combinedPoint {B R : Type u} [CommRing B] [Algebra κ B] [CommRing R] [Algebra κ R]
    (φ : B →ₐ[κ] R) (v : Fin (r + 1) → B) (w : Fin e' → B) :
    (combinedPoint T T₁ e v w).map φ = combinedPoint T T₁ e (fun i => φ (v i)) (fun j => φ (w j)) := by
  have hf : (fun i => φ (Fin.append (fun l => v l.succ + Polynomial.aeval (v 0) (e l)) w i)) =
      Fin.append (fun l => φ (v l.succ) + Polynomial.aeval (φ (v 0)) (e l)) (fun j => φ (w j)) := by
    funext i
    refine Fin.addCases (fun l => ?_) (fun j => ?_) i
    · rw [Fin.append_left, Fin.append_left, map_add, Polynomial.aeval_algHom_apply]
    · rw [Fin.append_right, Fin.append_right]
  simp only [combinedPoint, Matrix.map_mul, sectionMatrix_map, map_map_aeval]
  rw [hf]

noncomputable def combinedParametrization : Matrix (Fin m) (Fin m) (MvPolynomial (Fin ((r + 1) + e')) κ) :=
  combinedPoint T T₁ e (fun i => X (Fin.castAdd e' i)) (fun j => X (Fin.natAdd (r + 1) j))

theorem map_combinedParametrization {R : Type u} [CommRing R] [Algebra κ R] (x : Fin ((r + 1) + e') → R) :
    (combinedParametrization T T₁ e).map (aeval x) = combinedPoint T T₁ e (fun i => x (Fin.castAdd e' i)) (fun j => x (Fin.natAdd (r + 1) j)) := by
  rw [combinedParametrization, map_combinedPoint]
  simp only [aeval_X]

noncomputable def combinedCoordinates : Fin ((r + 1) + e') → MvPolynomial (Fin m × Fin m) κ :=
  Fin.append (combinedCharacters T T₁ e) (subTowerComplementCoordinates T T₁)

include hsub in
theorem aeval_entries_combinedCoordinates {R : Type u} [CommRing R] [Algebra κ R] (x : Fin ((r + 1) + e') → R) (i : Fin ((r + 1) + e')) :
    aeval (entries ((combinedParametrization T T₁ e).map (aeval x))) (combinedCoordinates T T₁ e i) = x i := by
  rw [map_combinedParametrization]
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · rw [combinedCoordinates, Fin.append_left]; exact (aeval_entries_combinedPoint T T₁ hsub e _ _).1 i
  · rw [combinedCoordinates, Fin.append_right]; exact (aeval_entries_combinedPoint T T₁ hsub e _ _).2 j

end

section
variable {κ : Type u} [Field κ] {m : ℕ}
variable {n : ℕ} (T : UnipotentCoordinateTower κ m (1 + n)) {r e' : ℕ} (T₁ : UnipotentCoordinateTower κ m (r + e'))
  (hsub : ∀ (R : Type u) [CommRing R] [Algebra κ R] (g : Matrix (Fin m) (Fin m) R),
    g ∈ T₁.points R ↔ g ∈ T.points R ∧ aeval (entries g) (T.ξ (firstIndex n)) = 0)
  (e : Fin r → Polynomial κ) (he0 : ∀ l, (e l).coeff 0 = 0)
  (hV : ∀ l, T.IsCharacter (combinedCharacters T T₁ e l))

include hsub he0 hV in
theorem exists_tower_coord_eq_combinedCoordinates : ∃ T₀ : UnipotentCoordinateTower κ m ((r + 1) + e'), T₀.ξ = combinedCoordinates T T₁ e ∧
    ∀ (R : Type u) [CommRing R] [Algebra κ R], T₀.points R = T.points R := by
  have hQ : (combinedParametrization T T₁ e).map (aeval X) = combinedParametrization T T₁ e := by
    ext a b; simp only [Matrix.map_apply, aeval_X_left_apply]
  have hz : Fin.append (fun l => (0 : Fin (r + 1) → κ) l.succ + Polynomial.aeval ((0 : Fin (r + 1) → κ) 0) (e l))
      (0 : Fin e' → κ) = 0 := by
    funext i
    refine Fin.addCases (fun l => ?_) (fun j => ?_) i
    · rw [Fin.append_left, Pi.zero_apply, Pi.zero_apply, aeval_zero_eq_zero_of_coeff_zero_eq_zero (R := κ) e l he0, add_zero]; rfl
    · rw [Fin.append_right]; rfl
  have hW : ∀ (R : Type u) [CommRing R] [Algebra κ R] (g : Matrix (Fin m) (Fin m) R) j,
      aeval (entries g) (combinedCoordinates T T₁ e (Fin.natAdd (r + 1) j)) = aeval (entries (normalizedMatrix T g)) (T₁.ξ (Fin.natAdd r j)) := by
    intro R _ _ g j; rw [combinedCoordinates, Fin.append_right, aeval_entries_subTowerComplementCoordinates]
  have hVl : ∀ (R : Type u) [CommRing R] [Algebra κ R] (g : Matrix (Fin m) (Fin m) R) i,
      aeval (entries g) (combinedCoordinates T T₁ e (Fin.castAdd e' i)) = aeval (entries g) (combinedCharacters T T₁ e i) := by
    intro R _ _ g i; rw [combinedCoordinates, Fin.append_left]
  have hpre : ∀ (R : Type u) [CommRing R] [Algebra κ R], ∀ g ∈ T.points R, ∀ g' ∈ T.points R,
      ∀ i : Fin ((r + 1) + e'),
      (∀ l, l < i → aeval (entries g) (combinedCoordinates T T₁ e l) = 0 ∧ aeval (entries g') (combinedCoordinates T T₁ e l) = 0) →
      (∀ l, l < i → aeval (entries (g * g')) (combinedCoordinates T T₁ e l) = 0) ∧
        aeval (entries (g * g')) (combinedCoordinates T T₁ e i) = aeval (entries g) (combinedCoordinates T T₁ e i) + aeval (entries g') (combinedCoordinates T T₁ e i) := by
    intro R _ _ g hg g' hg' i hi
    induction i using Fin.addCases with
    | left i =>
      refine ⟨fun l hl => ?_, ?_⟩
      · induction l using Fin.addCases with
        | left l =>
          have h0 := hi (Fin.castAdd e' l) hl
          rw [hVl, hVl] at h0
          rw [hVl, hV l R g hg g' hg', h0.1, h0.2, add_zero]
        | right j =>
          exfalso
          have := Fin.lt_def.mp hl
          simp at this
          omega
      · rw [hVl, hVl, hVl]; exact hV i R g hg g' hg'
    | right j =>
      have hV0 : ∀ i', aeval (entries g) (combinedCharacters T T₁ e i') = 0 ∧ aeval (entries g') (combinedCharacters T T₁ e i') = 0 := by
        intro i'
        have h0 := hi (Fin.castAdd e' i') (by rw [Fin.lt_def]; simp; omega)
        rw [hVl, hVl] at h0; exact h0
      have hW0 : ∀ j', j' < j → aeval (entries g) (combinedCoordinates T T₁ e (Fin.natAdd (r + 1) j')) = 0 ∧
          aeval (entries g') (combinedCoordinates T T₁ e (Fin.natAdd (r + 1) j')) = 0 := fun j' hj' =>
        hi _ (by rw [Fin.lt_def] at hj' ⊢; simp; omega)
      have hx : aeval (entries g) (T.ξ (firstIndex n)) = 0 := by
        have := (hV0 0).1; simpa [combinedCharacters] using this
      have hx' : aeval (entries g') (T.ξ (firstIndex n)) = 0 := by
        have := (hV0 0).2; simpa [combinedCharacters] using this
      have hxx : aeval (entries (g * g')) (T.ξ (firstIndex n)) = 0 := by
        rw [coord_firstIndex_mul T hg hg', hx, hx', add_zero]
      have hg1 := normalizedMatrix_eq_self_of_coord_eq_zero T hx
      have hg1' := normalizedMatrix_eq_self_of_coord_eq_zero T hx'
      have hgg1 := normalizedMatrix_eq_self_of_coord_eq_zero T hxx
      have m1 : g ∈ T₁.points R := (hsub R g).2 ⟨hg, hx⟩
      have m1' : g' ∈ T₁.points R := (hsub R g').2 ⟨hg', hx'⟩
      have hY : ∀ (h : Matrix (Fin m) (Fin m) R), aeval (entries h) (T.ξ (firstIndex n)) = 0 →
          (∀ i', aeval (entries h) (combinedCharacters T T₁ e i') = 0) → ∀ l, aeval (entries h) (T₁.ξ (Fin.castAdd e' l)) = 0 := by
        intro h h0 hv l
        have := hv l.succ
        simp only [combinedCharacters, Fin.cons_succ] at this
        rw [aeval_entries_shiftedSubTowerCoordinates, aeval_entries_subTowerCoordinates, normalizedMatrix_eq_self_of_coord_eq_zero T h0, h0, aeval_zero_eq_zero_of_coeff_zero_eq_zero e l he0, sub_zero] at this
        exact this
      have key := coord_mul_eq_add_of_forall_lt_eq_zero T₁ m1 m1' (Fin.natAdd r j) (by
        intro l hl
        induction l using Fin.addCases with
        | left l => exact ⟨hY g hx (fun i' => (hV0 i').1) l, hY g' hx' (fun i' => (hV0 i').2) l⟩
        | right j' =>
          have hj' : j' < j := by rw [Fin.lt_def] at hl ⊢; simpa using hl
          have := hW0 j' hj'
          rw [hW, hW, hg1, hg1'] at this
          exact this)
      refine ⟨fun l hl => ?_, ?_⟩
      · induction l using Fin.addCases with
        | left l =>
          rw [hVl, hV l R g hg g' hg', (hV0 l).1, (hV0 l).2, add_zero]
        | right j' =>
          have hj' : j' < j := by rw [Fin.lt_def] at hl ⊢; simpa using hl
          rw [hW, hgg1]
          exact key.1 _ (by rw [Fin.lt_def] at hj' ⊢; simpa using hj')
      · rw [hW, hW, hW, hgg1, hg1, hg1']
        exact key.2
  obtain ⟨T₀, -, hξ, hIm⟩ := exists_unipotentCoordinateTower (combinedParametrization T T₁ e) (combinedCoordinates T T₁ e) (fun R _ _ => T.points R)
    (by rw [combinedParametrization, combinedPoint]; exact isLowerUnitriangular_mul (isLowerUnitriangular_of_mem_points T (sectionMatrix_mem_points T _)) (isLowerUnitriangular_map _ T₁.ut))
    (by
      rw [map_combinedParametrization]
      show combinedPoint T T₁ e (0 : Fin (r + 1) → κ) (0 : Fin e' → κ) = 1
      rw [combinedPoint, hz, matrix_map_aeval_zero T₁ κ, Pi.zero_apply, sectionMatrix_zero, one_mul])
    (fun i => by rw [← hQ, aeval_entries_combinedCoordinates T T₁ hsub e])
    (fun R _ _ x => by rw [map_combinedParametrization]; exact combinedPoint_mem_points T T₁ hsub e _ _)
    (fun R _ _ g hg => by
      rw [map_combinedParametrization]
      simp only [hVl, hW]
      conv_lhs => rw [eq_combinedPoint_of_mem_points T T₁ hsub e hg]
      simp only [aeval_entries_subTowerComplementCoordinates])
    (fun R _ _ g hg g' hg' => mul_mem T hg hg')
    (fun R _ _ g hg => by
      obtain ⟨h, hh, hgh, -⟩ := exists_inverse_mem_points T hg
      exact ⟨h, hh, hgh⟩)
    hpre
  exact ⟨T₀, hξ, hIm⟩

end

end Desingularization.LogResolution.AdditivePolynomials.AdditiveSplitting

end CombinedParametrization
