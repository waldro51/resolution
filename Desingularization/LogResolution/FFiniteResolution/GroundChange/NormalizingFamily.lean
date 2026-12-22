module

public import Desingularization.LogResolution.FFiniteResolution.GroundChange.ClosedSubring

@[expose] public section

section EnlargedMatrix

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.FrameEnlargementMatrix
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction Desingularization.LogResolution.DeckTransformations.PBasisPowerSpan

section
variable {E : Type u} [Field E] {m M1 : ℕ}

noncomputable def enlargedMatrix (M : Matrix (Fin m) (Fin m) E) (β : Fin m → E) (c : E) : Matrix (Fin (m + 1)) (Fin (m + 1)) E :=
  fun i j => Fin.lastCases (Fin.lastCases c⁻¹ (fun j0 => -(c⁻¹ * ∑ l, β l * M l j0)) j)
    (fun i0 => Fin.lastCases 0 (fun j0 => M i0 j0) j) i

noncomputable def enlargedMatrixInv (N : Matrix (Fin m) (Fin m) E) (β : Fin m → E) (c : E) : Matrix (Fin (m + 1)) (Fin (m + 1)) E :=
  fun i j => Fin.lastCases (Fin.lastCases c (fun j0 => β j0) j) (fun i0 => Fin.lastCases 0 (fun j0 => N i0 j0) j) i

noncomputable def relCoeffAddZeroColumn (a : Matrix (Fin M1) (Fin m) E) : Matrix (Fin M1) (Fin (m + 1)) E :=
  fun r j => Fin.lastCases 0 (fun j0 => a r j0) j

@[simp] lemma enlargedMatrix_castSucc_castSucc (M : Matrix (Fin m) (Fin m) E) (β : Fin m → E) (c : E) (i j : Fin m) :
    enlargedMatrix M β c (Fin.castSucc i) (Fin.castSucc j) = M i j := by simp [enlargedMatrix]
@[simp] lemma enlargedMatrix_castSucc_last (M : Matrix (Fin m) (Fin m) E) (β : Fin m → E) (c : E) (i : Fin m) :
    enlargedMatrix M β c (Fin.castSucc i) (Fin.last m) = 0 := by simp [enlargedMatrix]
@[simp] lemma enlargedMatrix_last_castSucc (M : Matrix (Fin m) (Fin m) E) (β : Fin m → E) (c : E) (j : Fin m) :
    enlargedMatrix M β c (Fin.last m) (Fin.castSucc j) = -(c⁻¹ * ∑ l, β l * M l j) := by simp [enlargedMatrix]
@[simp] lemma enlargedMatrix_last_last (M : Matrix (Fin m) (Fin m) E) (β : Fin m → E) (c : E) :
    enlargedMatrix M β c (Fin.last m) (Fin.last m) = c⁻¹ := by simp [enlargedMatrix]
@[simp] lemma enlargedMatrixInv_castSucc_castSucc (N : Matrix (Fin m) (Fin m) E) (β : Fin m → E) (c : E) (i j : Fin m) :
    enlargedMatrixInv N β c (Fin.castSucc i) (Fin.castSucc j) = N i j := by simp [enlargedMatrixInv]
@[simp] lemma enlargedMatrixInv_castSucc_last (N : Matrix (Fin m) (Fin m) E) (β : Fin m → E) (c : E) (i : Fin m) :
    enlargedMatrixInv N β c (Fin.castSucc i) (Fin.last m) = 0 := by simp [enlargedMatrixInv]
@[simp] lemma enlargedMatrixInv_last_castSucc (N : Matrix (Fin m) (Fin m) E) (β : Fin m → E) (c : E) (j : Fin m) :
    enlargedMatrixInv N β c (Fin.last m) (Fin.castSucc j) = β j := by simp [enlargedMatrixInv]
@[simp] lemma enlargedMatrixInv_last_last (N : Matrix (Fin m) (Fin m) E) (β : Fin m → E) (c : E) :
    enlargedMatrixInv N β c (Fin.last m) (Fin.last m) = c := by simp [enlargedMatrixInv]
@[simp] lemma relCoeffAddZeroColumn_castSucc (a : Matrix (Fin M1) (Fin m) E) (r : Fin M1) (j : Fin m) : relCoeffAddZeroColumn a r (Fin.castSucc j) = a r j := by
  simp [relCoeffAddZeroColumn]
@[simp] lemma relCoeffAddZeroColumn_last (a : Matrix (Fin M1) (Fin m) E) (r : Fin M1) : relCoeffAddZeroColumn a r (Fin.last m) = 0 := by simp [relCoeffAddZeroColumn]

lemma enlargedMatrix_mul_enlargedMatrixInv {M N : Matrix (Fin m) (Fin m) E} (hM : M * N = 1) (β : Fin m → E) {c : E} (hc : c ≠ 0) :
    enlargedMatrix M β c * enlargedMatrixInv N β c = 1 := by
  have hsum : ∀ j0, ∑ k, (∑ l, β l * M l k) * N k j0 = β j0 := by
    intro j0
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, ← Matrix.mul_apply, hM, Matrix.one_apply]
    simp
  ext i j
  refine Fin.lastCases ?_ (fun i0 => ?_) i <;> refine Fin.lastCases ?_ (fun j0 => ?_) j
  · simp [Matrix.mul_apply, Fin.sum_univ_castSucc, hc]
  · simp only [Matrix.mul_apply, Fin.sum_univ_castSucc, enlargedMatrix_last_castSucc, enlargedMatrixInv_castSucc_castSucc, enlargedMatrix_last_last, enlargedMatrixInv_last_castSucc, Matrix.one_apply,
      if_neg (Fin.castSucc_lt_last j0).ne']
    simp only [neg_mul, mul_assoc, Finset.sum_neg_distrib, ← Finset.mul_sum, hsum]
    ring
  · simp [Matrix.mul_apply, Fin.sum_univ_castSucc, Matrix.one_apply]
  · simp only [Matrix.mul_apply, Fin.sum_univ_castSucc, enlargedMatrix_castSucc_castSucc, enlargedMatrixInv_castSucc_castSucc, enlargedMatrix_castSucc_last, enlargedMatrixInv_last_castSucc, zero_mul, add_zero,
      Matrix.one_apply, Fin.castSucc_inj]
    rw [← Matrix.mul_apply, hM, Matrix.one_apply]

end

section
variable {E : Type u} [NormedField E]

lemma rename_frameCoordInl {m M1 m' M1' : ℕ} (e : Fin m ↪ Fin m') (e1 : Fin M1 ↪ Fin M1') (l : Fin m)
    (h0 : ((e l : ℕ) = 0 ↔ (l : ℕ) = 0)) :
    rename (e.sumMap e1) (frameCoordInl (E := E) (M1 := M1) l) = frameCoordInl (M1 := M1') (e l) := by
  unfold frameCoordInl
  by_cases hl : (l : ℕ) = 0
  · rw [if_pos hl, if_pos (h0.2 hl), map_one]
  · rw [if_neg hl, if_neg (fun h => hl (h0.1 h)), rename_X]
    rfl

lemma frameLinearForms_enlargedMatrix_inl_castSucc {m M1 : ℕ} (M : Matrix (Fin m) (Fin m) E) (a : Matrix (Fin M1) (Fin m) E) (β : Fin m → E) (c : E)
    (hinv : (enlargedMatrix M β c)⁻¹ = enlargedMatrixInv M⁻¹ β c) (l : Fin m) :
    frameLinearForms (enlargedMatrix M β c) (relCoeffAddZeroColumn a) (Sum.inl (Fin.castSucc l)) =
      rename ((Fin.castSuccEmb : Fin m ↪ Fin (m + 1)).sumMap (Function.Embedding.refl (Fin M1))) (frameLinearForms M a (Sum.inl l)) := by
  simp only [frameLinearForms, Sum.elim_inl, hinv, Fin.sum_univ_castSucc, enlargedMatrixInv_castSucc_castSucc, enlargedMatrixInv_castSucc_last, map_zero, zero_mul, add_zero,
    map_sum, map_mul, rename_C]
  refine Finset.sum_congr rfl fun l' _ => ?_
  rw [rename_frameCoordInl _ _ _ (by simp)]
  rfl

lemma frameLinearForms_enlargedMatrix_sumMap {m M1 : ℕ} (M : Matrix (Fin m) (Fin m) E) (a : Matrix (Fin M1) (Fin m) E) (β : Fin m → E) (c : E)
    (hinv : (enlargedMatrix M β c)⁻¹ = enlargedMatrixInv M⁻¹ β c) (i : Fin m ⊕ Fin M1) :
    frameLinearForms (enlargedMatrix M β c) (relCoeffAddZeroColumn a) (Sum.map (Fin.castSuccEmb : Fin m ↪ Fin (m + 1)) (Function.Embedding.refl (Fin M1)) i) =
      rename ((Fin.castSuccEmb : Fin m ↪ Fin (m + 1)).sumMap (Function.Embedding.refl (Fin M1))) (frameLinearForms M a i) := by
  rcases i with l | r
  · exact frameLinearForms_enlargedMatrix_inl_castSucc M a β c hinv l
  · change X (Sum.inr r) + ∑ l', C (relCoeffAddZeroColumn a r l') * frameLinearForms (enlargedMatrix M β c) (relCoeffAddZeroColumn a) (Sum.inl l') =
      rename _ (X (Sum.inr r) + ∑ l, C (a r l) * frameLinearForms M a (Sum.inl l))
    rw [Fin.sum_univ_castSucc, relCoeffAddZeroColumn_last, map_zero, zero_mul, add_zero, map_add, rename_X, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [relCoeffAddZeroColumn_castSucc, frameLinearForms_enlargedMatrix_inl_castSucc M a β c hinv l, map_mul, rename_C]

end

section
variable {p : ℕ} {E Pf κ : Type u} [NormedField E] [IsUltrametricDist E] [NormedField Pf] [IsUltrametricDist Pf]
  [Field κ]

lemma norm_le_norm_sum_lastCases {m : ℕ} (ι : E →+* Pf) (hι : ∀ y, ‖ι y‖ = ‖y‖) (x : Fin m → Pf)
    (hon : ∀ b : Fin m → E, ∀ l, ‖b l‖ ≤ ‖∑ l', ι (b l') * x l'‖) (y : Pf) (β : Fin m → E)
    (hβ : ∀ γ : Fin m → E, ‖y - ∑ l, ι (β l) * x l‖ ≤ ‖y - ∑ l, ι (γ l) * x l‖) (c : E) (hc0 : c ≠ 0)
    (hcn : ‖c‖ = ‖y - ∑ l, ι (β l) * x l‖) (b : Fin (m + 1) → E) (l : Fin (m + 1)) :
    ‖b l‖ ≤ ‖∑ l', ι (b l') * Fin.lastCases ((y - ∑ l, ι (β l) * x l) * ι c⁻¹) x l'‖ := by
  have hcpos : 0 < ‖c‖ := norm_pos_iff.2 hc0
  have hxn : ‖(y - ∑ l, ι (β l) * x l) * ι c⁻¹‖ = 1 := by
    rw [norm_mul, hι, norm_inv, ← hcn]; field_simp
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
  have h1 : ‖b (Fin.last m)‖ ≤ ‖∑ l0, ι (b (Fin.castSucc l0)) * x l0 +
      ι (b (Fin.last m)) * ((y - ∑ l, ι (β l) * x l) * ι c⁻¹)‖ := by
    by_cases hb : b (Fin.last m) = 0
    · rw [hb, norm_zero]; exact norm_nonneg _
    have hγ : ∑ l, ι (β l - c * (b (Fin.last m))⁻¹ * b (Fin.castSucc l)) * x l =
        ∑ l, ι (β l) * x l - ι (c * (b (Fin.last m))⁻¹) * ∑ l0, ι (b (Fin.castSucc l0)) * x l0 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_sub, map_mul, map_mul]; ring
    have hu : ι (b (Fin.last m)) * ι c⁻¹ * ι (c * (b (Fin.last m))⁻¹) = 1 := by
      rw [← map_mul, ← map_mul, show b (Fin.last m) * c⁻¹ * (c * (b (Fin.last m))⁻¹) = 1 by field_simp, map_one]
    have hS : ∑ l0, ι (b (Fin.castSucc l0)) * x l0 + ι (b (Fin.last m)) * ((y - ∑ l, ι (β l) * x l) * ι c⁻¹) =
        ι (b (Fin.last m)) * ι c⁻¹ *
          (y - ∑ l, ι (β l - c * (b (Fin.last m))⁻¹ * b (Fin.castSucc l)) * x l) := by
      rw [hγ]
      linear_combination (-(∑ l0, ι (b (Fin.castSucc l0)) * x l0)) * hu
    rw [hS, norm_mul, norm_mul, hι, hι, norm_inv]
    have := hβ fun l => β l - c * (b (Fin.last m))⁻¹ * b (Fin.castSucc l)
    rw [← hcn] at this
    calc ‖b (Fin.last m)‖ = ‖b (Fin.last m)‖ * ‖c‖⁻¹ * ‖c‖ := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left this (by positivity)
  have h2 : ‖∑ l0, ι (b (Fin.castSucc l0)) * x l0‖ ≤ ‖∑ l0, ι (b (Fin.castSucc l0)) * x l0 +
      ι (b (Fin.last m)) * ((y - ∑ l, ι (β l) * x l) * ι c⁻¹)‖ := by
    have : ∑ l0, ι (b (Fin.castSucc l0)) * x l0 = (∑ l0, ι (b (Fin.castSucc l0)) * x l0 +
        ι (b (Fin.last m)) * ((y - ∑ l, ι (β l) * x l) * ι c⁻¹)) +
        -(ι (b (Fin.last m)) * ((y - ∑ l, ι (β l) * x l) * ι c⁻¹)) := by ring
    conv_lhs => rw [this]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le le_rfl ?_)
    rw [norm_neg, norm_mul, hxn, mul_one, hι]
    exact h1
  refine Fin.lastCases ?_ (fun l0 => ?_) l
  · exact h1
  · exact (hon (fun l => b (Fin.castSucc l)) l0).trans h2

end

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.FrameEnlargementMatrix

end EnlargedMatrix

section DependentGenerator

section IndependentGenerator

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.FrameEnlargementMatrix
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction Desingularization.LogResolution.DeckTransformations.PBasisPowerSpan

section
variable {p : ℕ} {E Pf κ : Type u} [NormedField E] [IsUltrametricDist E] [NormedField Pf] [IsUltrametricDist Pf]
  [Field κ] [CompleteSpace Pf]

lemma isPIndependentOverClosure_enlarge {F : FrobeniusFiniteFrame p E κ} {m' M1' : ℕ} {M' : Matrix (Fin m') (Fin m') E} {a' : Matrix (Fin M1') (Fin m') E}
    {e : Fin F.m ↪ Fin m'} {e1 : Fin F.M1 ↪ Fin M1'} {hm' : 0 < m'}
    {diag : ∀ i, M' i i ∈ F.P ∧ M' i i ≠ 0} {tri : ∀ i l, i < l → M' i l = 0}
    {M00 : M' ⟨0, hm'⟩ ⟨0, hm'⟩ = 1}
    {t_row : ∀ i (l : Fin m'), (l : ℕ) ≠ 0 → a' (e1 (F.tIdx i)) l = 0}
    {s0_t : ∀ i, ∃ i', F.al (F.s0 i) = a' (e1 (F.tIdx i')) ⟨0, hm'⟩}
    {hh : ∀ i, frameLinearForms M' a' (Sum.map e e1 i) = rename (e.sumMap e1) (frameLinearForms F.M F.a i)}
    {gnew : MvPolynomial (Fin m' ⊕ Fin M1') κ}
    {hpb : ∀ P : MvPolynomial (Fin m' ⊕ Fin M1') κ, ∃ Q : MvPolynomial (Fin F.m ⊕ Fin F.M1) κ,
      P - MvPolynomial.rename (Sum.map e e1) Q ∈ Ideal.span (Set.range (enlargedRelations F e e1 gnew))}
    {ι : E →+* Pf} {x : Fin F.m → Pf}
    {x' : Fin (enlarge F M' a' e e1 hm' diag tri M00 t_row s0_t hh gnew hpb).m → Pf}
    {ψ : Fin m' ⊕ Fin M1' → MvPolynomial (Fin F.m ⊕ Fin F.M1) κ}
    (h : FrameEnlargement F ι x (enlarge F M' a' e e1 hm' diag tri M00 t_row s0_t hh gnew hpb) x' e e1 ψ)
    (hι : ∀ y, ‖ι y‖ ≤ ‖y‖) (hx : ∀ l, ‖x l‖ ≤ 1) (hind : IsPIndependentOverClosure p F ι x) :
    IsPIndependentOverClosure p (enlarge F M' a' e e1 hm' diag tri M00 t_row s0_t hh gnew hpb) ι x' := by
  intro c hc hsum I J
  have hxi : ∀ b, evalFrame ι x (restrictYZero (F.extraPBasisSeries b)) =
      evalFrame ι x' (restrictYZero ((enlarge F M' a' e e1 hm' diag tri M00 t_row s0_t hh gnew hpb).extraPBasisSeries b)) := by
    intro b
    have h1 := (isRestricted_and_evalFrame_restrictYZero_eq (enlarge F M' a' e e1 hm' diag tri M00 t_row s0_t hh gnew hpb) ι x' hι h.fv.2.1
      (MvPolynomial.rename (Sum.map e e1) (F.Tpol b))).2
    have h2 := (isRestricted_and_evalFrame_restrictYZero_eq F ι x hι hx (F.Tpol b)).2
    have h4 := evalPolynomialAtGenerators_eq_aeval_of_frameEnlargement h hι hx (MvPolynomial.rename (Sum.map e e1) (F.Tpol b))
    have h5 := aeval_rename_of_frameEnlargement h (F.Tpol b)
    exact h2.trans (h1.trans (h4.trans (congrArg (evalPolynomialAtGenerators F ι x) h5))).symm
  refine hind c (fun I J => h.aacl (hc I J)) ?_ I J
  rw [← hsum]
  exact Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => by simp only [hxi]; rfl

lemma map_mem_closedSubring {m : ℕ} (ι : E →+* Pf) (x : Fin m → Pf) (z : E) : ι z ∈ closedSubring ι x := by
  rw [mem_closedSubring_iff]; exact subset_closure (Subring.subset_closure (Or.inl ⟨z, rfl⟩))

lemma apply_mem_closedSubring {m : ℕ} (ι : E →+* Pf) (x : Fin m → Pf) (l : Fin m) : x l ∈ closedSubring ι x := by
  rw [mem_closedSubring_iff]; exact subset_closure (Subring.subset_closure (Or.inr ⟨l, rfl⟩))

lemma sum_map_mul_mem_closedSubring {m : ℕ} (ι : E →+* Pf) (x : Fin m → Pf) (β : Fin m → E) : ∑ l, ι (β l) * x l ∈ closedSubring ι x :=
  Subring.sum_mem _ fun l _ => Subring.mul_mem _ (map_mem_closedSubring ι x _) (apply_mem_closedSubring ι x l)

end

section
variable {p : ℕ} {E κ : Type u} [NormedField E] [IsUltrametricDist E] [Field κ]

lemma enlargedMatrix_inv (F : FrobeniusFiniteFrame p E κ) (β : Fin F.m → E) {c : E} (hc0 : c ≠ 0) : (enlargedMatrix F.M β c)⁻¹ = enlargedMatrixInv F.M⁻¹ β c :=
  Matrix.inv_eq_right_inv (enlargedMatrix_mul_enlargedMatrixInv (WeightedRelationIdeal.matrix_mul_inv (F := F)) β hc0)

lemma enlargedMatrix_diag_mem_perfectSubfield_and_ne_zero (F : FrobeniusFiniteFrame p E κ) (β : Fin F.m → E) {c : E} (hc0 : c ≠ 0) (hcP : c ∈ F.P) :
    ∀ i, enlargedMatrix F.M β c i i ∈ F.P ∧ enlargedMatrix F.M β c i i ≠ 0 := by
  intro i
  refine Fin.lastCases ?_ (fun i0 => ?_) i
  · rw [enlargedMatrix_last_last]; exact ⟨F.P.inv_mem hcP, inv_ne_zero hc0⟩
  · rw [enlargedMatrix_castSucc_castSucc]; exact F.diag i0

lemma enlargedMatrix_eq_zero_of_lt (F : FrobeniusFiniteFrame p E κ) (β : Fin F.m → E) (c : E) : ∀ i l, i < l → enlargedMatrix F.M β c i l = 0 := by
  intro i l
  refine Fin.lastCases ?_ (fun i0 => ?_) i <;> refine Fin.lastCases ?_ (fun l0 => ?_) l
  · intro h; exact absurd h (lt_irrefl _)
  · intro h; exact absurd h (not_lt.2 (Fin.castSucc_lt_last l0).le)
  · intro _; rw [enlargedMatrix_castSucc_last]
  · intro h; rw [enlargedMatrix_castSucc_castSucc]; exact F.tri i0 l0 (Fin.castSucc_lt_castSucc_iff.1 h)

lemma mk_zero_eq_castSucc_mk_zero (F : FrobeniusFiniteFrame p E κ) : (⟨0, Nat.succ_pos F.m⟩ : Fin (F.m + 1)) = Fin.castSucc ⟨0, F.m_pos⟩ := Fin.ext rfl

lemma enlargedMatrix_zero_zero (F : FrobeniusFiniteFrame p E κ) (β : Fin F.m → E) (c : E) :
    enlargedMatrix F.M β c ⟨0, Nat.succ_pos _⟩ ⟨0, Nat.succ_pos _⟩ = 1 := by
  rw [mk_zero_eq_castSucc_mk_zero, enlargedMatrix_castSucc_castSucc]; exact F.M00

lemma relCoeffAddZeroColumn_constRowIndex_eq_zero (F : FrobeniusFiniteFrame p E κ) : ∀ i (l : Fin (F.m + 1)), (l : ℕ) ≠ 0 →
    relCoeffAddZeroColumn F.a ((Function.Embedding.refl (Fin F.M1)) (F.tIdx i)) l = 0 := by
  intro i l
  refine Fin.lastCases ?_ (fun l0 => ?_) l
  · intro _; rw [relCoeffAddZeroColumn_last]
  · intro h; rw [relCoeffAddZeroColumn_castSucc]; exact F.t_row i l0 (by simpa using h)

lemma exists_approxHom_constPBasis_eq_relCoeffAddZeroColumn (F : FrobeniusFiniteFrame p E κ) : ∀ i, ∃ i', F.al (F.s0 i) =
    relCoeffAddZeroColumn F.a ((Function.Embedding.refl (Fin F.M1)) (F.tIdx i')) ⟨0, Nat.succ_pos _⟩ := by
  intro i
  obtain ⟨i', hi'⟩ := F.s0_t i
  exact ⟨i', by rw [mk_zero_eq_castSucc_mk_zero, relCoeffAddZeroColumn_castSucc]; exact hi'⟩

noncomputable def independentRelation (F : FrobeniusFiniteFrame p E κ) (g : MvPolynomial (Fin F.m ⊕ Fin F.M1) κ) :
    MvPolynomial (Fin (F.m + 1) ⊕ Fin F.M1) κ :=
  MvPolynomial.X (Sum.inl (Fin.last F.m)) -
    MvPolynomial.rename (Sum.map (Fin.castSuccEmb : Fin F.m ↪ Fin (F.m + 1)) (Function.Embedding.refl (Fin F.M1))) g

noncomputable def independentSubst (F : FrobeniusFiniteFrame p E κ) (g : MvPolynomial (Fin F.m ⊕ Fin F.M1) κ) :
    Fin (F.m + 1) ⊕ Fin F.M1 → MvPolynomial (Fin F.m ⊕ Fin F.M1) κ :=
  Sum.elim (Fin.lastCases g (fun l => MvPolynomial.X (Sum.inl l))) (fun r => MvPolynomial.X (Sum.inr r))

lemma independentSubst_inl_last (F : FrobeniusFiniteFrame p E κ) (g : MvPolynomial (Fin F.m ⊕ Fin F.M1) κ) : independentSubst F g (Sum.inl (Fin.last F.m)) = g := by
  simp [independentSubst]

lemma independentSubst_inl_castSucc (F : FrobeniusFiniteFrame p E κ) (g : MvPolynomial (Fin F.m ⊕ Fin F.M1) κ) (l0 : Fin F.m) :
    independentSubst F g (Sum.inl (Fin.castSucc l0)) = MvPolynomial.X (Sum.inl l0) := by simp [independentSubst]

lemma independentSubst_inr (F : FrobeniusFiniteFrame p E κ) (g : MvPolynomial (Fin F.m ⊕ Fin F.M1) κ) (r : Fin F.M1) :
    independentSubst F g (Sum.inr r) = MvPolynomial.X (Sum.inr r) := by simp [independentSubst]

lemma independentSubst_sumMap (F : FrobeniusFiniteFrame p E κ) (g : MvPolynomial (Fin F.m ⊕ Fin F.M1) κ) (i : Fin F.m ⊕ Fin F.M1) :
    independentSubst F g (Sum.map (Fin.castSuccEmb : Fin F.m ↪ Fin (F.m + 1)) (Function.Embedding.refl (Fin F.M1)) i) =
      MvPolynomial.X i := by
  rcases i with l | r
  · exact independentSubst_inl_castSucc F g l
  · exact independentSubst_inr F g r

lemma X_sub_rename_independentSubst_mem_span (F : FrobeniusFiniteFrame p E κ) (g : MvPolynomial (Fin F.m ⊕ Fin F.M1) κ) (i : Fin (F.m + 1) ⊕ Fin F.M1) :
    MvPolynomial.X i - MvPolynomial.rename (Sum.map (Fin.castSuccEmb : Fin F.m ↪ Fin (F.m + 1))
      (Function.Embedding.refl (Fin F.M1))) (independentSubst F g i) ∈
      Ideal.span (Set.range (enlargedRelations F Fin.castSuccEmb (Function.Embedding.refl (Fin F.M1)) (independentRelation F g))) := by
  rcases i with j | r
  · refine Fin.lastCases ?_ (fun l0 => ?_) j
    · rw [independentSubst_inl_last]
      exact Ideal.subset_span ⟨Fin.last _, enlargedRelations_last F _ _ _⟩
    · rw [independentSubst_inl_castSucc, MvPolynomial.rename_X]
      convert Ideal.zero_mem _ using 1; exact sub_eq_zero.2 rfl
  · rw [independentSubst_inr, MvPolynomial.rename_X]
    convert Ideal.zero_mem _ using 1; exact sub_eq_zero.2 rfl

noncomputable def addIndependentGenerator (F : FrobeniusFiniteFrame p E κ) (β : Fin F.m → E) (c : E) (hc0 : c ≠ 0) (hcP : c ∈ F.P)
    (g : MvPolynomial (Fin F.m ⊕ Fin F.M1) κ) : FrobeniusFiniteFrame p E κ :=
  enlarge F (enlargedMatrix F.M β c) (relCoeffAddZeroColumn F.a) Fin.castSuccEmb (Function.Embedding.refl _) (Nat.succ_pos _) (enlargedMatrix_diag_mem_perfectSubfield_and_ne_zero F β hc0 hcP)
    (enlargedMatrix_eq_zero_of_lt F β c) (enlargedMatrix_zero_zero F β c) (relCoeffAddZeroColumn_constRowIndex_eq_zero F) (exists_approxHom_constPBasis_eq_relCoeffAddZeroColumn F) (frameLinearForms_enlargedMatrix_sumMap F.M F.a β c (enlargedMatrix_inv F β hc0)) (independentRelation F g)
    (fun P => ⟨MvPolynomial.aeval (independentSubst F g) P, sub_rename_aeval_mem _ _ _ (X_sub_rename_independentSubst_mem_span F g) P⟩)

end

section
variable {p : ℕ} {E Pf κ : Type u} [NormedField E] [IsUltrametricDist E] [NormedField Pf] [IsUltrametricDist Pf]
  [Field κ] [CompleteSpace Pf]

theorem exists_frameEnlargement_isPIndependentOverClosure (F : FrobeniusFiniteFrame p E κ) (ι : E →+* Pf) (hι : ∀ y, ‖ι y‖ = ‖y‖) (x : Fin F.m → Pf)
    (hfv : IsFrameValues p F ι x) (hind : IsPIndependentOverClosure p F ι x) (g : MvPolynomial (Fin F.m ⊕ Fin F.M1) κ)
    (β : Fin F.m → E)
    (hβ : ∀ γ : Fin F.m → E, ‖evalPolynomialAtGenerators F ι x g - ∑ l, ι (β l) * x l‖ ≤ ‖evalPolynomialAtGenerators F ι x g - ∑ l, ι (γ l) * x l‖)
    (hd : evalPolynomialAtGenerators F ι x g - ∑ l, ι (β l) * x l ≠ 0) :
    ∃ (F' : FrobeniusFiniteFrame p E κ) (x' : Fin F'.m → Pf) (e : Fin F.m ↪ Fin F'.m) (e1 : Fin F.M1 ↪ Fin F'.M1)
      (ψ : Fin F'.m ⊕ Fin F'.M1 → MvPolynomial (Fin F.m ⊕ Fin F.M1) κ),
      FrameEnlargement F ι x F' x' e e1 ψ ∧ IsPIndependentOverClosure p F' ι x' ∧ ∃ i, ψ i = g := by
  classical
  have hι' : ∀ y, ‖ι y‖ ≤ ‖y‖ := fun y => (hι y).le
  obtain ⟨hx0, hx1, hon⟩ := hfv
  obtain ⟨c, hcP, hcn⟩ := F.onto ‖evalPolynomialAtGenerators F ι x g - ∑ l, ι (β l) * x l‖ (norm_nonneg _)
  have hc0 : c ≠ 0 := by rintro rfl; rw [norm_zero] at hcn; exact hd (norm_eq_zero.1 hcn.symm)
  have hinv := enlargedMatrix_inv F β hc0
  have hh := frameLinearForms_enlargedMatrix_sumMap F.M F.a β c hinv
  have hψ' : independentSubst F g ∘ Sum.map (Fin.castSuccEmb : Fin F.m ↪ Fin (F.m + 1)) (Function.Embedding.refl (Fin F.M1)) =
      MvPolynomial.X := funext (independentSubst_sumMap F g)
  let xn : Pf := (evalPolynomialAtGenerators F ι x g - ∑ l, ι (β l) * x l) * ι c⁻¹
  let x' : Fin (F.m + 1) → Pf := Fin.lastCases xn x
  have hxn : ‖xn‖ = 1 := by
    have hcpos : 0 < ‖c‖ := norm_pos_iff.2 hc0
    simp only [xn]
    rw [norm_mul, hι, norm_inv, ← hcn]; field_simp
  have hx'0 : x' ⟨0, Nat.succ_pos _⟩ = 1 := by simp only [x']; rw [mk_zero_eq_castSucc_mk_zero, Fin.lastCases_castSucc]; exact hx0
  have hx'1 : ∀ l, ‖x' l‖ ≤ 1 := by
    intro l
    refine Fin.lastCases ?_ (fun l0 => ?_) l
    · simp only [x', Fin.lastCases_last]; rw [hxn]
    · simp only [x', Fin.lastCases_castSucc]; exact hx1 l0
  have hxe : ∀ l, x' (Fin.castSuccEmb l) = x l := fun l => Fin.lastCases_castSucc (motive := fun _ => Pf) l
  have hfv' : IsFrameValues p (addIndependentGenerator F β c hc0 hcP g) ι x' :=
    ⟨hx'0, hx'1, fun b l => norm_le_norm_sum_lastCases ι hι x hon (evalPolynomialAtGenerators F ι x g) β hβ c hc0 hcn b l⟩
  have hval : ∀ i : Fin (F.m + 1) ⊕ Fin F.M1, generatorValue (addIndependentGenerator F β c hc0 hcP g) ι x' i = evalPolynomialAtGenerators F ι x (independentSubst F g i) := by
    intro i
    rcases i with j | r
    · induction j using Fin.lastCases with
      | last =>
        rw [independentSubst_inl_last]
        change evalFrame ι x' (restrictYZero (frameLinearForms (enlargedMatrix F.M β c) (relCoeffAddZeroColumn F.a) (Sum.inl (Fin.last F.m)))) = _
        rw [evalFrame_restrictYZero_frameLinearForms_inl (enlargedMatrix F.M β c) (relCoeffAddZeroColumn F.a) ι x' (Nat.succ_pos _) hι' hx'1 hx'0, hinv, Fin.sum_univ_castSucc]
        simp only [enlargedMatrixInv_last_castSucc, enlargedMatrixInv_last_last, x', Fin.lastCases_castSucc, Fin.lastCases_last, xn]
        have hu : ι c * ι c⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hc0, map_one]
        linear_combination (evalPolynomialAtGenerators F ι x g - ∑ l, ι (β l) * x l) * hu
      | cast l0 =>
        rw [independentSubst_inl_castSucc, evalPolynomialAtGenerators_X]
        exact generatorValue_sumMap (F' := addIndependentGenerator F β c hc0 hcP g) hh hxe (Sum.inl l0)
    · rw [independentSubst_inr, evalPolynomialAtGenerators_X]
      exact generatorValue_sumMap (F' := addIndependentGenerator F β c hc0 hcP g) hh hxe (Sum.inr r)
  have hExt : FrameEnlargement F ι x (addIndependentGenerator F β c hc0 hcP g) x' Fin.castSuccEmb (Function.Embedding.refl _) (independentSubst F g) := {
    xe := hxe
    fv := hfv'
    aacl := closureAdjoinRange_subset_of_forall_mem ι x x' fun l => by
      refine Fin.lastCases ?_ (fun l0 => ?_) l
      · simp only [x', Fin.lastCases_last, xn]
        rw [← mem_closedSubring_iff]
        exact Subring.mul_mem _ (Subring.sub_mem _ ((mem_closedSubring_iff ι x _).2 (evalPolynomialAtGenerators_mem_closureAdjoinRange F ι x g)) (sum_map_mul_mem_closedSubring ι x β))
          (map_mem_closedSubring ι x _)
      · simp only [x', Fin.lastCases_castSucc]
        rw [← mem_closedSubring_iff]; exact apply_mem_closedSubring ι x l0
    eP := rfl
    eρ := rfl
    eal := rfl
    ej := ⟨rfl, fun _ => rfl⟩
    es0 := ⟨rfl, fun _ => rfl⟩
    ess := ⟨rfl, fun _ => rfl, fun _ => rfl⟩
    ent := ⟨rfl, fun _ => rfl⟩
    ezero := Fin.ext rfl
    eM := fun l l' => enlargedMatrix_castSucc_castSucc F.M β c l l'
    eM0 := fun l l'' hl => by
      change enlargedMatrix F.M β c (Fin.castSucc l) l'' = 0
      induction l'' using Fin.lastCases with
      | last => exact enlargedMatrix_castSucc_last F.M β c l
      | cast k => exact absurd ⟨k, rfl⟩ hl
    ea := fun r l => relCoeffAddZeroColumn_castSucc F.a r l
    ea0 := fun r l'' hl => by
      change relCoeffAddZeroColumn F.a r l'' = 0
      induction l'' using Fin.lastCases with
      | last => exact relCoeffAddZeroColumn_last F.a r
      | cast k => exact absurd ⟨k, rfl⟩ hl
    eτ := ⟨rfl, fun _ => rfl⟩
    ψX := independentSubst_sumMap F g
    ideal := aeval_mem_span_iff_mem_span _ (independentSubst F g) F.f (enlargedRelations F Fin.castSuccEmb (Function.Embedding.refl _) (independentRelation F g))
      (fun i => Ideal.subset_span ⟨Fin.castSucc i, enlargedRelations_castSucc F _ _ _ i⟩)
      (fun k => by
        induction k using Fin.lastCases with
        | last =>
          rw [enlargedRelations_last, independentRelation, map_sub, MvPolynomial.aeval_X, independentSubst_inl_last, MvPolynomial.aeval_rename, hψ',
            MvPolynomial.aeval_X_left_apply, sub_self]
          exact Ideal.zero_mem _
        | cast i =>
          rw [enlargedRelations_castSucc, MvPolynomial.aeval_rename, hψ', MvPolynomial.aeval_X_left_apply]
          exact Ideal.subset_span ⟨i, rfl⟩)
      (X_sub_rename_independentSubst_mem_span F g)
    ealT := fun _ => rfl
    ehXY := hh
    val := hval }
  exact ⟨addIndependentGenerator F β c hc0 hcP g, x', _, _, _, hExt, isPIndependentOverClosure_enlarge hExt hι' hx1 hind, ⟨Sum.inl (Fin.last _), independentSubst_inl_last F g⟩⟩

end

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.FrameEnlargementMatrix

end IndependentGenerator

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.FrameEnlargementMatrix
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction Desingularization.LogResolution.DeckTransformations.PBasisPowerSpan

section
variable {E : Type u} [NormedField E] {m M1 : ℕ}

noncomputable def relCoeffAddRow (a : Matrix (Fin M1) (Fin m) E) (w : Fin m → E) : Matrix (Fin (M1 + 1)) (Fin m) E :=
  fun r l => Fin.lastCases (w l) (fun r0 => a r0 l) r

@[simp] lemma relCoeffAddRow_castSucc (a : Matrix (Fin M1) (Fin m) E) (w : Fin m → E) (r : Fin M1) (l : Fin m) :
    relCoeffAddRow a w (Fin.castSucc r) l = a r l := by simp [relCoeffAddRow]
@[simp] lemma relCoeffAddRow_last (a : Matrix (Fin M1) (Fin m) E) (w : Fin m → E) (l : Fin m) :
    relCoeffAddRow a w (Fin.last M1) l = w l := by simp [relCoeffAddRow]

lemma frameLinearForms_relCoeffAddRow_inl (M : Matrix (Fin m) (Fin m) E) (a : Matrix (Fin M1) (Fin m) E) (w : Fin m → E) (l : Fin m) :
    frameLinearForms M (relCoeffAddRow a w) (Sum.inl l) =
      rename ((Function.Embedding.refl (Fin m)).sumMap (Fin.castSuccEmb : Fin M1 ↪ Fin (M1 + 1))) (frameLinearForms M a (Sum.inl l)) := by
  simp only [frameLinearForms, Sum.elim_inl, map_sum, map_mul, rename_C]
  refine Finset.sum_congr rfl fun l' _ => ?_
  rw [rename_frameCoordInl _ _ _ (by simp)]
  rfl

lemma frameLinearForms_relCoeffAddRow_sumMap (M : Matrix (Fin m) (Fin m) E) (a : Matrix (Fin M1) (Fin m) E) (w : Fin m → E) (i : Fin m ⊕ Fin M1) :
    frameLinearForms M (relCoeffAddRow a w) (Sum.map (Function.Embedding.refl (Fin m)) (Fin.castSuccEmb : Fin M1 ↪ Fin (M1 + 1)) i) =
      rename ((Function.Embedding.refl (Fin m)).sumMap (Fin.castSuccEmb : Fin M1 ↪ Fin (M1 + 1))) (frameLinearForms M a i) := by
  rcases i with l | r
  · exact frameLinearForms_relCoeffAddRow_inl M a w l
  · change X (Sum.inr (Fin.castSucc r)) + ∑ l, C (relCoeffAddRow a w (Fin.castSucc r) l) * frameLinearForms M (relCoeffAddRow a w) (Sum.inl l) =
      rename _ (X (Sum.inr r) + ∑ l, C (a r l) * frameLinearForms M a (Sum.inl l))
    rw [map_add, rename_X, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [relCoeffAddRow_castSucc, frameLinearForms_relCoeffAddRow_inl M a w l, map_mul, rename_C]

end

section
variable {p : ℕ} {E κ : Type u} [NormedField E] [IsUltrametricDist E] [Field κ]

lemma relCoeffAddRow_constRowIndex_eq_zero (F : FrobeniusFiniteFrame p E κ) (w : Fin F.m → E) : ∀ i (l : Fin F.m), (l : ℕ) ≠ 0 →
    relCoeffAddRow F.a w ((Fin.castSuccEmb : Fin F.M1 ↪ Fin (F.M1 + 1)) (F.tIdx i)) l = 0 := by
  intro i l h
  change relCoeffAddRow F.a w (Fin.castSucc (F.tIdx i)) l = 0
  rw [relCoeffAddRow_castSucc]; exact F.t_row i l h

lemma exists_approxHom_constPBasis_eq_relCoeffAddRow (F : FrobeniusFiniteFrame p E κ) (w : Fin F.m → E) : ∀ i, ∃ i', F.al (F.s0 i) =
    relCoeffAddRow F.a w ((Fin.castSuccEmb : Fin F.M1 ↪ Fin (F.M1 + 1)) (F.tIdx i')) ⟨0, F.m_pos⟩ := by
  intro i
  obtain ⟨i', hi'⟩ := F.s0_t i
  exact ⟨i', by change _ = relCoeffAddRow F.a w (Fin.castSucc (F.tIdx i')) _; rw [relCoeffAddRow_castSucc]; exact hi'⟩

noncomputable def dependentRelation (F : FrobeniusFiniteFrame p E κ) (g : MvPolynomial (Fin F.m ⊕ Fin F.M1) κ) :
    MvPolynomial (Fin F.m ⊕ Fin (F.M1 + 1)) κ :=
  MvPolynomial.X (Sum.inr (Fin.last F.M1)) -
    MvPolynomial.rename (Sum.map (Function.Embedding.refl (Fin F.m)) (Fin.castSuccEmb : Fin F.M1 ↪ Fin (F.M1 + 1))) g

noncomputable def dependentSubst (F : FrobeniusFiniteFrame p E κ) (g : MvPolynomial (Fin F.m ⊕ Fin F.M1) κ) :
    Fin F.m ⊕ Fin (F.M1 + 1) → MvPolynomial (Fin F.m ⊕ Fin F.M1) κ :=
  Sum.elim (fun l => MvPolynomial.X (Sum.inl l)) (Fin.lastCases g (fun r => MvPolynomial.X (Sum.inr r)))

lemma dependentSubst_inr_last (F : FrobeniusFiniteFrame p E κ) (g : MvPolynomial (Fin F.m ⊕ Fin F.M1) κ) : dependentSubst F g (Sum.inr (Fin.last F.M1)) = g := by
  simp [dependentSubst]
lemma dependentSubst_inr_castSucc (F : FrobeniusFiniteFrame p E κ) (g : MvPolynomial (Fin F.m ⊕ Fin F.M1) κ) (r : Fin F.M1) :
    dependentSubst F g (Sum.inr (Fin.castSucc r)) = MvPolynomial.X (Sum.inr r) := by simp [dependentSubst]
lemma dependentSubst_inl (F : FrobeniusFiniteFrame p E κ) (g : MvPolynomial (Fin F.m ⊕ Fin F.M1) κ) (l : Fin F.m) :
    dependentSubst F g (Sum.inl l) = MvPolynomial.X (Sum.inl l) := by simp [dependentSubst]

lemma dependentSubst_sumMap_castSucc (F : FrobeniusFiniteFrame p E κ) (g : MvPolynomial (Fin F.m ⊕ Fin F.M1) κ) (i : Fin F.m ⊕ Fin F.M1) :
    dependentSubst F g (Sum.map (Function.Embedding.refl (Fin F.m)) (Fin.castSuccEmb : Fin F.M1 ↪ Fin (F.M1 + 1)) i) =
      MvPolynomial.X i := by
  rcases i with l | r
  · exact dependentSubst_inl F g l
  · exact dependentSubst_inr_castSucc F g r

lemma X_sub_rename_dependentSubst_mem_span (F : FrobeniusFiniteFrame p E κ) (g : MvPolynomial (Fin F.m ⊕ Fin F.M1) κ) (i : Fin F.m ⊕ Fin (F.M1 + 1)) :
    MvPolynomial.X i - MvPolynomial.rename (Sum.map (Function.Embedding.refl (Fin F.m))
      (Fin.castSuccEmb : Fin F.M1 ↪ Fin (F.M1 + 1))) (dependentSubst F g i) ∈
      Ideal.span (Set.range (enlargedRelations F (Function.Embedding.refl _) Fin.castSuccEmb (dependentRelation F g))) := by
  rcases i with l | j
  · rw [dependentSubst_inl, MvPolynomial.rename_X]
    convert Ideal.zero_mem _ using 1; exact sub_eq_zero.2 rfl
  · refine Fin.lastCases ?_ (fun r => ?_) j
    · rw [dependentSubst_inr_last]
      exact Ideal.subset_span ⟨Fin.last _, enlargedRelations_last F _ _ _⟩
    · rw [dependentSubst_inr_castSucc, MvPolynomial.rename_X]
      convert Ideal.zero_mem _ using 1; exact sub_eq_zero.2 rfl

noncomputable def addDependentGenerator (F : FrobeniusFiniteFrame p E κ) (w : Fin F.m → E) (g : MvPolynomial (Fin F.m ⊕ Fin F.M1) κ) : FrobeniusFiniteFrame p E κ :=
  enlarge F F.M (relCoeffAddRow F.a w) (Function.Embedding.refl _) Fin.castSuccEmb F.m_pos F.diag F.tri F.M00 (relCoeffAddRow_constRowIndex_eq_zero F w)
    (exists_approxHom_constPBasis_eq_relCoeffAddRow F w) (frameLinearForms_relCoeffAddRow_sumMap F.M F.a w) (dependentRelation F g)
    (fun P => ⟨MvPolynomial.aeval (dependentSubst F g) P, sub_rename_aeval_mem _ _ _ (X_sub_rename_dependentSubst_mem_span F g) P⟩)

end

section
variable {E Pf : Type u} [NormedField E] [IsUltrametricDist E] [NormedField Pf] [IsUltrametricDist Pf]
  [CompleteSpace Pf]

lemma evalFrame_restrictYZero_relCoeffAddRow_last {m M1 : ℕ} (M : Matrix (Fin m) (Fin m) E) (hM : M * M⁻¹ = 1) (a : Matrix (Fin M1) (Fin m) E)
    (β : Fin m → E) (ι : E →+* Pf) (hι : ∀ y, ‖ι y‖ ≤ ‖y‖) (x : Fin m → Pf) (hm : 0 < m)
    (hx1 : ∀ l, ‖x l‖ ≤ 1) (hx0 : x ⟨0, hm⟩ = 1) :
    evalFrame ι x (restrictYZero (frameLinearForms M (relCoeffAddRow a fun l => ∑ k, β k * M k l) (Sum.inr (Fin.last M1)))) =
      ∑ k, ι (β k) * x k := by
  have hE : ∀ l', ∑ l, (∑ k, β k * M k l) * M⁻¹ l l' = β l' := by
    intro l'
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc, ← Finset.mul_sum, ← Matrix.mul_apply, hM, Matrix.one_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hP : ∀ l', ∑ l, ι (∑ k, β k * M k l) * ι (M⁻¹ l l') = ι (β l') := by
    intro l'; rw [← hE l', map_sum]; simp only [map_mul]
  change evalFrame ι x (restrictYZero ((X (Sum.inr (Fin.last M1)) : MvPowerSeries (Fin m ⊕ Fin (M1 + 1)) E) +
    ∑ l, C (relCoeffAddRow a (fun l => ∑ k, β k * M k l) (Fin.last M1) l) *
      frameLinearForms M (relCoeffAddRow a fun l => ∑ k, β k * M k l) (Sum.inl l))) = _
  have hr : ∀ l, Desingularization.NonarchimedeanAnalysis.IsRestricted (restrictYZero (frameLinearForms M (relCoeffAddRow a fun l => ∑ k, β k * M k l) (Sum.inl l))) := by
    intro l
    rw [restrictYZero_eq_setYZeroRingHom]
    simp only [frameLinearForms, Sum.elim_inl, map_sum, map_mul, setYZeroRingHom_C, setYZeroRingHom_frameCoordInl]
    exact isRestricted_sum _ _ fun l' _ => isRestricted_mul (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_C _) (isRestricted_frameCoord l')
  rw [restrictYZero_add, restrictYZero_eq_setYZeroRingHom (X _), setYZeroRingHom_X_inr, zero_add, restrictYZero_eq_setYZeroRingHom, map_sum]
  simp only [map_mul, setYZeroRingHom_C, relCoeffAddRow_last]
  have hr' : ∀ l, Desingularization.NonarchimedeanAnalysis.IsRestricted (setYZeroRingHom (frameLinearForms M (relCoeffAddRow a fun l => ∑ k, β k * M k l) (Sum.inl l))) := fun l => by
    rw [← restrictYZero_eq_setYZeroRingHom]; exact hr l
  have hv' : ∀ l, evalFrame ι x (setYZeroRingHom (frameLinearForms M (relCoeffAddRow a fun l => ∑ k, β k * M k l) (Sum.inl l))) =
      ∑ l', ι ((M)⁻¹ l l') * x l' := fun l => by
    rw [← restrictYZero_eq_setYZeroRingHom]; exact evalFrame_restrictYZero_frameLinearForms_inl M (relCoeffAddRow a fun l => ∑ k, β k * M k l) ι x hm hι hx1 hx0 l
  rw [evalFrame_sum hι hx1 _ _ fun l _ => isRestricted_mul (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_C _) (hr' l)]
  calc ∑ l, evalFrame ι x (C (∑ k, β k * M k l) * setYZeroRingHom (frameLinearForms M (relCoeffAddRow a fun l => ∑ k, β k * M k l) (Sum.inl l)))
      = ∑ l, ι (∑ k, β k * M k l) * ∑ l', ι (M⁻¹ l l') * x l' :=
        Finset.sum_congr rfl fun l _ => by rw [evalFrame_mul hι hx1 (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_C _) (hr' l), evalFrame_C, hv' l]
    _ = ∑ l, ∑ l', ι (∑ k, β k * M k l) * (ι (M⁻¹ l l') * x l') :=
        Finset.sum_congr rfl fun l _ => Finset.mul_sum _ _ _
    _ = ∑ l', ∑ l, ι (∑ k, β k * M k l) * (ι (M⁻¹ l l') * x l') := Finset.sum_comm
    _ = ∑ l', ι (β l') * x l' := Finset.sum_congr rfl fun l' _ => by
        rw [← hP l', Finset.sum_mul]
        exact Finset.sum_congr rfl fun l _ => by ring

end

section
variable {p : ℕ} {E Pf κ : Type u} [NormedField E] [IsUltrametricDist E] [NormedField Pf] [IsUltrametricDist Pf]
  [Field κ] [CompleteSpace Pf]

theorem exists_frameEnlargement_of_eval_eq_linear (F : FrobeniusFiniteFrame p E κ) (ι : E →+* Pf) (hι : ∀ y, ‖ι y‖ = ‖y‖) (x : Fin F.m → Pf)
    (hfv : IsFrameValues p F ι x) (hind : IsPIndependentOverClosure p F ι x) (g : MvPolynomial (Fin F.m ⊕ Fin F.M1) κ)
    (β : Fin F.m → E) (hd : evalPolynomialAtGenerators F ι x g = ∑ l, ι (β l) * x l) :
    ∃ (F' : FrobeniusFiniteFrame p E κ) (x' : Fin F'.m → Pf) (e : Fin F.m ↪ Fin F'.m) (e1 : Fin F.M1 ↪ Fin F'.M1)
      (ψ : Fin F'.m ⊕ Fin F'.M1 → MvPolynomial (Fin F.m ⊕ Fin F.M1) κ),
      FrameEnlargement F ι x F' x' e e1 ψ ∧ IsPIndependentOverClosure p F' ι x' ∧ ∃ i, ψ i = g := by
  classical
  have hι' : ∀ y, ‖ι y‖ ≤ ‖y‖ := fun y => (hι y).le
  obtain ⟨hx0, hx1, hon⟩ := hfv
  set w : Fin F.m → E := fun l => ∑ k, β k * F.M k l with hw
  have hM : F.M * F.M⁻¹ = 1 := WeightedRelationIdeal.matrix_mul_inv (F := F)
  have hh := frameLinearForms_relCoeffAddRow_sumMap F.M F.a w
  have hψ' : dependentSubst F g ∘ Sum.map (Function.Embedding.refl (Fin F.m)) (Fin.castSuccEmb : Fin F.M1 ↪ Fin (F.M1 + 1)) =
      MvPolynomial.X := funext (dependentSubst_sumMap_castSucc F g)
  have hxe : ∀ l, x ((Function.Embedding.refl (Fin F.m)) l) = x l := fun _ => rfl
  have hval : ∀ i : Fin F.m ⊕ Fin (F.M1 + 1), generatorValue (addDependentGenerator F w g) ι x i = evalPolynomialAtGenerators F ι x (dependentSubst F g i) := by
    intro i
    rcases i with l | j
    · rw [dependentSubst_inl, evalPolynomialAtGenerators_X]
      exact generatorValue_sumMap (F' := addDependentGenerator F w g) hh hxe (Sum.inl l)
    · induction j using Fin.lastCases with
      | last =>
        rw [dependentSubst_inr_last, hd]
        exact evalFrame_restrictYZero_relCoeffAddRow_last F.M hM F.a β ι hι' x F.m_pos hx1 hx0
      | cast r =>
        rw [dependentSubst_inr_castSucc, evalPolynomialAtGenerators_X]
        exact generatorValue_sumMap (F' := addDependentGenerator F w g) hh hxe (Sum.inr r)
  have hExt : FrameEnlargement F ι x (addDependentGenerator F w g) x (Function.Embedding.refl _) Fin.castSuccEmb (dependentSubst F g) := {
    xe := hxe
    fv := ⟨hx0, hx1, hon⟩
    aacl := fun _ h => h
    eP := rfl
    eρ := rfl
    eal := rfl
    ej := ⟨rfl, fun _ => rfl⟩
    es0 := ⟨rfl, fun _ => rfl⟩
    ess := ⟨rfl, fun _ => rfl, fun _ => rfl⟩
    ent := ⟨rfl, fun _ => rfl⟩
    ezero := rfl
    eM := fun _ _ => rfl
    eM0 := fun l l'' hl => absurd ⟨l'', rfl⟩ hl
    ea := fun r l => relCoeffAddRow_castSucc F.a w r l
    ea0 := fun r l'' hl => absurd ⟨l'', rfl⟩ hl
    eτ := ⟨rfl, fun _ => rfl⟩
    ψX := dependentSubst_sumMap_castSucc F g
    ideal := aeval_mem_span_iff_mem_span _ (dependentSubst F g) F.f (enlargedRelations F (Function.Embedding.refl _) Fin.castSuccEmb (dependentRelation F g))
      (fun i => Ideal.subset_span ⟨Fin.castSucc i, enlargedRelations_castSucc F _ _ _ i⟩)
      (fun k => by
        induction k using Fin.lastCases with
        | last =>
          rw [enlargedRelations_last, dependentRelation, map_sub, MvPolynomial.aeval_X, dependentSubst_inr_last, MvPolynomial.aeval_rename, hψ',
            MvPolynomial.aeval_X_left_apply, sub_self]
          exact Ideal.zero_mem _
        | cast i =>
          rw [enlargedRelations_castSucc, MvPolynomial.aeval_rename, hψ', MvPolynomial.aeval_X_left_apply]
          exact Ideal.subset_span ⟨i, rfl⟩)
      (X_sub_rename_dependentSubst_mem_span F g)
    ealT := fun _ => rfl
    ehXY := hh
    val := hval }
  exact ⟨addDependentGenerator F w g, x, _, _, _, hExt, isPIndependentOverClosure_enlarge hExt hι' hx1 hind, ⟨Sum.inr (Fin.last _), dependentSubst_inr_last F g⟩⟩

end

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.FrameEnlargementMatrix

end DependentGenerator

section FrameEnlargementSphericallyComplete

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.FrameEnlargementMatrix
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction Desingularization.LogResolution.DeckTransformations.PBasisPowerSpan

section
variable {p : ℕ} {E Pf κ : Type u} [NormedField E] [IsUltrametricDist E] [NormedField Pf] [IsUltrametricDist Pf]
  [Field κ] [CompleteSpace Pf]

theorem exists_frameEnlargement_of_sphericallyComplete (F : FrobeniusFiniteFrame p E κ) (ι : E →+* Pf) (hι : ∀ y, ‖ι y‖ = ‖y‖) (x : Fin F.m → Pf)
    (hsc : Desingularization.AbsorbingWords.SphericallyComplete (⊤ : Subfield E))
    (hfv : IsFrameValues p F ι x) (hind : IsPIndependentOverClosure p F ι x) (g : MvPolynomial (Fin F.m ⊕ Fin F.M1) κ) :
    ∃ (F' : FrobeniusFiniteFrame p E κ) (x' : Fin F'.m → Pf) (e : Fin F.m ↪ Fin F'.m) (e1 : Fin F.M1 ↪ Fin F'.M1)
      (ψ : Fin F'.m ⊕ Fin F'.M1 → MvPolynomial (Fin F.m ⊕ Fin F.M1) κ),
      FrameEnlargement F ι x F' x' e e1 ψ ∧ IsPIndependentOverClosure p F' ι x' ∧ ∃ i, ψ i = g := by
  obtain ⟨β, hβ⟩ := exists_best_approximation ι hι x hfv.2.1 hfv.2.2 hsc (evalPolynomialAtGenerators F ι x g)
  by_cases hd : evalPolynomialAtGenerators F ι x g - ∑ l, ι (β l) * x l = 0
  · exact exists_frameEnlargement_of_eval_eq_linear F ι hι x hfv hind g β (sub_eq_zero.1 hd)
  · exact exists_frameEnlargement_isPIndependentOverClosure F ι hι x hfv hind g β hβ hd

lemma coe_sumMap_refl {m M1 : ℕ} :
    ⇑((Function.Embedding.refl (Fin m)).sumMap (Function.Embedding.refl (Fin M1))) = id := by
  funext i
  rcases i with i | i <;> rfl

lemma sum_map_refl_apply {m M1 : ℕ} (i : Fin m ⊕ Fin M1) :
    Sum.map (Function.Embedding.refl (Fin m)) (Function.Embedding.refl (Fin M1)) i = i := by
  rcases i with i | i <;> rfl

theorem frameEnlargement_refl (F : FrobeniusFiniteFrame p E κ) (ι : E →+* Pf) (x : Fin F.m → Pf) (hfv : IsFrameValues p F ι x) :
    FrameEnlargement F ι x F x (Function.Embedding.refl _) (Function.Embedding.refl _) MvPolynomial.X where
  xe _ := rfl
  fv := hfv
  aacl := fun _ h => h
  eP := rfl
  eρ := rfl
  eal := rfl
  ej := ⟨rfl, fun _ => rfl⟩
  es0 := ⟨rfl, fun _ => rfl⟩
  ess := ⟨rfl, fun _ => rfl, fun b => (sum_map_refl_apply _).symm⟩
  ent := ⟨rfl, fun _ => rfl⟩
  ezero := rfl
  eM _ _ := rfl
  eM0 _ l'' hl := absurd ⟨l'', rfl⟩ hl
  ea _ _ := rfl
  ea0 _ l'' hl := absurd ⟨l'', rfl⟩ hl
  eτ := ⟨rfl, fun b => by
    change F.Tpol b = _
    rw [show (Sum.map ⇑(Function.Embedding.refl (Fin F.m)) ⇑(Function.Embedding.refl (Fin F.M1))) = id from
      funext sum_map_refl_apply, MvPolynomial.rename_id_apply]⟩
  ψX i := by rw [sum_map_refl_apply]
  ideal Q := by rw [MvPolynomial.aeval_X_left_apply]
  ealT c := by simp only [coe_sumMap_refl, rename_id_apply]
  ehXY i := by simp only [sum_map_refl_apply, coe_sumMap_refl, rename_id_apply]
  val i := (evalPolynomialAtGenerators_X F ι x i).symm

theorem exists_frameEnlargement_forall_mem_list (F : FrobeniusFiniteFrame p E κ) (ι : E →+* Pf) (hι : ∀ y, ‖ι y‖ = ‖y‖) (x : Fin F.m → Pf)
    (hsc : Desingularization.AbsorbingWords.SphericallyComplete (⊤ : Subfield E))
    (hfv : IsFrameValues p F ι x) (hind : IsPIndependentOverClosure p F ι x) (L : List (MvPolynomial (Fin F.m ⊕ Fin F.M1) κ)) :
    ∃ (F' : FrobeniusFiniteFrame p E κ) (x' : Fin F'.m → Pf) (e : Fin F.m ↪ Fin F'.m) (e1 : Fin F.M1 ↪ Fin F'.M1)
      (ψ : Fin F'.m ⊕ Fin F'.M1 → MvPolynomial (Fin F.m ⊕ Fin F.M1) κ),
      FrameEnlargement F ι x F' x' e e1 ψ ∧ IsPIndependentOverClosure p F' ι x' ∧ ∀ g ∈ L, ∃ i, ψ i = g := by
  induction L with
  | nil => exact ⟨F, x, _, _, _, frameEnlargement_refl F ι x hfv, hind, fun g hg => absurd hg List.not_mem_nil⟩
  | cons g L ih =>
    obtain ⟨F1, x1, e, e1, ψ, h1, ind1, hL⟩ := ih
    obtain ⟨F2, x2, e', e1', ψ', h2, ind2, i, hi⟩ :=
      exists_frameEnlargement_of_sphericallyComplete F1 ι hι x1 hsc h1.fv ind1 (MvPolynomial.rename (Sum.map e e1) g)
    refine ⟨F2, x2, _, _, _, FrameEnlargement.trans h1 h2 (fun y => (hι y).le) hfv.2.1, ind2, fun g' hg' => ?_⟩
    rcases List.mem_cons.1 hg' with rfl | hg'
    · exact ⟨i, by simp only [hi, aeval_rename_of_frameEnlargement h1]⟩
    · obtain ⟨j, hj⟩ := hL g' hg'
      exact ⟨Sum.map e' e1' j, by simp only [h2.ψX, MvPolynomial.aeval_X, hj]⟩

end

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.FrameEnlargementMatrix

end FrameEnlargementSphericallyComplete

section NormalizingFamily

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.FrameEnlargementMatrix
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction Desingularization.LogResolution.DeckTransformations.PBasisPowerSpan

variable (p : ℕ)

def ExistsNormalizingFamily : Prop :=
  ∀ (E Pf : Type u) [NormedField E] [IsUltrametricDist E] [CharP E p] [CompleteSpace E] [NormedField Pf]
    [IsUltrametricDist Pf] [CompleteSpace Pf] (κ : Type u) [Field κ] (F : FrobeniusFiniteFrame p E κ) (ι : E →+* Pf)
    (x : Fin F.m → Pf), (∀ y, ‖ι y‖ = ‖y‖) → IsFrameValues p F ι x → IsPIndependentOverClosure p F ι x → (∀ i, evalFrame ι x (F.relationsAtZero i) = 0) →
    (∀ y ∈ closureAdjoinRange ι x, ∃ c : MvPowerSeries (Fin F.m) E, Desingularization.NonarchimedeanAnalysis.IsRestricted c ∧ (∀ I, ‖coeff I c‖ ≤ ‖y‖) ∧ evalFrame ι x c = y) →
    ∃ (n : ℕ) (Q : Fin n → MvPolynomial (Fin F.m ⊕ Fin F.M1) κ),
      ∀ (F' : FrobeniusFiniteFrame p E κ) (x' : Fin F'.m → Pf) (e : Fin F.m ↪ Fin F'.m) (e1 : Fin F.M1 ↪ Fin F'.M1)
        (ψ : Fin F'.m ⊕ Fin F'.M1 → MvPolynomial (Fin F.m ⊕ Fin F.M1) κ),
        FrameEnlargement F ι x F' x' e e1 ψ → (∀ i, ∃ j, ψ j = Q i) →
          ∀ G : MvPowerSeries (Fin F'.m) E, Desingularization.NonarchimedeanAnalysis.IsRestricted G → evalFrame ι x' G = 0 → F'.MemIdealRelationsAtZeroWithUnit G

variable {p}

lemma evalFrame_eq_zero_of_memIdealRelationsAtZeroWithUnit {E Pf κ : Type u} [NormedField E] [IsUltrametricDist E] [NormedField Pf] [IsUltrametricDist Pf]
    [CompleteSpace Pf] [Field κ] (F : FrobeniusFiniteFrame p E κ) (ι : E →+* Pf) (x : Fin F.m → Pf) (hι : ∀ y, ‖ι y‖ ≤ ‖y‖)
    (hfv : IsFrameValues p F ι x) (h0 : ∀ i, evalFrame ι x (F.relationsAtZero i) = 0) {G : MvPowerSeries (Fin F.m) E}
    (hG : F.MemIdealRelationsAtZeroWithUnit G) : evalFrame ι x G = 0 := by
  obtain ⟨q, q0, hq, hq0, rfl⟩ := hG
  have hx1 := hfv.2.1
  have hX : Desingularization.NonarchimedeanAnalysis.IsRestricted (X ⟨0, F.m_pos⟩ - 1 : MvPowerSeries (Fin F.m) E) := isRestricted_sub (isRestricted_X _) isRestricted_one
  rw [evalFrame_add hι hx1 (isRestricted_sum _ _ fun i _ => isRestricted_mul (hq i) (isRestricted_relationsAtZero F i)) (isRestricted_mul hq0 hX),
    evalFrame_sum hι hx1 _ _ fun i _ => isRestricted_mul (hq i) (isRestricted_relationsAtZero F i), evalFrame_mul hι hx1 hq0 hX,
    evalFrame_sub hι hx1 (isRestricted_X _) isRestricted_one, evalFrame_X, evalFrame_one, hfv.1, sub_self, mul_zero, add_zero]
  exact Finset.sum_eq_zero fun i _ => by rw [evalFrame_mul hι hx1 (hq i) (isRestricted_relationsAtZero F i), h0 i, mul_zero]

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.FrameEnlargementMatrix

end NormalizingFamily
