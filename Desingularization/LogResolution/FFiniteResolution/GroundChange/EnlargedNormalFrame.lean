module

public import Desingularization.LogResolution.FFiniteResolution.GroundChange.ClosedSubring
public import Desingularization.LogResolution.PurelyInseparableApproximation.PolynomialCoefficientApproximation
public import Desingularization.LogResolution.FFiniteResolution.GroundChange.NormalizingFamily

@[expose] public section

section FrameEnlargementKernel

section SubstAtYZero

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.FrameEnlargementMatrix
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction Desingularization.LogResolution.DeckTransformations.PBasisPowerSpan

section
variable {p : ℕ} {E κ : Type u} [NormedField E] [IsUltrametricDist E] [Field κ]

noncomputable def substAtYZero (F : FrobeniusFiniteFrame p E κ) (Q : MvPolynomial (Fin F.m ⊕ Fin F.M1) κ) : MvPowerSeries (Fin F.m) E :=
  restrictYZero (MvPolynomial.eval₂ F.alT (frameLinearForms F.M F.a) Q)

lemma substAtYZero_mul (F : FrobeniusFiniteFrame p E κ) (Q Q' : MvPolynomial (Fin F.m ⊕ Fin F.M1) κ) : substAtYZero F (Q * Q') = substAtYZero F Q * substAtYZero F Q' := by
  unfold substAtYZero; rw [MvPolynomial.eval₂_mul, restrictYZero_mul]

lemma substAtYZero_one (F : FrobeniusFiniteFrame p E κ) : substAtYZero F 1 = 1 := by
  unfold substAtYZero; rw [MvPolynomial.eval₂_one, restrictYZero_eq_setYZeroRingHom, map_one]

lemma substAtYZero_X (F : FrobeniusFiniteFrame p E κ) (i) : substAtYZero F (MvPolynomial.X i) = restrictYZero (frameLinearForms F.M F.a i) := by
  unfold substAtYZero; rw [MvPolynomial.eval₂_X]

lemma isRestricted_substAtYZero (F : FrobeniusFiniteFrame p E κ) (Q) : Desingularization.NonarchimedeanAnalysis.IsRestricted (substAtYZero F Q) := isRestricted_restrictYZero_eval₂ F Q

lemma restrictYZero_frameLinearForms_inl {m M1 : ℕ} (M : Matrix (Fin m) (Fin m) E) (a : Matrix (Fin M1) (Fin m) E) (l : Fin m) :
    restrictYZero (frameLinearForms M a (Sum.inl l)) = ∑ l', C (M⁻¹ l l') * frameCoord l' := by
  rw [restrictYZero_eq_setYZeroRingHom]
  simp only [frameLinearForms, Sum.elim_inl, map_sum, map_mul, setYZeroRingHom_C, setYZeroRingHom_frameCoordInl]

lemma exists_restrictYZero_frameLinearForms_eq_linear {m M1 : ℕ} (M : Matrix (Fin m) (Fin m) E) (a : Matrix (Fin M1) (Fin m) E) (i : Fin m ⊕ Fin M1) :
    ∃ b : Fin m → E, restrictYZero (frameLinearForms M a i) = ∑ l', C (b l') * frameCoord l' := by
  rcases i with l | r
  · exact ⟨_, restrictYZero_frameLinearForms_inl M a l⟩
  · refine ⟨fun l' => ∑ l, a r l * M⁻¹ l l', ?_⟩
    rw [restrictYZero_eq_setYZeroRingHom]
    simp only [frameLinearForms, Sum.elim_inr, map_add, map_sum, map_mul, setYZeroRingHom_C, setYZeroRingHom_frameCoordInl, setYZeroRingHom_X_inr, zero_add, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma frameCoord_eq_sum (F : FrobeniusFiniteFrame p E κ) (l : Fin F.m) :
    (frameCoord l : MvPowerSeries (Fin F.m) E) = ∑ l', C (F.M l l') * restrictYZero (frameLinearForms F.M F.a (Sum.inl l')) := by
  classical
  simp only [restrictYZero_frameLinearForms_inl, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h := WeightedRelationIdeal.matrix_mul_inv (F := F)
  have : ∀ k, ∑ l', C (F.M l l') * (C (F.M⁻¹ l' k) * (frameCoord k : MvPowerSeries (Fin F.m) E)) =
      C ((1 : Matrix (Fin F.m) (Fin F.m) E) l k) * frameCoord k := fun k => by
    rw [← h, Matrix.mul_apply, map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => by rw [map_mul, mul_assoc]
  simp only [this, Matrix.one_apply]
  rw [Finset.sum_eq_single l]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

lemma memSpanRestrictedMultipliers_X_sub_frameCoord (F : FrobeniusFiniteFrame p E κ) (l : Fin F.m) : MemSpanRestrictedMultipliers (idealGenerators F) (X l - frameCoord l) := by
  unfold frameCoord
  split_ifs with h
  · have : l = ⟨0, F.m_pos⟩ := Fin.ext h
    subst this
    have := memSpanRestrictedMultipliers_generator (g := idealGenerators F) (Fin.last F.nf)
    simpa [idealGenerators] using this
  · rw [sub_self]; exact memSpanRestrictedMultipliers_zero

def IsLinearCombinationModIdeal (F : FrobeniusFiniteFrame p E κ) (G : MvPowerSeries (Fin F.m) E) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (c : ι → E) (Q : ι → MvPolynomial (Fin F.m ⊕ Fin F.M1) κ),
    MemSpanRestrictedMultipliers (idealGenerators F) (G - ∑ i, C (c i) * substAtYZero F (Q i))

lemma isRestricted_sum_C_mul_substAtYZero (F : FrobeniusFiniteFrame p E κ) {ι : Type} [Fintype ι] (c : ι → E) (Q : ι → MvPolynomial (Fin F.m ⊕ Fin F.M1) κ) :
    Desingularization.NonarchimedeanAnalysis.IsRestricted (∑ i, C (c i) * substAtYZero F (Q i)) :=
  isRestricted_sum _ _ fun i _ => isRestricted_mul (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_C _) (isRestricted_substAtYZero F _)

lemma isLinearCombinationModIdeal_coe (F : FrobeniusFiniteFrame p E κ) (P : MvPolynomial (Fin F.m) E) : IsLinearCombinationModIdeal F (P : MvPowerSeries (Fin F.m) E) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨Unit, inferInstance, fun _ => a, fun _ => 1, ?_⟩
    simp only [Finset.univ_unique, Finset.sum_singleton, substAtYZero_one, mul_one, MvPolynomial.coe_C, sub_self]
    exact memSpanRestrictedMultipliers_zero
  | add P Q hP hQ =>
    obtain ⟨ι, _, c, R, h⟩ := hP
    obtain ⟨ι', _, c', R', h'⟩ := hQ
    refine ⟨ι ⊕ ι', inferInstance, Sum.elim c c', Sum.elim R R', ?_⟩
    have := memSpanRestrictedMultipliers_add h h'
    rw [Fintype.sum_sum_type, MvPolynomial.coe_add]
    simp only [Sum.elim_inl, Sum.elim_inr]
    convert this using 1; ring
  | mul_X P l hP =>
    obtain ⟨ι, _, c, R, h⟩ := hP
    refine ⟨ι × Fin F.m, inferInstance, fun z => c z.1 * F.M l z.2,
      fun z => R z.1 * MvPolynomial.X (Sum.inl z.2), ?_⟩
    have e1 : ∑ z : ι × Fin F.m, C (c z.1 * F.M l z.2) * substAtYZero F (R z.1 * MvPolynomial.X (Sum.inl z.2)) =
        (∑ i, C (c i) * substAtYZero F (R i)) * frameCoord l := by
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [frameCoord_eq_sum F l, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [substAtYZero_mul, substAtYZero_X, map_mul]; ring
    rw [e1, MvPolynomial.coe_mul, MvPolynomial.coe_X]
    have h1 := memSpanRestrictedMultipliers_mul (X l) (isRestricted_X l) h
    have h2 := memSpanRestrictedMultipliers_mul _ (isRestricted_sum_C_mul_substAtYZero F c R) (memSpanRestrictedMultipliers_X_sub_frameCoord F l)
    convert memSpanRestrictedMultipliers_add h1 h2 using 1; ring

lemma supNorm_rename_le {m m' : ℕ} (e : Fin m ↪ Fin m') {G : MvPowerSeries (Fin m) E} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ I, ‖coeff I G‖ ≤ c) : Desingularization.NonarchimedeanAnalysis.supNorm (rename e G) ≤ c :=
  supNorm_le_of_forall_norm_coeff_le fun K => by
    rw [coeff_rename_of_embedding]; split_ifs
    · exact h _
    · simpa using hc

lemma supNorm_sum_C_mul_frameCoord_le {m : ℕ} (b : Fin m → E) {c : ℝ} (hc : 0 ≤ c) (h : ∀ l, ‖b l‖ ≤ c) :
    Desingularization.NonarchimedeanAnalysis.supNorm (∑ l, C (b l) * (frameCoord l : MvPowerSeries (Fin m) E)) ≤ c :=
  supNorm_le_of_forall_norm_coeff_le fun I => by
    classical
    rw [map_sum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hc fun l _ => ?_
    rw [coeff_C_mul, norm_mul]
    have : ‖coeff I (frameCoord l : MvPowerSeries (Fin m) E)‖ ≤ 1 := by
      unfold frameCoord; split_ifs
      · rw [coeff_one]; split_ifs <;> simp
      · rw [coeff_X]; split_ifs <;> simp
    calc _ ≤ c * 1 := mul_le_mul (h l) this (norm_nonneg _) hc
      _ = c := mul_one c

lemma restrictYZero_rename_inl {m M1 : ℕ} (G : MvPowerSeries (Fin m) E) :
    restrictYZero (rename (⟨Sum.inl, Sum.inl_injective⟩ : Fin m ↪ Fin m ⊕ Fin M1) G) = G := by
  ext J
  change coeff (Finsupp.mapDomain Sum.inl J) (rename _ G) = _
  rw [coeff_rename_of_embedding, if_pos]
  · congr 2
    ext l
    simp [Finsupp.comapDomain_apply, Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
  · intro t ht
    exact Finsupp.mapDomain_notin_range _ _ ht

lemma isWeightedRestricted_rename_inl {m M1 : ℕ} {G : MvPowerSeries (Fin m) E} (hG : Desingularization.NonarchimedeanAnalysis.IsRestricted G) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    IsWeightedRestricted 1 ε (rename (⟨Sum.inl, Sum.inl_injective⟩ : Fin m ↪ Fin m ⊕ Fin M1) G) := by
  classical
  intro δ hδ
  apply ((hG δ hδ).image (Finsupp.mapDomain Sum.inl)).subset
  intro K hK
  simp only [Set.mem_setOf_eq, one_pow, mul_one] at hK
  have hle : δ ≤ ‖coeff K (rename (⟨Sum.inl, Sum.inl_injective⟩ : Fin m ↪ Fin m ⊕ Fin M1) G)‖ :=
    hK.trans (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ h0 h1))
  rw [coeff_rename_of_embedding] at hle
  split_ifs at hle with h
  · refine ⟨_, hle, ?_⟩
    ext t
    rcases t with l | r
    · simp [Finsupp.mapDomain_apply_of_injective Sum.inl_injective, Finsupp.comapDomain_apply]
    · rw [Finsupp.mapDomain_notin_range _ _ (by rintro ⟨l, hl⟩; cases hl)]
      exact (h _ (by rintro ⟨l, hl⟩; cases hl)).symm
  · simp at hle; linarith

lemma memIdealRelationsAtZeroWithUnit_restrictYZero (F : FrobeniusFiniteFrame p E κ) {ε : ℝ} {G : MvPowerSeries (Fin F.m ⊕ Fin F.M1) E} (h : F.MemRelationIdealWithUnit 1 ε G) :
    F.MemIdealRelationsAtZeroWithUnit (restrictYZero G) := by
  obtain ⟨q, q', q0, hq, -, hq0, rfl⟩ := h
  refine ⟨fun i => restrictYZero (q i), restrictYZero q0, fun i => isRestricted_restrictYZero le_rfl (hq i), isRestricted_restrictYZero le_rfl hq0, ?_⟩
  have hX : setYZeroRingHom (M1 := F.M1) (X (Sum.inl ⟨0, F.m_pos⟩) : MvPowerSeries (Fin F.m ⊕ Fin F.M1) E) = X ⟨0, F.m_pos⟩ :=
    killCompl_X (R := E) (e := (⟨Sum.inl, Sum.inl_injective⟩ : Fin F.m ↪ Fin F.m ⊕ Fin F.M1)) _
  simp only [FrobeniusFiniteFrame.relationsAtZero, restrictYZero_eq_setYZeroRingHom, map_add, map_sum, map_mul, map_sub, map_one, setYZeroRingHom_X_inr, mul_zero, Finset.sum_const_zero,
    add_zero, hX]

end

section
variable {p : ℕ} {E Pf κ : Type u} [NormedField E] [IsUltrametricDist E] [NormedField Pf] [IsUltrametricDist Pf]
  [CompleteSpace Pf] [Field κ]

theorem exists_unit_mul_mem_of_evalFrame_eq_zero [CharP E p] [CompleteSpace E] (F : FrobeniusFiniteFrame p E κ) (ι : E →+* Pf) (x : Fin F.m → Pf) (hι : ∀ y, ‖ι y‖ = ‖y‖)
    (hfv : IsFrameValues p F ι x) (hind : IsPIndependentOverClosure p F ι x) (h0 : ∀ i, evalFrame ι x (F.relationsAtZero i) = 0) :
    ∃ ε₀ : MvPowerSeries (Fin F.m) E, Desingularization.NonarchimedeanAnalysis.IsRestricted ε₀ ∧ evalFrame ι x ε₀ = 1 ∧
      ∀ G, Desingularization.NonarchimedeanAnalysis.IsRestricted G → evalFrame ι x G = 0 → F.MemIdealRelationsAtZeroWithUnit (ε₀ * G) := by
  obtain ⟨e, he, h1, hG⟩ := existsIdempotentPIndepClosure_of_values p (existsIdempotentPIndepValues p) E Pf κ F ι x 1 (1 / 2) hι hfv le_rfl (by norm_num) (by norm_num)
    (by rw [mul_one]; exact F.ρ_lt) hind h0
  refine ⟨restrictYZero e, isRestricted_restrictYZero le_rfl he, h1, fun G hr hz => ?_⟩
  have := memIdealRelationsAtZeroWithUnit_restrictYZero F (hG _ (isWeightedRestricted_rename_inl hr (by norm_num) (by norm_num)) (by rw [restrictYZero_rename_inl]; exact hz))
  rwa [restrictYZero_mul, restrictYZero_rename_inl] at this

lemma evalFrame_eq_zero_of_memSpanRestrictedMultipliers (F : FrobeniusFiniteFrame p E κ) (ι : E →+* Pf) (x : Fin F.m → Pf) (hι : ∀ y, ‖ι y‖ ≤ ‖y‖) (hfv : IsFrameValues p F ι x)
    (h0 : ∀ i, evalFrame ι x (F.relationsAtZero i) = 0) {A : MvPowerSeries (Fin F.m) E} (hA : MemSpanRestrictedMultipliers (idealGenerators F) A) : evalFrame ι x A = 0 := by
  obtain ⟨q, hq, rfl⟩ := hA
  rw [evalFrame_sum hι hfv.2.1 _ _ fun i _ => isRestricted_mul (hq i) (isRestricted_idealGenerators F i)]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [evalFrame_mul hι hfv.2.1 (hq i) (isRestricted_idealGenerators F i)]
  have : evalFrame ι x (idealGenerators F i) = 0 := by
    unfold idealGenerators; split_ifs
    · exact h0 _
    · rw [evalFrame_sub hι hfv.2.1 (isRestricted_X _) isRestricted_one, evalFrame_X, evalFrame_one, hfv.1, sub_self]
  rw [this, mul_zero]

lemma evalFrame_sum_C_mul_substAtYZero (F : FrobeniusFiniteFrame p E κ) (ι : E →+* Pf) (x : Fin F.m → Pf) (hι : ∀ y, ‖ι y‖ ≤ ‖y‖) (hx : ∀ l, ‖x l‖ ≤ 1)
    {ι' : Type} [Fintype ι'] (c : ι' → E) (Q : ι' → MvPolynomial (Fin F.m ⊕ Fin F.M1) κ) :
    evalFrame ι x (∑ i, C (c i) * substAtYZero F (Q i)) = ∑ i, ι (c i) * evalPolynomialAtGenerators F ι x (Q i) := by
  rw [evalFrame_sum hι hx _ _ fun i _ => isRestricted_mul (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_C _) (isRestricted_substAtYZero F _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [evalFrame_mul hι hx (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_C _) (isRestricted_substAtYZero F _), evalFrame_C]
  exact congrArg _ (isRestricted_and_evalFrame_restrictYZero_eq F ι x hι hx (Q i)).2

lemma evalFrame_sum_C_mul_frameCoord {m : ℕ} (ι : E →+* Pf) (x : Fin m → Pf) (hm : 0 < m) (hι : ∀ y, ‖ι y‖ ≤ ‖y‖) (hx : ∀ l, ‖x l‖ ≤ 1)
    (hx0 : x ⟨0, hm⟩ = 1) (b : Fin m → E) : evalFrame ι x (∑ l, C (b l) * frameCoord l) = ∑ l, ι (b l) * x l := by
  rw [evalFrame_sum hι hx _ _ fun l' _ => isRestricted_mul (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_C _) (isRestricted_frameCoord l')]
  refine Finset.sum_congr rfl fun l' _ => ?_
  rw [evalFrame_mul hι hx (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_C _) (isRestricted_frameCoord l'), evalFrame_C, evalFrame_frameCoord ι x hm hx0]

end

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.FrameEnlargementMatrix

end SubstAtYZero

section FrameEnlargementKernel

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.FrameEnlargementMatrix
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction Desingularization.LogResolution.DeckTransformations.PBasisPowerSpan

variable {p : ℕ} {E Pf κ : Type u} [NormedField E] [IsUltrametricDist E] [CompleteSpace E] [NormedField Pf]
  [IsUltrametricDist Pf] [CompleteSpace Pf] [Field κ]

lemma memSpanRestrictedMultipliers_of_one_sub_mul {r k : ℕ} {g : Fin k → MvPowerSeries (Fin r) E} (hg : ∀ i, Desingularization.NonarchimedeanAnalysis.IsRestricted (g i))
    {n G : MvPowerSeries (Fin r) E} (hn : Desingularization.NonarchimedeanAnalysis.IsRestricted n) (hn2 : Desingularization.NonarchimedeanAnalysis.supNorm n ≤ 1 / 2) (hG : Desingularization.NonarchimedeanAnalysis.IsRestricted G)
    (h : MemSpanRestrictedMultipliers g ((1 - n) * G)) : MemSpanRestrictedMultipliers g G := by
  have key : ∀ N : ℕ, MemSpanRestrictedMultipliers g (G - n ^ (N + 1) * G) := by
    intro N
    induction N with
    | zero => convert h using 1; ring
    | succ N ih =>
      have := memSpanRestrictedMultipliers_add ih (memSpanRestrictedMultipliers_mul (n ^ (N + 1)) (isRestricted_pow hn _) h)
      convert this using 1; ring
  refine memSpanRestrictedMultipliers_of_forall_supNorm_sub_le hg hG fun δ hδ => ?_
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (1 / 2 : ℝ) ^ N < δ / (Desingularization.NonarchimedeanAnalysis.supNorm G + 1) :=
    exists_pow_lt_of_lt_one (div_pos hδ (by linarith [supNorm_nonneg G])) (by norm_num)
  refine ⟨_, key N, ?_⟩
  rw [sub_sub_cancel]
  have h1 := supNorm_mul_le (isRestricted_pow hn (N + 1)) hG
  have h2 := supNorm_pow_succ_le hn (by linarith) N
  have h3 : Desingularization.NonarchimedeanAnalysis.supNorm n ^ (N + 1) ≤ (1 / 2 : ℝ) ^ N :=
    (pow_le_pow_left₀ (supNorm_nonneg n) hn2 _).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ N))
  have h4 : 0 ≤ Desingularization.NonarchimedeanAnalysis.supNorm G := supNorm_nonneg G
  rw [lt_div_iff₀ (by linarith)] at hN
  have h5 : (0 : ℝ) ≤ (1 / 2) ^ N := by positivity
  nlinarith [mul_le_mul_of_nonneg_right (h2.trans h3) h4]

variable {F : FrobeniusFiniteFrame p E κ} {ι : E →+* Pf} {x : Fin F.m → Pf} {F' : FrobeniusFiniteFrame p E κ} {x' : Fin F'.m → Pf}
  {e : Fin F.m ↪ Fin F'.m} {e1 : Fin F.M1 ↪ Fin F'.M1}
  {ψ : Fin F'.m ⊕ Fin F'.M1 → MvPolynomial (Fin F.m ⊕ Fin F.M1) κ}

lemma memSpanRestrictedMultipliers_sum_sub_rename_sum (h : FrameEnlargement F ι x F' x' e e1 ψ) {ι' : Type} [Fintype ι'] (c : ι' → E) (j : ι' → Fin F'.m ⊕ Fin F'.M1) :
    MemSpanRestrictedMultipliers (idealGenerators F') (∑ i, C (c i) * restrictYZero (frameLinearForms F'.M F'.a (j i)) - rename e (∑ i, C (c i) * substAtYZero F (ψ (j i)))) := by
  rw [map_sum, ← Finset.sum_sub_distrib]
  refine memSpanRestrictedMultipliers_sum _ _ fun i _ => ?_
  have := memSpanRestrictedMultipliers_mul (C (c i)) (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_C _) ((memIdealRelationsAtZeroWithUnit_iff_memSpanRestrictedMultipliers F' _).1 (memIdealRelationsAtZeroWithUnit_frameLinearForms_sub_rename h (j i)))
  rw [map_mul, rename_C]
  convert this using 1
  unfold substAtYZero; ring

lemma memSpanRestrictedMultipliers_rename_of_evalFrame_eq_zero (h : FrameEnlargement F ι x F' x' e e1 ψ) (hι : ∀ y, ‖ι y‖ = ‖y‖) (hfv : IsFrameValues p F ι x)
    (h0 : ∀ i, evalFrame ι x (F.relationsAtZero i) = 0) {ε₀ : MvPowerSeries (Fin F.m) E} (hε : Desingularization.NonarchimedeanAnalysis.IsRestricted ε₀) (hε1 : evalFrame ι x ε₀ = 1)
    (hεG : ∀ G, Desingularization.NonarchimedeanAnalysis.IsRestricted G → evalFrame ι x G = 0 → F.MemIdealRelationsAtZeroWithUnit (ε₀ * G)) {ι' : Type} [Fintype ι'] (c : ι' → E)
    (j : ι' → Fin F'.m ⊕ Fin F'.M1) {P : MvPowerSeries (Fin F.m) E} (hP : Desingularization.NonarchimedeanAnalysis.IsRestricted P)
    (hPε : ∀ I, ‖coeff I (ε₀ - P)‖ ≤ 1 / 2) (hL : MemSpanRestrictedMultipliers (idealGenerators F) (P - ∑ i, C (c i) * substAtYZero F (ψ (j i))))
    {G : MvPowerSeries (Fin F.m) E} (hG : Desingularization.NonarchimedeanAnalysis.IsRestricted G) (hG0 : evalFrame ι x G = 0) : MemSpanRestrictedMultipliers (idealGenerators F') (rename e G) := by
  classical
  have hι' : ∀ y, ‖ι y‖ ≤ ‖y‖ := fun y => (hι y).le
  choose b hb using fun i => exists_restrictYZero_frameLinearForms_eq_linear F'.M F'.a (j i)
  set z : Fin F'.m := ⟨0, F'.m_pos⟩
  set β : Fin F'.m → E := fun l => (if l = z then 1 else 0) - ∑ i, c i * b i l with hβ
  set lam : MvPowerSeries (Fin F'.m) E := ∑ i, C (c i) * restrictYZero (frameLinearForms F'.M F'.a (j i)) with hlam
  have hXz : (frameCoord z : MvPowerSeries (Fin F'.m) E) = 1 := by simp [frameCoord, z]
  have hform : ∑ l, C (β l) * (frameCoord l : MvPowerSeries (Fin F'.m) E) = 1 - lam := by
    simp only [hβ, map_sub, sub_mul, Finset.sum_sub_distrib, hlam, hb, map_sum, Finset.sum_mul, Finset.mul_sum, map_mul]
    congr 1
    · rw [Finset.sum_eq_single z]
      · simp [hXz]
      · intro l _ hl; simp [hl]
      · simp
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have hlamR : Desingularization.NonarchimedeanAnalysis.IsRestricted lam := isRestricted_sum _ _ fun i _ => isRestricted_mul (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_C _) (isRestricted_restrictYZero_frameLinearForms F' _)
  have hev : evalFrame ι x' lam = evalFrame ι x P := by
    have e1' : evalFrame ι x' lam = ∑ i, ι (c i) * evalPolynomialAtGenerators F ι x (ψ (j i)) := by
      rw [hlam, evalFrame_sum hι' h.fv.2.1 _ _ fun i _ => isRestricted_mul (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_C _) (isRestricted_restrictYZero_frameLinearForms F' _)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [evalFrame_mul hι' h.fv.2.1 (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_C _) (isRestricted_restrictYZero_frameLinearForms F' _), evalFrame_C]
      exact congrArg _ (h.val (j i))
    have e2 := evalFrame_eq_zero_of_memSpanRestrictedMultipliers F ι x hι' hfv h0 hL
    rw [evalFrame_sub hι' hfv.2.1 hP (isRestricted_sum_C_mul_substAtYZero F _ _), evalFrame_sum_C_mul_substAtYZero F ι x hι' hfv.2.1, sub_eq_zero] at e2
    rw [e1', e2]
  have hβle : ∀ l, ‖β l‖ ≤ 1 / 2 := fun l => by
    refine (h.fv.2.2 β l).trans ?_
    rw [← evalFrame_sum_C_mul_frameCoord ι x' F'.m_pos hι' h.fv.2.1 h.fv.1, hform, evalFrame_sub hι' h.fv.2.1 isRestricted_one hlamR, evalFrame_one, hev,
      ← hε1, ← evalFrame_sub hι' hfv.2.1 hε hP]
    exact (norm_evalFrame_le_supNorm hι' hfv.2.1 (isRestricted_sub hε hP)).trans (supNorm_le_of_forall_norm_coeff_le hPε)
  have hs1 : Desingularization.NonarchimedeanAnalysis.supNorm (1 - lam) ≤ 1 / 2 := hform ▸ supNorm_sum_C_mul_frameCoord_le β (by norm_num) hβle
  have hs2 : Desingularization.NonarchimedeanAnalysis.supNorm (rename e (ε₀ - P)) ≤ 1 / 2 := supNorm_rename_le e (by norm_num) hPε
  have hr1 : Desingularization.NonarchimedeanAnalysis.IsRestricted (1 - lam) := isRestricted_sub isRestricted_one hlamR
  have hr2 : Desingularization.NonarchimedeanAnalysis.IsRestricted (rename e (ε₀ - P)) := isRestricted_rename e (isRestricted_sub hε hP)
  refine memSpanRestrictedMultipliers_of_one_sub_mul (isRestricted_idealGenerators F') (isRestricted_sub hr1 hr2) ((supNorm_sub_le hr1 hr2).trans (max_le hs1 hs2))
    (isRestricted_rename e hG) ?_
  have g1 := (memIdealRelationsAtZeroWithUnit_iff_memSpanRestrictedMultipliers F' _).1 (memIdealRelationsAtZeroWithUnit_rename h (hεG G hG hG0))
  have g2 := memSpanRestrictedMultipliers_mul _ (isRestricted_rename e hG) (memSpanRestrictedMultipliers_sum_sub_rename_sum h c j)
  have g3 := memSpanRestrictedMultipliers_mul _ (isRestricted_rename e hG) ((memIdealRelationsAtZeroWithUnit_iff_memSpanRestrictedMultipliers F' _).1 (memIdealRelationsAtZeroWithUnit_rename h ((memIdealRelationsAtZeroWithUnit_iff_memSpanRestrictedMultipliers F _).2 hL)))
  have := memSpanRestrictedMultipliers_sub (memSpanRestrictedMultipliers_add g1 g2) g3
  convert this using 1
  simp only [map_mul, map_sub, hlam]; ring

lemma memIdealRelationsAtZeroWithUnit_of_evalFrame_eq_zero (h : FrameEnlargement F ι x F' x' e e1 ψ) (hι : ∀ y, ‖ι y‖ = ‖y‖) (hfv : IsFrameValues p F ι x)
    (h0 : ∀ i, evalFrame ι x (F.relationsAtZero i) = 0)
    (hA : ∀ y ∈ closureAdjoinRange ι x, ∃ c : MvPowerSeries (Fin F.m) E, Desingularization.NonarchimedeanAnalysis.IsRestricted c ∧ (∀ I, ‖coeff I c‖ ≤ ‖y‖) ∧ evalFrame ι x c = y)
    (hK : ∀ G, Desingularization.NonarchimedeanAnalysis.IsRestricted G → evalFrame ι x G = 0 → MemSpanRestrictedMultipliers (idealGenerators F') (rename e G))
    {G : MvPowerSeries (Fin F'.m) E} (hG : Desingularization.NonarchimedeanAnalysis.IsRestricted G) (hG0 : evalFrame ι x' G = 0) : F'.MemIdealRelationsAtZeroWithUnit G := by
  have hι' : ∀ y, ‖ι y‖ ≤ ‖y‖ := fun y => (hι y).le
  have h0' := evalFrame_relationsAtZero_eq_zero_of_frameEnlargement h hι' hfv.2.1 h0
  have hpoly : ∀ P : MvPolynomial (Fin F'.m) E, ∃ w, Desingularization.NonarchimedeanAnalysis.IsRestricted w ∧
      MemSpanRestrictedMultipliers (idealGenerators F') ((P : MvPowerSeries (Fin F'.m) E) - rename e w) := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => exact ⟨C a, Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_C a, by rw [MvPolynomial.coe_C, rename_C, sub_self]; exact memSpanRestrictedMultipliers_zero⟩
    | add P Q hP hQ =>
      obtain ⟨w, hw, g⟩ := hP
      obtain ⟨w', hw', g'⟩ := hQ
      refine ⟨w + w', isRestricted_add hw hw', ?_⟩
      convert memSpanRestrictedMultipliers_add g g' using 1
      rw [MvPolynomial.coe_add, map_add]; ring
    | mul_X P l hP =>
      obtain ⟨w, hw, g⟩ := hP
      refine ⟨w * ∑ l', C (F'.M l l') * substAtYZero F (ψ (Sum.inl l')), isRestricted_mul hw (isRestricted_sum_C_mul_substAtYZero F _ _), ?_⟩
      have g1 := memSpanRestrictedMultipliers_sum_sub_rename_sum h (fun l' => F'.M l l') (fun l' => Sum.inl l')
      rw [← frameCoord_eq_sum F' l] at g1
      have g2 := memSpanRestrictedMultipliers_mul _ (isRestricted_rename e hw) (memSpanRestrictedMultipliers_add (memSpanRestrictedMultipliers_X_sub_frameCoord F' l) g1)
      convert memSpanRestrictedMultipliers_add (memSpanRestrictedMultipliers_mul (X l) (isRestricted_X l) g) g2 using 1
      rw [MvPolynomial.coe_mul, MvPolynomial.coe_X, map_mul]; ring
  rw [memIdealRelationsAtZeroWithUnit_iff_memSpanRestrictedMultipliers]
  refine memSpanRestrictedMultipliers_of_forall_supNorm_sub_le (isRestricted_idealGenerators F') hG fun δ hδ => ?_
  obtain ⟨P, hP⟩ := exists_mvPolynomial_norm_coeff_sub_le hG hδ
  obtain ⟨w, hw, g⟩ := hpoly P
  have hr : Desingularization.NonarchimedeanAnalysis.IsRestricted (G - (P : MvPowerSeries (Fin F'.m) E)) := isRestricted_sub hG (isRestricted_coe P)
  have hs : Desingularization.NonarchimedeanAnalysis.supNorm (G - (P : MvPowerSeries (Fin F'.m) E)) ≤ δ := supNorm_le_of_forall_norm_coeff_le fun I => by rw [map_sub]; exact hP I
  have hw' : ‖evalFrame ι x w‖ ≤ δ := by
    have e1' := evalFrame_eq_zero_of_memSpanRestrictedMultipliers F' ι x' hι' h.fv h0' g
    rw [evalFrame_sub hι' h.fv.2.1 (isRestricted_coe P) (isRestricted_rename e hw), evalFrame_rename ι e x x' h.xe, sub_eq_zero] at e1'
    have e2 := norm_evalFrame_le_supNorm hι' h.fv.2.1 hr
    rw [evalFrame_sub hι' h.fv.2.1 hG (isRestricted_coe P), hG0, zero_sub, norm_neg, e1'] at e2
    exact e2.trans hs
  obtain ⟨d, hd, hdle, hdv⟩ := hA _ (evalFrame_mem_closureAdjoinRange ι x w)
  have g2 := hK (w - d) (isRestricted_sub hw hd) (by rw [evalFrame_sub hι' hfv.2.1 hw hd, hdv, sub_self])
  refine ⟨_, memSpanRestrictedMultipliers_add g g2, ?_⟩
  have : G - ((P : MvPowerSeries (Fin F'.m) E) - rename e w + rename e (w - d)) = (G - P) + rename e d := by
    rw [map_sub]; ring
  rw [this]
  exact (supNorm_add_le hr (isRestricted_rename e hd)).trans
    (max_le hs (supNorm_rename_le e hδ.le fun I => (hdle I).trans hw'))

theorem exists_family_forall_frameEnlargement_kernel_le [CharP E p] (F : FrobeniusFiniteFrame p E κ) (ι : E →+* Pf) (x : Fin F.m → Pf) (hι : ∀ y, ‖ι y‖ = ‖y‖)
    (hfv : IsFrameValues p F ι x) (hind : IsPIndependentOverClosure p F ι x) (h0 : ∀ i, evalFrame ι x (F.relationsAtZero i) = 0)
    (hA : ∀ y ∈ closureAdjoinRange ι x, ∃ c : MvPowerSeries (Fin F.m) E, Desingularization.NonarchimedeanAnalysis.IsRestricted c ∧ (∀ I, ‖coeff I c‖ ≤ ‖y‖) ∧ evalFrame ι x c = y) :
    ∃ (n : ℕ) (Q : Fin n → MvPolynomial (Fin F.m ⊕ Fin F.M1) κ), ∀ (F' : FrobeniusFiniteFrame p E κ) (x' : Fin F'.m → Pf)
      (e : Fin F.m ↪ Fin F'.m) (e1 : Fin F.M1 ↪ Fin F'.M1)
      (ψ : Fin F'.m ⊕ Fin F'.M1 → MvPolynomial (Fin F.m ⊕ Fin F.M1) κ), FrameEnlargement F ι x F' x' e e1 ψ →
      (∀ i, ∃ j, ψ j = Q i) → ∀ G : MvPowerSeries (Fin F'.m) E, Desingularization.NonarchimedeanAnalysis.IsRestricted G → evalFrame ι x' G = 0 → F'.MemIdealRelationsAtZeroWithUnit G := by
  obtain ⟨ε₀, hε, hε1, hεG⟩ := exists_unit_mul_mem_of_evalFrame_eq_zero F ι x hι hfv hind h0
  obtain ⟨P, hP⟩ := exists_mvPolynomial_norm_coeff_sub_le hε (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨ι', _, c, Q, hL⟩ := isLinearCombinationModIdeal_coe F P
  refine ⟨Fintype.card ι', Q ∘ (Fintype.equivFin ι').symm, fun F' x' e e1 ψ h hψ G hG hG0 => ?_⟩
  choose j hj using hψ
  have hQ : ∀ i, ψ (j (Fintype.equivFin ι' i)) = Q i := fun i => by rw [hj]; simp
  refine memIdealRelationsAtZeroWithUnit_of_evalFrame_eq_zero h hι hfv h0 hA (fun G' hG' hG0' => ?_) hG hG0
  exact memSpanRestrictedMultipliers_rename_of_evalFrame_eq_zero h hι hfv h0 hε hε1 hεG c (fun i => j (Fintype.equivFin ι' i)) (isRestricted_coe P)
    (fun I => by rw [map_sub]; exact hP I) (by simpa only [hQ] using hL) hG' hG0'

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.FrameEnlargementMatrix

end FrameEnlargementKernel

end FrameEnlargementKernel

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.GroundFieldChange

variable (p : ℕ)

def ExistsEnlargedNormalFrame : Prop :=
  ∀ (E Pf : Type u) [NormedField E] [IsUltrametricDist E] [CharP E p] [CompleteSpace E] [NormedField Pf]
    [IsUltrametricDist Pf] [CompleteSpace Pf] (κ : Type u) [Field κ] (F : FrobeniusFiniteFrame p E κ) (ι : E →+* Pf)
    (x : Fin F.m → Pf), Desingularization.AbsorbingWords.SphericallyComplete (⊤ : Subfield E) →
    (∀ y, ‖ι y‖ = ‖y‖) → IsFrameValues p F ι x → IsPIndependentOverClosure p F ι x → (∀ i, evalFrame ι x (F.relationsAtZero i) = 0) →
    (∀ y ∈ closureAdjoinRange ι x, ∃ c : MvPowerSeries (Fin F.m) E, Desingularization.NonarchimedeanAnalysis.IsRestricted c ∧ (∀ I, ‖coeff I c‖ ≤ ‖y‖) ∧ evalFrame ι x c = y) →
    ∃ (F' : FrobeniusFiniteFrame p E κ) (x' : Fin F'.m → Pf) (e : Fin F.m ↪ Fin F'.m) (e1 : Fin F.M1 ↪ Fin F'.M1)
      (ψ : Fin F'.m ⊕ Fin F'.M1 → MvPolynomial (Fin F.m ⊕ Fin F.M1) κ),
      (∀ l, x' (e l) = x l) ∧ IsFrameValues p F' ι x' ∧ IsPIndependentOverClosure p F' ι x' ∧ (∀ i, evalFrame ι x' (F'.relationsAtZero i) = 0) ∧
      (∀ G : MvPowerSeries (Fin F'.m) E, Desingularization.NonarchimedeanAnalysis.IsRestricted G → (evalFrame ι x' G = 0 ↔ F'.MemIdealRelationsAtZeroWithUnit G)) ∧
      F'.P = F.P ∧ F'.ρ = F.ρ ∧ F'.al = F.al ∧
      (∃ hj : F'.j = F.j, ∀ s, F'.u (Fin.cast hj.symm s) = F.u s) ∧
      (∃ h0 : F'.e0 = F.e0, ∀ i, F'.s0 (Fin.cast h0.symm i) = F.s0 i) ∧
      (∃ h1 : F'.e'' = F.e'', (∀ b, F'.ss (Fin.cast h1.symm b) = F.ss b) ∧
        ∀ b, F'.ssIdx (Fin.cast h1.symm b) = Sum.map e e1 (F.ssIdx b)) ∧
      (∃ hnt : F'.nt = F.nt, ∀ i, F'.tIdx (Fin.cast hnt.symm i) = e1 (F.tIdx i)) ∧
      e ⟨0, F.m_pos⟩ = ⟨0, F'.m_pos⟩ ∧
      (∀ l l', F'.M (e l) (e l') = F.M l l') ∧ (∀ l (l'' : Fin F'.m), l'' ∉ Set.range e → F'.M (e l) l'' = 0) ∧
      (∀ r l, F'.a (e1 r) (e l) = F.a r l) ∧ (∀ r (l'' : Fin F'.m), l'' ∉ Set.range e → F'.a (e1 r) l'' = 0) ∧
      (∃ hτ : F'.mτ = F.mτ, ∀ b, F'.Tpol (Fin.cast hτ.symm b) = MvPolynomial.rename (Sum.map e e1) (F.Tpol b)) ∧
      (∀ i, ψ (Sum.map e e1 i) = MvPolynomial.X i) ∧
      (∀ Q : MvPolynomial (Fin F'.m ⊕ Fin F'.M1) κ,
        MvPolynomial.aeval ψ Q ∈ Ideal.span (Set.range F.f) ↔ Q ∈ Ideal.span (Set.range F'.f)) ∧
      ∀ i, evalFrame ι x' (restrictYZero (frameLinearForms F'.M F'.a i)) =
        ∑ s ∈ (ψ i).support, evalFrame ι x (restrictYZero (F.alT (AddMonoidAlgebra.coeff (ψ i) s))) *
          s.prod fun j n => evalFrame ι x (restrictYZero (frameLinearForms F.M F.a j)) ^ n

namespace FrameEnlargementMatrix
open Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction Desingularization.LogResolution.DeckTransformations.PBasisPowerSpan
variable {p}

theorem existsEnlargedNormalFrame_of_existsNormalizingFamily (hN : ExistsNormalizingFamily.{u} p) : ExistsEnlargedNormalFrame.{u} p := by
  intro E Pf _ _ _ _ _ _ _ κ _ F ι x hsc hι hfv hind h0 haff
  have hι' : ∀ y, ‖ι y‖ ≤ ‖y‖ := fun y => (hι y).le
  obtain ⟨n, Q, hQ⟩ := hN E Pf κ F ι x hι hfv hind h0 haff
  obtain ⟨F', x', e, e1, ψ, hE, ind', hL⟩ := exists_frameEnlargement_forall_mem_list F ι hι x hsc hfv hind (List.ofFn Q)
  have h0' := evalFrame_relationsAtZero_eq_zero_of_frameEnlargement hE hι' hfv.2.1 h0
  refine ⟨F', x', e, e1, ψ, hE.xe, hE.fv, ind', h0', fun G hG => ⟨fun hev => ?_, fun hI => ?_⟩,
    hE.eP, hE.eρ, hE.eal, hE.ej, hE.es0, hE.ess, hE.ent, hE.ezero, hE.eM, hE.eM0, hE.ea, hE.ea0, hE.eτ, hE.ψX,
    hE.ideal, fun i => hE.val i⟩
  · exact hQ F' x' e e1 ψ hE (fun i => hL (Q i) (List.mem_ofFn.2 ⟨i, rfl⟩)) G hG hev
  · exact evalFrame_eq_zero_of_memIdealRelationsAtZeroWithUnit F' ι x' hι' hE.fv h0' hI

end FrameEnlargementMatrix

theorem existsEnlargedNormalFrame (p : ℕ) : ExistsEnlargedNormalFrame.{u} p :=
  FrameEnlargementMatrix.existsEnlargedNormalFrame_of_existsNormalizingFamily fun _ _ _ _ _ _ _ _ _ _ _ F ι x hι hfv hind h0 hA => FrameEnlargementMatrix.exists_family_forall_frameEnlargement_kernel_le F ι x hι hfv hind h0 hA

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
