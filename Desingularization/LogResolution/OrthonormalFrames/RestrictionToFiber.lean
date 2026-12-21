module

public import Desingularization.LogResolution.OrthonormalFrames.VirtualCoordinateConjugation
public import Desingularization.LogResolution.ContractionFlows.JacobianChainRule

@[expose] public section

section BaseEmbeddingConjugation

open MvPowerSeries

universe u

namespace Desingularization.LogResolution.DeckTransformations.NormDetectingFibers
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.ArtinSchreierFlows.BaseChangeConjugation

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q]

lemma norm_det_le_one {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι Q)
    (h : ∀ a b, ‖M a b‖ ≤ 1) : ‖M.det‖ ≤ 1 := by
  rw [Matrix.det_apply']
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun σ _ => ?_
  rw [norm_mul]
  have hs : ‖((Equiv.Perm.sign σ : ℤ) : Q)‖ ≤ 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;> simp [h1]
  refine mul_le_one₀ hs (norm_nonneg _) ?_
  rw [norm_prod]
  exact Finset.prod_le_one (fun _ _ => norm_nonneg _) fun i _ => h _ _

variable {n j : ℕ}

lemma coeff_single_castLE_baseToAll (hj : j ≤ n) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) (b : Fin j) :
    coeff (Finsupp.single (Fin.castLE hj b) 1) (DeckTransformations.baseToAll hj f) = coeff (Finsupp.single b 1) f := by
  have := coeff_embDomain_rename (R := Q) (baseEmbedding hj) f (Finsupp.single b 1)
  rw [Finsupp.embDomain_single] at this
  rw [baseToAll_eq_rename]; exact this

lemma coeff_single_vertical_baseToAll (hj : j ≤ n) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) (b : Fin n) (hb : j ≤ (b : ℕ)) :
    coeff (Finsupp.single b 1) (DeckTransformations.baseToAll hj f) = 0 := by
  rw [baseToAll_eq_rename, coeff_rename_eq_zero]
  rintro ⟨I', hI'⟩
  have h1 : (Finsupp.mapDomain (baseEmbedding hj) I') b = 1 := by rw [hI']; simp
  rw [Finsupp.mapDomain_of_notMem_range] at h1
  · exact one_ne_zero h1.symm
  · rintro ⟨y, rfl⟩; exact absurd y.2 (not_lt.2 hb)

theorem exists_det_linearPart_eq_mul_of_base (hj : j ≤ n) (F : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q) (G : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q)
    (hFG : ∀ m, F (Fin.castLE hj m) = DeckTransformations.baseToAll hj (G m)) :
    ∃ d : Q, (linearPart F).det = (linearPart G).det * d ∧ ((∀ m, CoeffNormLeOne (F m)) → ‖d‖ ≤ 1) := by
  classical
  set p : Fin n → Prop := fun i => (i : ℕ) < j
  have hz : ∀ i, p i → ∀ i', ¬p i' → linearPart F i i' = 0 := by
    intro i hi i' hi'
    have : i = Fin.castLE hj ⟨i, hi⟩ := rfl
    simp only [linearPart, Matrix.of_apply]
    rw [this, hFG]
    exact coeff_single_vertical_baseToAll hj _ i' (not_lt.1 hi')
  refine ⟨(Matrix.toSquareBlockProp (linearPart F) fun i => ¬p i).det, ?_, ?_⟩
  · rw [Matrix.twoBlockTriangular_det' (linearPart F) p hz]
    congr 1
    let e : Fin j ≃ {a : Fin n // p a} :=
      { toFun := fun m => ⟨Fin.castLE hj m, m.2⟩
        invFun := fun a => ⟨a.1, a.2⟩
        left_inv := fun m => rfl
        right_inv := fun a => rfl }
    rw [← Matrix.det_reindex_self e.symm]
    congr 1
    ext a b
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Matrix.toSquareBlockProp_def,
      Matrix.of_apply, linearPart]
    show coeff (Finsupp.single (Fin.castLE hj b) 1) (F (Fin.castLE hj a)) = _
    rw [hFG, coeff_single_castLE_baseToAll]
  · intro hF
    exact norm_det_le_one _ fun a b => hF a.1 _

end

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] {n j : ℕ}

lemma constantCoeff_baseToAll (hj : j ≤ n) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) : constantCoeff (DeckTransformations.baseToAll hj f) = constantCoeff f := by
  rw [baseToAll_eq_rename, constantCoeff_rename]

lemma subst_baseToAll (hj : j ≤ n) (A : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q) (hA : ∀ m, constantCoeff (A m) = 0) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) :
    subst A (DeckTransformations.baseToAll hj f) = subst (fun m => A (Fin.castLE hj m)) f := by
  unfold DeckTransformations.baseToAll
  rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero fun m => constantCoeff_X _)
    (hasSubst_of_constantCoeff_zero hA)]
  congr 1; funext m
  rw [subst_X (hasSubst_of_constantCoeff_zero hA)]

lemma baseToAll_subst (hj : j ≤ n) (σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) (hσ : ∀ m, constantCoeff (σ m) = 0) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) :
    DeckTransformations.baseToAll hj (subst σ f) = subst (fun m => DeckTransformations.baseToAll hj (σ m)) f := by
  unfold DeckTransformations.baseToAll
  rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hσ)
    (hasSubst_of_constantCoeff_zero fun m => constantCoeff_X _)]

theorem exists_isAutFixingOrigin_base_subst (hj : j ≤ n) (τ : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q) (hτ : ∀ m, CoeffNormLeOne (τ m) ∧ constantCoeff (τ m) = 0)
    (hτd : ‖(linearPart τ).det‖ = 1) (β β' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) (hβ : (linearPart β).det ≠ 0)
    (h : ∀ a, DeckTransformations.baseToAll hj (β' a) = subst τ (DeckTransformations.baseToAll hj (β a))) :
    ∃ σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q, IsAutFixingOrigin σ ∧ (∀ m, τ (Fin.castLE hj m) = DeckTransformations.baseToAll hj (σ m)) ∧
      ∀ a, β' a = subst σ (β a) := by
  set σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q := fun m => killCompl (baseEmbedding hj) (τ (Fin.castLE hj m)) with hσdef
  have hσ0 : ∀ m, constantCoeff (σ m) = 0 := fun m => by
    rw [hσdef, constantCoeff_killCompl, (hτ _).2]
  have hσI : ∀ m, CoeffNormLeOne (σ m) := fun m I => by
    rw [hσdef, coeff_killCompl]; exact (hτ _).1 _
  have hτ0 : ∀ m, constantCoeff (τ m) = 0 := fun m => (hτ m).2
  have h1 : ∀ a, β' a = subst σ (β a) := by
    intro a
    have := congrArg (killCompl (baseEmbedding hj)) (h a)
    rw [baseToAll_eq_rename, killCompl_rename_app] at this
    rw [this, ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hτ0, baseToAll_eq_rename, Desingularization.LogResolution.ArtinSchreierFlows.BaseChangeConjugation.killCompl_comp_rename hj τ (β a)]
    exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hσ0 _
  have h2 : (fun m => τ (Fin.castLE hj m)) = fun m => DeckTransformations.baseToAll hj (σ m) := by
    refine Desingularization.FiniteGeneration.SubstitutionOrder.eq_of_subst_eq_of_det_ne_zero hβ (fun m => hτ0 _) (fun m => by rw [constantCoeff_baseToAll, hσ0]) fun a => ?_
    rw [← subst_baseToAll hj τ hτ0, ← h a, h1 a, baseToAll_subst hj σ hσ0]
  refine ⟨σ, ⟨⟨fun m => ⟨hσI m, by rw [hσ0, norm_zero]; exact zero_lt_one⟩, ?_⟩, hσ0⟩,
    fun m => congrFun h2 m, h1⟩
  obtain ⟨d, hd, hdn⟩ := exists_det_linearPart_eq_mul_of_base hj τ σ (fun m => congrFun h2 m)
  have hd1 := hdn fun m => (hτ m).1
  have hs1 := norm_det_linearPart_le_one (τ := σ) hσI
  rw [constantCoeff_jacobian]
  rw [hd, norm_mul] at hτd
  refine le_antisymm hs1 ?_
  by_contra hlt
  push Not at hlt
  have : ‖(linearPart σ).det‖ * ‖d‖ ≤ ‖(linearPart σ).det‖ := mul_le_of_le_one_right (norm_nonneg _) hd1
  linarith

end
end Desingularization.LogResolution.DeckTransformations.NormDetectingFibers

end BaseEmbeddingConjugation

section RestrictionToFiber

open MvPowerSeries

universe u

namespace Desingularization.LogResolution.DeckTransformations.NormDetectingFibers
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems

section
variable {σ τ : Type} {R : Type u} [CommRing R] (e : σ ↪ τ)

open Classical in
noncomputable def substOfEmbedding (t : τ) : MvPowerSeries σ R :=
  if h : ∃ s, e s = t then X (Classical.choose h) else 0

lemma substOfEmbedding_apply (s : σ) : substOfEmbedding (R := R) e (e s) = X s := by
  have h : ∃ s', e s' = e s := ⟨s, rfl⟩
  rw [substOfEmbedding, dif_pos h]
  congr 1
  exact e.injective (Classical.choose_spec h)

lemma substOfEmbedding_of_not_mem_range (t : τ) (h : t ∉ Set.range e) : substOfEmbedding (R := R) e t = 0 := by
  rw [substOfEmbedding, dif_neg]
  rintro ⟨s, rfl⟩
  exact h ⟨s, rfl⟩

lemma constantCoeff_substOfEmbedding (t : τ) : constantCoeff (substOfEmbedding (R := R) e t) = 0 := by
  by_cases h : t ∈ Set.range e
  · obtain ⟨s, rfl⟩ := h
    rw [substOfEmbedding_apply, constantCoeff_X]
  · rw [substOfEmbedding_of_not_mem_range e t h, map_zero]

lemma prod_substOfEmbedding_embDomain (x : σ →₀ ℕ) :
    ((Finsupp.embDomain e x).prod fun s k => substOfEmbedding (R := R) e s ^ k) = monomial x 1 := by
  rw [Finsupp.prod_embDomain, MvPowerSeries.monomial_one_eq]
  simp only [substOfEmbedding_apply]

lemma prod_substOfEmbedding_of_not_mem_range (d : τ →₀ ℕ) (hd : d ∉ Set.range (Finsupp.embDomain e)) :
    (d.prod fun s k => substOfEmbedding (R := R) e s ^ k) = 0 := by
  classical
  have : ¬ (↑d.support ⊆ Set.range e) := by
    intro hs
    exact hd ⟨_, Finsupp.embDomain_comapDomain hs⟩
  rw [Set.not_subset] at this
  obtain ⟨t, ht, htr⟩ := this
  rw [Finsupp.prod]
  refine Finset.prod_eq_zero ht ?_
  rw [substOfEmbedding_of_not_mem_range e t htr, zero_pow (Finsupp.mem_support_iff.1 ht)]

theorem killCompl_eq_subst_substOfEmbedding [Finite τ] (f : MvPowerSeries τ R) :
    killCompl e f = subst (substOfEmbedding e) f := by
  classical
  have hs : HasSubst (substOfEmbedding (R := R) e) := hasSubst_of_constantCoeff_zero (constantCoeff_substOfEmbedding e)
  ext x
  rw [coeff_killCompl, coeff_subst hs, finsum_eq_single _ (Finsupp.embDomain e x)]
  · rw [prod_substOfEmbedding_embDomain, coeff_monomial_same, smul_eq_mul, mul_one]
  · intro d hd
    by_cases hr : d ∈ Set.range (Finsupp.embDomain e)
    · obtain ⟨d', rfl⟩ := hr
      rw [prod_substOfEmbedding_embDomain, coeff_monomial, if_neg, smul_zero]
      rintro rfl
      exact hd rfl
    · rw [prod_substOfEmbedding_of_not_mem_range e d hr, map_zero, smul_zero]

theorem killCompl_subst [Finite τ] {ι : Type} [Finite ι] (A : ι → MvPowerSeries τ R)
    (hA : ∀ m, constantCoeff (A m) = 0) (f : MvPowerSeries ι R) :
    killCompl e (subst A f) = subst (fun m => killCompl e (A m)) f := by
  rw [killCompl_eq_subst_substOfEmbedding, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hA)
    (hasSubst_of_constantCoeff_zero (constantCoeff_substOfEmbedding e))]
  congr 1
  funext m
  rw [killCompl_eq_subst_substOfEmbedding]

end

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] {n j : ℕ}

def verticalEmbedding (n j : ℕ) : Desingularization.NonarchimedeanAnalysis.FrameIndex n j ↪ Fin n := Function.Embedding.subtype _

lemma restrictToFiber_eq_killCompl (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q) : restrictToFiber (j := j) f = killCompl (verticalEmbedding n j) f := by
  ext I
  rw [coeff_killCompl, Finsupp.embDomain_eq_mapDomain]
  rfl

lemma restrictToFiber_baseToAll (hj : j ≤ n) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) : restrictToFiber (j := j) (DeckTransformations.baseToAll hj f) = C (constantCoeff f) := by
  ext I
  rw [restrictToFiber_eq_killCompl, coeff_killCompl, coeff_C]
  split_ifs with hI
  · subst hI
    rw [Finsupp.embDomain_zero, coeff_zero_eq_constantCoeff_apply, NormDetectingFibers.constantCoeff_baseToAll]
  · rw [ArtinSchreierFlows.BaseChangeConjugation.baseToAll_eq_rename, coeff_rename_eq_zero]
    rintro ⟨I', hI'⟩
    obtain ⟨l, hl⟩ : ∃ l, I l ≠ 0 := by
      by_contra h
      push Not at h
      exact hI (Finsupp.ext h)
    have h1 : (Finsupp.embDomain (verticalEmbedding n j) I) l.1 ≠ 0 := by
      rw [show l.1 = verticalEmbedding n j l from rfl, Finsupp.embDomain_apply_self]
      exact hl
    rw [← hI', Finsupp.mapDomain_of_notMem_range] at h1
    · exact h1 rfl
    · rintro ⟨y, hy⟩
      have := l.2
      rw [← hy] at this
      exact absurd y.2 (not_lt.2 this)

lemma restrictToFiber_map (g : Q →+* Q) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q) : restrictToFiber (j := j) (map g f) = map g (restrictToFiber (j := j) f) := by
  ext I
  rfl

theorem restrictToFiber_subst (hj : j ≤ n) (τ : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q) (hτ : ∀ m, constantCoeff (τ m) = 0)
    (σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) (hσ : ∀ m, constantCoeff (σ m) = 0)
    (hτσ : ∀ m, τ (Fin.castLE hj m) = DeckTransformations.baseToAll hj (σ m)) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q) :
    restrictToFiber (j := j) (subst τ f) = subst (fun l : Desingularization.NonarchimedeanAnalysis.FrameIndex n j => restrictToFiber (j := j) (τ l.1)) (restrictToFiber (j := j) f) := by
  have hρ : ∀ l : Desingularization.NonarchimedeanAnalysis.FrameIndex n j, constantCoeff (restrictToFiber (j := j) (τ l.1)) = 0 := fun l => by
    rw [restrictToFiber_eq_killCompl, ← coeff_zero_eq_constantCoeff_apply, coeff_killCompl, Finsupp.embDomain_zero,
      coeff_zero_eq_constantCoeff_apply, hτ]
  rw [restrictToFiber_eq_killCompl, killCompl_subst _ τ hτ, restrictToFiber_eq_killCompl, killCompl_eq_subst_substOfEmbedding,
    subst_comp_subst_apply (hasSubst_of_constantCoeff_zero (constantCoeff_substOfEmbedding _))
      (hasSubst_of_constantCoeff_zero hρ)]
  congr 1
  funext m
  by_cases hm : j ≤ (m : ℕ)
  · have : m = verticalEmbedding n j ⟨m, hm⟩ := rfl
    rw [this, substOfEmbedding_apply, subst_X (hasSubst_of_constantCoeff_zero hρ), ← restrictToFiber_eq_killCompl]
    rfl
  · have hm' : m = Fin.castLE hj ⟨m, not_le.1 hm⟩ := rfl
    have hnr : m ∉ Set.range (verticalEmbedding n j) := by
      rintro ⟨y, hy⟩
      rw [← hy] at hm
      exact hm y.2
    rw [substOfEmbedding_of_not_mem_range _ _ hnr, ← coe_substAlgHom (hasSubst_of_constantCoeff_zero hρ), map_zero, hm', hτσ,
      ← restrictToFiber_eq_killCompl, restrictToFiber_baseToAll, hσ, map_zero]

end
end Desingularization.LogResolution.DeckTransformations.NormDetectingFibers

end RestrictionToFiber
