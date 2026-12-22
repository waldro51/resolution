module

public import Desingularization.LogResolution.PurelyInseparableApproximation.TaylorHulls
public import Desingularization.LogResolution.AdditivePolynomials.TaylorProperties
public import Desingularization.LogResolution.PurelyInseparableApproximation.RestrictedSeriesSubst
public import Desingularization.LogResolution.AdditivePolynomials.BaseInclusion
public import Desingularization.LogResolution.OrthonormalFrames.PointEmbeddingRangeCard
public import Desingularization.LogResolution.IsometricExtensions.JacobianEvaluationBounds

@[expose] public section

section LinearSubstitution

section PointEmbeddingExpansion

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.ModelCoordinates
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.AnalyticFrames.RootComponentDecomposition

variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : TangentModelData p ι t j} {hj : j ≤ n} {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
  {E : BigIsometricExtension k P} {L : FieldTower S₀ hj w₀ E}

lemma pointEmbedding_mem_completedFirstVarsField (Y : TaylorData L) (h : Y.S.M) : L.η h ∈ L.KKj := by
  have hm : (h : K) ∈ S₀.M := by
    rw [← Y.M_eq]
    exact h.2
  have hx := L.ξ_L ⟨h, hm⟩ ⟨S₀.Φ ⟨h, hm⟩, (L.O_eq _).2 ⟨_, S₀.vc.contr ⟨h, hm⟩⟩⟩ rfl
  rw [← hx]
  exact L.O_le _

theorem flagTaylor_pointEmbedding [Fact p.Prime] [CharP P p] [CharP E.Q p] (hroot : ∀ x : P, ∃ y, y ^ p = x)
    (Y : TaylorData L) (h : Y.S.M) : Y.tayj ⟨L.η h, pointEmbedding_mem_completedFirstVarsField Y h⟩ = Y.S.Φ h := by
  have hm : (h : K) ∈ S₀.M := by
    rw [← Y.M_eq]
    exact h.2
  let h₀ : S₀.M := ⟨h, hm⟩
  let f : L.O := ⟨S₀.Φ h₀, (L.O_eq _).2 ⟨_, S₀.vc.contr h₀⟩⟩
  have hf : L.ξ f = L.η h := L.ξ_L h₀ f rfl
  let ξ' : L.O →+* L.KKj := L.ξ.codRestrict L.KKj L.O_le
  have hxf : (⟨L.η h, pointEmbedding_mem_completedFirstVarsField Y h⟩ : L.KKj) = ξ' f :=
    Subtype.ext (by show L.η h = L.ξ f; exact hf.symm)
  ext I
  have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.LogResolution.DeckTransformations.hasseDeriv I (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)) := hasBoundedCoeffs_hasseDeriv I ((L.O_eq _).1 f.2)
  have hT := coeff_taylor_eq_hasseDeriv (p := p) L.O L.O_eq L.ξ (Y.tayj.comp ξ')
    (fun g => by rw [RingHom.comp_apply, Y.tayj_c]; rfl)
    (fun m hm => by
      have hξ : ξ' ⟨X m, hm⟩ = L.εj m := Subtype.ext ((L.εj_eq m ⟨X m, hm⟩ rfl).symm)
      rw [RingHom.comp_apply, hξ, Y.tayj_ε, ← (L.εj_eq m ⟨X m, hm⟩ rfl)])
    hroot f I ((L.O_eq _).2 hb)
  rw [hxf, ← RingHom.comp_apply, hT]
  exact (Y.Φ_eq h₀ h I ⟨_, (L.O_eq _).2 hb⟩ rfl rfl).symm

theorem subst_inl_expansion_eq_subst_coordChange [Fact p.Prime] [CharP P p] [CharP E.Q p] (hroot : ∀ x : P, ∃ y, y ^ p = x)
    (Y : TaylorData L) (h : Y.S.M) :
    subst (fun m => (X (Sum.inl m) : MvPowerSeries (Fin n ⊕ Fin 0) E.Q)) (Y.Φ h) = subst Y.c (Y.S.Φ h) := by
  rw [← Y.taylor_pointEmbedding, ← flagTaylor_pointEmbedding hroot Y h]
  exact Y.taylor_eq_subst_coordChange ⟨L.η h, pointEmbedding_mem_completedFirstVarsField Y h⟩ (Y.L_le h)

end Desingularization.LogResolution.DeckTransformations.ModelCoordinates

end PointEmbeddingExpansion

section LinearSubstitution

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.ModelCoordinates
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

lemma exists_eq_single_of_degree_eq_one {σ : Type} (F : σ →₀ ℕ) (h : F.degree = 1) : ∃ b, F = Finsupp.single b 1 := by
  classical
  have hne : F ≠ 0 := by rintro rfl; simp at h
  obtain ⟨b, hb⟩ := Finsupp.support_nonempty_iff.2 hne
  refine ⟨b, ?_⟩
  have hdeg : F.degree = ∑ i ∈ F.support, F i := rfl
  have hle : F b ≤ F.degree := by
    rw [hdeg]
    exact Finset.single_le_sum (f := fun m => F m) (fun _ _ => Nat.zero_le _) hb
  have hb1 : F b = 1 := by have := Finsupp.mem_support_iff.1 hb; omega
  ext m
  by_cases hm : m = b
  · subst hm; simp [hb1]
  · rw [Finsupp.single_apply, if_neg (Ne.symm hm)]
    by_contra hc
    have h2 : F b + F m ≤ F.degree := by
      rw [hdeg, ← Finset.sum_pair (f := fun m => F m) (Ne.symm hm)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (by
        intro x hx; simp at hx; rcases hx with rfl | rfl
        · exact hb
        · exact Finsupp.mem_support_iff.2 hc) (fun _ _ _ => Nat.zero_le _)
    omega

variable {σ τ : Type} [Fintype σ] [DecidableEq σ] [DecidableEq τ] {R : Type u} [NormedField R]

lemma hasOrderAtLeast_finsuppProd_pow (d : ℕ) (γ : σ → MvPowerSeries τ R) (hγ : ∀ b, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast d (γ b)) (I : σ →₀ ℕ) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast (d * I.degree) (I.prod fun s e => γ s ^ e) := by
  classical
  have hdeg : I.degree = ∑ i ∈ I.support, I i := rfl
  rw [Finsupp.prod, hdeg, Finset.mul_sum]
  induction I.support using Finset.induction_on with
  | empty => simpa using (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasOrderAtLeast_zero_one : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast 0 (1 : MvPowerSeries τ R))
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact ((hγ a).pow (I a)).mul ih

theorem eq_zero_of_subst_eq_C_of_det_ne_zero [Finite τ] (F : σ → MvPowerSeries σ R) (γ : σ → MvPowerSeries τ R)
    (h0 : ∀ b, constantCoeff (γ b) = 0) (hF : ∀ a, subst γ (F a) = C (constantCoeff (F a)))
    (hdet : (Matrix.of fun a b => coeff (Finsupp.single b 1) (F a)).det ≠ 0) : γ = 0 := by
  classical
  have hs : HasSubst γ := hasSubst_of_constantCoeff_zero h0
  have key : ∀ d, 1 ≤ d → ∀ b, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast d (γ b) := by
    intro d hd
    induction d with
    | zero => omega
    | succ d ih =>
      rcases Nat.eq_zero_or_pos d with rfl | hdpos
      · intro b K hK
        have : K = 0 := by
          have : K.degree = 0 := by omega
          exact (Finsupp.degree_eq_zero_iff K).1 this
        rw [this, coeff_zero_eq_constantCoeff_apply, h0]
      · have ihd := ih hdpos
        have hK : ∀ K : τ →₀ ℕ, K.degree = d → ∀ b, coeff K (γ b) = 0 := by
          intro K hKd
          have hK0 : K ≠ 0 := by rintro rfl; simp at hKd; omega
          have hlin : ∀ a, ∑ b, coeff (Finsupp.single b 1) (F a) * coeff K (γ b) = 0 := by
            intro a
            have e := congrArg (coeff K) (hF a)
            rw [coeff_C, if_neg hK0, coeff_subst hs] at e
            rw [← e]
            rw [finsum_eq_sum_of_support_subset (s := Finset.univ.image fun b => Finsupp.single b 1)]
            · rw [Finset.sum_image (fun b _ b' _ h => by
                simpa using (Finsupp.single_left_inj (one_ne_zero)).1 h)]
              refine Finset.sum_congr rfl fun b _ => ?_
              simp [Finsupp.prod_single_index, smul_eq_mul]
            · intro I hI
              rw [Function.mem_support] at hI
              simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
              rcases Nat.lt_or_ge I.degree 2 with h2 | h2
              · rcases Nat.lt_or_ge I.degree 1 with h1 | h1
                · exfalso; apply hI
                  have : I = 0 := (Finsupp.degree_eq_zero_iff I).1 (by omega)
                  subst this
                  simp [coeff_one, hK0]
                · obtain ⟨b, hb⟩ := exists_eq_single_of_degree_eq_one I (by omega)
                  exact ⟨b, hb.symm⟩
              · exfalso; apply hI
                have := hasOrderAtLeast_finsuppProd_pow d γ ihd I K (by nlinarith)
                rw [this, smul_zero]
          have hmv : (Matrix.of fun a b => coeff (Finsupp.single b 1) (F a)).mulVec
              (fun b => coeff K (γ b)) = 0 := by
            ext a; simpa [Matrix.mulVec, dotProduct] using hlin a
          have := Matrix.eq_zero_of_mulVec_eq_zero hdet hmv
          intro b; exact congrFun this b
        intro b K hKlt
        rcases Nat.lt_or_ge K.degree d with h | h
        · exact ihd b K h
        · exact hK K (by omega) b
  funext b
  ext K
  rw [Pi.zero_apply, map_zero]
  exact key (K.degree + 1) (by omega) b K (by omega)

end Desingularization.LogResolution.DeckTransformations.ModelCoordinates

end LinearSubstitution

end LinearSubstitution

section ModelCoordinates

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.ModelCoordinates
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {σ τ : Type} [Fintype σ] [DecidableEq σ] [DecidableEq τ] {R : Type u} [NormedField R]

lemma hasOrderAtLeast_one_of_constantCoeff_eq_zero {g : MvPowerSeries τ R} (h : constantCoeff g = 0) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast 1 g := by
  intro K hK
  have : K = 0 := (Finsupp.degree_eq_zero_iff K).1 (by omega)
  rw [this, coeff_zero_eq_constantCoeff_apply, h]

lemma coeff_single_subst [Finite τ] (c : σ → MvPowerSeries τ R) (h0 : ∀ m, constantCoeff (c m) = 0)
    (F : MvPowerSeries σ R) (b : τ) :
    coeff (Finsupp.single b 1) (subst c F) =
      ∑ m, coeff (Finsupp.single m 1) F * coeff (Finsupp.single b 1) (c m) := by
  classical
  have hs : HasSubst c := hasSubst_of_constantCoeff_zero h0
  rw [coeff_subst hs]
  rw [finsum_eq_sum_of_support_subset (s := Finset.univ.image fun b => Finsupp.single b 1)]
  · rw [Finset.sum_image (fun b _ b' _ h => by
      simpa using (Finsupp.single_left_inj (one_ne_zero)).1 h)]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [Finsupp.prod_single_index, smul_eq_mul]
  · intro I hI
    rw [Function.mem_support] at hI
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
    rcases Nat.lt_or_ge I.degree 2 with h2 | h2
    · rcases Nat.lt_or_ge I.degree 1 with h1 | h1
      · exfalso; apply hI
        have : I = 0 := (Finsupp.degree_eq_zero_iff I).1 (by omega)
        subst this
        simp [coeff_one]
      · obtain ⟨m, hm⟩ := exists_eq_single_of_degree_eq_one I (by omega)
        exact ⟨m, hm.symm⟩
    · exfalso; apply hI
      have := hasOrderAtLeast_finsuppProd_pow 1 c (fun m => hasOrderAtLeast_one_of_constantCoeff_eq_zero (h0 m)) I (Finsupp.single b 1)
        (by simp; omega)
      rw [this, smul_zero]

end

variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : TangentModelData p ι t j} {hj : j ≤ n}
  {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {E : BigIsometricExtension k P} {L : FieldTower S₀ hj w₀ E}

noncomputable def renameSumEmpty (n : ℕ) (R : Type u) [CommRing R] : Fin n ⊕ Fin 0 → MvPowerSeries (Fin n) R :=
  fun s => Sum.elim (fun m => X m) (fun z => Fin.elim0 z) s

lemma constantCoeff_renameSumEmpty (R : Type u) [CommRing R] (s : Fin n ⊕ Fin 0) : constantCoeff (renameSumEmpty n R s) = 0 := by
  rcases s with m | z
  · simp [renameSumEmpty]
  · exact Fin.elim0 z

lemma hasSubst_renameSumEmpty (R : Type u) [CommRing R] : HasSubst (renameSumEmpty n R) :=
  hasSubst_of_constantCoeff_zero (constantCoeff_renameSumEmpty R)

noncomputable def modelCoords (Y : TaylorData L) : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n E.Q := fun m => subst (renameSumEmpty n E.Q) (Y.c m)

lemma constantCoeff_modelCoords (Y : TaylorData L) (m : Fin n) : constantCoeff (modelCoords Y m) = 0 := by
  unfold modelCoords
  rw [Desingularization.LogResolution.DeckTransformations.RestrictTaylor.constantCoeff_subst_of_constantCoeff_eq_zero (constantCoeff_renameSumEmpty E.Q), (Y.c_int m).2]

lemma coeffNormLeOne_modelCoords (Y : TaylorData L) (m : Fin n) : CoeffNormLeOne (modelCoords Y m) := by
  intro I
  refine Desingularization.LogResolution.DeckTransformations.RestrictTaylor.norm_coeff_subst_le (fun s => ?_) (constantCoeff_renameSumEmpty E.Q) (Y.c_int m).1 I
  rcases s with l | z
  · intro J; simp only [renameSumEmpty, Sum.elim_inl, coeff_X]; split_ifs <;> simp
  · exact Fin.elim0 z

lemma hasSubst_coordChange (Y : TaylorData L) : HasSubst Y.c := hasSubst_of_constantCoeff_zero fun m => (Y.c_int m).2

lemma hasSubst_X_inl : HasSubst (fun m : Fin n => (X (Sum.inl m) : MvPowerSeries (Fin n ⊕ Fin 0) E.Q)) :=
  hasSubst_of_constantCoeff_zero fun m => constantCoeff_X _

theorem expansion_eq_subst_modelCoords [Fact p.Prime] [CharP P p] [CharP E.Q p] (hroot : ∀ x : P, ∃ y, y ^ p = x)
    (Y : TaylorData L) (h : Y.S.M) : Y.Φ h = subst (modelCoords Y) (Y.S.Φ h) := by
  have e := congrArg (subst (renameSumEmpty n E.Q)) (subst_inl_expansion_eq_subst_coordChange hroot Y h)
  rw [subst_comp_subst_apply hasSubst_X_inl (hasSubst_renameSumEmpty E.Q),
    subst_comp_subst_apply (hasSubst_coordChange Y) (hasSubst_renameSumEmpty E.Q)] at e
  have hX : (fun m : Fin n => subst (renameSumEmpty n E.Q) (X (Sum.inl m) : MvPowerSeries (Fin n ⊕ Fin 0) E.Q)) =
      fun m => X m := by
    funext m; rw [subst_X (hasSubst_renameSumEmpty E.Q)]; rfl
  rw [hX, subst_self] at e
  exact e

def baseElement (Y : TaylorData L) (a : Fin j) : Y.S.M := ⟨t (Fin.castLE hj a), Y.S.base_mem ⟨Fin.castLE hj a, a.2⟩⟩

lemma state_seriesMap_baseElement (Y : TaylorData L) (a : Fin j) : Y.S.Φ (baseElement Y a) = baseToAll hj (baseMap Y.S hj a) :=
  Desingularization.LogResolution.AnalyticFrames.FiberAtZero.eq_baseToAll_fiberCoeff_zero_of_varsSubset hj (Y.S.base ⟨Fin.castLE hj a, a.2⟩)

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : TangentModelData p ι t j} {hj : j ≤ n}
  {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {E : BigIsometricExtension k P} {L : FieldTower S₀ hj w₀ E}

lemma sum_eq_sum_castLE_of_eq_zero {R : Type*} [AddCommMonoid R] (hj : j ≤ n) (g : Fin n → R)
    (h : ∀ m : Fin n, ¬ (m : ℕ) < j → g m = 0) : ∑ m, g m = ∑ a : Fin j, g (Fin.castLE hj a) := by
  symm
  refine Fintype.sum_of_injective (Fin.castLE hj) (Fin.castLE_injective hj) _ g ?_ (fun _ => rfl)
  intro m hm
  apply h
  intro hlt
  exact hm ⟨⟨m, hlt⟩, rfl⟩

lemma coeff_single_castLE_seriesMap_baseElement (Y : TaylorData L) (a : Fin j) (m : Fin j) :
    coeff (Finsupp.single (Fin.castLE hj m) 1) (Y.S.Φ (baseElement Y a)) =
      coeff (Finsupp.single m 1) (baseMap Y.S hj a) := by
  show _ = coeff (Finsupp.mapDomain (Fin.castLE hj) (Finsupp.single m 1) + Finsupp.mapDomain Subtype.val 0) _
  rw [Finsupp.mapDomain_single, Finsupp.mapDomain_zero, add_zero]
  rfl

lemma coeff_single_seriesMap_baseElement_of_le (Y : TaylorData L) (a : Fin j) (m : Fin n) (hm : ¬ (m : ℕ) < j) :
    coeff (Finsupp.single m 1) (Y.S.Φ (baseElement Y a)) = 0 := by
  by_contra hc
  exact hm (Y.S.base ⟨Fin.castLE hj a, a.2⟩ _ hc m (by simp))

theorem det_linearCoeff_baseMap_ne_zero [Fact p.Prime] [CharP P p] [CharP E.Q p] (hroot : ∀ x : P, ∃ y, y ^ p = x)
    (hVC : FiberSystems.VirtualCoordinatesIsFiberSystem k p) (hsep : IsSeparatingBasis k t) (Y : TaylorData L) :
    (Matrix.of fun a b : Fin j => coeff (Finsupp.single b 1) (baseMap Y.S hj a)).det ≠ 0 := by
  classical
  have hsm : CardLtResidueField (Set.range L.η) := by
    have hsub : Set.range L.η ⊆ (L.KK : Set E.Q) := by
      rintro _ ⟨h, rfl⟩
      exact Y.L_le h
    exact ⟨(Cardinal.mk_le_mk_of_subset hsub).trans_lt L.small.1, L.small.2⟩
  have hF := ((hVC K E.Q n L.η Y.Φ Y.vc hsm).1 t hsep).et
  intro hd
  obtain ⟨y, hy0, hy⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hd
  apply hF
  unfold FiberSystems.jacobianAtOrigin
  apply Matrix.exists_vecMul_eq_zero_iff.1
  let y' : Fin n → E.Q := fun i => if h : (i : ℕ) < j then y ⟨i, h⟩ else 0
  refine ⟨y', ?_, ?_⟩
  · intro h0
    apply hy0
    funext a
    have := congrFun h0 (Fin.castLE hj a)
    simpa [y'] using this
  · funext b
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply]
    rw [sum_eq_sum_castLE_of_eq_zero hj _ (fun m hm => by simp [y', hm])]
    have hrow : ∀ a : Fin j, coeff (Finsupp.single b 1) (Y.Φ (t (Fin.castLE hj a))) =
        ∑ m : Fin j, coeff (Finsupp.single m 1) (baseMap Y.S hj a) *
          coeff (Finsupp.single b 1) (modelCoords Y (Fin.castLE hj m)) := by
      intro a
      have e := expansion_eq_subst_modelCoords hroot Y (baseElement Y a)
      have e2 : Y.Φ (t (Fin.castLE hj a)) = Y.Φ ((baseElement Y a : Y.S.M) : K) := rfl
      rw [e2, e, coeff_single_subst _ (constantCoeff_modelCoords Y)]
      rw [sum_eq_sum_castLE_of_eq_zero hj _ (fun m hm => by rw [coeff_single_seriesMap_baseElement_of_le Y a m hm, zero_mul])]
      simp_rw [coeff_single_castLE_seriesMap_baseElement]
    simp only [y', Fin.val_castLE, Fin.is_lt, dif_pos, Fin.eta]
    simp_rw [hrow, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun m _ => ?_
    have := congrFun hy m
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply] at this
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul, this, zero_mul]

end

end Desingularization.LogResolution.DeckTransformations.ModelCoordinates

end ModelCoordinates

section ExpansionOnField

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.ModelCoordinates
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : TangentModelData p ι t j} {hj : j ≤ n}
  {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {E : BigIsometricExtension k P} {L : FieldTower S₀ hj w₀ E}

lemma topEquiv_symm_apply (h : K) :
    (IntermediateField.topEquiv (F := k) (E := K)).symm h = ⟨h, trivial⟩ := by
  apply Subtype.ext; simp

noncomputable def expansionOnField {m : ℕ} {B₀ : IntermediateField k K} (H : PolydiscHull L.η ⊤ B₀ m) : K →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m E.Q :=
  H.ex.comp (IntermediateField.topEquiv (F := k) (E := K)).symm.toAlgHom

lemma expansionOnField_apply {m : ℕ} {B₀ : IntermediateField k K} (H : PolydiscHull L.η ⊤ B₀ m) (h : K) :
    expansionOnField H h = H.ex ⟨h, trivial⟩ := by
  show H.ex ((IntermediateField.topEquiv (F := k) (E := K)).symm h) = _
  rw [topEquiv_symm_apply]

lemma isContractingPolydisc_expansionOnField {m : ℕ} {B₀ : IntermediateField k K} (H : PolydiscHull L.η ⊤ B₀ m) :
    FiberSystems.IsContractingPolydisc ⊥ ((AlgHom.id k E.Q).comp L.η) (expansionOnField H) := by
  refine ⟨fun h => ?_, fun h I => ?_, fun b hb => ?_⟩
  · rw [expansionOnField_apply, H.const]; rfl
  · rw [expansionOnField_apply]
    by_cases hI : I = 0
    · subst hI; rw [coeff_zero_eq_constantCoeff_apply, H.const]; exact le_rfl
    by_cases hh : h = 0
    · subst hh
      have : (⟨0, trivial⟩ : (⊤ : IntermediateField k K)) = 0 := rfl
      rw [this, map_zero, map_zero, norm_zero]; exact norm_nonneg _
    · exact (H.cls ⟨h, trivial⟩ (fun e => hh (congrArg Subtype.val e)) I hI).le
  · obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.1 hb
    rw [AlgHom.commutes, AlgHom.commutes, MvPowerSeries.algebraMap_apply]

lemma hasSubst_of_coeffNormLeOne {σ τ : Type} [Finite σ] {R : Type u} [NormedField R] {a : σ → MvPowerSeries τ R}
    (h : ∀ s, CoeffNormLeOne (a s) ∧ constantCoeff (a s) = 0) : HasSubst a :=
  hasSubst_of_constantCoeff_zero fun s => (h s).2

theorem exists_lift_subst_taylor_eq_expansion [Fact p.Prime] [CharP P p] [CharP E.Q p] (hroot : ∀ x : P, ∃ y, y ^ p = x)
    (hVC : FiberSystems.VirtualCoordinatesIsFiberSystem k p) (hsep : IsSeparatingBasis k t) (Y : TaylorData L) (H : PolydiscHull L.η ⊤ (baseSubfield k t j) (n - j)) :
    ∃ lift : Fin n ⊕ Fin 0 → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) E.Q, (∀ a, CoeffNormLeOne (lift a) ∧ constantCoeff (lift a) = 0) ∧
      (∀ h : K, subst lift (Y.taylor ⟨L.η h, Y.L_le h⟩) = H.ex ⟨h, trivial⟩) ∧
      ∀ i, subst lift (Y.st' i) = 0 := by
  classical
  have hfib := (hVC K E.Q n L.η Y.Φ Y.vc (Desingularization.LogResolution.FrameConstructions.ResidueFieldCardPointEmbedding.cardLtResidueField_range_pointEmbedding Y)).1 t hsep
  obtain ⟨τ, hτ, hτeq⟩ := hfib.univ E.Q (AlgHom.id k E.Q) (fun x => rfl) (Fin (n - j)) (expansionOnField H)
    (isContractingPolydisc_expansionOnField H)
  have hmap : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n E.Q, map ((AlgHom.id k E.Q) : E.Q →+* E.Q) f = f := fun f => by
    ext I; simp
  let lift : Fin n ⊕ Fin 0 → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) E.Q := fun s => Sum.elim τ (fun z => Fin.elim0 z) s
  have hlift : ∀ a, CoeffNormLeOne (lift a) ∧ constantCoeff (lift a) = 0 := by
    intro a; rcases a with m | z
    · exact hτ m
    · exact Fin.elim0 z
  have hsl : HasSubst lift := hasSubst_of_coeffNormLeOne hlift
  have hL : ∀ h : K, subst lift (Y.taylor ⟨L.η h, Y.L_le h⟩) = H.ex ⟨h, trivial⟩ := by
    intro h
    rw [Y.taylor_pointEmbedding, subst_comp_subst_apply hasSubst_X_inl hsl]
    have : (fun m : Fin n => subst lift (X (Sum.inl m) : MvPowerSeries (Fin n ⊕ Fin 0) E.Q)) = τ := by
      funext m; rw [subst_X hsl]; rfl
    rw [this, ← expansionOnField_apply, hτeq h, hmap]
  refine ⟨lift, hlift, hL, fun i => ?_⟩
  let δ : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) E.Q := fun s => subst lift (Y.c s)
  have hδ0 : ∀ s, constantCoeff (δ s) = 0 := fun s => by
    simp only [δ]; rw [Desingularization.LogResolution.DeckTransformations.RestrictTaylor.constantCoeff_subst_of_constantCoeff_eq_zero (fun a => (hlift a).2), (Y.c_int s).2]
  have hsδ : HasSubst δ := hasSubst_of_constantCoeff_zero hδ0
  let γ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) E.Q := fun l => δ (Fin.castLE hj l)
  have hγ0 : ∀ l, constantCoeff (γ l) = 0 := fun l => hδ0 _
  have hcomp : ∀ G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E.Q, subst lift (subst Y.c (baseToAll hj G)) = subst γ G := by
    intro G
    rw [subst_comp_subst_apply (hasSubst_coordChange Y) hsl]
    show subst δ (subst (fun m : Fin j => (X (Fin.castLE hj m) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n E.Q)) G) = _
    rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero fun m => constantCoeff_X _) hsδ]
    congr 1; funext l; rw [subst_X hsδ]
  have hF : ∀ a, subst γ (baseMap Y.S hj a) = C (constantCoeff (baseMap Y.S hj a)) := by
    intro a
    rw [← hcomp, ← state_seriesMap_baseElement Y a, ← flagTaylor_pointEmbedding hroot Y (baseElement Y a),
      ← Y.taylor_eq_subst_coordChange ⟨L.η (baseElement Y a), pointEmbedding_mem_completedFirstVarsField Y (baseElement Y a)⟩ (Y.L_le _)]
    have e1 : subst lift (Y.taylor ⟨L.η ((baseElement Y a : Y.S.M) : K), Y.L_le _⟩) = H.ex ⟨t (Fin.castLE hj a), trivial⟩ :=
      hL _
    rw [e1, H.base _ (IntermediateField.subset_adjoin _ _ ⟨Fin.castLE hj a, a.2, rfl⟩)]
    congr 1
    show L.η (t (Fin.castLE hj a)) = coeff (Finsupp.mapDomain (Fin.castLE hj) 0 + Finsupp.mapDomain Subtype.val 0) _
    rw [Finsupp.mapDomain_zero, Finsupp.mapDomain_zero, add_zero, coeff_zero_eq_constantCoeff_apply]
    exact (Y.S.vc.const (baseElement Y a)).symm
  have hγ : γ = 0 := eq_zero_of_subst_eq_C_of_det_ne_zero _ γ hγ0 hF (det_linearCoeff_baseMap_ne_zero hroot hVC hsep Y)
  have hw0 : constantCoeff (Y.w i) = 0 := by
    have h1 : constantCoeff (Y.st' i) = 0 := by rw [Y.st_eq, map_sub, Y.constantCoeff_taylor, constantCoeff_C, sub_self]
    rw [Y.w_eq, Desingularization.LogResolution.DeckTransformations.RestrictTaylor.constantCoeff_subst_of_constantCoeff_eq_zero (fun s => (Y.c_int s).2)] at h1
    unfold baseToAll at h1
    rwa [Desingularization.LogResolution.DeckTransformations.RestrictTaylor.constantCoeff_subst_of_constantCoeff_eq_zero (fun m => constantCoeff_X _)] at h1
  rw [Y.w_eq, hcomp, hγ]
  exact subst_zero_of_constantCoeff_zero hw0

end Desingularization.LogResolution.DeckTransformations.ModelCoordinates

end ExpansionOnField

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.ModelCoordinates
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {j : ℕ} {Q : Type u} [NormedField Q] [IsUltrametricDist Q]

noncomputable def scaleVars (π : Q) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q := fun I => π ^ I.degree * coeff I g

lemma coeff_scaleVars (π : Q) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) (I : Fin j →₀ ℕ) : coeff I (scaleVars π g) = π ^ I.degree * coeff I g := rfl

lemma evalTsum_scaleVars (π : Q) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) (b : Fin j → Q) :
    Desingularization.NonarchimedeanAnalysis.evalTsum b (scaleVars π g) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => π * b m) g := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]
  congr 1; funext I
  rw [coeff_scaleVars, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_const_mul]; ring

lemma isRestricted_scaleVars {π : Q} (hπ : ‖π‖ < 1) {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) : Desingularization.NonarchimedeanAnalysis.IsRestricted (scaleVars π g) := by
  obtain ⟨C, hC⟩ := hg
  intro ε hε
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  obtain ⟨D, hD⟩ : ∃ D : ℕ, C * ‖π‖ ^ D < ε := by
    rcases eq_or_lt_of_le hC0 with h | h
    · exact ⟨0, by rw [← h]; simpa using hε⟩
    obtain ⟨D, hD⟩ := exists_pow_lt_of_lt_one (div_pos hε h) hπ
    exact ⟨D, by rwa [lt_div_iff₀' h] at hD⟩
  apply (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.finite_setOf_degree_le (σ := Fin j) D).subset
  intro I hI
  simp only [Set.mem_setOf_eq, coeff_scaleVars, norm_mul, norm_pow] at hI ⊢
  by_contra hlt
  push_neg at hlt
  have h1 : ‖π‖ ^ I.degree ≤ ‖π‖ ^ D := pow_le_pow_of_le_one (norm_nonneg _) hπ.le hlt.le
  have : ‖π‖ ^ I.degree * ‖coeff I g‖ ≤ C * ‖π‖ ^ D := by
    rw [mul_comm]; exact mul_le_mul (hC I) h1 (by positivity) hC0
  linarith

lemma formalPartialDeriv_scaleVars (π : Q) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) (m : Fin j) : Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m (scaleVars π g) = C π * scaleVars π (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m g) := by
  ext I
  rw [coeff_C_mul, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv, coeff_scaleVars, coeff_scaleVars, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv]
  rw [map_add, Finsupp.degree_single, pow_succ]; ring

lemma evalTsum_C_mul (π : Q) (S : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) (a : Fin j → Q) : Desingularization.NonarchimedeanAnalysis.evalTsum a (C π * S) = π * Desingularization.NonarchimedeanAnalysis.evalTsum a S := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, ← tsum_mul_left]
  congr 1; funext I; rw [coeff_C_mul, mul_assoc]

lemma formalPartialDeriv_sub_C (m : Fin j) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) (c : Q) : Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m (g - C c) = Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m g := by
  ext I
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv, map_sub, coeff_C, if_neg, sub_zero]
  intro h
  have := congrArg (fun J : Fin j →₀ ℕ => J m) h
  simp at this

end

section
variable {k : Type u} [Field k] {j : ℕ} {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [Algebra k Q]

lemma det_evalTsum_formalPartialDeriv_eq_jacobian [CompleteSpace Q] (β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) (hβ : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m)) {y : Fin j → Q}
    (hy : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y) :
    (Matrix.of fun i m => Desingularization.NonarchimedeanAnalysis.evalTsum y (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m (β i))).det = Desingularization.NonarchimedeanAnalysis.evalTsum y (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β) := by
  let M' : Matrix (Fin j) (Fin j) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) Q) := Matrix.of fun a b => ⟨Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (β a), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_formalPartialDeriv (hβ a) b⟩
  have h1 : Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β = (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) Q).val M'.det := by
    unfold Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian
    rw [AlgHom.map_det]; rfl
  have h2 : Desingularization.NonarchimedeanAnalysis.evalTsum y (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β) = Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalAlgHom y hy M'.det := by rw [h1]; rfl
  rw [h2, AlgHom.map_det]; rfl

theorem countable_fiber_of_hasConstantNorm_jacobian (hQ : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k Q) (hFZ : Desingularization.NonarchimedeanAnalysis.FiniteSeparableCommonZeros.{u}) (β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) (hβ : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m))
    (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)) (c : Fin j → Q) :
    {b : Fin j → Q | InOpenUnitPolydisc b ∧ ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum b (β m) = c m}.Countable := by
  classical
  have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hQ.sph
  set Z := {b : Fin j → Q | InOpenUnitPolydisc b ∧ ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum b (β m) = c m}
  have hr : ∀ N : ℕ, 0 < (1 : ℝ) - 1 / (N + 2) ∧ (1 : ℝ) - 1 / (N + 2) < 1 := by
    intro N
    have : (0 : ℝ) < N + 2 := by positivity
    constructor
    · rw [sub_pos, div_lt_one this]; linarith
    · have : 0 < 1 / ((N : ℝ) + 2) := by positivity
      linarith
  choose π hπ using fun N : ℕ => hQ.onto (1 - 1 / (N + 2)) (hr N).1.le
  let ZN : ℕ → Set (Fin j → Q) := fun N => {b ∈ Z | ∀ m, ‖b m‖ ≤ 1 - 1 / (N + 2)}
  have hcover : Z ⊆ ⋃ N, ZN N := by
    intro b hb
    obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le hb.1
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (1 - ρ))
    refine Set.mem_iUnion.2 ⟨N, hb, fun m => (hρ m).trans ?_⟩
    have h1 : 0 < 1 - ρ := by linarith
    have h2 : 1 / ((N : ℝ) + 2) ≤ 1 - ρ := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_lt_iff₀ h1] at hN
      nlinarith
    linarith
  refine Set.Countable.mono hcover (Set.countable_iUnion fun N => Set.Finite.countable ?_)
  have hπ1 : ‖π N‖ < 1 := by rw [hπ N]; exact (hr N).2
  have hπ0 : π N ≠ 0 := by
    intro h; have := hπ N; rw [h, norm_zero] at this; linarith [(hr N).1]
  let f : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q := fun i => scaleVars (π N) (β i - C (c i))
  have hmapid : ∀ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q, map (algebraMap Q Q) g = g := fun g => by ext; simp
  have hc0 : 0 < ‖π N‖ ^ j * ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)‖ :=
    mul_pos (pow_pos (norm_pos_iff.2 hπ0) j) (norm_pos_iff.2 hJ.1)
  have hfin := (hFZ Q Q j f _ hc0 (fun i => isRestricted_scaleVars hπ1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hβ i) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _))) (by
    intro a ha
    have hy : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun m => π N * a m := fun m => by
      rw [norm_mul]; calc ‖π N‖ * ‖a m‖ ≤ ‖π N‖ * 1 := by gcongr; exact ha m
        _ < 1 := by rw [mul_one]; exact hπ1
    have e : (Matrix.of fun i m => Desingularization.NonarchimedeanAnalysis.evalTsum a (map (algebraMap Q Q) (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m (f i)))) =
        π N • Matrix.of fun i m => Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => π N * a m) (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m (β i)) := by
      ext i m
      simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, hmapid, f]
      rw [formalPartialDeriv_scaleVars, evalTsum_C_mul, evalTsum_scaleVars, formalPartialDeriv_sub_C]
    rw [e, Matrix.det_smul, Fintype.card_fin, det_evalTsum_formalPartialDeriv_eq_jacobian β hβ hy, norm_mul, norm_pow,
      Desingularization.LogResolution.FiberSystems.GenericTaylorFiberSystem.norm_evalTsum_of_hasConstantNorm hJ hy])).1
  refine (hfin.image fun b' m => π N * b' m).subset ?_
  intro b hb
  refine ⟨fun m => (π N)⁻¹ * b m, ⟨fun m => ?_, fun i => ?_⟩, ?_⟩
  · rw [norm_mul, norm_inv, hπ N, inv_mul_le_iff₀ (hr N).1, mul_one]; exact hb.2 m
  · rw [hmapid, evalTsum_scaleVars]
    have : (fun m => π N * ((π N)⁻¹ * b m)) = b := by funext m; field_simp
    rw [this, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hb.1.1 (hβ i) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C, hb.1.2 i, sub_self]
  · funext m; field_simp

end

end Desingularization.LogResolution.DeckTransformations.ModelCoordinates
