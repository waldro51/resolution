module

public import Desingularization.LogResolution.HahnFieldEmbeddings.WordSetup

@[expose] public section

section ClassMap

open Set MvPolynomial

namespace Desingularization.LogResolution.AdditiveWords.LetterSetup

open Desingularization.LogResolution.AdditiveWords.ResidueClassMoves Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.HahnSeriesApproximation

section
variable {k K κ : Type*} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k κ]
  {v : AbsoluteValue K ℝ}

noncomputable def representative (y : Desingularization.AbsorbingWords.PointClassOver k κ v) : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ := (exists_eq_mkPointClassOver y).choose

theorem representative_mem_pointsOver (y : Desingularization.AbsorbingWords.PointClassOver k κ v) : representative y ∈ Desingularization.AbsorbingWords.pointsOver k κ v := (exists_eq_mkPointClassOver y).choose_spec.choose

theorem mkPointClassOver_representative (y : Desingularization.AbsorbingWords.PointClassOver k κ v) : Desingularization.AbsorbingWords.mkPointClassOver (representative y) (representative_mem_pointsOver y) = y :=
  (exists_eq_mkPointClassOver y).choose_spec.choose_spec.symm

end

section
variable {k K κ I : Type*} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k κ]
  {v : AbsoluteValue K ℝ} {N nS : ℕ} {E : I → Type*} [∀ i, NormedField (E i)]
  [∀ i, Algebra k (E i)] {T : ∀ i, Desingularization.AbsorbingWords.GaussFamily k (E i) v N}
  {S : Desingularization.AbsorbingWords.MoveSystem k κ (Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (Desingularization.AbsorbingWords.PointClassOver k κ v) (Desingularization.AbsorbingWords.GradedEmbedding k κ v) I N nS} {i₀ : I} {j₀ : Fin N}
  {R : S.AdditiveFamily i₀ j₀} {M : ℕ} {sh : List (((I × Bool) × Fin M) ⊕ Bool)}
  (hc : IsAttachedSystem T S) (St : WordSetup S R sh)

namespace WordSetup

noncomputable abbrev denominator : MvPolynomial (Fin (M * N + 1)) K := rename Fin.castSucc St.Ũ

theorem coeff_denomPoly_le_one (m : Fin (M * N) →₀ ℕ) : v (St.Ũ.coeff m) ≤ 1 := by
  have hg : Desingularization.AbsorbingWords.IsGaussPoint St.B.P₀ fun i => Desingularization.AbsorbingWords.RealHahnSeries.C (St.α₀ i) := by
    refine Desingularization.AbsorbingWords.GaussPointIsometries.isGaussPoint_of_algebraicIndependent (fun i => Desingularization.AbsorbingWords.RealHahnSeries.norm_C_le_one _) ?_
    have := (St.gen.comp Fin.castSucc (Fin.castSucc_injective _))
    have e : (Fin.snoc (α := fun _ => κ) St.α₀ St.t₀ ∘ Fin.castSucc) =
        fun i => (Desingularization.AbsorbingWords.RealHahnSeries.C (St.α₀ i)).coeff 0 := by
      funext i; simp
    rw [e] at this
    exact (Desingularization.AbsorbingWords.isGenericOver_intermediateField_iff_algebraicIndependent (Desingularization.AbsorbingWords.GaussPointIsometries.residueIntermediateField St.B.P₀)).1 this
  have h1 := hg.2 St.Ũ m
  have h2 : eval₂ (St.B.P₀ : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ) (fun i => Desingularization.AbsorbingWords.RealHahnSeries.C (St.α₀ i)) St.Ũ =
      evalAt St.B.P₀ St.B.c₀ St.denominator := by
    rw [evalAt_eq_eval₂, eval₂_rename, St.hc₀]
    congr 1
    funext i; exact (constParams_castSucc _ _ i).symm
  rw [h2, St.B.adm.norm_U, St.hP₀] at h1
  exact h1

theorem evalAt_denominator (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (α : Fin (M * N) → κ) (s : κ) :
    evalAt Q (constParams α s) St.denominator = eval₂ (Q : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ) (fun i => Desingularization.AbsorbingWords.RealHahnSeries.C (α i)) St.Ũ := by
  rw [evalAt_eq_eval₂, eval₂_rename]
  congr 1
  funext i; exact constParams_castSucc _ _ i

theorem coeff_zero_evalAt_denominator {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v) (α : Fin (M * N) → κ) (s : κ) :
    (evalAt Q (constParams α s) St.denominator).coeff 0 =
      ∑ m ∈ St.Ũ.support, (Q (St.Ũ.coeff m)).coeff 0 * ∏ i, α i ^ m i := by
  rw [St.evalAt_denominator, Desingularization.AbsorbingWords.GaussPointIsometries.coeff_zero_eval₂ (fun i => Desingularization.AbsorbingWords.RealHahnSeries.norm_C_le_one _) (fun m => (hQ _).trans_le (St.coeff_denomPoly_le_one m))]
  simp only [Desingularization.AbsorbingWords.RealHahnSeries.coeff_C_zero]

theorem norm_evalAt_denominator_le_one {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v) (α : Fin (M * N) → κ) (s : κ) :
    ‖evalAt Q (constParams α s) St.denominator‖ ≤ 1 := by
  rw [St.evalAt_denominator]
  exact Desingularization.AbsorbingWords.GaussPointIsometries.norm_eval₂_le_of_norm_coeff_le (fun i => Desingularization.AbsorbingWords.RealHahnSeries.norm_C_le_one _) zero_le_one
    fun m => (hQ _).trans_le (St.coeff_denomPoly_le_one m)

include hc in
theorem coeff_zero_mem_defField (y : Desingularization.AbsorbingWords.PointClassOver k κ v) (m : Fin (M * N) →₀ ℕ) :
    ((representative y) (St.Ũ.coeff m)).coeff 0 ∈ S.L (S.xi y) := by
  have h := hc.2.1 (representative y) (representative_mem_pointsOver y)
  rw [mkPointClassOver_representative] at h
  change _ ∈ (S.L (S.xi y) : Set κ)
  rw [h]
  exact ⟨_, (representative_mem_pointsOver y _).trans_le (St.coeff_denomPoly_le_one m), rfl⟩

noncomputable def reducedDenominator (y : Desingularization.AbsorbingWords.PointClassOver k κ v) : MvPolynomial (Fin (M * N)) (S.L (S.xi y)) :=
  ∑ m ∈ St.Ũ.support, monomial m ⟨_, St.coeff_zero_mem_defField hc y m⟩

theorem aeval_reducedDenominator (y : Desingularization.AbsorbingWords.PointClassOver k κ v) (α : Fin (M * N) → κ) :
    aeval α (St.reducedDenominator hc y) = ∑ m ∈ St.Ũ.support, ((representative y) (St.Ũ.coeff m)).coeff 0 * ∏ i, α i ^ m i :=
  Desingularization.AbsorbingWords.GaussPointIsometries.aeval_sum_monomial α _ _

theorem aeval_reducedDenominator_eq_coeff_zero (y : Desingularization.AbsorbingWords.PointClassOver k κ v) {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v)
    (hy : S.xi (Desingularization.AbsorbingWords.mkPointClassOver Q hQ) = S.xi y) (α : Fin (M * N) → κ) (s : κ) :
    aeval α (St.reducedDenominator hc y) = (evalAt Q (constParams α s) St.denominator).coeff 0 := by
  rw [St.aeval_reducedDenominator, St.coeff_zero_evalAt_denominator hQ]
  have hsg : Desingularization.AbsorbingWords.SameGraded (representative y) Q := by
    have h1 := hy
    rw [← mkPointClassOver_representative y, hc.1, hc.1] at h1
    exact (Quotient.exact h1).symm
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Desingularization.AbsorbingWords.GaussPointIsometries.coeff_zero_eq_of_sameGraded hsg ((representative_mem_pointsOver y _).trans_le (St.coeff_denomPoly_le_one m))]

theorem isAdmissible_constParams {y : Desingularization.AbsorbingWords.PointClassOver k κ v} {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v)
    (hy : S.xi (Desingularization.AbsorbingWords.mkPointClassOver Q hQ) = S.xi y) {α : Fin (M * N) → κ} (s : κ) (h : aeval α (St.reducedDenominator hc y) ≠ 0) :
    IsAdmissible v St.denominator Q (constParams α s) := by
  refine ⟨fun f => hQ f, norm_constParams_le_one α s, norm_eq_one_of_coeff_zero_ne_zero (St.norm_evalAt_denominator_le_one hQ α s) ?_⟩
  rwa [← St.aeval_reducedDenominator_eq_coeff_zero hc y hQ hy α s]

open Classical in
noncomputable def classMap (α : Fin (M * N) → κ) (s : κ) (y : Desingularization.AbsorbingWords.PointClassOver k κ v) : Desingularization.AbsorbingWords.PointClassOver k κ v :=
  if h : aeval α (St.reducedDenominator hc y) ≠ 0 then
    Desingularization.AbsorbingWords.mkPointClassOver (St.B.pointOf (St.isAdmissible_constParams hc (representative_mem_pointsOver y) (by rw [mkPointClassOver_representative]) s h))
      (fun f => St.B.norm_pointOf _ f)
  else y

theorem classMap_eq_representative_of_ne_zero {α : Fin (M * N) → κ} {y : Desingularization.AbsorbingWords.PointClassOver k κ v} (h : aeval α (St.reducedDenominator hc y) ≠ 0) (s : κ) :
    St.classMap hc α s y = Desingularization.AbsorbingWords.mkPointClassOver (St.B.pointOf (St.isAdmissible_constParams hc (representative_mem_pointsOver y) (by rw [mkPointClassOver_representative]) s h))
      (fun f => St.B.norm_pointOf _ f) := dif_pos h

theorem classMap_eq_self_of_aeval_eq_zero {α : Fin (M * N) → κ} {y : Desingularization.AbsorbingWords.PointClassOver k κ v} (h : aeval α (St.reducedDenominator hc y) = 0) (s : κ) :
    St.classMap hc α s y = y := dif_neg (not_not.2 h)

theorem classMap_eq_of_norm_sub_lt {y : Desingularization.AbsorbingWords.PointClassOver k κ v} {α : Fin (M * N) → κ} {s : κ} (h : aeval α (St.reducedDenominator hc y) ≠ 0)
    {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v) (hy : Desingularization.AbsorbingWords.mkPointClassOver Q hQ = y) {c : Fin (M * N + 1) → Desingularization.AbsorbingWords.RealHahnSeries κ}
    (ha : IsAdmissible v St.denominator Q c) {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ < 1) (hcθ : ∀ i, ‖c i - constParams α s i‖ ≤ θ) :
    St.classMap hc α s y = Desingularization.AbsorbingWords.mkPointClassOver (St.B.pointOf ha) (fun f => St.B.norm_pointOf _ f) := by
  rw [St.classMap_eq_representative_of_ne_zero hc h]
  have hnear : Desingularization.AbsorbingWords.IsNear (representative y) Q := by
    have : Desingularization.AbsorbingWords.embeddingClass (representative y) = Desingularization.AbsorbingWords.embeddingClass Q := by
      have e := congrArg Subtype.val ((mkPointClassOver_representative y).trans hy.symm)
      exact e
    exact Desingularization.AbsorbingWords.embeddingClass_eq_iff.1 this
  obtain ⟨θ', hθ', hQθ⟩ := hnear
  apply Subtype.ext
  change Desingularization.AbsorbingWords.embeddingClass _ = Desingularization.AbsorbingWords.embeddingClass _
  rw [Desingularization.AbsorbingWords.embeddingClass_eq_iff]
  refine ⟨max θ θ', max_lt hθ hθ', fun f => ?_⟩
  have := St.B.norm_pointOf_sub_le ha (St.isAdmissible_constParams hc (representative_mem_pointsOver y) (by rw [mkPointClassOver_representative]) s h) (le_max_of_le_left hθ0)
    (fun f => by
      refine (hQθ f).trans ?_
      rw [representative_mem_pointsOver y f]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (v.nonneg f))
    (fun i => (hcθ i).trans (le_max_left _ _)) f
  exact this

theorem mkPointClassOver_congr {Q Q' : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (e : Q = Q') (hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v) (hQ' : Q' ∈ Desingularization.AbsorbingWords.pointsOver k κ v) :
    Desingularization.AbsorbingWords.mkPointClassOver Q hQ = Desingularization.AbsorbingWords.mkPointClassOver Q' hQ' := by subst e; rfl

include hc in
theorem aeval_reducedDenominator_smul (g : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (y : Desingularization.AbsorbingWords.PointClassOver k κ v) (α : Fin (M * N) → κ) :
    aeval (fun i => S.res g (α i)) (St.reducedDenominator hc (g • y)) = S.res g (aeval α (St.reducedDenominator hc y)) := by
  have hQ' := comp_mem_pointsOver g (representative_mem_pointsOver y)
  have hy' : Desingularization.AbsorbingWords.mkPointClassOver _ hQ' = g • y := by rw [← smul_mkPointClassOver g (representative_mem_pointsOver y), mkPointClassOver_representative]
  rw [St.aeval_reducedDenominator_eq_coeff_zero hc (g • y) hQ' (by rw [hy']) _ 0,
    St.aeval_reducedDenominator_eq_coeff_zero hc y (representative_mem_pointsOver y) (by rw [mkPointClassOver_representative]) _ 0, St.coeff_zero_evalAt_denominator hQ', St.coeff_zero_evalAt_denominator (representative_mem_pointsOver y),
    map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_mul, map_prod]
  congr 1
  · exact (hc.2.2.2.1 g _ ((representative_mem_pointsOver y _).trans_le (St.coeff_denomPoly_le_one m))).symm
  · simp only [map_pow]

theorem norm_aut_C_sub_C_toAut_lt_one (hc : IsAttachedSystem T S) (g : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (a : κ) :
    ‖(g : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (Desingularization.AbsorbingWords.RealHahnSeries.C a) - Desingularization.AbsorbingWords.RealHahnSeries.C (S.res g a)‖ < 1 := by
  refine Desingularization.AbsorbingWords.GaussPointIsometries.norm_sub_lt_one_of_coeff_zero_eq ((Desingularization.AbsorbingWords.isometricAut.norm_apply g _).trans_le (Desingularization.AbsorbingWords.RealHahnSeries.norm_C_le_one a)) (Desingularization.AbsorbingWords.RealHahnSeries.norm_C_le_one _) ?_
  rw [Desingularization.AbsorbingWords.RealHahnSeries.coeff_C_zero, ← hc.2.2.2.1 g _ (Desingularization.AbsorbingWords.RealHahnSeries.norm_C_le_one a), Desingularization.AbsorbingWords.RealHahnSeries.coeff_C_zero]

theorem classMap_smul (g : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (y : Desingularization.AbsorbingWords.PointClassOver k κ v) (α : Fin (M * N) → κ) (s : κ)
    (h : aeval α (St.reducedDenominator hc y) ≠ 0) :
    St.classMap hc (fun i => S.res g (α i)) (S.res g s) (g • y) = g • St.classMap hc α s y := by
  have h' : aeval (fun i => S.res g (α i)) (St.reducedDenominator hc (g • y)) ≠ 0 := by
    rw [St.aeval_reducedDenominator_smul hc]; exact (map_ne_zero _).2 h
  have ha := St.isAdmissible_constParams hc (representative_mem_pointsOver y) (by rw [mkPointClassOver_representative]) s h
  have ha' := isAdmissible_comp_algEquiv (g : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (Desingularization.AbsorbingWords.isometricAut.norm_apply g) ha
  have hQ' := comp_mem_pointsOver g (representative_mem_pointsOver y)
  have hy' : Desingularization.AbsorbingWords.mkPointClassOver _ hQ' = g • y := by rw [← smul_mkPointClassOver g (representative_mem_pointsOver y), mkPointClassOver_representative]
  have hbound : ∀ i, ‖(g : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (constParams α s i) - constParams (fun i => S.res g (α i)) (S.res g s) i‖ < 1 :=
    fun i => by
      induction i using Fin.lastCases with
      | last => rw [constParams_last, constParams_last]; exact norm_aut_C_sub_C_toAut_lt_one hc g s
      | cast i => rw [constParams_castSucc, constParams_castSucc]; exact norm_aut_C_sub_C_toAut_lt_one hc g (α i)
  obtain ⟨i₁, hi₁⟩ := Finite.exists_max fun i =>
    ‖(g : Desingularization.AbsorbingWords.RealHahnSeries κ ≃ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (constParams α s i) - constParams (fun i => S.res g (α i)) (S.res g s) i‖
  rw [St.classMap_eq_of_norm_sub_lt hc h' hQ' hy' ha' (norm_nonneg _) (hbound i₁) hi₁, St.classMap_eq_representative_of_ne_zero hc h]
  apply Subtype.ext
  change Desingularization.AbsorbingWords.embeddingClass (St.B.pointOf ha') = g • Desingularization.AbsorbingWords.embeddingClass (St.B.pointOf ha)
  rw [Desingularization.AbsorbingWords.smul_embeddingClass, St.B.comp_pointOf ha _ (Desingularization.AbsorbingWords.isometricAut.norm_apply g)]

end WordSetup

end

end Desingularization.LogResolution.AdditiveWords.LetterSetup

end ClassMap

section ClassComposite

open Set MvPolynomial

namespace Desingularization.LogResolution.AdditiveWords.LetterSetup

open Desingularization.LogResolution.AdditiveWords.ResidueClassMoves Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.HahnSeriesApproximation

abbrev Letter (ι : Type) (n : ℕ) := (Fin n → ι) × MvPolynomial ι ℤ

section
variable {k K κ I : Type*} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k κ]
  {v : AbsoluteValue K ℝ} {N nS : ℕ} {E : I → Type*} [∀ i, NormedField (E i)]
  [∀ i, Algebra k (E i)] {T : ∀ i, Desingularization.AbsorbingWords.GaussFamily k (E i) v N}
  {S : Desingularization.AbsorbingWords.MoveSystem k κ (Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (Desingularization.AbsorbingWords.PointClassOver k κ v) (Desingularization.AbsorbingWords.GradedEmbedding k κ v) I N nS} {i₀ : I} {j₀ : Fin N}
  {R : S.AdditiveFamily i₀ j₀} {M : ℕ} {sh : List (((I × Bool) × Fin M) ⊕ Bool)}
  (hc : IsAttachedSystem T S) (St : WordSetup S R sh) {ι : Type}

namespace WordSetup

noncomputable def classComposite (Λ : List (Letter ι (M * N))) (x : ι → κ) (y : Desingularization.AbsorbingWords.PointClassOver k κ v) : Desingularization.AbsorbingWords.PointClassOver k κ v :=
  Λ.foldr (fun l z => St.classMap hc (x ∘ l.1) (aeval x l.2) z) y

theorem classComposite_nil (x : ι → κ) (y : Desingularization.AbsorbingWords.PointClassOver k κ v) : St.classComposite hc [] x y = y := rfl

theorem classComposite_cons (l : Letter ι (M * N)) (Λ : List (Letter ι (M * N))) (x : ι → κ)
    (y : Desingularization.AbsorbingWords.PointClassOver k κ v) : St.classComposite hc (l :: Λ) x y = St.classMap hc (x ∘ l.1) (aeval x l.2) (St.classComposite hc Λ x y) :=
  rfl

theorem aeval_reducedDenominator_of_index_eq {y z : Desingularization.AbsorbingWords.PointClassOver k κ v} (h : S.xi z = S.xi y) (α : Fin (M * N) → κ) :
    aeval α (St.reducedDenominator hc z) = aeval α (St.reducedDenominator hc y) := by
  rw [St.aeval_reducedDenominator_eq_coeff_zero hc z (representative_mem_pointsOver z) (by rw [mkPointClassOver_representative]) α 0,
    St.aeval_reducedDenominator_eq_coeff_zero hc y (representative_mem_pointsOver z) (by rw [mkPointClassOver_representative, h]) α 0]

include hc in
theorem index_eq_of_sameGraded {P Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hP : P ∈ Desingularization.AbsorbingWords.pointsOver k κ v) (hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v) (h : Desingularization.AbsorbingWords.SameGraded P Q) :
    S.xi (Desingularization.AbsorbingWords.mkPointClassOver Q hQ) = S.xi (Desingularization.AbsorbingWords.mkPointClassOver P hP) := by
  rw [hc.1, hc.1]; exact Quotient.sound h.symm

theorem index_classMap (α : Fin (M * N) → κ) (s : κ) (z : Desingularization.AbsorbingWords.PointClassOver k κ v) : S.xi (St.classMap hc α s z) = S.xi z := by
  by_cases h : aeval α (St.reducedDenominator hc z) = 0
  · rw [St.classMap_eq_self_of_aeval_eq_zero hc h]
  · rw [St.classMap_eq_representative_of_ne_zero hc h]
    refine (index_eq_of_sameGraded hc (representative_mem_pointsOver z) _ (St.B.sameGraded_pointOf _)).trans ?_
    rw [mkPointClassOver_representative]

theorem index_classComposite (Λ : List (Letter ι (M * N))) (x : ι → κ) (y : Desingularization.AbsorbingWords.PointClassOver k κ v) :
    S.xi (St.classComposite hc Λ x y) = S.xi y := by
  induction Λ with
  | nil => rfl
  | cons l Λ ih => rw [classComposite_cons, index_classMap, ih]

theorem aeval_toAut (g : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (x : ι → κ) (q : MvPolynomial ι ℤ) :
    aeval (fun i => S.res g (x i)) q = S.res g (aeval x q) :=
  (MvPolynomial.comp_aeval_apply (f := x) ((S.res g : κ →+* κ).toIntAlgHom) q).symm

theorem classComposite_smul (Λ : List (Letter ι (M * N))) (x : ι → κ) (y : Desingularization.AbsorbingWords.PointClassOver k κ v)
    (hu : ∀ l ∈ Λ, aeval (x ∘ l.1) (St.reducedDenominator hc y) ≠ 0) (g : Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) :
    St.classComposite hc Λ (fun i => S.res g (x i)) (g • y) = g • St.classComposite hc Λ x y := by
  induction Λ with
  | nil => rfl
  | cons l Λ ih =>
    rw [classComposite_cons, classComposite_cons, ih fun l' hl' => hu l' (List.mem_cons_of_mem _ hl'), aeval_toAut]
    have hu' : aeval (x ∘ l.1) (St.reducedDenominator hc (St.classComposite hc Λ x y)) ≠ 0 := by
      rw [St.aeval_reducedDenominator_of_index_eq hc (St.index_classComposite hc Λ x y)]; exact hu l List.mem_cons_self
    exact St.classMap_smul hc g _ (x ∘ l.1) _ hu'

open Classical in
noncomputable def pointStep (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (c : Fin (M * N + 1) → Desingularization.AbsorbingWords.RealHahnSeries κ) : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ :=
  if h : IsAdmissible v St.denominator Q c then St.B.pointOf h else Q

theorem pointStep_eq_pointOf {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} {c : Fin (M * N + 1) → Desingularization.AbsorbingWords.RealHahnSeries κ} (h : IsAdmissible v St.denominator Q c) :
    St.pointStep Q c = St.B.pointOf h := dif_pos h

theorem sameGraded_pointStep (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (c : Fin (M * N + 1) → Desingularization.AbsorbingWords.RealHahnSeries κ) : Desingularization.AbsorbingWords.SameGraded Q (St.pointStep Q c) := by
  by_cases h : IsAdmissible v St.denominator Q c
  · rw [St.pointStep_eq_pointOf h]; exact St.B.sameGraded_pointOf h
  · rw [pointStep, dif_neg h]; exact Desingularization.AbsorbingWords.SameGraded.refl Q

noncomputable def pointComposite (Λ : List (Letter ι (M * N))) (x : ι → κ) (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) :
    K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ :=
  Λ.foldr (fun l Q' => St.pointStep Q' (constParams (x ∘ l.1) (aeval x l.2))) Q

theorem pointComposite_cons (l : Letter ι (M * N)) (Λ : List (Letter ι (M * N))) (x : ι → κ)
    (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) :
    St.pointComposite (l :: Λ) x Q = St.pointStep (St.pointComposite Λ x Q) (constParams (x ∘ l.1) (aeval x l.2)) := rfl

theorem sameGraded_pointComposite (Λ : List (Letter ι (M * N))) (x : ι → κ) (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) :
    Desingularization.AbsorbingWords.SameGraded Q (St.pointComposite Λ x Q) := by
  induction Λ with
  | nil => exact Desingularization.AbsorbingWords.SameGraded.refl Q
  | cons l Λ ih => exact ih.trans (St.sameGraded_pointStep _ _)

theorem pointComposite_mem_pointsOver (Λ : List (Letter ι (M * N))) (x : ι → κ) {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ}
    (hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v) : St.pointComposite Λ x Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v := fun f =>
  ((St.sameGraded_pointComposite Λ x Q).norm_eq f).trans (hQ f)

include hc in
theorem index_mkPointClassOver_pointComposite (Λ : List (Letter ι (M * N))) (x : ι → κ) {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ}
    (hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v) : S.xi (Desingularization.AbsorbingWords.mkPointClassOver _ (St.pointComposite_mem_pointsOver Λ x hQ)) = S.xi (Desingularization.AbsorbingWords.mkPointClassOver Q hQ) := by
  rw [hc.1, hc.1]
  exact Quotient.sound (St.sameGraded_pointComposite Λ x Q).symm

theorem classComposite_eq_mkPointClassOver_pointComposite (Λ : List (Letter ι (M * N))) (x : ι → κ) {y : Desingularization.AbsorbingWords.PointClassOver k κ v}
    (hu : ∀ l ∈ Λ, aeval (x ∘ l.1) (St.reducedDenominator hc y) ≠ 0) {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hQ : Q ∈ Desingularization.AbsorbingWords.pointsOver k κ v)
    (hy : Desingularization.AbsorbingWords.mkPointClassOver Q hQ = y) : St.classComposite hc Λ x y = Desingularization.AbsorbingWords.mkPointClassOver _ (St.pointComposite_mem_pointsOver Λ x hQ) := by
  induction Λ with
  | nil => exact hy.symm
  | cons l Λ ih =>
    rw [classComposite_cons, ih fun l' hl' => hu l' (List.mem_cons_of_mem _ hl')]
    have hxi : S.xi (Desingularization.AbsorbingWords.mkPointClassOver _ (St.pointComposite_mem_pointsOver Λ x hQ)) = S.xi y := by rw [St.index_mkPointClassOver_pointComposite hc Λ x hQ, hy]
    have hu' : aeval (x ∘ l.1) (St.reducedDenominator hc (Desingularization.AbsorbingWords.mkPointClassOver _ (St.pointComposite_mem_pointsOver Λ x hQ))) ≠ 0 := by
      rw [St.aeval_reducedDenominator_of_index_eq hc hxi]; exact hu l List.mem_cons_self
    have ha := St.isAdmissible_constParams hc (St.pointComposite_mem_pointsOver Λ x hQ) (rfl : S.xi (Desingularization.AbsorbingWords.mkPointClassOver _ _) = _) (aeval x l.2) hu'
    rw [St.classMap_eq_of_norm_sub_lt hc hu' (St.pointComposite_mem_pointsOver Λ x hQ) rfl ha le_rfl zero_lt_one (fun i => by simp)]
    exact mkPointClassOver_congr (St.pointStep_eq_pointOf ha).symm _ _

end WordSetup

end

end Desingularization.LogResolution.AdditiveWords.LetterSetup

end ClassComposite

section NearCoefficientMaps

open Set MvPolynomial

namespace Desingularization.LogResolution.AdditiveWords.LetterSetup

open Desingularization.LogResolution.AdditiveWords.ResidueClassMoves Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.HahnSeriesApproximation

theorem order_eq_zero_of_norm_eq_one {κ : Type*} [Field κ] {x : Desingularization.AbsorbingWords.RealHahnSeries κ} (h : ‖x‖ = 1) : x.order = 0 := by
  have hx : x ≠ 0 := by rintro rfl; simp at h
  rw [Desingularization.AbsorbingWords.RealHahnSeries.norm_of_ne_zero hx] at h
  have := Real.exp_eq_one_iff _ |>.1 h
  linarith

section
variable {k K κ I : Type*} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k κ]
  {v : AbsoluteValue K ℝ} {N nS : ℕ} {E : I → Type*} [∀ i, NormedField (E i)]
  [∀ i, Algebra k (E i)] {T : ∀ i, Desingularization.AbsorbingWords.GaussFamily k (E i) v N}
  {S : Desingularization.AbsorbingWords.MoveSystem k κ (Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (Desingularization.AbsorbingWords.PointClassOver k κ v) (Desingularization.AbsorbingWords.GradedEmbedding k κ v) I N nS} {i₀ : I} {j₀ : Fin N}
  {R : S.AdditiveFamily i₀ j₀} {M : ℕ} {sh : List (((I × Bool) × Fin M) ⊕ Bool)}
  (hc : IsAttachedSystem T S) (St : WordSetup S R sh) {ι : Type}

namespace GaussBase

theorem pointOf_congr {k K κ : Type*} [Field k] [Field K] [Algebra k K] [Field κ] [Algebra k κ]
    {v : AbsoluteValue K ℝ} {N : ℕ} {U : MvPolynomial (Fin N) K} (B : GaussBase k κ v U)
    {Q Q' : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} {c c' : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ} (eQ : Q = Q') (ec : c = c') (h : IsAdmissible v U Q c)
    (h' : IsAdmissible v U Q' c') : B.pointOf h = B.pointOf h' := by subst eQ ec; rfl

end GaussBase

namespace WordSetup

variable (Rs : Subring κ) (φ : Rs →+* κ)
  (hφk : ∀ a : k, ∃ hm : algebraMap k κ a ∈ Rs, φ ⟨_, hm⟩ = algebraMap k κ a)

include hc in
theorem mapCoeffsComp_pointComposite {y : Desingularization.AbsorbingWords.PointClassOver k κ v} {P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hP : P ∈ Desingularization.AbsorbingWords.pointsOver k κ v) (hy : Desingularization.AbsorbingWords.mkPointClassOver P hP = y)
    (hPR : ∀ f γ, (P f).coeff γ ∈ Rs)
    (hPφ : ∀ f γ (h : (P f).coeff γ ∈ Rs), φ ⟨_, h⟩ = (P f).coeff γ)
    (hPlc : ∀ f : K, f ≠ 0 → ∃ d ∈ Rs, d * (P f).coeff (P f).order = 1)
    (x x' : ι → κ) (hxR : ∀ i, x i ∈ Rs) (hxφ : ∀ i, φ ⟨x i, hxR i⟩ = x' i) :
    ∀ (Λ : List (Letter ι (M * N))),
    (∀ l ∈ Λ, ∃ e ∈ Rs, e * aeval (x ∘ l.1) (St.reducedDenominator hc y) = 1) →
    (∀ l ∈ Λ, aeval (x' ∘ l.1) (St.reducedDenominator hc y) ≠ 0) →
    ∃ hm : ∀ f, St.pointComposite Λ x P f ∈ coeffSubring Rs,
      (∀ f : K, f ≠ 0 → ∃ d ∈ Rs, d * (St.pointComposite Λ x P f).coeff (St.pointComposite Λ x P f).order = 1) ∧
      mapCoeffsComp Rs φ hφk (St.pointComposite Λ x P) hm = St.pointComposite Λ x' P := by
  have hRaeval : ∀ q : MvPolynomial ι ℤ, aeval x q ∈ Rs ∧
      ∀ h : aeval x q ∈ Rs, φ ⟨_, h⟩ = aeval x' q := fun q => by
    let xs : ι → Rs := fun i => ⟨x i, hxR i⟩
    have e1 : (Rs.subtype) (aeval xs q) = aeval x q :=
      (MvPolynomial.comp_aeval_apply (f := xs) (Rs.subtype.toIntAlgHom) q).trans (by rfl)
    have e2 : φ (aeval xs q) = aeval x' q := by
      have := MvPolynomial.comp_aeval_apply (f := xs) (φ.toIntAlgHom) q
      refine this.trans ?_
      have e3 : (fun i => φ.toIntAlgHom (xs i)) = x' := funext fun i => hxφ i
      rw [e3]
    refine ⟨e1 ▸ (aeval xs q).2, fun h => ?_⟩
    rw [← e2]; congr 1; exact Subtype.ext e1.symm
  intro Λ
  induction Λ with
  | nil =>
    intro _ _
    have hm : ∀ f, St.pointComposite [] x P f ∈ coeffSubring Rs := fun f => mem_coeffSubring.2 (hPR f)
    refine ⟨hm, hPlc, AlgHom.ext fun f => ?_⟩
    rw [mapCoeffsComp_apply]
    exact mapCoeffs_eq_self Rs φ _ fun γ => hPφ f γ _
  | cons l Λ ih =>
    intro hu hu'
    obtain ⟨hm, hlc, hφQ⟩ := ih (fun l' hl' => hu l' (List.mem_cons_of_mem _ hl'))
      (fun l' hl' => hu' l' (List.mem_cons_of_mem _ hl'))
    set Q := St.pointComposite Λ x P
    set c := constParams (x ∘ l.1) (aeval x l.2)
    have hQ := St.pointComposite_mem_pointsOver Λ x hP
    have hxi : S.xi (Desingularization.AbsorbingWords.mkPointClassOver Q hQ) = S.xi y := by rw [St.index_mkPointClassOver_pointComposite hc Λ x hP, hy]
    obtain ⟨e, he, he1⟩ := hu l List.mem_cons_self
    have hu0 : aeval (x ∘ l.1) (St.reducedDenominator hc y) ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at he1; exact zero_ne_one he1
    have ha : IsAdmissible v St.denominator Q c := St.isAdmissible_constParams hc hQ hxi _ hu0
    have hcR : ∀ i, c i ∈ coeffSubring Rs := fun i => by
      induction i using Fin.lastCases with
      | last =>
        show constParams (x ∘ l.1) (aeval x l.2) (Fin.last _) ∈ coeffSubring Rs
        rw [constParams_last]; exact C_mem_coeffSubring (hRaeval l.2).1
      | cast i =>
        show constParams (x ∘ l.1) (aeval x l.2) (Fin.castSucc i) ∈ coeffSubring Rs
        rw [constParams_castSucc]; exact C_mem_coeffSubring (hxR _)
    have hUR : (evalAt Q c St.denominator)⁻¹ ∈ coeffSubring Rs := by
      refine inv_mem_coeffSubring (evalAt_mem_coeffSubring Rs hm hcR _) ha.evalAt_ne_zero he ?_
      rw [order_eq_zero_of_norm_eq_one ha.norm_U, ← St.aeval_reducedDenominator_eq_coeff_zero hc y hQ hxi _ _]
      exact he1
    have hW := St.pointStep_eq_pointOf ha
    have hmem : ∀ f, St.pointComposite (l :: Λ) x P f ∈ coeffSubring Rs := fun f => by
      rw [pointComposite_cons, hW]; exact St.B.pointOf_mem_coeffSubring Rs ha hm hcR hUR hlc f
    refine ⟨hmem, fun f hf => ?_, ?_⟩
    · rw [pointComposite_cons, hW]; exact St.B.exists_mul_leadingCoeff_pointOf_eq_one Rs ha hlc f hf
    · have hQ' := St.pointComposite_mem_pointsOver Λ x' hP
      have hxi' : S.xi (Desingularization.AbsorbingWords.mkPointClassOver _ hQ') = S.xi y := by rw [St.index_mkPointClassOver_pointComposite hc Λ x' hP, hy]
      have ha' : IsAdmissible v St.denominator (St.pointComposite Λ x' P) (constParams (x' ∘ l.1) (aeval x' l.2)) :=
        St.isAdmissible_constParams hc hQ' hxi' _ (hu' l List.mem_cons_self)
      have e1 := St.B.mapCoeffsComp_pointOf Rs φ hφk ha hm hcR hUR hlc
      have e2 : mapCoeffsComp Rs φ hφk (St.pointComposite (l :: Λ) x P) hmem = mapCoeffsComp Rs φ hφk (St.B.pointOf ha)
          (St.B.pointOf_mem_coeffSubring Rs ha hm hcR hUR hlc) := by
        congr 1
      rw [e2, e1, pointComposite_cons, St.pointStep_eq_pointOf ha']
      refine St.B.pointOf_congr hφQ ?_ _ _
      funext i
      induction i using Fin.lastCases with
      | last =>
        simp only [c, constParams_last]
        rw [mapCoeffs_C Rs φ (hRaeval l.2).1, (hRaeval l.2).2]
      | cast i =>
        simp only [c, constParams_castSucc]
        exact (mapCoeffs_C Rs φ (hxR (l.1 i))).trans (congrArg Desingularization.AbsorbingWords.RealHahnSeries.C (hxφ _))

theorem isNear_mapCoeffsComp {Q₁ Q₂ : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (h₁ : Q₁ ∈ Desingularization.AbsorbingWords.pointsOver k κ v) (h₂ : Q₂ ∈ Desingularization.AbsorbingWords.pointsOver k κ v)
    (hm₁ : ∀ f, Q₁ f ∈ coeffSubring Rs) (hm₂ : ∀ f, Q₂ f ∈ coeffSubring Rs) (hn : Desingularization.AbsorbingWords.IsNear Q₁ Q₂)
    (h₁' : mapCoeffsComp Rs φ hφk Q₁ hm₁ ∈ Desingularization.AbsorbingWords.pointsOver k κ v) :
    Desingularization.AbsorbingWords.IsNear (mapCoeffsComp Rs φ hφk Q₁ hm₁) (mapCoeffsComp Rs φ hφk Q₂ hm₂) := by
  obtain ⟨θ, hθ, h⟩ := hn
  refine ⟨θ, hθ, fun f => ?_⟩
  rw [mapCoeffsComp_apply, mapCoeffsComp_apply, ← map_sub]
  refine (norm_mapCoeffs_le Rs φ _).trans ?_
  change ‖Q₂ f - Q₁ f‖ ≤ θ * ‖mapCoeffsComp Rs φ hφk Q₁ hm₁ f‖
  rw [h₁' f, ← h₁ f]
  exact h f

end WordSetup

end

end Desingularization.LogResolution.AdditiveWords.LetterSetup

end NearCoefficientMaps
