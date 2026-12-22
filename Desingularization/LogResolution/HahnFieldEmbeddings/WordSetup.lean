module

public import Desingularization.LogResolution.HahnFieldEmbeddings.RangeClosure
public import Desingularization.LogResolution.HahnFieldEmbeddings.WordExtension

@[expose] public section

section GoodPoints

open Set MvPolynomial

namespace Desingularization.LogResolution.AdditiveWords.LetterSetup

open Desingularization.LogResolution.AdditiveWords.ResidueClassMoves Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.HahnSeriesApproximation

section
variable {k K κ : Type*} [Field k] [Field K] [Algebra k K] [Field κ] [Algebra k κ]
  {v : AbsoluteValue K ℝ} {n : ℕ}

noncomputable def constParams (α₀ : Fin n → κ) (t₀ : κ) : Fin (n + 1) → Desingularization.AbsorbingWords.RealHahnSeries κ :=
  Fin.snoc (fun i => Desingularization.AbsorbingWords.RealHahnSeries.C (α₀ i)) (Desingularization.AbsorbingWords.RealHahnSeries.C t₀)

theorem constParams_castSucc (α₀ : Fin n → κ) (t₀ : κ) (i : Fin n) :
    constParams α₀ t₀ (Fin.castSucc i) = Desingularization.AbsorbingWords.RealHahnSeries.C (α₀ i) := Fin.snoc_castSucc (α := fun _ => Desingularization.AbsorbingWords.RealHahnSeries κ) _ _ _

theorem constParams_last (α₀ : Fin n → κ) (t₀ : κ) : constParams α₀ t₀ (Fin.last n) = Desingularization.AbsorbingWords.RealHahnSeries.C t₀ :=
  Fin.snoc_last (α := fun _ => Desingularization.AbsorbingWords.RealHahnSeries κ) _ _

theorem norm_constParams_le_one (α₀ : Fin n → κ) (t₀ : κ) (i : Fin (n + 1)) : ‖constParams α₀ t₀ i‖ ≤ 1 := by
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [constParams_last]; exact Desingularization.AbsorbingWords.RealHahnSeries.norm_C_le_one _
  · rw [constParams_castSucc]; exact Desingularization.AbsorbingWords.RealHahnSeries.norm_C_le_one _

variable (P₀ : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (α₀ : Fin n → κ) (t₀ : κ)

variable {P₀ α₀ t₀}

theorem coeff_zero_evalAt_rename_castSucc (hP : ∀ f, ‖P₀ f‖ = v f) {p : MvPolynomial (Fin n) K}
    (hp : ∀ m, v (p.coeff m) ≤ 1) :
    (evalAt P₀ (constParams α₀ t₀) (rename Fin.castSucc p)).coeff 0 =
      ∑ m ∈ p.support, (P₀ (p.coeff m)).coeff 0 * ∏ i, α₀ i ^ m i := by
  rw [evalAt_eq_eval₂, eval₂_rename]
  have e : (constParams α₀ t₀ ∘ Fin.castSucc) = fun i => Desingularization.AbsorbingWords.RealHahnSeries.C (α₀ i) := funext (constParams_castSucc α₀ t₀)
  rw [e, Desingularization.AbsorbingWords.GaussPointIsometries.coeff_zero_eval₂ (fun i => Desingularization.AbsorbingWords.RealHahnSeries.norm_C_le_one _) (fun m => (hP _).trans_le (hp m))]
  simp only [Desingularization.AbsorbingWords.RealHahnSeries.coeff_C_zero]

theorem norm_evalAt_rename_castSucc_le_one (hP : ∀ f, ‖P₀ f‖ = v f) {p : MvPolynomial (Fin n) K}
    (hp : ∀ m, v (p.coeff m) ≤ 1) : ‖evalAt P₀ (constParams α₀ t₀) (rename Fin.castSucc p)‖ ≤ 1 := by
  rw [evalAt_eq_eval₂, eval₂_rename]
  exact Desingularization.AbsorbingWords.GaussPointIsometries.norm_eval₂_le_of_norm_coeff_le (fun i => norm_constParams_le_one α₀ t₀ _) zero_le_one fun m => (hP _).trans_le (hp m)

theorem exists_coeff_lift (r : MvPolynomial (Fin n) (Desingularization.AbsorbingWords.GaussPointIsometries.residueIntermediateField P₀)) :
    ∃ p : MvPolynomial (Fin n) K, (∀ m, ‖P₀ (p.coeff m)‖ ≤ 1) ∧
      ∀ m, (P₀ (p.coeff m)).coeff 0 = r.coeff m := by
  classical
  have hch : ∀ c : Desingularization.AbsorbingWords.GaussPointIsometries.residueIntermediateField P₀, ∃ f, ‖P₀ f‖ ≤ 1 ∧ (c : κ) = (P₀ f).coeff 0 := fun c => Desingularization.AbsorbingWords.GaussPointIsometries.mem_residueIntermediateField_iff.1 c.2
  choose F hF1 hF2 using hch
  let F' : Desingularization.AbsorbingWords.GaussPointIsometries.residueIntermediateField P₀ → K := fun c => if c = 0 then 0 else F c
  have hF'0 : F' 0 = 0 := by simp [F']
  let p : MvPolynomial (Fin n) K := ∑ m ∈ r.support, monomial m (F' (r.coeff m))
  have hp : ∀ m, p.coeff m = F' (r.coeff m) := fun m => by
    simp only [p, coeff_sum, coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [notMem_support_iff.1 h, hF'0]
  refine ⟨p, fun m => ?_, fun m => ?_⟩
  · rw [hp]
    by_cases h : r.coeff m = 0
    · simp [F', h]
    · simp only [F', if_neg h]; exact hF1 _
  · rw [hp]
    by_cases h : r.coeff m = 0
    · simp [F', h]
    · simp only [F', if_neg h]; exact (hF2 _).symm

theorem coeff_zero_evalAt_rename_eq_aeval (hP : ∀ f, ‖P₀ f‖ = v f) {p : MvPolynomial (Fin n) K} {r : MvPolynomial (Fin n) (Desingularization.AbsorbingWords.GaussPointIsometries.residueIntermediateField P₀)}
    (hp1 : ∀ m, ‖P₀ (p.coeff m)‖ ≤ 1) (hp2 : ∀ m, (P₀ (p.coeff m)).coeff 0 = r.coeff m) :
    (evalAt P₀ (constParams α₀ t₀) (rename Fin.castSucc p)).coeff 0 = aeval α₀ r := by
  classical
  rw [coeff_zero_evalAt_rename_castSucc hP (fun m => (hP _).symm.trans_le (hp1 m)), aeval_eq_eval₂Hom, coe_eval₂Hom,
    eval₂_eq']
  have h1 : ∑ m ∈ p.support, (P₀ (AddMonoidAlgebra.coeff p m)).coeff 0 * ∏ i, α₀ i ^ m i =
      ∑ m ∈ p.support ∪ r.support, (P₀ (AddMonoidAlgebra.coeff p m)).coeff 0 * ∏ i, α₀ i ^ m i :=
    Finset.sum_subset Finset.subset_union_left (fun m _ hm => by
      rw [notMem_support_iff.1 hm, map_zero, Desingularization.AbsorbingWords.RealHahnSeries.coeff_zero, zero_mul])
  have h2 : ∑ m ∈ r.support, (algebraMap (Desingularization.AbsorbingWords.GaussPointIsometries.residueIntermediateField P₀) κ) (AddMonoidAlgebra.coeff r m) * ∏ i, α₀ i ^ m i =
      ∑ m ∈ p.support ∪ r.support, (algebraMap (Desingularization.AbsorbingWords.GaussPointIsometries.residueIntermediateField P₀) κ) (AddMonoidAlgebra.coeff r m) * ∏ i, α₀ i ^ m i :=
    Finset.sum_subset Finset.subset_union_right (fun m _ hm => by
      rw [notMem_support_iff.1 hm, map_zero, zero_mul])
  rw [h1, h2]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hp2]; rfl

theorem exists_mul_coeff_zero_eq (hP : ∀ f, ‖P₀ f‖ = v f) {z : κ}
    (hz : z ∈ (Desingularization.AbsorbingWords.GaussPointIsometries.residueIntermediateField P₀ ⊔ IntermediateField.adjoin k (range α₀) : IntermediateField k κ))
    (hz0 : z ≠ 0) : ∃ p q : MvPolynomial (Fin n) K,
      ‖evalAt P₀ (constParams α₀ t₀) (rename Fin.castSucc p)‖ ≤ 1 ∧
      ‖evalAt P₀ (constParams α₀ t₀) (rename Fin.castSucc q)‖ ≤ 1 ∧
      (evalAt P₀ (constParams α₀ t₀) (rename Fin.castSucc p)).coeff 0 ≠ 0 ∧
      z * (evalAt P₀ (constParams α₀ t₀) (rename Fin.castSucc q)).coeff 0 =
        (evalAt P₀ (constParams α₀ t₀) (rename Fin.castSucc p)).coeff 0 := by
  rw [← IntermediateField.restrictScalars_adjoin_eq_sup, IntermediateField.mem_restrictScalars,
    IntermediateField.mem_adjoin_range_iff] at hz
  obtain ⟨r, s, hrs⟩ := hz
  obtain ⟨p, hp1, hp2⟩ := exists_coeff_lift (P₀ := P₀) r
  obtain ⟨q, hq1, hq2⟩ := exists_coeff_lift (P₀ := P₀) s
  have hs0 : aeval α₀ s ≠ 0 := by intro h0; rw [h0, div_zero] at hrs; exact hz0 hrs
  refine ⟨p, q, norm_evalAt_rename_castSucc_le_one hP fun m => (hP _).symm.trans_le (hp1 m),
    norm_evalAt_rename_castSucc_le_one hP fun m => (hP _).symm.trans_le (hq1 m), ?_, ?_⟩
  · rw [coeff_zero_evalAt_rename_eq_aeval hP hp1 hp2]
    intro h0; rw [h0, zero_div] at hrs; exact hz0 hrs
  · rw [coeff_zero_evalAt_rename_eq_aeval hP hp1 hp2, coeff_zero_evalAt_rename_eq_aeval hP hq1 hq2, hrs, div_mul_cancel₀ _ hs0]

noncomputable abbrev residueBound (P₀ : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (α₀ : Fin n → κ) : IntermediateField k κ :=
  Desingularization.AbsorbingWords.GaussPointIsometries.residueIntermediateField P₀ ⊔ IntermediateField.adjoin k (range α₀)

end

end Desingularization.LogResolution.AdditiveWords.LetterSetup

end GoodPoints

section ShapeEvaluation

open Set MvPolynomial

namespace Desingularization.LogResolution.AdditiveWords.LetterSetup

open Desingularization.LogResolution.AdditiveWords.ResidueClassMoves Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.HahnSeriesApproximation

section
variable {k K κ I : Type*} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k κ]
  {v : AbsoluteValue K ℝ} {N nS : ℕ} {E : I → Type*} [∀ i, NormedField (E i)]
  [∀ i, Algebra k (E i)] {T : ∀ i, Desingularization.AbsorbingWords.GaussFamily k (E i) v N}
  {S : Desingularization.AbsorbingWords.MoveSystem k κ (Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (Desingularization.AbsorbingWords.PointClassOver k κ v) (Desingularization.AbsorbingWords.GradedEmbedding k κ v) I N nS} {i₀ : I} {j₀ : Fin N}
  (R : S.AdditiveFamily i₀ j₀) {M : ℕ}

def applyLetter (α : Fin M → Fin N → κ) (s : κ) (y : Desingularization.AbsorbingWords.PointClassOver k κ v) (t : ((I × Bool) × Fin M) ⊕ Bool) :
    Desingularization.AbsorbingWords.PointClassOver k κ v :=
  match t with
  | .inl (l, j) => S.mv l (α j) y
  | .inr b => R.rho (if b then s else -s) y

theorem applyLetter_inl (α : Fin M → Fin N → κ) (s : κ) (y : Desingularization.AbsorbingWords.PointClassOver k κ v) (l : I × Bool) (j : Fin M) :
    applyLetter R α s y (.inl (l, j)) = S.mv l (α j) y := rfl

theorem applyLetter_inr (α : Fin M → Fin N → κ) (s : κ) (y : Desingularization.AbsorbingWords.PointClassOver k κ v) (b : Bool) :
    applyLetter R α s y (.inr b) = R.rho (if b then s else -s) y := rfl

theorem evalShape_cons (x : ((I × Bool) × Fin M) ⊕ Bool) (l : List (((I × Bool) × Fin M) ⊕ Bool))
    (α : Fin M → Fin N → κ) (s : κ) (y : Desingularization.AbsorbingWords.PointClassOver k κ v) :
    S.evalShape R (x :: l) α s y = S.evalShape R l α s (applyLetter R α s y x) := rfl

theorem isLegalShape_of_isLegalShape_cons {x : ((I × Bool) × Fin M) ⊕ Bool} {l : List (((I × Bool) × Fin M) ⊕ Bool)}
    {α : Fin M → Fin N → κ} {s : κ} {y : Desingularization.AbsorbingWords.PointClassOver k κ v} (h : S.IsLegalShape R (x :: l) α s y) :
    S.IsLegalShape R l α s (applyLetter R α s y x) := by
  intro p q l' j e
  have := h (x :: p) q l' j (by rw [e]; rfl)
  rwa [evalShape_cons] at this

theorem move_false_eq_toFun_neg (y : Desingularization.AbsorbingWords.PointClassOver k κ v) (a : Fin N → κ) (ha : S.IsLegal y a) :
    S.mv (i₀, false) a y = R.rho (-(a j₀)) y := by
  set y' := R.rho (-(a j₀)) y
  have hxi : S.xi y' = S.xi y := R.rho_xi _ _
  have ha' : S.IsLegal y' a := ha.of_index_eq hxi
  have h1 : S.mv (i₀, true) a y' = y := by
    rw [R.rho_mv y' a ha', ← R.rho_add, add_neg_cancel, R.rho_zero]
  have h2 := S.mv_inv i₀ true a y' ha'
  rw [h1] at h2
  exact h2

end

end Desingularization.LogResolution.AdditiveWords.LetterSetup

end ShapeEvaluation

section WordSetup

open Set MvPolynomial

namespace Desingularization.LogResolution.AdditiveWords.LetterSetup

open Desingularization.LogResolution.AdditiveWords.ResidueClassMoves Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.HahnSeriesApproximation

theorem exists_finset_le_one_eq_div_adjoin (k K : Type*) [Field k] [Field K] [Algebra k K] [Algebra.EssFiniteType k K]
    (v : AbsoluteValue K ℝ) : ∃ A : Finset K, (∀ a ∈ A, v a ≤ 1) ∧
      ∀ z : K, ∃ a ∈ Algebra.adjoin k (A : Set K), ∃ b ∈ Algebra.adjoin k (A : Set K),
        b ≠ 0 ∧ z = a / b := by
  classical
  obtain ⟨s, hs⟩ := (IntermediateField.fg_top_iff (F := k) (E := K)).2 inferInstance
  let g : K → K := fun a => if v a ≤ 1 then a else a⁻¹
  refine ⟨s.image g, fun a ha => ?_, fun z => ?_⟩
  · obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 ha
    by_cases h : v b ≤ 1
    · simp only [g, if_pos h]; exact h
    · simp only [g, if_neg h, map_inv₀]
      exact inv_le_one_of_one_le₀ (le_of_lt (not_le.1 h))
  · have hsub : (s : Set K) ⊆ IntermediateField.adjoin k ((s.image g : Finset K) : Set K) := by
      intro b hb
      rw [SetLike.mem_coe]
      have hgb : g b ∈ IntermediateField.adjoin k ((s.image g : Finset K) : Set K) :=
        IntermediateField.subset_adjoin k _ (Finset.mem_coe.2 (Finset.mem_image_of_mem g hb))
      by_cases h : v b ≤ 1
      · simpa only [g, if_pos h] using hgb
      · simp only [g, if_neg h] at hgb
        simpa using inv_mem hgb
    have : z ∈ IntermediateField.adjoin k ((s.image g : Finset K) : Set K) := by
      have h1 : IntermediateField.adjoin k (s : Set K) ≤
          IntermediateField.adjoin k ((s.image g : Finset K) : Set K) :=
        IntermediateField.adjoin_le_iff.2 hsub
      rw [hs] at h1
      exact h1 trivial
    obtain ⟨a, ha, b, hb, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 this
    by_cases hb0 : b = 0
    · exact ⟨0, Subalgebra.zero_mem _, 1, Subalgebra.one_mem _, one_ne_zero, by simp [hb0]⟩
    · exact ⟨a, ha, b, hb, hb0, rfl⟩

section
variable {k K κ I : Type*} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k κ]
  {v : AbsoluteValue K ℝ} {N nS : ℕ} {E : I → Type*} [∀ i, NormedField (E i)]
  [∀ i, Algebra k (E i)] (T : ∀ i, Desingularization.AbsorbingWords.GaussFamily k (E i) v N)
  (S : Desingularization.AbsorbingWords.MoveSystem k κ (Desingularization.AbsorbingWords.isometricAut k (Desingularization.AbsorbingWords.RealHahnSeries κ)) (Desingularization.AbsorbingWords.PointClassOver k κ v) (Desingularization.AbsorbingWords.GradedEmbedding k κ v) I N nS) {i₀ : I} {j₀ : Fin N}
  (R : S.AdditiveFamily i₀ j₀) {M : ℕ} (sh : List (((I × Bool) × Fin M) ⊕ Bool))

structure WordSetup where
  Ũ : MvPolynomial (Fin (M * N)) K
  B : GaussBase k κ v (rename Fin.castSucc Ũ)
  α₀ : Fin (M * N) → κ
  t₀ : κ
  hc₀ : B.c₀ = constParams α₀ t₀
  hP₀ : B.P₀ ∈ Desingularization.AbsorbingWords.pointsOver k κ v
  hW₀ : B.W₀ ∈ Desingularization.AbsorbingWords.pointsOver k κ v
  gen : Desingularization.AbsorbingWords.IsGenericOver k (Desingularization.AbsorbingWords.residueFieldImage B.P₀) (Fin.snoc (α := fun _ => κ) α₀ t₀)
  hev : Desingularization.AbsorbingWords.mkPointClassOver B.W₀ hW₀ = S.evalShape R sh (fun i j => α₀ (finProdFinEquiv (i, j))) t₀ (Desingularization.AbsorbingWords.mkPointClassOver B.P₀ hP₀)

end

end Desingularization.LogResolution.AdditiveWords.LetterSetup

end WordSetup
