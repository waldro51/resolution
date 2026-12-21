module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.GaussExtensionLocalUniformization

@[expose] public section

section CoeffsInEvaluation

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

section
variable (w : SeminormPoint k K)

theorem toFun_zero : w.v 0 = 0 := (w.supp 0 w.R.zero_mem).2 (fun h => h.2.1 rfl)

theorem isUnitIn_of_toFun_ne_zero {x : K} (hx : x ∈ w.R) (h : w.v x ≠ 0) : IsUnitIn w.R x := by
  by_contra hc; exact h ((w.supp x hx).2 hc)

theorem toFun_ne_zero_of_isUnitIn {x : K} (hx : IsUnitIn w.R x) : w.v x ≠ 0 := fun h => ((w.supp x hx.1).1 h) hx

theorem toFun_neg_one : w.v (-1) = 1 := by
  have h1 := w.mul (-1) (w.R.neg_mem w.R.one_mem) (-1) (w.R.neg_mem w.R.one_mem)
  rw [neg_one_mul, neg_neg, w.one] at h1
  rcases mul_self_eq_one_iff.mp h1.symm with h | h
  · exact h
  · linarith [w.nonneg (-1)]

theorem toFun_neg {x : K} (hx : x ∈ w.R) : w.v (-x) = w.v x := by
  rw [← neg_one_mul, w.mul _ (w.R.neg_mem w.R.one_mem) _ hx, toFun_neg_one, one_mul]

theorem toFun_sub_le_max {x y : K} (hx : x ∈ w.R) (hy : y ∈ w.R) : w.v (x - y) ≤ max (w.v x) (w.v y) := by
  rw [sub_eq_add_neg]; have := w.add x hx (-y) (w.R.neg_mem hy); rwa [toFun_neg w hy] at this

theorem toFun_sum_le {α : Type*} (s : Finset α) (f : α → K) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ j ∈ s, f j ∈ w.R ∧ w.v (f j) ≤ t) : (∑ j ∈ s, f j) ∈ w.R ∧ w.v (∑ j ∈ s, f j) ≤ t := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact ⟨w.R.zero_mem, by rw [toFun_zero]; exact ht⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    exact ⟨w.R.add_mem h1.1 h2.1, (w.add _ h1.1 _ h2.1).trans (max_le h1.2 h2.2)⟩

theorem toFun_prod {α : Type*} (s : Finset α) (f : α → K) (h : ∀ j ∈ s, f j ∈ w.R) :
    (∏ j ∈ s, f j) ∈ w.R ∧ w.v (∏ j ∈ s, f j) = ∏ j ∈ s, w.v (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty]; exact ⟨w.R.one_mem, w.one⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    exact ⟨w.R.mul_mem h1 h2.1, by rw [w.mul _ h1 _ h2.1, h2.2]⟩

theorem toFun_pow {x : K} (hx : x ∈ w.R) (n : ℕ) : w.v (x ^ n) = w.v x ^ n := by
  have := (toFun_prod w (Finset.range n) (fun _ => x) (fun _ _ => hx)).2
  simpa using this

theorem mem_support_and_toFun_le_one_of_mem_bot {x : K} (hx : x ∈ (⊥ : Subalgebra k K)) : x ∈ w.R ∧ w.v x ≤ 1 := by
  obtain ⟨c, rfl⟩ := Algebra.mem_bot.mp hx
  exact ⟨w.R.algebraMap_mem c, w.triv c⟩

end

def CoeffsIn (S : Subalgebra k K) {ι : Type} (P : MvPolynomial ι K) : Prop := ∀ d, P.coeff d ∈ S

section
variable {ι : Type} {S : Subalgebra k K}

theorem coeffsIn_add {P Q : MvPolynomial ι K} (hP : CoeffsIn S P) (hQ : CoeffsIn S Q) : CoeffsIn S (P + Q) :=
  fun d => by rw [MvPolynomial.coeff_add]; exact S.add_mem (hP d) (hQ d)

theorem coeffsIn_mul {P Q : MvPolynomial ι K} (hP : CoeffsIn S P) (hQ : CoeffsIn S Q) : CoeffsIn S (P * Q) := fun d => by
  classical
  rw [MvPolynomial.coeff_mul]; exact S.sum_mem fun x _ => S.mul_mem (hP _) (hQ _)

theorem coeffsIn_C {f : K} (hf : f ∈ S) : CoeffsIn S (MvPolynomial.C f : MvPolynomial ι K) := fun d => by
  classical
  rw [MvPolynomial.coeff_C]; split_ifs
  · exact hf
  · exact S.zero_mem

theorem coeffsIn_X (a : ι) : CoeffsIn S (MvPolynomial.X a : MvPolynomial ι K) := fun d => by
  classical
  rw [MvPolynomial.coeff_X']; split_ifs
  · exact S.one_mem
  · exact S.zero_mem

variable (i : K →ₐ[k] K') (v : ι → K')

theorem eval₂_mem_adjoin_of_coeffsIn {P : MvPolynomial ι K} (hP : CoeffsIn S P) :
    MvPolynomial.eval₂ (i : K →+* K') v P ∈ Algebra.adjoin k (i '' (S : Set K) ∪ Set.range v) := by
  rw [MvPolynomial.eval₂_eq]
  refine Subalgebra.sum_mem _ fun d _ => Subalgebra.mul_mem _ ?_
    (Subalgebra.prod_mem _ fun a _ => Subalgebra.pow_mem _ ?_ _)
  · exact Algebra.subset_adjoin (Or.inl ⟨_, hP d, rfl⟩)
  · exact Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩)

theorem exists_coeffsIn_eval₂_eq_of_mem_adjoin {x : K'} (hx : x ∈ Algebra.adjoin k (i '' (S : Set K) ∪ Set.range v)) :
    ∃ P : MvPolynomial ι K, CoeffsIn S P ∧ MvPolynomial.eval₂ (i : K →+* K') v P = x := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨f, hf, rfl⟩ | ⟨a, rfl⟩
    · exact ⟨MvPolynomial.C f, coeffsIn_C hf, by simp⟩
    · exact ⟨MvPolynomial.X a, coeffsIn_X a, by simp⟩
  | algebraMap c =>
    exact ⟨MvPolynomial.C (algebraMap k K c), coeffsIn_C (S.algebraMap_mem c), by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨P, hP, rfl⟩ := hx; obtain ⟨Q, hQ, rfl⟩ := hy
    exact ⟨P + Q, coeffsIn_add hP hQ, by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨P, hP, rfl⟩ := hx; obtain ⟨Q, hQ, rfl⟩ := hy
    exact ⟨P * Q, coeffsIn_mul hP hQ, by simp⟩

theorem eval₂Hom_injective_of_isPureTranscendentalBy (hV : IsPureTranscendentalBy i v) : Function.Injective (MvPolynomial.eval₂Hom (i : K →+* K') v) := by
  let g : K →+* i.fieldRange :=
    { toFun := fun f => ⟨i f, (AlgHom.mem_fieldRange).2 ⟨f, rfl⟩⟩
      map_one' := Subtype.ext (map_one i)
      map_mul' := fun a b => Subtype.ext (map_mul i a b)
      map_zero' := Subtype.ext (map_zero i)
      map_add' := fun a b => Subtype.ext (map_add i a b) }
  have hg : Function.Injective g := fun a b h => i.toRingHom.injective (congrArg Subtype.val h)
  rw [injective_iff_map_eq_zero]
  intro P hP
  have h1 : MvPolynomial.aeval v (MvPolynomial.map g P) = 0 := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    exact hP
  have h2 := hV.1.eq_zero_of_aeval_eq_zero _ h1
  exact MvPolynomial.map_injective g hg (by rw [h2, map_zero])

theorem exists_eq_eval₂_div_eval₂ (hV : IsPureTranscendentalBy i v) (x : K') : ∃ P Q : MvPolynomial ι K, Q ≠ 0 ∧
    x = MvPolynomial.eval₂ (i : K →+* K') v P / MvPolynomial.eval₂ (i : K →+* K') v Q := by
  have hx : x ∈ IntermediateField.adjoin k (Set.range i ∪ Set.range v) := by rw [hV.2]; trivial
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hx
  have e : Set.range i = i '' ((⊤ : Subalgebra k K) : Set K) := by simp
  rw [e] at hr hs
  obtain ⟨P, -, rfl⟩ := exists_coeffsIn_eval₂_eq_of_mem_adjoin (S := ⊤) i v hr
  obtain ⟨Q, -, rfl⟩ := exists_coeffsIn_eval₂_eq_of_mem_adjoin (S := ⊤) i v hs
  by_cases hQ : Q = 0
  · refine ⟨0, 1, one_ne_zero, ?_⟩
    simp [hQ]
  · exact ⟨P, Q, hQ, rfl⟩

end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionProperties

end CoeffsInEvaluation

section GaussNorm

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem seminormPoint_ext {w₁ w₂ : SeminormPoint k K} (hR : w₁.R = w₂.R) (hv : w₁.v = w₂.v) : w₁ = w₂ := by
  cases w₁; cases w₂; cases hR; cases hv; rfl

section
variable {ι : Type} (c : ι → ℝ)

theorem radiusPow_nonneg (hc : ∀ a, 0 ≤ c a) (d : ι →₀ ℕ) : 0 ≤ radiusPow c d := by
  unfold radiusPow Finsupp.prod; exact Finset.prod_nonneg fun a _ => pow_nonneg (hc a) _

theorem radiusPow_zero : radiusPow c 0 = 1 := by unfold radiusPow; exact Finsupp.prod_zero_index

theorem radiusPow_single (a : ι) (n : ℕ) : radiusPow c (Finsupp.single a n) = c a ^ n := by
  unfold radiusPow; exact Finsupp.prod_single_index (pow_zero _)

theorem radiusPow_add (d e : ι →₀ ℕ) : radiusPow c (d + e) = radiusPow c d * radiusPow c e := by
  unfold radiusPow; exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

variable (w : SeminormPoint k K)

noncomputable def gaussNorm (P : MvPolynomial ι K) : ℝ := P.support.fold max 0 fun d => w.v (P.coeff d) * radiusPow c d

theorem coeff_eq_zero_of_not_mem_support {P : MvPolynomial ι K} {d : ι →₀ ℕ} (hd : d ∉ P.support) : P.coeff d = 0 := by
  by_contra h; exact hd (MvPolynomial.mem_support_iff.mpr h)

theorem gaussNorm_le_iff (P : MvPolynomial ι K) {t : ℝ} : gaussNorm c w P ≤ t ↔ 0 ≤ t ∧ ∀ d, w.v (P.coeff d) * radiusPow c d ≤ t := by
  unfold gaussNorm; rw [Finset.fold_max_le]
  refine and_congr_right fun ht => ⟨fun h d => ?_, fun h d _ => h d⟩
  by_cases hd : d ∈ P.support
  · exact h d hd
  · rw [coeff_eq_zero_of_not_mem_support hd, toFun_zero, zero_mul]; exact ht

theorem gaussNorm_nonneg (P : MvPolynomial ι K) : 0 ≤ gaussNorm c w P := by
  unfold gaussNorm; rw [Finset.le_fold_max]; exact Or.inl le_rfl

theorem le_gaussNorm (P : MvPolynomial ι K) (d : ι →₀ ℕ) : w.v (P.coeff d) * radiusPow c d ≤ gaussNorm c w P :=
  ((gaussNorm_le_iff c w P).1 le_rfl).2 d

theorem exists_gaussNorm_eq_coeff (hc : ∀ a, 0 ≤ c a) (P : MvPolynomial ι K) : ∃ d, gaussNorm c w P = w.v (P.coeff d) * radiusPow c d := by
  by_cases hP : P.support.Nonempty
  · obtain ⟨d, hd, hmax⟩ := Finset.exists_max_image P.support (fun d => w.v (P.coeff d) * radiusPow c d) hP
    refine ⟨d, le_antisymm ((gaussNorm_le_iff c w P).2 ⟨mul_nonneg (w.nonneg _) (radiusPow_nonneg c hc d), fun e => ?_⟩)
      (le_gaussNorm c w P d)⟩
    by_cases he : e ∈ P.support
    · exact hmax e he
    · rw [coeff_eq_zero_of_not_mem_support he, toFun_zero, zero_mul]; exact mul_nonneg (w.nonneg _) (radiusPow_nonneg c hc d)
  · rw [Finset.not_nonempty_iff_eq_empty] at hP
    refine ⟨0, ?_⟩
    have h0 : (0 : ι →₀ ℕ) ∉ P.support := by rw [hP]; exact Finset.notMem_empty _
    rw [coeff_eq_zero_of_not_mem_support h0, toFun_zero, zero_mul]; unfold gaussNorm; rw [hP]; rfl

theorem isBoundedOnPolydisc_coe_iff (P : MvPolynomial ι K) (t : ℝ) :
    IsBoundedOnPolydisc w c (P : MvPowerSeries ι K) t ↔ CoeffsIn w.R P ∧ ∀ d, w.v (P.coeff d) * radiusPow c d ≤ t := by
  simp only [IsBoundedOnPolydisc, HasCoeffsIn, CoeffsIn, MvPolynomial.coeff_coe, SetLike.mem_coe]

theorem gaussNorm_mul (hGaussBoundRules : GaussBoundRules k) [Finite ι] (hc : ∀ a, 0 ≤ c a) {P Q : MvPolynomial ι K} (hP : CoeffsIn w.R P)
    (hQ : CoeffsIn w.R Q) : gaussNorm c w (P * Q) = gaussNorm c w P * gaussNorm c w Q := by
  have bP : IsBoundedOnPolydisc w c (P : MvPowerSeries ι K) (gaussNorm c w P) := (isBoundedOnPolydisc_coe_iff c w P _).2 ⟨hP, le_gaussNorm c w P⟩
  have bQ : IsBoundedOnPolydisc w c (Q : MvPowerSeries ι K) (gaussNorm c w Q) := (isBoundedOnPolydisc_coe_iff c w Q _).2 ⟨hQ, le_gaussNorm c w Q⟩
  apply le_antisymm
  · have := hGaussBoundRules.mul hc bP bQ
    rw [← MvPolynomial.coe_mul, isBoundedOnPolydisc_coe_iff] at this
    exact (gaussNorm_le_iff c w _).2 ⟨mul_nonneg (gaussNorm_nonneg c w P) (gaussNorm_nonneg c w Q), this.2⟩
  · have bPQ : IsBoundedOnPolydisc w c ((P : MvPowerSeries ι K) * Q) (gaussNorm c w (P * Q)) := by
      rw [← MvPolynomial.coe_mul, isBoundedOnPolydisc_coe_iff]; exact ⟨coeffsIn_mul hP hQ, le_gaussNorm c w _⟩
    obtain ⟨d, hd⟩ := exists_gaussNorm_eq_coeff c w hc P
    obtain ⟨e, he⟩ := exists_gaussNorm_eq_coeff c w hc Q
    have := hGaussBoundRules.cancel hc bP bQ bPQ d e
    rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_coe] at this
    rw [hd, he]; exact this

theorem gaussNorm_add_le (hc : ∀ a, 0 ≤ c a) {P Q : MvPolynomial ι K} (hP : CoeffsIn w.R P) (hQ : CoeffsIn w.R Q) :
    gaussNorm c w (P + Q) ≤ max (gaussNorm c w P) (gaussNorm c w Q) := by
  refine (gaussNorm_le_iff c w _).2 ⟨le_max_of_le_left (gaussNorm_nonneg c w P), fun d => ?_⟩
  rw [MvPolynomial.coeff_add]
  calc w.v (P.coeff d + Q.coeff d) * radiusPow c d ≤ max (w.v (P.coeff d)) (w.v (Q.coeff d)) * radiusPow c d :=
        mul_le_mul_of_nonneg_right (w.add _ (hP d) _ (hQ d)) (radiusPow_nonneg c hc d)
    _ = max (w.v (P.coeff d) * radiusPow c d) (w.v (Q.coeff d) * radiusPow c d) := max_mul_of_nonneg _ _ (radiusPow_nonneg c hc d)
    _ ≤ max (gaussNorm c w P) (gaussNorm c w Q) := max_le_max (le_gaussNorm c w P d) (le_gaussNorm c w Q d)

theorem gaussNorm_C (f : K) : gaussNorm c w (MvPolynomial.C f : MvPolynomial ι K) = w.v f := by
  classical
  apply le_antisymm
  · refine (gaussNorm_le_iff c w _).2 ⟨w.nonneg f, fun d => ?_⟩
    rw [MvPolynomial.coeff_C]; split_ifs with h
    · subst h; rw [radiusPow_zero, mul_one]
    · rw [toFun_zero, zero_mul]; exact w.nonneg f
  · have := le_gaussNorm c w (MvPolynomial.C f : MvPolynomial ι K) 0
    rwa [MvPolynomial.coeff_C, if_pos rfl, radiusPow_zero, mul_one] at this

theorem gaussNorm_one : gaussNorm c w (1 : MvPolynomial ι K) = 1 := by
  have := gaussNorm_C c w (1 : K) (ι := ι); rwa [map_one, w.one] at this

theorem gaussNorm_X (hc : ∀ a, 0 ≤ c a) (a : ι) : gaussNorm c w (MvPolynomial.X a : MvPolynomial ι K) = c a := by
  classical
  apply le_antisymm
  · refine (gaussNorm_le_iff c w _).2 ⟨hc a, fun d => ?_⟩
    rw [MvPolynomial.coeff_X']; split_ifs with h
    · subst h; rw [radiusPow_single, w.one, pow_one, one_mul]
    · rw [toFun_zero, zero_mul]; exact hc a
  · have := le_gaussNorm c w (MvPolynomial.X a : MvPolynomial ι K) (Finsupp.single a 1)
    rw [MvPolynomial.coeff_X', if_pos rfl, w.one, one_mul, radiusPow_single, pow_one] at this; exact this

end

section
variable {ι : Type} {i : K →ₐ[k] K'} {v : ι → K'} {c : ι → ℝ} {η : SeminormPoint k K} {η' : SeminormPoint k K'}

theorem toFun_eval₂_eq_gaussNorm_of_isGaussExtension (hG : IsGaussExtension i v c η η') {P : MvPolynomial ι K} (hP : CoeffsIn η.R P) :
    MvPolynomial.eval₂ (i : K →+* K') v P ∈ η'.R ∧
      η'.v (MvPolynomial.eval₂ (i : K →+* K') v P) = gaussNorm c η P := by
  obtain ⟨⟨hR, hv⟩, hL, hc, hlow⟩ := hG
  have hmem : MvPolynomial.eval₂ (i : K →+* K') v P ∈ η'.R := hL.1 (eval₂_mem_adjoin_of_coeffsIn i v hP)
  refine ⟨hmem, le_antisymm ?_ ((gaussNorm_le_iff c η P).2 ⟨η'.nonneg _, hlow P hP⟩)⟩
  have hva : ∀ a, v a ∈ η'.R := fun a => hL.1 (Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩))
  rw [MvPolynomial.eval₂_eq]
  refine (toFun_sum_le η' _ _ (gaussNorm_nonneg c η P) fun d _ => ?_).2
  have hpr := toFun_prod η' d.support (fun a => v a ^ d a) (fun a _ => η'.R.pow_mem (hva a) _)
  have hi : (i : K →+* K') (P.coeff d) ∈ η'.R := by
    have := hP d; rw [hR] at this; exact this
  have hvi : η'.v ((i : K →+* K') (P.coeff d)) = η.v (P.coeff d) := (hv _).symm
  refine ⟨η'.R.mul_mem hi hpr.1, ?_⟩
  rw [η'.mul _ hi _ hpr.1, hpr.2, hvi]
  refine le_trans (le_of_eq ?_) (le_gaussNorm c η P d)
  congr 1
  unfold radiusPow Finsupp.prod
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [toFun_pow η' (hva a), hc]

theorem exists_eval₂_eq_and_toFun_eq_gaussNorm (hG : IsGaussExtension i v c η η') {x : K'}
    (hx : x ∈ Algebra.adjoin k (i '' (η.R : Set K) ∪ Set.range v)) :
    ∃ P : MvPolynomial ι K, CoeffsIn η.R P ∧ MvPolynomial.eval₂ (i : K →+* K') v P = x ∧ x ∈ η'.R ∧ η'.v x = gaussNorm c η P := by
  obtain ⟨P, hP, rfl⟩ := exists_coeffsIn_eval₂_eq_of_mem_adjoin i v hx
  exact ⟨P, hP, rfl, toFun_eval₂_eq_gaussNorm_of_isGaussExtension hG hP⟩

theorem isGaussExtension_unique {η₁ η₂ : SeminormPoint k K'} (h₁ : IsGaussExtension i v c η η₁) (h₂ : IsGaussExtension i v c η η₂) : η₁ = η₂ := by
  have hA : ∀ x ∈ Algebra.adjoin k (i '' (η.R : Set K) ∪ Set.range v), η₁.v x = η₂.v x := by
    intro x hx
    obtain ⟨P, hP, rfl, -, e1⟩ := exists_eval₂_eq_and_toFun_eq_gaussNorm h₁ hx
    rw [e1, (toFun_eval₂_eq_gaussNorm_of_isGaussExtension h₂ hP).2]
  have sub : ∀ {w₁ w₂ : SeminormPoint k K'}, IsGaussExtension i v c η w₁ → IsGaussExtension i v c η w₂ →
      (∀ x ∈ Algebra.adjoin k (i '' (η.R : Set K) ∪ Set.range v), w₁.v x = w₂.v x) →
      ∀ x ∈ w₁.R, x ∈ w₂.R ∧ w₁.v x = w₂.v x := by
    intro w₁ w₂ g₁ g₂ hA x hx
    obtain ⟨a, ha, b, hb, hu, rfl⟩ := g₁.2.1.2 x hx
    have hb2 : IsUnitIn w₂.R b := isUnitIn_of_toFun_ne_zero w₂ (g₂.2.1.1 hb) (by rw [← hA b hb]; exact toFun_ne_zero_of_isUnitIn w₁ hu)
    have ha2 := g₂.2.1.1 ha
    refine ⟨by rw [div_eq_mul_inv]; exact w₂.R.mul_mem ha2 hb2.2.2, ?_⟩
    have e1 : w₁.v (a / b) * w₁.v b = w₁.v a := by
      rw [← w₁.mul _ hx _ hu.1, div_mul_cancel₀ a hu.2.1]
    have e2 : w₂.v (a / b) * w₂.v b = w₂.v a := by
      rw [← w₂.mul _ (by rw [div_eq_mul_inv]; exact w₂.R.mul_mem ha2 hb2.2.2) _ hb2.1, div_mul_cancel₀ a hu.2.1]
    have hbne : w₁.v b ≠ 0 := toFun_ne_zero_of_isUnitIn w₁ hu
    rw [← hA b hb, ← hA a ha] at e2
    exact mul_right_cancel₀ hbne (e1.trans e2.symm)
  have s12 := sub h₁ h₂ hA
  have s21 := sub h₂ h₁ (fun x hx => (hA x hx).symm)
  have hR : η₁.R = η₂.R := Subalgebra.ext fun x => ⟨fun h => (s12 x h).1, fun h => (s21 x h).1⟩
  refine seminormPoint_ext hR (funext fun x => ?_)
  by_cases hx : x ∈ η₁.R
  · exact (s12 x hx).2
  · rw [η₁.junk x hx, η₂.junk x (by rw [← hR]; exact hx)]

end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionProperties

end GaussNorm

section GaussLocalization

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem gaussNorm_zero {ι : Type} (c : ι → ℝ) (w : SeminormPoint k K) : gaussNorm c w (0 : MvPolynomial ι K) = 0 :=
  le_antisymm ((gaussNorm_le_iff c w 0).2 ⟨le_rfl, fun d => by simp [toFun_zero]⟩) (gaussNorm_nonneg c w 0)

theorem coeffsIn_one {ι : Type} {S : Subalgebra k K} : CoeffsIn S (1 : MvPolynomial ι K) := by
  have h := coeffsIn_C (ι := ι) S.one_mem
  rwa [map_one] at h

section
variable {ι : Type} (i : K →ₐ[k] K') (v : ι → K') (c : ι → ℝ) (η : SeminormPoint k K)

noncomputable abbrev evalAt : MvPolynomial ι K →+* K' := MvPolynomial.eval₂Hom (i : K →+* K') v

def gaussLocalizationSet : Set K' := {x | ∃ P Q : MvPolynomial ι K, CoeffsIn η.R P ∧ CoeffsIn η.R Q ∧ gaussNorm c η Q ≠ 0 ∧ x = evalAt i v P / evalAt i v Q}

variable {i v c η}

theorem evalAt_ne_zero (hV : IsPureTranscendentalBy i v) {Q : MvPolynomial ι K} (h : gaussNorm c η Q ≠ 0) : evalAt i v Q ≠ 0 := by
  intro h0
  apply h
  have hQ : Q = 0 := eval₂Hom_injective_of_isPureTranscendentalBy i v hV (by rw [h0, map_zero])
  rw [hQ, gaussNorm_zero]

theorem gaussNorm_div_eq_of_evalAt_div_eq (hGaussBoundRules : GaussBoundRules k) [Finite ι] (hV : IsPureTranscendentalBy i v) (hc : ∀ a, 0 ≤ c a) {P Q P' Q' : MvPolynomial ι K}
    (hP : CoeffsIn η.R P) (hQ : CoeffsIn η.R Q) (hP' : CoeffsIn η.R P') (hQ' : CoeffsIn η.R Q') (h : gaussNorm c η Q ≠ 0)
    (h' : gaussNorm c η Q' ≠ 0) (he : evalAt i v P / evalAt i v Q = evalAt i v P' / evalAt i v Q') :
    gaussNorm c η P / gaussNorm c η Q = gaussNorm c η P' / gaussNorm c η Q' := by
  rw [div_eq_div_iff (evalAt_ne_zero hV h) (evalAt_ne_zero hV h'), ← map_mul, ← map_mul] at he
  have hinj := eval₂Hom_injective_of_isPureTranscendentalBy i v hV he
  rw [div_eq_div_iff h h', ← gaussNorm_mul c η hGaussBoundRules hc hP hQ', ← gaussNorm_mul c η hGaussBoundRules hc hP' hQ, hinj]

theorem evalAt_mem_gaussLocalizationSet {P : MvPolynomial ι K} (hP : CoeffsIn η.R P) : evalAt i v P ∈ gaussLocalizationSet i v c η :=
  ⟨P, 1, hP, coeffsIn_one, by rw [gaussNorm_one]; exact one_ne_zero, by rw [map_one, div_one]⟩

def gaussLocalization (hGaussBoundRules : GaussBoundRules k) [Finite ι] (hV : IsPureTranscendentalBy i v) (hc : ∀ a, 0 ≤ c a) : Subalgebra k K' where
  carrier := gaussLocalizationSet i v c η
  mul_mem' := by
    rintro _ _ ⟨P, Q, hP, hQ, h, rfl⟩ ⟨P', Q', hP', hQ', h', rfl⟩
    refine ⟨P * P', Q * Q', coeffsIn_mul hP hP', coeffsIn_mul hQ hQ', ?_, ?_⟩
    · rw [gaussNorm_mul c η hGaussBoundRules hc hQ hQ']; exact mul_ne_zero h h'
    · rw [map_mul, map_mul, div_mul_div_comm]
  add_mem' := by
    rintro _ _ ⟨P, Q, hP, hQ, h, rfl⟩ ⟨P', Q', hP', hQ', h', rfl⟩
    refine ⟨P * Q' + Q * P', Q * Q', coeffsIn_add (coeffsIn_mul hP hQ') (coeffsIn_mul hQ hP'), coeffsIn_mul hQ hQ', ?_, ?_⟩
    · rw [gaussNorm_mul c η hGaussBoundRules hc hQ hQ']; exact mul_ne_zero h h'
    · rw [div_add_div _ _ (evalAt_ne_zero hV h) (evalAt_ne_zero hV h'), map_add, map_mul, map_mul, map_mul]
  algebraMap_mem' := fun r => by
    have := evalAt_mem_gaussLocalizationSet (i := i) (v := v) (c := c) (coeffsIn_C (ι := ι) (η.R.algebraMap_mem r))
    simpa using this

noncomputable def gaussValue (i : K →ₐ[k] K') (v : ι → K') (c : ι → ℝ) (η : SeminormPoint k K) (x : K') : ℝ := by
  classical
  exact if h : x ∈ gaussLocalizationSet i v c η then gaussNorm c η h.choose / gaussNorm c η h.choose_spec.choose else 0

theorem gaussValue_div_evalAt (hGaussBoundRules : GaussBoundRules k) [Finite ι] (hV : IsPureTranscendentalBy i v) (hc : ∀ a, 0 ≤ c a) {P Q : MvPolynomial ι K}
    (hP : CoeffsIn η.R P) (hQ : CoeffsIn η.R Q) (h : gaussNorm c η Q ≠ 0) :
    gaussValue i v c η (evalAt i v P / evalAt i v Q) = gaussNorm c η P / gaussNorm c η Q := by
  have hx : evalAt i v P / evalAt i v Q ∈ gaussLocalizationSet i v c η := ⟨P, Q, hP, hQ, h, rfl⟩
  unfold gaussValue
  rw [dif_pos hx]
  obtain ⟨h1, h2, h3, h4⟩ := hx.choose_spec.choose_spec
  exact gaussNorm_div_eq_of_evalAt_div_eq hGaussBoundRules hV hc h1 h2 hP hQ h3 h h4.symm

theorem gaussValue_evalAt (hGaussBoundRules : GaussBoundRules k) [Finite ι] (hV : IsPureTranscendentalBy i v) (hc : ∀ a, 0 ≤ c a) {P : MvPolynomial ι K}
    (hP : CoeffsIn η.R P) : gaussValue i v c η (evalAt i v P) = gaussNorm c η P := by
  have := gaussValue_div_evalAt hGaussBoundRules hV hc hP coeffsIn_one (by rw [gaussNorm_one]; exact one_ne_zero) (i := i) (v := v)
  rwa [map_one, div_one, gaussNorm_one, div_one] at this

theorem gaussNorm_pos {P : MvPolynomial ι K} (h : gaussNorm c η P ≠ 0) : 0 < gaussNorm c η P :=
  lt_of_le_of_ne (gaussNorm_nonneg c η P) (Ne.symm h)

noncomputable def gaussPoint (hGaussBoundRules : GaussBoundRules k) [Finite ι] (hV : IsPureTranscendentalBy i v) (hc : ∀ a, 0 ≤ c a) : SeminormPoint k K' where
  R := gaussLocalization (η := η) hGaussBoundRules hV hc
  v := gaussValue i v c η
  junk := fun x hx => by unfold gaussValue; rw [dif_neg (show x ∉ gaussLocalizationSet i v c η from hx)]
  nonneg := fun x => by
    unfold gaussValue; split_ifs
    · exact div_nonneg (gaussNorm_nonneg _ _ _) (gaussNorm_nonneg _ _ _)
    · exact le_rfl
  one := by
    have := gaussValue_evalAt hGaussBoundRules hV hc (coeffsIn_one (S := η.R)) (i := i) (v := v) (c := c) (ι := ι)
    rwa [map_one, gaussNorm_one] at this
  mul := fun x hx y hy => by
    obtain ⟨P, Q, hP, hQ, h, rfl⟩ : x ∈ gaussLocalizationSet i v c η := hx
    obtain ⟨P', Q', hP', hQ', h', rfl⟩ : y ∈ gaussLocalizationSet i v c η := hy
    have hne : gaussNorm c η (Q * Q') ≠ 0 := by rw [gaussNorm_mul c η hGaussBoundRules hc hQ hQ']; exact mul_ne_zero h h'
    rw [div_mul_div_comm, ← map_mul, ← map_mul, gaussValue_div_evalAt hGaussBoundRules hV hc (coeffsIn_mul hP hP') (coeffsIn_mul hQ hQ') hne,
      gaussValue_div_evalAt hGaussBoundRules hV hc hP hQ h, gaussValue_div_evalAt hGaussBoundRules hV hc hP' hQ' h', gaussNorm_mul c η hGaussBoundRules hc hP hP',
      gaussNorm_mul c η hGaussBoundRules hc hQ hQ', mul_div_mul_comm]
  add := fun x hx y hy => by
    obtain ⟨P, Q, hP, hQ, h, rfl⟩ : x ∈ gaussLocalizationSet i v c η := hx
    obtain ⟨P', Q', hP', hQ', h', rfl⟩ : y ∈ gaussLocalizationSet i v c η := hy
    have hne : gaussNorm c η (Q * Q') ≠ 0 := by rw [gaussNorm_mul c η hGaussBoundRules hc hQ hQ']; exact mul_ne_zero h h'
    rw [div_add_div _ _ (evalAt_ne_zero hV h) (evalAt_ne_zero hV h'), ← map_mul, ← map_mul, ← map_mul, ← map_add,
      gaussValue_div_evalAt hGaussBoundRules hV hc (coeffsIn_add (coeffsIn_mul hP hQ') (coeffsIn_mul hQ hP')) (coeffsIn_mul hQ hQ') hne,
      gaussValue_div_evalAt hGaussBoundRules hV hc hP hQ h, gaussValue_div_evalAt hGaussBoundRules hV hc hP' hQ' h', gaussNorm_mul c η hGaussBoundRules hc hQ hQ']
    have hq := gaussNorm_pos h
    have hq' := gaussNorm_pos h'
    rw [div_le_iff₀ (mul_pos hq hq')]
    refine (gaussNorm_add_le c η hc (coeffsIn_mul hP hQ') (coeffsIn_mul hQ hP')).trans ?_
    rw [gaussNorm_mul c η hGaussBoundRules hc hP hQ', gaussNorm_mul c η hGaussBoundRules hc hQ hP', max_mul_of_nonneg _ _ (mul_pos hq hq').le]
    apply max_le_max
    · apply le_of_eq; field_simp
    · apply le_of_eq; field_simp
  triv := fun r => by
    have e : algebraMap k K' r = evalAt i v (MvPolynomial.C (algebraMap k K r)) := by simp
    rw [e, gaussValue_evalAt hGaussBoundRules hV hc (coeffsIn_C (η.R.algebraMap_mem r)), gaussNorm_C]
    exact η.triv r
  supp := fun x hx => by
    obtain ⟨P, Q, hP, hQ, h, rfl⟩ : x ∈ gaussLocalizationSet i v c η := hx
    rw [gaussValue_div_evalAt hGaussBoundRules hV hc hP hQ h]
    constructor
    · intro h0 hU
      have hP0 : gaussNorm c η P = 0 := by
        rcases div_eq_zero_iff.mp h0 with h0 | h0
        · exact h0
        · exact absurd h0 h
      obtain ⟨P', Q', hP', hQ', h', he⟩ : (evalAt i v P / evalAt i v Q)⁻¹ ∈ gaussLocalizationSet i v c η := hU.2.2
      have hmul : evalAt i v (P * P') / evalAt i v (Q * Q') = evalAt i v 1 / evalAt i v 1 := by
        rw [map_mul, map_mul, ← div_mul_div_comm, ← he, mul_inv_cancel₀ hU.2.1, map_one, div_one]
      have hne : gaussNorm c η (Q * Q') ≠ 0 := by rw [gaussNorm_mul c η hGaussBoundRules hc hQ hQ']; exact mul_ne_zero h h'
      have := gaussNorm_div_eq_of_evalAt_div_eq hGaussBoundRules hV hc (coeffsIn_mul hP hP') (coeffsIn_mul hQ hQ') coeffsIn_one coeffsIn_one hne
        (by rw [gaussNorm_one]; exact one_ne_zero) hmul
      rw [gaussNorm_mul c η hGaussBoundRules hc hP hP', hP0, zero_mul, zero_div, gaussNorm_one, div_one] at this
      exact zero_ne_one this
    · intro hnU
      by_contra h0
      have hP0 : gaussNorm c η P ≠ 0 := fun e => h0 (by rw [e, zero_div])
      apply hnU
      refine ⟨⟨P, Q, hP, hQ, h, rfl⟩, div_ne_zero (evalAt_ne_zero hV hP0) (evalAt_ne_zero hV h), ?_⟩
      rw [inv_div]; exact ⟨Q, P, hQ, hP, hP0, rfl⟩

theorem isGaussExtension_gaussPoint (hGaussBoundRules : GaussBoundRules k) [Finite ι] (hV : IsPureTranscendentalBy i v) (hc : ∀ a, 0 ≤ c a) :
    IsGaussExtension i v c η (gaussPoint (η := η) hGaussBoundRules hV hc) := by
  have hR : ∀ f, f ∈ η.R ↔ i f ∈ gaussLocalizationSet i v c η := by
    intro f; constructor
    · intro hf; have := evalAt_mem_gaussLocalizationSet (i := i) (v := v) (c := c) (coeffsIn_C (ι := ι) hf); simpa using this
    · rintro ⟨P, Q, hP, hQ, h, he⟩
      have h1 : evalAt i v (MvPolynomial.C f * Q) = evalAt i v P := by
        rw [map_mul, MvPolynomial.eval₂Hom_C]
        show i f * evalAt i v Q = evalAt i v P
        rw [he, div_mul_cancel₀ _ (evalAt_ne_zero hV h)]
      have h2 := eval₂Hom_injective_of_isPureTranscendentalBy i v hV h1
      obtain ⟨d, hd⟩ := exists_gaussNorm_eq_coeff c η hc Q
      have hqd : η.v (Q.coeff d) ≠ 0 := by intro e; apply h; rw [hd, e, zero_mul]
      have hu := isUnitIn_of_toFun_ne_zero η (hQ d) hqd
      have h3 : f * Q.coeff d = P.coeff d := by rw [← h2, MvPolynomial.coeff_C_mul]
      have : f = P.coeff d * (Q.coeff d)⁻¹ := by rw [← h3, mul_inv_cancel_right₀ hu.2.1]
      rw [this]; exact η.R.mul_mem (hP d) hu.2.2
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · ext f; rw [Subalgebra.mem_comap]; exact hR f
  · intro f
    by_cases hf : f ∈ η.R
    · show η.v f = gaussValue i v c η (i f)
      have : i f = evalAt i v (MvPolynomial.C f) := by simp
      rw [this, gaussValue_evalAt hGaussBoundRules hV hc (coeffsIn_C hf), gaussNorm_C]
    · rw [η.junk f hf]; show 0 = gaussValue i v c η (i f); unfold gaussValue; rw [dif_neg (fun h => hf ((hR f).2 h))]
  · refine Algebra.adjoin_le ?_
    rintro _ (⟨f, hf, rfl⟩ | ⟨a, rfl⟩)
    · exact (hR f).1 hf
    · have e : v a = evalAt i v (MvPolynomial.X a) := by simp
      rw [e]; exact evalAt_mem_gaussLocalizationSet (coeffsIn_X a)
  · intro x hx
    obtain ⟨P, Q, hP, hQ, h, rfl⟩ : x ∈ gaussLocalizationSet i v c η := hx
    refine ⟨evalAt i v P, eval₂_mem_adjoin_of_coeffsIn i v hP, evalAt i v Q, eval₂_mem_adjoin_of_coeffsIn i v hQ, ?_, rfl⟩
    refine isUnitIn_of_toFun_ne_zero (gaussPoint (η := η) hGaussBoundRules hV hc) (evalAt_mem_gaussLocalizationSet hQ) ?_
    show gaussValue i v c η (evalAt i v Q) ≠ 0
    rw [gaussValue_evalAt hGaussBoundRules hV hc hQ]; exact h
  · intro a; show gaussValue i v c η (v a) = c a
    have : v a = evalAt i v (MvPolynomial.X a) := by simp
    rw [this, gaussValue_evalAt hGaussBoundRules hV hc (coeffsIn_X a), gaussNorm_X c η hc a]
  · intro P hP d
    show _ ≤ gaussValue i v c η (evalAt i v P)
    rw [gaussValue_evalAt hGaussBoundRules hV hc hP]
    exact le_gaussNorm c η P d

end

theorem existsUnique_isGaussExtension (hGaussBoundRules : GaussBoundRules k) {ι : Type} [Finite ι] (i : K →ₐ[k] K') (v : ι → K') (c : ι → ℝ)
    (η : SeminormPoint k K) (hV : IsPureTranscendentalBy i v) (hc : ∀ a, 0 < c a) : ∃! η', IsGaussExtension i v c η η' :=
  ⟨_, isGaussExtension_gaussPoint hGaussBoundRules hV (fun a => (hc a).le), fun _ h₂ => isGaussExtension_unique h₂ (isGaussExtension_gaussPoint hGaussBoundRules hV (fun a => (hc a).le))⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionProperties

end GaussLocalization
