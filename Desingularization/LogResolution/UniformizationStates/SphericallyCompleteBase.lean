module

public import Desingularization.LogResolution.UniformizationStates.ImmediateIntermediateField
public import Desingularization.HahnEmbedding.HahnSeriesAlgClosed

@[expose] public section

section UltrametricProductNorm

universe u

namespace Desingularization.LogResolution.AlgClosedValuedFields.TowerConnectedness

open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

open Polynomial

section

theorem norm_sub_le_max {F : Type*} [NormedField F] [IsUltrametricDist F] (a b : F) :
    ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  rw [sub_eq_add_neg, ← norm_neg b]
  exact IsUltrametricDist.norm_add_le_max _ _

theorem norm_coeff_prod_X_sub_C_le {C : Type u} [NormedField C] [IsUltrametricDist C] (s : Multiset C) (k : ℕ) :
    ‖((s.map fun r => X - Polynomial.C r).prod).coeff k‖ ≤ (s.map fun r => max 1 ‖r‖).prod := by
  induction s using Multiset.induction_on generalizing k with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, coeff_one]
    split_ifs <;> simp
  | cons r s ih =>
    have hPi : 0 ≤ (s.map fun r => max 1 ‖r‖).prod :=
      Multiset.prod_nonneg fun x hx => by
        obtain ⟨y, -, rfl⟩ := Multiset.mem_map.1 hx
        exact le_trans zero_le_one (le_max_left _ _)
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
      mul_comm (X - Polynomial.C r), mul_comm (max 1 ‖r‖)]
    cases k with
    | zero =>
      rw [mul_coeff_zero, coeff_sub, coeff_X_zero, coeff_C_zero, zero_sub, norm_mul, norm_neg]
      exact mul_le_mul (ih 0) (le_max_right _ _) (norm_nonneg _) hPi
    | succ k =>
      rw [coeff_mul_X_sub_C]
      refine (norm_sub_le_max _ _).trans (max_le ?_ ?_)
      · exact (ih k).trans (le_mul_of_one_le_right hPi (le_max_left _ _))
      · rw [norm_mul]
        exact mul_le_mul (ih (k + 1)) (le_max_right _ _) (norm_nonneg _) hPi

theorem norm_sub_eq_left_of_norm_lt {F : Type*} [NormedField F] [IsUltrametricDist F] {a b : F} (h : ‖b‖ < ‖a‖) :
    ‖a - b‖ = ‖a‖ := by
  refine le_antisymm ((norm_sub_le_max a b).trans (max_le le_rfl h.le)) ?_
  have key := IsUltrametricDist.norm_add_le_max (a - b) b
  rw [sub_add_cancel] at key
  rcases le_max_iff.1 key with h' | h'
  · exact h'
  · exact absurd h' (not_le.2 h)

theorem norm_eq_of_norm_sub_lt {F : Type*} [NormedField F] [IsUltrametricDist F] {a b : F} (h : ‖a - b‖ < ‖a‖) :
    ‖b‖ = ‖a‖ := by
  have key := norm_sub_eq_left_of_norm_lt h
  rwa [sub_sub_cancel] at key

theorem prod_max_one_norm_le_norm_prod_sub {C S : Type u} [NormedField C] [NormedField S] (g : C →+* S) (u : S)
    (s : Multiset C) (h : ∀ r ∈ s, max 1 ‖r‖ ≤ ‖u - g r‖) :
    (s.map fun r => max 1 ‖r‖).prod ≤ ‖(s.map fun r => u - g r).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons, norm_mul]
    have hPi : 0 ≤ (s.map fun r => max 1 ‖r‖).prod :=
      Multiset.prod_nonneg fun x hx => by
        obtain ⟨y, -, rfl⟩ := Multiset.mem_map.1 hx
        exact le_trans zero_le_one (le_max_left _ _)
    exact mul_le_mul (h a (Multiset.mem_cons_self a s))
      (ih fun r hr => h r (Multiset.mem_cons_of_mem hr)) hPi (norm_nonneg _)

end

end Desingularization.LogResolution.AlgClosedValuedFields.TowerConnectedness

end UltrametricProductNorm

section RootApproximation

open scoped NNReal TensorProduct

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.TowerConnectedness
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

open Polynomial

section
variable {C M S : Type u} [NormedField C] [IsUltrametricDist C] [IsAlgClosed C]
  [NormedField M] [IsUltrametricDist M] [NormedAlgebra C M] [NormedField S] [IsUltrametricDist S]

theorem exists_norm_sub_algebraMap_lt_one_of_eval₂_eq_zero (himm : ∀ x : M, x ≠ 0 → ∃ c : C, ‖x - algebraMap C M c‖ < ‖x‖)
    (f : M →+* S) (hf : ∀ x, ‖f x‖ = ‖x‖) {u : S} (hu : ‖u‖ ≤ 1) (P : M[X]) (hP : P ≠ 0)
    (h0 : P.eval₂ f u = 0) : ∃ r : C, ‖u - f (algebraMap C M r)‖ < 1 := by
  classical
  let c : ℕ → C := fun k => if h : P.coeff k = 0 then 0 else Classical.choose (himm _ h)
  have hc0 : ∀ k, P.coeff k = 0 → c k = 0 := fun k h => by simp [c, h]
  have hc1 : ∀ k, P.coeff k ≠ 0 → ‖P.coeff k - algebraMap C M (c k)‖ < ‖P.coeff k‖ := by
    intro k h; simp only [c, dif_neg h]; exact Classical.choose_spec (himm _ h)
  have hcn : ∀ k, ‖c k‖ = ‖P.coeff k‖ := by
    intro k
    by_cases h : P.coeff k = 0
    · rw [hc0 k h, h, norm_zero, norm_zero]
    · rw [← norm_eq_of_norm_sub_lt (hc1 k h), norm_algebraMap']
  set n := P.natDegree + 1
  let q : C[X] := ∑ k ∈ Finset.range n, monomial k (c k)
  have hq : ∀ k, q.coeff k = c k := by
    intro k
    simp only [q, finset_sum_coeff, coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
    split_ifs with h
    · rfl
    · rw [hc0 k (coeff_eq_zero_of_natDegree_lt (by omega))]
  have hqdeg : q.natDegree < n := by
    have : q.natDegree ≤ P.natDegree := by
      rw [natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rw [hq, hc0 N (coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hN))]
    omega
  obtain ⟨k₀, hk₀, hmax⟩ := Finset.exists_max_image (Finset.range n) (fun k => ‖P.coeff k‖)
    ⟨0, by simp [n]⟩
  have hBpos : 0 < ‖P.coeff k₀‖ := by
    have := hmax P.natDegree (by simp [n])
    have h1 : 0 < ‖P.coeff P.natDegree‖ := norm_pos_iff.2 (by
      rw [coeff_natDegree]; exact leadingCoeff_ne_zero.2 hP)
    linarith
  let g : C →+* S := f.comp (algebraMap C M)
  have hsmall : ‖q.eval₂ g u‖ < ‖P.coeff k₀‖ := by
    have e1 := eval₂_eq_sum_range' f (p := P) (n := n) (by omega) u
    have e2 := eval₂_eq_sum_range' g (p := q) hqdeg u
    have e : q.eval₂ g u = -(∑ i ∈ Finset.range n, f (P.coeff i - algebraMap C M (c i)) * u ^ i) := by
      have : ∑ i ∈ Finset.range n, g (q.coeff i) * u ^ i = ∑ i ∈ Finset.range n, f (P.coeff i) * u ^ i -
          ∑ i ∈ Finset.range n, f (P.coeff i - algebraMap C M (c i)) * u ^ i := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [map_sub, sub_mul, hq, g, RingHom.comp_apply]
        ring
      rw [e2, this, ← e1, h0, zero_sub]
    rw [e, norm_neg]
    obtain ⟨i, hi, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
      (t := Finset.range n) ⟨0, by simp [n]⟩ fun i => f (P.coeff i - algebraMap C M (c i)) * u ^ i
    refine hle.trans_lt ?_
    rw [norm_mul, hf, norm_pow]
    have hu' : ‖u‖ ^ i ≤ 1 := pow_le_one₀ (norm_nonneg _) hu
    by_cases hPi : P.coeff i = 0
    · rw [hPi, hc0 i hPi, map_zero, sub_zero, norm_zero, zero_mul]; exact hBpos
    · calc ‖P.coeff i - algebraMap C M (c i)‖ * ‖u‖ ^ i ≤ ‖P.coeff i - algebraMap C M (c i)‖ :=
            mul_le_of_le_one_right (norm_nonneg _) hu'
        _ < ‖P.coeff i‖ := hc1 i hPi
        _ ≤ ‖P.coeff k₀‖ := hmax i hi
  have hsplit := (IsAlgClosed.splits q).eq_prod_roots
  have hcoeff : q.coeff k₀ = q.leadingCoeff * ((q.roots.map fun a => X - Polynomial.C a).prod).coeff k₀ := by
    conv_lhs => rw [hsplit]
    rw [coeff_C_mul]
  have hev : q.eval₂ g u = g q.leadingCoeff * (q.roots.map fun a => u - g a).prod := by
    conv_lhs => rw [hsplit]
    rw [eval₂_mul, eval₂_C, eval₂_multiset_prod, Multiset.map_map]
    congr 2
    refine Multiset.map_congr rfl fun a _ => ?_
    simp
  by_contra hno
  push Not at hno
  have hall : ∀ r ∈ q.roots, max 1 ‖r‖ ≤ ‖u - g r‖ := by
    intro r _
    rcases le_or_gt ‖r‖ 1 with h | h
    · rw [max_eq_left h]; exact hno r
    · have hg : ‖g r‖ = ‖r‖ := by simp [g, hf, norm_algebraMap']
      rw [max_eq_right h.le, norm_sub_rev, norm_sub_eq_left_of_norm_lt (by rw [hg]; linarith), hg]
  have hB : ‖P.coeff k₀‖ ≤ ‖q.leadingCoeff‖ * (q.roots.map fun r => max 1 ‖r‖).prod := by
    rw [← hcn, ← hq, hcoeff, norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_coeff_prod_X_sub_C_le _ _) (norm_nonneg _)
  have hB2 : ‖q.leadingCoeff‖ * (q.roots.map fun r => max 1 ‖r‖).prod ≤ ‖q.eval₂ g u‖ := by
    rw [hev, norm_mul]
    have hg : ‖g q.leadingCoeff‖ = ‖q.leadingCoeff‖ := by simp [g, hf, norm_algebraMap']
    rw [hg]
    exact mul_le_mul_of_nonneg_left (prod_max_one_norm_le_norm_prod_sub g u _ hall) (norm_nonneg _)
  linarith

end
end Desingularization.LogResolution.AlgClosedValuedFields.TowerConnectedness

end RootApproximation

section AlgClosedOfSphericallyComplete

open scoped NNReal TensorProduct

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.TowerConnectedness
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

open Polynomial

theorem isAlgClosed_of_sphericallyComplete {p : ℕ} (hAmb : Desingularization.NonarchimedeanAnalysis.ExistsIsometricCompleteAlgClosed.{u}) {C M : Type u} [NormedField C] [NormedField M]
    [IsUltrametricDist M] [NormedAlgebra C M] (hC : IsCompleteAlgClosedBase p C) (hsph : Desingularization.AbsorbingWords.SphericallyComplete M)
    (himm : ∀ x : M, x ≠ 0 → ∃ c : C, ‖x - algebraMap C M c‖ < ‖x‖) : IsAlgClosed M := by
  have := hC.um
  have := hC.ac
  obtain ⟨S, _, _, _, _, f, hf⟩ := hAmb M
  refine IsAlgClosed.of_exists_root M fun P hmon hirr => ?_
  have hdeg : P.degree ≠ 0 := by
    have := hirr.natDegree_pos
    intro h
    rw [natDegree_eq_of_degree_eq_some h] at this
    exact lt_irrefl 0 this
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_eval₂_eq_zero f P hdeg
  obtain ⟨c₀, hc₀⟩ := Desingularization.AbsorbingWords.HahnSeriesApproximation.exists_forall_norm_sub_le_of_sphericallyComplete hsph f hf y
  by_cases hyc : y = f c₀
  · refine ⟨c₀, f.injective ?_⟩
    rw [← eval₂_at_apply, ← hyc, hy, map_zero]
  exfalso
  have hd : 0 < ‖y - f c₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hyc)
  obtain ⟨t, ht⟩ := hC.onto _ hd.le
  set T := f (algebraMap C M t)
  have hT : ‖T‖ = ‖y - f c₀‖ := by simp [T, hf, norm_algebraMap', ht]
  have hT0 : T ≠ 0 := norm_pos_iff.1 (hT ▸ hd)
  have ht0 : algebraMap C M t ≠ 0 := fun h => hT0 (by simp [T, h])
  set u := (y - f c₀) / T
  have hu : ‖u‖ = 1 := by rw [norm_div, hT, div_self hd.ne']
  have huT : T * u = y - f c₀ := mul_div_cancel₀ _ hT0
  set Q := P.comp (Polynomial.C c₀ + Polynomial.C (algebraMap C M t) * X)
  have hQ0 : Q.eval₂ f u = 0 := by
    rw [eval₂_comp]
    have : (Polynomial.C c₀ + Polynomial.C (algebraMap C M t) * X).eval₂ f u = y := by
      simp only [eval₂_add, eval₂_C, eval₂_mul, eval₂_X]
      change f c₀ + T * u = y
      rw [huT]; ring
    rw [this, hy]
  have hQne : Q ≠ 0 := by
    intro h0
    rcases comp_eq_zero_iff.1 h0 with h | ⟨-, h⟩
    · exact hmon.ne_zero h
    · have := congrArg (fun q => q.coeff 1) h
      simp at this
      exact ht0 (by rw [this, map_zero])
  obtain ⟨r, hr⟩ := exists_norm_sub_algebraMap_lt_one_of_eval₂_eq_zero himm f hf hu.le Q hQne hQ0
  have e : y - f (c₀ + algebraMap C M t * algebraMap C M r) = T * (u - f (algebraMap C M r)) := by
    simp only [map_add, map_mul]
    change y - (f c₀ + T * f (algebraMap C M r)) = T * (u - f (algebraMap C M r))
    rw [mul_sub, huT]; ring
  have := hc₀ (c₀ + algebraMap C M t * algebraMap C M r)
  rw [e, norm_mul, hT] at this
  have h2 : ‖y - f c₀‖ * ‖u - f (algebraMap C M r)‖ < ‖y - f c₀‖ := mul_lt_of_lt_one_right hd hr
  linarith

end Desingularization.LogResolution.AlgClosedValuedFields.TowerConnectedness

end AlgClosedOfSphericallyComplete

open scoped NNReal TensorProduct

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.TowerConnectedness
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {M : Type u} [NormedField M] [IsUltrametricDist M] [CompleteSpace M] [IsAlgClosed M]

theorem isCompleteAlgClosedBase_of_sphericallyComplete {p : ℕ} (hAmb : Desingularization.NonarchimedeanAnalysis.ExistsIsometricCompleteAlgClosed.{u}) {C K : Type u} [NormedField C] [NormedField K]
    [IsUltrametricDist K] [NormedAlgebra C K] (hC : IsCompleteAlgClosedBase p C) (hsph : Desingularization.AbsorbingWords.SphericallyComplete K)
    (himm : ∀ x : K, x ≠ 0 → ∃ c : C, ‖x - algebraMap C K c‖ < ‖x‖) : IsCompleteAlgClosedBase p K where
  cpl := Desingularization.AbsorbingWords.HahnSeriesApproximation.completeSpace_of_sphericallyComplete hsph
  um := inferInstance
  ac := isAlgClosed_of_sphericallyComplete hAmb hC hsph himm
  chr := by
    have := hC.chr
    exact charP_of_injective_algebraMap (algebraMap C K).injective p
  onto r hr := by
    obtain ⟨c, hc⟩ := hC.onto r hr
    exact ⟨algebraMap C K c, by rw [norm_algebraMap', hc]⟩

@[instance_reducible] noncomputable def normedAlgebraOfScalarTower {C Ĉ S : Type u} [NormedField C] [NormedField Ĉ]
    [NormedField S] [NormedAlgebra C Ĉ] [NormedAlgebra Ĉ S] [NormedAlgebra C S] [IsScalarTower C Ĉ S]
    (E : IntermediateField Ĉ S) : NormedAlgebra C E where
  norm_smul_le c m := by
    show ‖((c • m : E) : S)‖ ≤ ‖c‖ * ‖(m : S)‖
    rw [IntermediateField.coe_smul]; exact norm_smul_le c (m : S)

theorem tensorSpectrumConnected_singleton_of_sphericallyComplete {p : ℕ} (hOne : TensorConnectedOfSimpleAdjoin.{u} p) {C Ĉ S : Type u} [NormedField C] [NormedField Ĉ]
    [NormedField S] [IsUltrametricDist Ĉ] [IsUltrametricDist S] [NormedAlgebra C Ĉ] [NormedAlgebra Ĉ S]
    [NormedAlgebra C S] [IsScalarTower C Ĉ S] (hCĈ : TensorSpectrumConnected C Ĉ) (hB : IsCompleteAlgClosedBase p Ĉ)
    (hsph : Desingularization.AbsorbingWords.SphericallyComplete Ĉ) (b : S) :
    letI := normedAlgebraOfScalarTower (C := C) (relativeAlgebraicClosure Ĉ S {b}); TensorSpectrumConnected C (relativeAlgebraicClosure Ĉ S {b}) := by
  letI := normedAlgebraOfScalarTower (C := C) (relativeAlgebraicClosure Ĉ S {b})
  exact tensorSpectrumConnected_trans hCĈ (hOne Ĉ (relativeAlgebraicClosure Ĉ S {b}) ⟨b, mem_relativeAlgebraicClosure_singleton_self b⟩ hB (Or.inl hsph) (isAlgebraic_adjoin_relativeAlgebraicClosure_singleton b))

omit [CompleteSpace M] [IsAlgClosed M] in
theorem map_mem_relativeAlgebraicClosure_singleton {C Ĉ S : Type u} [NormedField C] [NormedField Ĉ] [NormedField S]
    [IsUltrametricDist M] [IsUltrametricDist S] [NormedAlgebra C M]
    [NormedAlgebra C Ĉ] [NormedAlgebra Ĉ S] [NormedAlgebra C S] [IsScalarTower C Ĉ S]
    (f : M →ₐ[C] S) (hf : ∀ x, ‖f x‖ = ‖x‖) (a : M) {x : M} (hx : x ∈ relativeAlgebraicClosure C M {a}) :
    f x ∈ relativeAlgebraicClosure Ĉ S {f a} := by
  rw [mem_relativeAlgebraicClosure_iff] at hx ⊢
  have h1 := isAlgebraic_intermediateField_map f _ hx
  rw [IntermediateField.adjoin_map, Set.image_singleton] at h1
  rw [isAlgebraic_iff_isAlgebraic_toSubfield] at h1 ⊢
  refine isAlgebraic_of_subfield_le (fun y hy => ?_) h1
  have hle : IntermediateField.adjoin C {f a} ≤
      (IntermediateField.adjoin Ĉ {f a}).restrictScalars C := by
    rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    exact (IntermediateField.mem_restrictScalars C).2
      (IntermediateField.mem_adjoin_simple_self Ĉ (f a))
  exact (IntermediateField.mem_restrictScalars C).1 (hle hy)

end
end Desingularization.LogResolution.AlgClosedValuedFields.TowerConnectedness
