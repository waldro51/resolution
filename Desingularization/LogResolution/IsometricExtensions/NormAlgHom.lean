module

public import Desingularization.LogResolution.IsometricExtensions.GaussPointTowerLevels
public import Desingularization.CompleteValuedFields.SupNormEvalTsum
public import Mathlib.Analysis.Normed.Unbundled.SpectralNorm

@[expose] public section

section MatrixMapNorms

open scoped NNReal Topology
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Filter

universe u
namespace Desingularization.LogResolution.FiberSystems.MatrixDistance

section
variable {j : ℕ} {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H]
  {A : Type u} [CommRing A]

lemma coeff_map_mul_prod_pow_eq (ψ : A →+* H) (y : Fin j → A) (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j A) (I : Fin j →₀ ℕ) :
    coeff I (map ψ F) * I.prod (fun m e => ψ (y m) ^ e) =
      ψ (coeff I F * I.prod (fun m e => y m ^ e)) := by
  simp [coeff_map, map_mul, map_finsuppProd, map_pow]

lemma finite_setOf_le_norm_of_tendsto {t : (Fin j →₀ ℕ) → H} (h : Tendsto t cofinite (𝓝 0)) (ε : ℝ) (hε : 0 < ε) :
    {I | ε ≤ ‖t I‖}.Finite := by
  rw [Metric.tendsto_nhds] at h
  have hev := h ε hε
  rw [eventually_cofinite] at hev
  simpa [dist_zero_right, not_lt] using hev

theorem evalTsum_map_eq_of_norm_eq (i φ : A →+* H) (hφ : ∀ a, ‖φ a‖ = ‖i a‖) (y : Fin j → A) (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j A)
    (s : A) (hs : Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => i (y m)) (map i F) = i s) :
    Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => φ (y m)) (map φ F) = φ s := by
  set t : (Fin j →₀ ℕ) → A := fun I => coeff I F * I.prod (fun m e => y m ^ e) with ht
  have hi : Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => i (y m)) (map i F) = ∑' I, i (t I) := by
    unfold Desingularization.NonarchimedeanAnalysis.evalTsum; exact tsum_congr fun I => coeff_map_mul_prod_pow_eq i y F I
  have hφ' : Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => φ (y m)) (map φ F) = ∑' I, φ (t I) := by
    unfold Desingularization.NonarchimedeanAnalysis.evalTsum; exact tsum_congr fun I => coeff_map_mul_prod_pow_eq φ y F I
  rw [hφ']; rw [hi] at hs
  by_cases hsum : Summable (fun I => i (t I))
  · have h1 : HasSum (fun I => i (t I)) (i s) := hs ▸ hsum.hasSum
    have h2 : HasSum (fun I => φ (t I)) (φ s) := by
      unfold HasSum at h1 ⊢
      rw [tendsto_iff_norm_sub_tendsto_zero] at h1 ⊢
      refine h1.congr fun S => ?_
      have e1 : ∑ b ∈ S, φ (t b) - φ s = φ (∑ b ∈ S, t b - s) := by simp [map_sub, map_sum]
      have e2 : ∑ b ∈ S, i (t b) - i s = i (∑ b ∈ S, t b - s) := by simp [map_sub, map_sum]
      simp only [e1, e2, hφ]
    exact h2.tsum_eq
  · have hs0 : φ s = 0 := by
      rw [tsum_eq_zero_of_not_summable hsum] at hs
      rw [← norm_eq_zero, hφ, ← hs, norm_zero]
    rw [hs0]
    apply tsum_eq_zero_of_not_summable
    intro hφs
    apply hsum
    apply Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_of_finite_setOf_le_norm
    intro ε hε
    have hfin := finite_setOf_le_norm_of_tendsto hφs.tendsto_cofinite_zero ε hε
    simpa [hφ] using hfin

end

section
variable {n : Type*} [Fintype n] [DecidableEq n]

lemma inv_matrix_map {K L : Type*} [Field K] [Field L] (f : K →+* L) (A : Matrix n n K) :
    (A.map f)⁻¹ = A⁻¹.map f := by
  rw [Matrix.inv_def, Matrix.inv_def]
  have h1 : (A.map f).det = f A.det := (RingHom.map_det f A).symm
  have h2 : (A.map f).adjugate = A.adjugate.map f := (RingHom.map_adjugate f A).symm
  rw [h1, h2]
  ext a b
  simp [Ring.inverse_eq_inv', map_inv₀]

lemma norm_mul_apply_le_mul {H : Type*} [NormedField H] [IsUltrametricDist H] (X Y : Matrix n n H)
    {c c' : ℝ} (hc : 0 ≤ c) (hc' : 0 ≤ c') (hX : ∀ a b, ‖X a b‖ ≤ c) (hY : ∀ a b, ‖Y a b‖ ≤ c') (a b : n) :
    ‖(X * Y) a b‖ ≤ c * c' := by
  rw [Matrix.mul_apply]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hc hc')
  intro k _
  rw [norm_mul]
  exact mul_le_mul (hX a k) (hY k b) (norm_nonneg _) hc

end

end Desingularization.LogResolution.FiberSystems.MatrixDistance

end MatrixMapNorms

section NormAlgHom

open scoped NNReal Topology
open Polynomial

universe u
namespace Desingularization.LogResolution.FiberSystems.MatrixDistance

theorem mem_of_forall_root_minpoly_eq {H : Type u} [Field H] [IsAlgClosed H] (K : Subfield H) (x : H)
    (hx : IsSeparable K x) (hroot : ∀ y : H, aeval y (minpoly K x) = 0 → y = x) : x ∈ K := by
  classical
  have hint : IsIntegral K x := hx.isIntegral
  have hsplit : Splits ((minpoly K x).map (algebraMap K H)) := IsAlgClosed.splits _
  have hcard := card_rootSet_eq_natDegree (K := H) hx hsplit
  have hle : Fintype.card ((minpoly K x).rootSet H) ≤ 1 := by
    rw [Fintype.card_le_one_iff]
    intro a b
    have ha := a.2
    have hb := b.2
    rw [mem_rootSet] at ha hb
    exact Subtype.ext ((hroot _ ha.2).trans (hroot _ hb.2).symm)
  have hpos := minpoly.natDegree_pos hint
  have h1 : (minpoly K x).natDegree = 1 := by omega
  have hdeg : (minpoly K x).degree = 1 := by
    rw [degree_eq_natDegree (minpoly.ne_zero hint), h1]; rfl
  obtain ⟨k, hk⟩ := minpoly.mem_range_of_degree_eq_one K x hdeg
  rw [← hk]
  exact k.2

theorem norm_algHom_apply_eq {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H]
    (K : Subfield H) (hK : IsClosed (K : Set H)) (hnt : ∃ a ∈ K, a ≠ 0 ∧ ‖a‖ ≠ 1)
    (L : IntermediateField K H) [Algebra.IsAlgebraic K L] (φ : L →ₐ[K] H) (y : L) :
    ‖φ y‖ = ‖(y : H)‖ := by
  obtain ⟨a, haK, ha0, ha1⟩ := hnt
  let _ : NontriviallyNormedField K :=
    NontriviallyNormedField.ofNormNeOne ⟨⟨a, haK⟩, fun h => ha0 (congrArg Subtype.val h), ha1⟩
  have : CompleteSpace K := hK.completeSpace_coe
  let f₁ : AbsoluteValue L ℝ :=
    { toFun := fun y => ‖(y : H)‖
      map_mul' := fun x y => by simp
      nonneg' := fun x => norm_nonneg _
      eq_zero' := fun x => by simp
      add_le' := fun x y => by simpa using norm_add_le (x : H) (y : H) }
  let f₂ : AbsoluteValue L ℝ :=
    { toFun := fun y => ‖φ y‖
      map_mul' := fun x y => by simp
      nonneg' := fun x => norm_nonneg _
      eq_zero' := fun x => by simp
      add_le' := fun x y => by simpa using norm_add_le (φ x) (φ y) }
  have e₁ := spectralNorm_unique_field_norm_ext (f := f₁) (fun x => by
    show ‖((algebraMap K L x : L) : H)‖ = ‖x‖
    rfl) y
  have e₂ := spectralNorm_unique_field_norm_ext (f := f₂) (fun x => by
    show ‖φ (algebraMap K L x)‖ = ‖x‖
    rw [φ.commutes]; rfl) y
  exact e₂.trans e₁.symm

end Desingularization.LogResolution.FiberSystems.MatrixDistance

end NormAlgHom
