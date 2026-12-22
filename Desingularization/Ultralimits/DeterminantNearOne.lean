module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Desingularization.HahnEmbedding.AlgebraicMatroidGeometry
public import Mathlib.Analysis.Normed.MulAction
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.Topology.MetricSpace.Ultra.Pi

@[expose] public section

section IntegralMatrix

open Matrix

universe u
namespace Desingularization.Ultralimits.UltralimitNorm

variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j : ℕ}

def IsIntegralMatrix (M : Matrix (Fin j) (Fin j) P) : Prop := ∀ a b, ‖M a b‖ ≤ 1

lemma norm_sum_le_of_forall_le {ι : Type*} (s : Finset ι) (f : ι → P) {C : ℝ} (hC : 0 ≤ C) (h : ∀ i ∈ s, ‖f i‖ ≤ C) :
    ‖∑ i ∈ s, f i‖ ≤ C :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC h

lemma norm_det_le_prod (M : Matrix (Fin j) (Fin j) P) (r : Fin j → ℝ) (hr : ∀ i, 0 ≤ r i)
    (h : ∀ i k, ‖M i k‖ ≤ r i) : ‖M.det‖ ≤ ∏ i, r i := by
  rw [det_apply]
  refine norm_sum_le_of_forall_le _ _ (Finset.prod_nonneg fun i _ => hr i) fun σ _ => ?_
  have h1 : ‖(Equiv.Perm.sign σ • ∏ i, M (σ i) i : P)‖ = ‖∏ i, M (σ i) i‖ := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> simp
  rw [h1, norm_prod]
  calc ∏ i, ‖M (σ i) i‖ ≤ ∏ i, r (σ i) :=
        Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => h _ _
    _ = ∏ i, r i := Equiv.prod_comp σ r

lemma norm_det_le_one_of_isIntegralMatrix {M : Matrix (Fin j) (Fin j) P} (h : IsIntegralMatrix M) : ‖M.det‖ ≤ 1 := by
  have := norm_det_le_prod M (fun _ => 1) (fun _ => zero_le_one) h
  simpa using this

lemma isIntegralMatrix_adjugate {M : Matrix (Fin j) (Fin j) P} (h : IsIntegralMatrix M) : IsIntegralMatrix M.adjugate := by
  intro a b
  rw [adjugate_apply]
  apply norm_det_le_one_of_isIntegralMatrix
  intro a' b'
  rw [updateRow_apply]
  split_ifs
  · by_cases hb : b' = a
    · subst hb; simp
    · simp [hb]
  · exact h _ _

lemma isIntegralMatrix_mul {M M' : Matrix (Fin j) (Fin j) P} (h : IsIntegralMatrix M) (h' : IsIntegralMatrix M') : IsIntegralMatrix (M * M') := by
  intro a b
  rw [Matrix.mul_apply]
  refine norm_sum_le_of_forall_le _ _ zero_le_one fun k _ => ?_
  rw [norm_mul]
  exact mul_le_one₀ (h _ _) (norm_nonneg _) (h' _ _)

lemma isIntegralMatrix_one : IsIntegralMatrix (1 : Matrix (Fin j) (Fin j) P) := by
  intro a b
  rw [Matrix.one_apply]; split_ifs <;> simp

lemma inv_eq_det_inv_smul_adjugate (M : Matrix (Fin j) (Fin j) P) : M⁻¹ = M.det⁻¹ • M.adjugate := by
  rw [inv_def, Ring.inverse_eq_inv']

lemma norm_inv_apply_le_norm_det_inv {M : Matrix (Fin j) (Fin j) P} (hM : IsIntegralMatrix M) (a b : Fin j) :
    ‖M⁻¹ a b‖ ≤ ‖M.det‖⁻¹ := by
  rw [inv_eq_det_inv_smul_adjugate M, Matrix.smul_apply, smul_eq_mul, norm_mul, norm_inv]
  exact mul_le_of_le_one_right (inv_nonneg.2 (norm_nonneg _)) (isIntegralMatrix_adjugate hM a b)

lemma norm_vecMul_le_mul (x : Fin j → P) (M : Matrix (Fin j) (Fin j) P) {R : ℝ} (hR : 0 ≤ R)
    (h : ∀ a b, ‖M a b‖ ≤ R) : ‖x ᵥ* M‖ ≤ ‖x‖ * R := by
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) hR)).2 fun k => ?_
  change ‖∑ i, x i * M i k‖ ≤ _
  refine norm_sum_le_of_forall_le _ _ (mul_nonneg (norm_nonneg _) hR) fun i _ => ?_
  rw [norm_mul]
  exact mul_le_mul (norm_le_pi_norm x i) (h _ _) (norm_nonneg _) (norm_nonneg _)

lemma norm_vecMul_le_of_isIntegralMatrix (x : Fin j → P) {M : Matrix (Fin j) (Fin j) P} (h : IsIntegralMatrix M) : ‖x ᵥ* M‖ ≤ ‖x‖ := by
  simpa using norm_vecMul_le_mul x M zero_le_one h

end Desingularization.Ultralimits.UltralimitNorm

end IntegralMatrix

section OrthonormalExtension

section UltrametricNorm

open Matrix

universe u
namespace Desingularization.Ultralimits.UltralimitNorm

variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j : ℕ}

structure IsUltrametricNorm (N : (Fin j → P) → ℝ) : Prop where
  add : ∀ x y, N (x + y) ≤ max (N x) (N y)
  smul : ∀ (a : P) x, N (a • x) = ‖a‖ * N x
  pos : ∀ x, x ≠ 0 → 0 < N x

def IsOrthonormal (N : (Fin j → P) → ℝ) {k : ℕ} (ω : Fin k → Fin j → P) : Prop :=
  ∀ c : Fin k → P, N (∑ i, c i • ω i) = ‖c‖

variable {N : (Fin j → P) → ℝ}

lemma IsUltrametricNorm.map_zero (hN : IsUltrametricNorm N) : N 0 = 0 := by
  have := hN.smul 0 0
  rwa [zero_smul, norm_zero, zero_mul] at this

lemma IsUltrametricNorm.map_neg (hN : IsUltrametricNorm N) (x : Fin j → P) : N (-x) = N x := by
  have := hN.smul (-1) x
  rwa [neg_one_smul, norm_neg, norm_one, one_mul] at this

lemma IsUltrametricNorm.nonneg (hN : IsUltrametricNorm N) (x : Fin j → P) : 0 ≤ N x := by
  by_cases hx : x = 0
  · rw [hx, hN.map_zero]
  · exact (hN.pos x hx).le

lemma IsUltrametricNorm.map_sub_le_max (hN : IsUltrametricNorm N) (x y : Fin j → P) : N (x - y) ≤ max (N x) (N y) := by
  rw [sub_eq_add_neg, ← hN.map_neg y]; exact hN.add _ _

lemma sum_sub_smul_eq_sum_sub_sum {k : ℕ} (ω : Fin k → Fin j → P) (c c' : Fin k → P) :
    ∑ i, (c i - c' i) • ω i = ∑ i, c i • ω i - ∑ i, c' i • ω i := by
  rw [← Finset.sum_sub_distrib]; simp only [sub_smul]

lemma norm_sub_le_max_of_isOrthonormal (hN : IsUltrametricNorm N) {k : ℕ} {ω : Fin k → Fin j → P} (hω : IsOrthonormal N ω) (v : Fin j → P)
    (c c' : Fin k → P) : ‖c - c'‖ ≤ max (N (v - ∑ i, c i • ω i)) (N (v - ∑ i, c' i • ω i)) := by
  have h := hω (c' - c)
  have e : ∑ i, (c' - c) i • ω i = (v - ∑ i, c i • ω i) - (v - ∑ i, c' i • ω i) := by
    simp only [Pi.sub_apply]; rw [sum_sub_smul_eq_sum_sub_sum]; abel
  rw [e, ← norm_neg, neg_sub] at h
  rw [← h]; exact hN.map_sub_le_max _ _

lemma exists_best_approximation_of_isOrthonormal (hN : IsUltrametricNorm N) (hsph : Desingularization.AbsorbingWords.SphericallyComplete P) {k : ℕ} {ω : Fin k → Fin j → P}
    (hω : IsOrthonormal N ω) (v : Fin j → P) :
    ∃ c₀ : Fin k → P, ∀ c : Fin k → P, N (v - ∑ i, c₀ i • ω i) ≤ N (v - ∑ i, c i • ω i) := by
  set ρ : (Fin k → P) → ℝ := fun c => N (v - ∑ i, c i • ω i) with hρ
  have hz : ∀ i : Fin k, ∃ z : P, ∀ c : Fin k → P, ‖z - c i‖ ≤ ρ c := by
    intro i
    obtain ⟨z, hz⟩ := hsph (Set.range fun c : Fin k → P => (c i, ρ c)) ⟨_, 0, rfl⟩ (by
      rintro _ ⟨c, rfl⟩ _ ⟨c', rfl⟩
      have h1 : ‖c i - c' i‖ ≤ max (ρ c) (ρ c') :=
        (norm_le_pi_norm (c - c') i).trans (norm_sub_le_max_of_isOrthonormal hN hω v c c')
      rcases le_total (ρ c) (ρ c') with h | h
      · refine ⟨c i, Metric.mem_closedBall_self (hN.nonneg _), ?_⟩
        rw [Metric.mem_closedBall, dist_eq_norm]; exact h1.trans (max_le h le_rfl)
      · refine ⟨c' i, ?_, Metric.mem_closedBall_self (hN.nonneg _)⟩
        rw [Metric.mem_closedBall, dist_eq_norm, ← norm_neg, neg_sub]
        exact h1.trans (max_le le_rfl h))
    refine ⟨z, fun c => ?_⟩
    have := Set.mem_iInter₂.1 hz (c i, ρ c) ⟨c, rfl⟩
    rwa [Metric.mem_closedBall, dist_eq_norm] at this
  choose z hz using hz
  refine ⟨z, fun c => ?_⟩
  have h1 : ‖z - c‖ ≤ ρ c := (pi_norm_le_iff_of_nonneg (hN.nonneg _)).2 fun i => hz i c
  have h3 : v - ∑ i, z i • ω i = (v - ∑ i, c i • ω i) - ∑ i, (z - c) i • ω i := by
    simp only [Pi.sub_apply]; rw [sum_sub_smul_eq_sum_sub_sum]; abel
  rw [h3]
  refine (hN.map_sub_le_max _ _).trans (max_le le_rfl ?_)
  rw [hω]; exact h1

lemma norm_eq_max_norm_init_norm_last {k : ℕ} (c : Fin (k + 1) → P) :
    ‖c‖ = max ‖(Fin.init c : Fin k → P)‖ ‖c (Fin.last k)‖ := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg (le_max_of_le_right (norm_nonneg _))).2 fun i => ?_
    induction i using Fin.lastCases with
    | last => exact le_max_right _ _
    | cast i => exact (norm_le_pi_norm (Fin.init c) i).trans (le_max_left _ _)
  · exact max_le ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => norm_le_pi_norm c _)
      (norm_le_pi_norm c _)

end Desingularization.Ultralimits.UltralimitNorm

end UltrametricNorm

section OrthonormalExtension

universe u
namespace Desingularization.Ultralimits.UltralimitNorm

variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j : ℕ} {N : (Fin j → P) → ℝ}

lemma exists_ne_sum_smul_of_lt {k : ℕ} (hk : k < j) (ω : Fin k → Fin j → P) :
    ∃ v : Fin j → P, ∀ c : Fin k → P, v ≠ ∑ i, c i • ω i := by
  by_contra hcon
  push Not at hcon
  have htop : Submodule.span P (Set.range ω) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    obtain ⟨c, hc⟩ := hcon v
    rw [hc]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have h1 := finrank_range_le_card (R := P) ω
  rw [Set.finrank, htop, finrank_top, Module.finrank_fin_fun, Fintype.card_fin] at h1
  omega

lemma exists_isOrthonormal_succ (hN : IsUltrametricNorm N) (hsph : Desingularization.AbsorbingWords.SphericallyComplete P) (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r)
    {k : ℕ} (hk : k < j) {ω : Fin k → Fin j → P} (hω : IsOrthonormal N ω) :
    ∃ ω' : Fin (k + 1) → Fin j → P, IsOrthonormal N ω' := by
  obtain ⟨v, hv⟩ := exists_ne_sum_smul_of_lt hk ω
  obtain ⟨c₀, hc₀⟩ := exists_best_approximation_of_isOrthonormal hN hsph hω v
  set u := v - ∑ i, c₀ i • ω i with hu_def
  have hu : u ≠ 0 := fun h => hv c₀ (sub_eq_zero.1 h)
  have hr := hN.pos u hu
  obtain ⟨a, ha⟩ := honto (N u)⁻¹ (inv_nonneg.2 hr.le)
  refine ⟨Fin.snoc ω (a • u), fun c => ?_⟩
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  set c' : Fin k → P := Fin.init c with hc'_def
  have hc' : ∀ i, c (Fin.castSucc i) = c' i := fun i => rfl
  simp only [hc']
  set w := ∑ i, c' i • ω i with hw_def
  set t := c (Fin.last k) * a with ht_def
  have e1 : c (Fin.last k) • (a • u) = t • u := by rw [smul_smul]
  rw [e1, norm_eq_max_norm_init_norm_last c]
  have hNt : N (t • u) = ‖c (Fin.last k)‖ := by
    rw [hN.smul, norm_mul, ha, mul_assoc, inv_mul_cancel₀ hr.ne', mul_one]
  have key : N (t • u) ≤ N (w + t • u) := by
    by_cases ht : t = 0
    · rw [ht, zero_smul, hN.map_zero]; exact hN.nonneg _
    · have e3 : v - ∑ i, (c₀ i - t⁻¹ * c' i) • ω i = u + t⁻¹ • w := by
        rw [sum_sub_smul_eq_sum_sub_sum]
        simp only [mul_smul, ← Finset.smul_sum]
        rw [hu_def, hw_def]; abel
      have e2 : w + t • u = t • (v - ∑ i, (c₀ i - t⁻¹ * c' i) • ω i) := by
        rw [e3, smul_add, smul_smul, mul_inv_cancel₀ ht, one_smul, add_comm]
      rw [e2, hN.smul, hN.smul]
      exact mul_le_mul_of_nonneg_left (hc₀ _) (norm_nonneg _)
  have hw : N w = ‖c'‖ := hω c'
  apply le_antisymm
  · rw [← hw, ← hNt]; exact hN.add _ _
  · rw [← hw, ← hNt]
    refine max_le ?_ key
    calc N w = N ((w + t • u) - t • u) := by rw [add_sub_cancel_right]
      _ ≤ max (N (w + t • u)) (N (t • u)) := hN.map_sub_le_max _ _
      _ ≤ N (w + t • u) := max_le le_rfl key

lemma exists_isOrthonormal (hN : IsUltrametricNorm N) (hsph : Desingularization.AbsorbingWords.SphericallyComplete P)
    (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) : ∀ k ≤ j, ∃ ω : Fin k → Fin j → P, IsOrthonormal N ω := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨Fin.elim0, fun c => ?_⟩
    rw [Subsingleton.elim c 0, norm_zero, Finset.univ_eq_empty, Finset.sum_empty, hN.map_zero]
  | succ k ih =>
    intro hk
    obtain ⟨ω, hω⟩ := ih (by omega)
    exact exists_isOrthonormal_succ hN hsph honto (by omega) hω

lemma exists_eq_sum_smul_of_isOrthonormal (hN : IsUltrametricNorm N) {ω : Fin j → Fin j → P} (hω : IsOrthonormal N ω) (x : Fin j → P) :
    ∃ c : Fin j → P, x = ∑ i, c i • ω i := by
  have hli : LinearIndependent P ω := by
    refine Fintype.linearIndependent_iff.2 fun g hg i => ?_
    have h := hω g
    rw [hg, hN.map_zero] at h
    have h0 : g = 0 := norm_eq_zero.1 h.symm
    simp [h0]
  let b := basisOfLinearIndependentOfCardEqFinrank' ω hli (by simp)
  refine ⟨b.repr x, ?_⟩
  have := (b.sum_repr x).symm
  simpa [b] using this

end Desingularization.Ultralimits.UltralimitNorm

end OrthonormalExtension

end OrthonormalExtension

section IntegralMatrixProduct

open Matrix

universe u
namespace Desingularization.Ultralimits.UltralimitNorm

variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j : ℕ}

structure IntegralMatrixProductSeq (A B : ℕ → Matrix (Fin j) (Fin j) P) (c : ℝ) : Prop where
  pos : 0 < c
  intA : ∀ n, IsIntegralMatrix (A n)
  intB : ∀ n, IsIntegralMatrix (B n)
  step : ∀ n, A (n + 1) = B n * A n
  hdet : ∀ n, c ≤ ‖(A n).det‖

variable {A B : ℕ → Matrix (Fin j) (Fin j) P} {c : ℝ}

lemma IntegralMatrixProductSeq.det_ne_zero (h : IntegralMatrixProductSeq A B c) (n : ℕ) : (A n).det ≠ 0 := by
  intro h0
  have := h.hdet n
  rw [h0, norm_zero] at this
  linarith [h.pos]

lemma IntegralMatrixProductSeq.isUnit_det (h : IntegralMatrixProductSeq A B c) (n : ℕ) : IsUnit (A n).det :=
  isUnit_iff_ne_zero.2 (h.det_ne_zero n)

lemma IntegralMatrixProductSeq.exists_isIntegralMatrix_mul_eq (h : IntegralMatrixProductSeq A B c) (m d : ℕ) : ∃ C, IsIntegralMatrix C ∧ A (m + d) = C * A m := by
  induction d with
  | zero => exact ⟨1, isIntegralMatrix_one, by simp⟩
  | succ d ih =>
    obtain ⟨C, hC, hm⟩ := ih
    refine ⟨B (m + d) * C, isIntegralMatrix_mul (h.intB _) hC, ?_⟩
    rw [← add_assoc, h.step, hm, Matrix.mul_assoc]

noncomputable def normDet (A : ℕ → Matrix (Fin j) (Fin j) P) (n : ℕ) : ℝ := ‖(A n).det‖

lemma IntegralMatrixProductSeq.antitone_normDet (h : IntegralMatrixProductSeq A B c) : Antitone (normDet A) := by
  refine antitone_nat_of_succ_le fun n => ?_
  simp only [normDet]
  rw [h.step, det_mul, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_det_le_one_of_isIntegralMatrix (h.intB n))

lemma IntegralMatrixProductSeq.bddBelow_range_normDet (h : IntegralMatrixProductSeq A B c) : BddBelow (Set.range (normDet A)) :=
  ⟨c, by rintro _ ⟨n, rfl⟩; exact h.hdet n⟩

noncomputable def infNormDet (A : ℕ → Matrix (Fin j) (Fin j) P) : ℝ := ⨅ n, normDet A n

lemma IntegralMatrixProductSeq.le_infNormDet (h : IntegralMatrixProductSeq A B c) : c ≤ infNormDet A := le_ciInf fun n => h.hdet n

lemma IntegralMatrixProductSeq.infNormDet_pos (h : IntegralMatrixProductSeq A B c) : 0 < infNormDet A := h.pos.trans_le h.le_infNormDet

lemma IntegralMatrixProductSeq.infNormDet_le_normDet (h : IntegralMatrixProductSeq A B c) (n : ℕ) : infNormDet A ≤ normDet A n := ciInf_le h.bddBelow_range_normDet n

lemma IntegralMatrixProductSeq.norm_inv_apply_le_inv (h : IntegralMatrixProductSeq A B c) (n : ℕ) (a b : Fin j) : ‖(A n)⁻¹ a b‖ ≤ c⁻¹ :=
  (norm_inv_apply_le_norm_det_inv (h.intA n) a b).trans (inv_anti₀ h.pos (h.hdet n))

noncomputable def supNormVecMulInv (A : ℕ → Matrix (Fin j) (Fin j) P) (x : Fin j → P) : ℝ := ⨆ n, ‖x ᵥ* (A n)⁻¹‖

lemma IntegralMatrixProductSeq.bddAbove_range_norm_vecMul_inv (h : IntegralMatrixProductSeq A B c) (x : Fin j → P) : BddAbove (Set.range fun n => ‖x ᵥ* (A n)⁻¹‖) :=
  ⟨‖x‖ * c⁻¹, by
    rintro _ ⟨n, rfl⟩
    exact norm_vecMul_le_mul x _ (inv_nonneg.2 h.pos.le) (h.norm_inv_apply_le_inv n)⟩

lemma IntegralMatrixProductSeq.norm_vecMul_inv_le_supNormVecMulInv (h : IntegralMatrixProductSeq A B c) (x : Fin j → P) (n : ℕ) : ‖x ᵥ* (A n)⁻¹‖ ≤ supNormVecMulInv A x :=
  le_ciSup (h.bddAbove_range_norm_vecMul_inv x) n

lemma IntegralMatrixProductSeq.supNormVecMulInv_le (h : IntegralMatrixProductSeq A B c) (x : Fin j → P) {R : ℝ} (hR : ∀ n, ‖x ᵥ* (A n)⁻¹‖ ≤ R) :
    supNormVecMulInv A x ≤ R :=
  ciSup_le hR

lemma IntegralMatrixProductSeq.isUltrametricNorm_supNormVecMulInv (h : IntegralMatrixProductSeq A B c) : IsUltrametricNorm (supNormVecMulInv A) where
  add x y := h.supNormVecMulInv_le _ fun n => by
    rw [Matrix.add_vecMul]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (h.norm_vecMul_inv_le_supNormVecMulInv x n) (h.norm_vecMul_inv_le_supNormVecMulInv y n))
  smul a x := by
    simp only [supNormVecMulInv, Matrix.smul_vecMul, norm_smul]
    rw [Real.mul_iSup_of_nonneg (norm_nonneg _)]
  pos x hx := by
    have h1 : x = (x ᵥ* (A 0)⁻¹) ᵥ* A 0 := by
      rw [vecMul_vecMul, nonsing_inv_mul _ (h.isUnit_det 0), vecMul_one]
    have h2 : ‖x‖ ≤ ‖x ᵥ* (A 0)⁻¹‖ := by
      conv_lhs => rw [h1]
      exact norm_vecMul_le_of_isIntegralMatrix _ (h.intA 0)
    exact (norm_pos_iff.2 hx).trans_le (h2.trans (h.norm_vecMul_inv_le_supNormVecMulInv x 0))

end Desingularization.Ultralimits.UltralimitNorm

end IntegralMatrixProduct

section DeterminantNearOne

open Matrix Filter Topology

universe u
namespace Desingularization.Ultralimits.UltralimitNorm

variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j : ℕ}
variable {A B : ℕ → Matrix (Fin j) (Fin j) P} {c : ℝ}

lemma vecMul_eq_mul_apply (M M' : Matrix (Fin j) (Fin j) P) (i : Fin j) : M i ᵥ* M' = (M * M') i := by
  ext b; simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]

lemma norm_pi_single_one (a : Fin j) : ‖(Pi.single a (1 : P) : Fin j → P)‖ = 1 := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    by_cases hi : i = a
    · subst hi; simp
    · simp [hi]
  · have := norm_le_pi_norm (Pi.single a (1 : P) : Fin j → P) a
    simpa using this

lemma IntegralMatrixProductSeq.supNormVecMulInv_row_le (h : IntegralMatrixProductSeq A B c) (m : ℕ) (i : Fin j) : supNormVecMulInv A (A m i) ≤ normDet A m / infNormDet A := by
  have hg := h.infNormDet_pos
  have hgm := h.infNormDet_le_normDet m
  apply h.supNormVecMulInv_le
  intro n
  rw [vecMul_eq_mul_apply]
  refine (pi_norm_le_iff_of_nonneg (div_nonneg (norm_nonneg _) hg.le)).2 fun b => ?_
  rcases le_total n m with hnm | hmn
  · obtain ⟨C, hC, hCe⟩ := h.exists_isIntegralMatrix_mul_eq n (m - n)
    rw [Nat.add_sub_cancel' hnm] at hCe
    have e : A m * (A n)⁻¹ = C := by
      rw [hCe, Matrix.mul_assoc, mul_nonsing_inv _ (h.isUnit_det n), Matrix.mul_one]
    rw [e]
    exact (hC i b).trans ((one_le_div hg).2 hgm)
  · obtain ⟨C, hC, hCe⟩ := h.exists_isIntegralMatrix_mul_eq m (n - m)
    rw [Nat.add_sub_cancel' hmn] at hCe
    have hdc : (A n).det = C.det * (A m).det := by rw [hCe, det_mul]
    have e : A m * (A n)⁻¹ = C⁻¹ := by
      rw [hCe, Matrix.mul_inv_rev, ← Matrix.mul_assoc, mul_nonsing_inv _ (h.isUnit_det m), Matrix.one_mul]
    rw [e]
    refine (norm_inv_apply_le_norm_det_inv hC i b).trans ?_
    have hC' : ‖C.det‖ = normDet A n / normDet A m := by
      simp only [normDet]
      rw [hdc, norm_mul, mul_div_cancel_right₀ _ (norm_ne_zero_iff.2 (h.det_ne_zero m))]
    rw [hC', inv_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hg (h.infNormDet_le_normDet n)

theorem IntegralMatrixProductSeq.exists_mul_inv_integral_norm_det_near_one (h : IntegralMatrixProductSeq A B c) (hsph : Desingularization.AbsorbingWords.SphericallyComplete P)
    (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) :
    ∃ Ω : Matrix (Fin j) (Fin j) P, (∀ n a b, ‖(Ω * (A n)⁻¹) a b‖ ≤ 1) ∧
      ∀ γ : ℝ, γ < 1 → ∃ n, γ ≤ ‖(Ω * (A n)⁻¹).det‖ := by
  obtain ⟨ω, hω⟩ := exists_isOrthonormal h.isUltrametricNorm_supNormVecMulInv hsph honto j le_rfl
  have hone : ∀ a, supNormVecMulInv A (ω a) = 1 := by
    intro a
    have := hω (Pi.single a 1)
    rw [norm_pi_single_one] at this
    rwa [show ∑ i, (Pi.single a (1 : P) : Fin j → P) i • ω i = ω a by
      simp [Pi.single_apply]] at this
  have key : ∀ m, (infNormDet A / normDet A m) ^ j ≤ ‖(Matrix.of ω * (A m)⁻¹).det‖ := by
    intro m
    have hM : ∀ i, ∃ r : Fin j → P, A m i = ∑ k, r k • ω k := fun i => exists_eq_sum_smul_of_isOrthonormal h.isUltrametricNorm_supNormVecMulInv hω (A m i)
    choose M₀ hM using hM
    set M : Matrix (Fin j) (Fin j) P := Matrix.of M₀ with hMdef
    have hAM : A m = M * Matrix.of ω := by
      ext i b
      rw [hM i]
      simp only [Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rfl
    have hMle : ∀ i k, ‖M i k‖ ≤ normDet A m / infNormDet A := fun i k =>
      (norm_le_pi_norm (M₀ i) k).trans (by rw [← hω (M₀ i), ← hM i]; exact h.supNormVecMulInv_row_le m i)
    have hdM := norm_det_le_prod M (fun _ => normDet A m / infNormDet A)
      (fun _ => div_nonneg (norm_nonneg _) h.infNormDet_pos.le) hMle
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hdM
    have hdA : (A m).det = M.det * (Matrix.of ω).det := by rw [hAM, det_mul]
    have hne := h.det_ne_zero m
    rw [hdA] at hne
    have hMne : M.det ≠ 0 := left_ne_zero_of_mul hne
    have hΩne : (Matrix.of ω).det ≠ 0 := right_ne_zero_of_mul hne
    have e : (Matrix.of ω * (A m)⁻¹).det = M.det⁻¹ := by
      rw [det_mul, det_nonsing_inv, Ring.inverse_eq_inv', hdA]
      field_simp
    rw [e, norm_inv]
    calc (infNormDet A / normDet A m) ^ j = ((normDet A m / infNormDet A) ^ j)⁻¹ := by rw [← inv_pow, inv_div]
      _ ≤ ‖M.det‖⁻¹ := inv_anti₀ (norm_pos_iff.2 hMne) hdM
  refine ⟨Matrix.of ω, fun n a b => ?_, fun γ hγ => ?_⟩
  · have hrow : ω a ᵥ* (A n)⁻¹ = (Matrix.of ω * (A n)⁻¹) a := vecMul_eq_mul_apply (Matrix.of ω) _ a
    calc ‖(Matrix.of ω * (A n)⁻¹) a b‖ = ‖(ω a ᵥ* (A n)⁻¹) b‖ := by rw [hrow]
      _ ≤ ‖ω a ᵥ* (A n)⁻¹‖ := norm_le_pi_norm _ b
      _ ≤ supNormVecMulInv A (ω a) := h.norm_vecMul_inv_le_supNormVecMulInv _ n
      _ = 1 := hone a
  · have ht : Tendsto (normDet A) atTop (𝓝 (infNormDet A)) := tendsto_atTop_ciInf h.antitone_normDet h.bddBelow_range_normDet
    have ht2 : Tendsto (fun m => (infNormDet A / normDet A m) ^ j) atTop (𝓝 1) := by
      have := (tendsto_const_nhds (x := infNormDet A)).div ht h.infNormDet_pos.ne'
      rw [div_self h.infNormDet_pos.ne'] at this
      simpa using this.pow j
    obtain ⟨m, hm⟩ := (ht2.eventually (lt_mem_nhds hγ)).exists
    exact ⟨m, hm.le.trans (key m)⟩

end Desingularization.Ultralimits.UltralimitNorm

end DeterminantNearOne
