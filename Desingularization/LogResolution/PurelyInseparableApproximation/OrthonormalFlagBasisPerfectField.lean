module

public import Desingularization.LogResolution.PurelyInseparableApproximation.IndependentSpanningFamily
public import Desingularization.LogResolution.UniformizationStates.BestApproximation

@[expose] public section

section OrthonormalFlag

universe u
namespace Desingularization.LogResolution.DeckTransformations.FrobeniusSpan

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] (K' P₀ : Subfield P)

def HasOrthonormalFlag {M : ℕ} (v : Fin M → P) : Prop :=
  ∃ A : Matrix (Fin M) (Fin M) P, (∀ a l, A a l ∈ K') ∧ (∀ a, A a a ∈ P₀ ∧ A a a ≠ 0) ∧
    (∀ a l, a < l → A a l = 0) ∧ (∀ a, ‖∑ l, A a l * v l‖ ≤ 1) ∧
    ∀ c : Fin M → P, (∀ a, c a ∈ K') → ∀ a, ‖c a‖ ≤ ‖∑ b, c b * ∑ l, A b l * v l‖

def LinearIndependentOver {M : ℕ} (v : Fin M → P) : Prop :=
  ∀ g : Fin M → P, (∀ i, g i ∈ K') → ∑ i, g i * v i = 0 → ∀ i, g i = 0

lemma exists_norm_sub_sum_le_of_sphericallyComplete (hsph : Desingularization.AbsorbingWords.SphericallyComplete K') {M : ℕ} (x : Fin M → P) (z : P) :
    ∃ c : Fin M → K', ∀ c' : Fin M → K', ‖z - ∑ i, (c i : P) * x i‖ ≤ ‖z - ∑ i, (c' i : P) * x i‖ := by
  obtain ⟨c, hc⟩ := Desingularization.LogResolution.AlgClosedValuedFields.BestApproximation.exists_forall_norm_sub_sum_smul_le K' hsph M (fun b => fun _ : Fin 1 => x b) (fun _ => z)
  refine ⟨c, fun c' => ?_⟩
  have e : ∀ c'' : Fin M → K', ((fun _ : Fin 1 => z) - ∑ i, (c'' i : P) • fun _ : Fin 1 => x i) =
      fun _ : Fin 1 => z - ∑ i, (c'' i : P) * x i := fun c'' => by
    funext t; simp [Finset.sum_apply]
  have := hc c'
  rwa [e, e, pi_norm_const, pi_norm_const] at this

lemma hasOrthonormalFlag_zero (v : Fin 0 → P) : HasOrthonormalFlag K' P₀ v :=
  ⟨0, fun a => Fin.elim0 a, fun a => Fin.elim0 a, fun a => Fin.elim0 a, fun a => Fin.elim0 a,
    fun _ _ a => Fin.elim0 a⟩

variable {K' P₀}

lemma hasOrthonormalFlag_succ_of_sphericallyComplete (hsph : Desingularization.AbsorbingWords.SphericallyComplete K') (hle : P₀ ≤ K')
    (honto : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ P₀, ‖x‖ = r) {M : ℕ} (v : Fin (M + 1) → P)
    (hind : LinearIndependentOver K' v) (hIH : HasOrthonormalFlag K' P₀ (fun i => v i.castSucc)) : HasOrthonormalFlag K' P₀ v := by
  classical
  obtain ⟨A, hAm, hAd, hAt, hAle, hAo⟩ := hIH
  set x : Fin M → P := fun b => ∑ l, A b l * v l.castSucc with hx
  set z := v (Fin.last M)
  obtain ⟨cs, hcs⟩ := exists_norm_sub_sum_le_of_sphericallyComplete K' hsph x z
  set d := ‖z - ∑ i, (cs i : P) * x i‖
  have hd : 0 < d := by
    refine lt_of_le_of_ne (norm_nonneg _) fun h0 => ?_
    have h0' : z - ∑ i, (cs i : P) * x i = 0 := norm_eq_zero.1 h0.symm
    have := hind (snoc (fun l => -∑ b, (cs b : P) * A b l) 1) (fun i => ?_) ?_ (Fin.last M)
    · simp at this
    · refine Fin.lastCases ?_ (fun l => ?_) i
      · rw [snoc_last]; exact K'.one_mem
      · rw [snoc_castSucc]
        exact K'.neg_mem (K'.sum_mem fun b _ => K'.mul_mem (cs b).2 (hAm b l))
    · rw [Fin.sum_univ_castSucc]
      simp only [snoc_castSucc, snoc_last, one_mul]
      rw [← h0']
      simp only [hx, Finset.mul_sum, neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
      rw [Finset.sum_comm]
      simp only [mul_assoc]
      abel
  obtain ⟨π, hπ, hπn⟩ := honto d⁻¹ (inv_nonneg.2 hd.le)
  have hπ0 : π ≠ 0 := fun h => by rw [h, norm_zero] at hπn; exact (inv_pos.2 hd).ne' hπn.symm
  set row : Fin M → P := fun l => -(π * ∑ b, (cs b : P) * A b l)
  set A' : Matrix (Fin (M + 1)) (Fin (M + 1)) P := snoc (fun a => snoc (A a) 0) (snoc row π)
  have hx'cs : ∀ a, ∑ l, A' a.castSucc l * v l = x a := fun a => by
    rw [Fin.sum_univ_castSucc]; simp [A', hx]
  have hx'last : ∑ l, A' (Fin.last M) l * v l = π * (z - ∑ i, (cs i : P) * x i) := by
    rw [Fin.sum_univ_castSucc]
    simp only [A', snoc_last, snoc_castSucc, row, hx, z, mul_sub, Finset.mul_sum, neg_mul, Finset.sum_neg_distrib,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc]
    abel
  have hnlast : ‖∑ l, A' (Fin.last M) l * v l‖ = 1 := by
    rw [hx'last, norm_mul, hπn, inv_mul_cancel₀ hd.ne']
  refine ⟨A', fun a l => ?_, fun a => ?_, fun a l hal => ?_, fun a => ?_, fun c hc a => ?_⟩
  · refine Fin.lastCases ?_ (fun a => ?_) a <;> refine Fin.lastCases ?_ (fun l => ?_) l
    · simp only [A', snoc_last]; exact hle hπ
    · simp only [A', snoc_last, snoc_castSucc, row]
      exact K'.neg_mem (K'.mul_mem (hle hπ) (K'.sum_mem fun b _ => K'.mul_mem (cs b).2 (hAm b l)))
    · simp only [A', snoc_last, snoc_castSucc]; exact K'.zero_mem
    · simp only [A', snoc_castSucc]; exact hAm a l
  · refine Fin.lastCases ?_ (fun a => ?_) a
    · simp only [A', snoc_last]; exact ⟨hπ, hπ0⟩
    · simp only [A', snoc_castSucc]; exact hAd a
  · revert hal
    refine Fin.lastCases ?_ (fun a => ?_) a <;> refine Fin.lastCases ?_ (fun l => ?_) l
    · intro h; exact absurd h (lt_irrefl _)
    · intro h; exact absurd h (not_lt.2 (Fin.le_last _))
    · intro _; simp [A']
    · intro h; simp only [A', snoc_castSucc]; exact hAt a l (Fin.castSucc_lt_castSucc_iff.1 h)
  · refine Fin.lastCases ?_ (fun a => ?_) a
    · rw [hnlast]
    · rw [hx'cs]; exact hAle a
  · set γ := c (Fin.last M)
    set c₀ : Fin M → P := fun b => c b.castSucc
    set tot := ∑ b, c b * ∑ l, A' b l * v l
    have htot : tot = ∑ b, c₀ b * x b + γ * (π * (z - ∑ i, (cs i : P) * x i)) := by
      simp only [tot]; rw [Fin.sum_univ_castSucc]; simp only [hx'cs, hx'last, c₀, γ]
    have hA : ‖γ‖ ≤ ‖tot‖ := by
      by_cases hγ : γ = 0
      · rw [hγ, norm_zero]; exact norm_nonneg _
      · have hmem : ∀ i, (cs i : P) - c₀ i / (γ * π) ∈ K' := fun i =>
          K'.sub_mem (cs i).2 (K'.div_mem (hc _) (K'.mul_mem (hc _) (hle hπ)))
        have hmin := hcs (fun i => ⟨_, hmem i⟩)
        have e : tot = (γ * π) * (z - ∑ i, ((cs i : P) - c₀ i / (γ * π)) * x i) := by
          rw [htot]
          simp only [sub_mul, Finset.sum_sub_distrib, mul_sub, Finset.mul_sum]
          have : ∀ i, γ * π * (c₀ i / (γ * π) * x i) = c₀ i * x i := fun i => by
            field_simp
          simp only [this]; ring
        rw [e, norm_mul, norm_mul, hπn]
        calc ‖γ‖ = ‖γ‖ * d⁻¹ * d := by field_simp
          _ ≤ ‖γ‖ * d⁻¹ * ‖z - ∑ i, ((cs i : P) - c₀ i / (γ * π)) * x i‖ := by gcongr
    refine Fin.lastCases ?_ (fun a => ?_) a
    · exact hA
    · have h1 := hAo c₀ (fun b => hc _) a
      have e : ∑ b, c₀ b * x b = tot + -(γ * (π * (z - ∑ i, (cs i : P) * x i))) := by rw [htot]; ring
      have h2 : ‖∑ b, c₀ b * x b‖ ≤ ‖tot‖ := by
        rw [e]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le le_rfl ?_)
        rw [norm_neg, norm_mul, ← hx'last, hnlast, mul_one]; exact hA
      exact h1.trans h2

theorem hasOrthonormalFlag_of_linearIndependentOver (hsph : Desingularization.AbsorbingWords.SphericallyComplete K') (hle : P₀ ≤ K')
    (honto : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ P₀, ‖x‖ = r) {M : ℕ} (v : Fin M → P) (hind : LinearIndependentOver K' v) :
    HasOrthonormalFlag K' P₀ v := by
  induction M with
  | zero => exact hasOrthonormalFlag_zero K' P₀ v
  | succ M ih =>
    refine hasOrthonormalFlag_succ_of_sphericallyComplete hsph hle honto v hind (ih _ fun g hg h0 i => ?_)
    have := hind (snoc g 0) (fun i => Fin.lastCases (by simpa using K'.zero_mem) (fun i => by simpa using hg i) i)
      (by rw [Fin.sum_univ_castSucc]; simpa using h0) i.castSucc
    simpa using this

end
end Desingularization.LogResolution.DeckTransformations.FrobeniusSpan

end OrthonormalFlag

section LinearIndependentSpanningExtension

universe u
namespace Desingularization.LogResolution.DeckTransformations.FrobeniusSpan

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] (K' : Subfield P) {K : Type*} (η : K → P)

theorem exists_extend_linearIndependentOver_spanning {r : ℕ} (h₀ : Fin r → K) (hind0 : LinearIndependentOver K' (fun i => η (h₀ i))) (S : Finset K) :
    ∃ (M : ℕ) (hr : r ≤ M) (h : Fin M → K), (∀ s, h (Fin.castLE hr s) = h₀ s) ∧
      LinearIndependentOver K' (fun i => η (h i)) ∧
      ∀ g ∈ S, ∃ c : Fin M → P, (∀ i, c i ∈ K') ∧ η g = ∑ i, c i * η (h i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨r, le_rfl, h₀, fun s => rfl, hind0, fun g hg => absurd hg (Finset.notMem_empty g)⟩
  | insert g S hgS ih =>
    obtain ⟨M, hr, h, hh, hind, hspan⟩ := ih
    by_cases hg : ∃ c : Fin M → P, (∀ i, c i ∈ K') ∧ η g = ∑ i, c i * η (h i)
    · refine ⟨M, hr, h, hh, hind, fun g' hg' => ?_⟩
      rcases Finset.mem_insert.1 hg' with rfl | hg'
      · exact hg
      · exact hspan g' hg'
    · push Not at hg
      refine ⟨M + 1, hr.trans (Nat.le_succ M), snoc h g, fun s => ?_,
        fun c hc h0 i => ?_, fun g' hg' => ?_⟩
      · have : (Fin.castLE (hr.trans (Nat.le_succ M)) s) = (Fin.castLE hr s).castSucc :=
          Fin.ext rfl
        rw [this, snoc_castSucc, hh]
      · have hl : c (Fin.last M) = 0 := by
          by_contra hl
          rw [Fin.sum_univ_castSucc] at h0
          simp only [snoc_castSucc, snoc_last] at h0
          refine hg (fun i => -(c i.castSucc / c (Fin.last M)))
            (fun i => K'.neg_mem (K'.div_mem (hc _) (hc _))) ?_
          simp only [neg_mul, Finset.sum_neg_distrib, div_mul_eq_mul_div, ← Finset.sum_div]
          rw [neg_div', eq_div_iff hl]
          linear_combination h0
        have h0' : ∑ i, c i.castSucc * η (h i) = 0 := by
          rw [Fin.sum_univ_castSucc] at h0
          simpa [hl] using h0
        refine Fin.lastCases hl (fun i => ?_) i
        exact hind (fun i => c i.castSucc) (fun i => hc _) h0' i
      · rcases Finset.mem_insert.1 hg' with rfl | hg'
        · refine ⟨snoc 0 1, fun i => Fin.lastCases (by simpa using K'.one_mem)
            (fun i => by simpa using K'.zero_mem) i, ?_⟩
          rw [Fin.sum_univ_castSucc]
          simp
        · obtain ⟨c, hc, hce⟩ := hspan g' hg'
          refine ⟨snoc c 0, fun i => Fin.lastCases (by simpa using K'.zero_mem)
            (fun i => by simpa using hc i) i, ?_⟩
          rw [Fin.sum_univ_castSucc]
          simp [hce]
end

end Desingularization.LogResolution.DeckTransformations.FrobeniusSpan

end LinearIndependentSpanningExtension

section OrthonormalFlagBasisPerfectField

universe u
namespace Desingularization.LogResolution.DeckTransformations
open Desingularization.LogResolution.DeckTransformations.FrobeniusSpan

theorem existsOrthonormalFlagBasis_of_perfectBaseField {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p] :
    ExistsOrthonormalFlagBasis k p := by
  intro K P _ _ _ _ _ η n n' j T _hbig r h₀ S hli
  have hind0 : LinearIndependentOver T.K' (fun i => η (h₀ i)) := by
    intro g hg h0 i
    have hzero := Fintype.linearIndependent_iff.1 hli (fun i => ⟨g i, hg i⟩) (by
      rw [← h0]; rfl) i
    simpa using congrArg Subtype.val hzero
  obtain ⟨M, hr, h, hh, hind, hspan⟩ := exists_extend_linearIndependentOver_spanning T.K' η h₀ hind0 S
  obtain ⟨A, hAm, hAd, hAt, hAle, hAo⟩ := hasOrthonormalFlag_of_linearIndependentOver T.sph T.le₁ T.P₀_onto (fun i => η (h i)) hind
  refine ⟨M, hr, h, A, ⟨hAm, hAd, hAt, hAle, hAo⟩, hh, fun g hg => ?_⟩
  obtain ⟨c, hc, hce⟩ := hspan g hg
  rw [Submodule.mem_span_range_iff_exists_fun]
  exact ⟨fun i => ⟨c i, hc i⟩, by rw [hce]; rfl⟩

end Desingularization.LogResolution.DeckTransformations

end OrthonormalFlagBasisPerfectField
