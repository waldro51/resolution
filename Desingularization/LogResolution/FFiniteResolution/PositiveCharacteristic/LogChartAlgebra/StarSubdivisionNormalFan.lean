import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.ConeTruncation

section ConeTruncationFaces

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.ConeTruncation

variable {r : ℕ} {ι : Type} [Fintype ι]
variable {Q : AddSubmonoid (Fin r → ℤ)} {G : Finset (Fin r → ℤ)} {φ : ι → ((Fin r → ℤ) →+ ℤ)}
  {W : (Fin r → ℤ) →+ ℤ} {N : ℕ} {Γ : Set (Fin r → ℤ)} {j : Fin r → ℤ}

lemma ConeTruncationData.weight_eq_zero_of_mem_face (h : ConeTruncationData Q G φ W N Γ j) (hWj : W j = N) {F : Set (Fin r → ℤ)}
    (hF : IsFace (saturationAdjoin Q Γ j) F) (hFQ : ∀ a ∈ Q, a ∈ F → a = 0) {f : Fin r → ℤ} (hf : f ∈ F) :
    W f = 0 := by
  have hfM := hF.1 hf
  have h0 := h.weight_nonneg_of_mem_saturationAdjoin hWj hfM
  have hN0 : (0 : ℤ) < N := by exact_mod_cast h.hN
  by_contra hne
  have h1 : 1 ≤ W f := by omega
  have hx : (N : ℤ) • f - j ∈ saturationAdjoin Q Γ j :=
    h.mem_saturationAdjoin_of_nonneg hWj (by rw [map_sub, map_zsmul, hWj, smul_eq_mul]; nlinarith)
      (fun i hi => by
        rw [map_sub, map_zsmul, hi, smul_eq_mul, sub_zero]
        exact mul_nonneg hN0.le (h.functional_nonneg_of_mem_saturationAdjoin hi hfM))
  have hjF : j ∈ F := hF.2.2.2 j (mem_saturationAdjoin_of_mem_closureAddTranslates (mem_closureAddTranslates_of_mem (h.hΓQ h.hj))) _ hx (by
    have : j + ((N : ℤ) • f - j) = N • f := by rw [natCast_zsmul]; abel
    rw [this]; exact nsmul_mem_of_isFace hF hf N)
  have := hFQ j (h.hΓQ h.hj) hjF
  rw [this, map_zero] at hWj; omega

lemma ConeTruncationData.exists_mem_functional_eq_zero_iff (h : ConeTruncationData Q G φ W N Γ j) {F : Set (Fin r → ℤ)} (hF : F ⊆ saturationAdjoin Q Γ j) :
    ∃ b ∈ Q, ∀ i, φ i b = 0 ↔ (φ i j = 0 ∧ ∀ a ∈ F, φ i a = 0) := by
  classical
  have hjQ := h.hΓQ h.hj
  have hb : ∀ i, ¬ (φ i j = 0 ∧ ∀ a ∈ F, φ i a = 0) → ∃ b, b ∈ Q ∧ 0 < φ i b ∧
      ∀ k, (φ k j = 0 ∧ ∀ a ∈ F, φ k a = 0) → φ k b = 0 := by
    intro i hi
    by_cases hij : φ i j = 0
    · have hi' : ∃ a ∈ F, φ i a ≠ 0 := by
        by_contra hc; push Not at hc; exact hi ⟨hij, hc⟩
      obtain ⟨f, hf, hfi⟩ := hi'
      obtain ⟨n, hn, m, hQm⟩ := exists_nsmul_add_nsmul_mem_of_mem_saturationAdjoin h.hΓQ (hF hf)
      refine ⟨_, hQm, ?_, fun k hk => by
        rw [map_add, map_nsmul, map_nsmul, hk.1, hk.2 f hf]; simp⟩
      have h1 := (h.hQ _).1 hQm i
      rw [map_add, map_nsmul, map_nsmul, hij, nsmul_zero, add_zero] at h1 ⊢
      rcases h1.lt_or_eq with h2 | h2
      · exact h2
      · exfalso; rw [eq_comm, smul_eq_zero] at h2
        rcases h2 with h2 | h2
        · omega
        · exact hfi h2
    · exact ⟨j, hjQ, lt_of_le_of_ne ((h.hQ j).1 hjQ i) (Ne.symm hij), fun k hk => hk.1⟩
  choose! bb hbQ hbpos hbz using hb
  refine ⟨∑ i ∈ Finset.univ.filter (fun i => ¬ (φ i j = 0 ∧ ∀ a ∈ F, φ i a = 0)), bb i,
    sum_mem fun i hi => hbQ i (Finset.mem_filter.mp hi).2, fun k => ?_⟩
  rw [map_sum]
  constructor
  · intro hsum; by_contra hk
    have hkT : k ∈ Finset.univ.filter (fun i => ¬ (φ i j = 0 ∧ ∀ a ∈ F, φ i a = 0)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩
    have := Finset.single_le_sum (f := fun i => φ k (bb i))
      (fun i hi => (h.hQ _).1 (hbQ i (Finset.mem_filter.mp hi).2) k) hkT
    have := hbpos k hk
    omega
  · intro hk; exact Finset.sum_eq_zero fun i hi => hbz i (Finset.mem_filter.mp hi).2 k hk

lemma ConeTruncationData.exists_weight_eq_zero_one_le_functional (h : ConeTruncationData Q G φ W N Γ j) (hWj : W j = N)
    (hfac : ∀ i, IsFacetFunctional (Q : Set (Fin r → ℤ)) (φ i)) :
    ∃ y : Fin r → ℤ, W y = 0 ∧ ∀ i, φ i j = 0 → 1 ≤ φ i y := by
  classical
  choose aa haQ ha1 using fun i => (hfac i).2.1
  have hint : ∀ k, 1 ≤ φ k (∑ i, aa i) := by
    intro k; rw [map_sum]
    have := Finset.single_le_sum (f := fun i => φ k (aa i)) (fun i _ => (h.hQ _).1 (haQ i) k)
      (Finset.mem_univ k)
    rw [ha1 k] at this; exact this
  refine ⟨(N : ℤ) • (∑ i, aa i) - W (∑ i, aa i) • j, ?_, fun i hi => ?_⟩
  · rw [map_sub, map_zsmul, map_zsmul, hWj, smul_eq_mul, smul_eq_mul]; ring
  · have hN1 : (1 : ℤ) ≤ N := by exact_mod_cast h.hN
    rw [map_sub, map_zsmul, map_zsmul, hi, smul_eq_mul, smul_eq_mul, mul_zero, sub_zero]
    nlinarith [hint i]

lemma ConeTruncationData.exists_add_zsmul_mem_saturationAdjoin (h : ConeTruncationData Q G φ W N Γ j) (hWj : W j = N) {y : Fin r → ℤ} (hy0 : W y = 0)
    (hy1 : ∀ i, φ i j = 0 → 1 ≤ φ i y) (x : Fin r → ℤ) (hx : 0 ≤ W x) :
    ∃ m : ℤ, x + m • y ∈ saturationAdjoin Q Γ j ∧ m • y ∈ saturationAdjoin Q Γ j ∧ W (x + m • y) = W x := by
  have hWm : ∀ m : ℤ, W (m • y) = 0 := fun m => by rw [map_zsmul, hy0, smul_zero]
  refine ⟨((∑ k, (φ k x).natAbs : ℕ) : ℤ), h.mem_saturationAdjoin_of_nonneg hWj ?_ ?_, h.mem_saturationAdjoin_of_nonneg hWj ?_ ?_, ?_⟩
  · rw [map_add, hWm, add_zero]; exact hx
  · intro i hi
    rw [map_add, map_zsmul, smul_eq_mul]
    have := neg_le_sum_natAbs (fun k => φ k x) i
    have := hy1 i hi
    nlinarith
  · rw [hWm]
  · intro i hi
    rw [map_zsmul, smul_eq_mul]
    exact mul_nonneg (by positivity) (by linarith [hy1 i hi])
  · rw [map_add, hWm, add_zero]

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.ConeTruncation

end ConeTruncationFaces

section PrimitiveFacetWeight

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.ConeTruncation

variable {r : ℕ} {ι : Type} [Fintype ι]
variable {Q : AddSubmonoid (Fin r → ℤ)} {G : Finset (Fin r → ℤ)} {φ : ι → ((Fin r → ℤ) →+ ℤ)}
  {W : (Fin r → ℤ) →+ ℤ} {N : ℕ} {Γ : Set (Fin r → ℤ)} {j : Fin r → ℤ}

lemma eq_one_of_mul_eq_one_of_nonneg {a m : ℤ} (hm : 0 ≤ m) (h : a * m = 1) : m = 1 := by
  exact Int.eq_one_of_dvd_one hm (Dvd.intro_left a h)

lemma ConeTruncationData.isFacetFunctional_primitiveWeight (h : ConeTruncationData Q G φ W N Γ j) (hWj : W j = N)
    (hfac : ∀ i, IsFacetFunctional (Q : Set (Fin r → ℤ)) (φ i)) {c : ℕ} (hc : 0 < c)
    {ψ₀ : (Fin r → ℤ) →+ ℤ} (hψ : ∀ a, (c : ℤ) * ψ₀ a = W a) {x₀ : Fin r → ℤ} (hx₀ : ψ₀ x₀ = 1) :
    IsFacetFunctional (saturationAdjoin Q Γ j) ψ₀ := by
  obtain ⟨y, hy0, hy1⟩ := h.exists_weight_eq_zero_one_le_functional hWj hfac
  have hc0 : (0 : ℤ) < c := by exact_mod_cast hc
  have hcan : ∀ p q : ℤ, (c : ℤ) * p = (c : ℤ) * q → p = q := fun p q hpq =>
    mul_left_cancel₀ hc0.ne' hpq
  refine ⟨fun a ha => ?_, ?_, fun b hb => ?_⟩
  · have := h.weight_nonneg_of_mem_saturationAdjoin hWj ha
    rw [← hψ] at this; exact (mul_nonneg_iff_of_pos_left hc0).mp this
  · have hWx : W x₀ = c := by rw [← hψ, hx₀, mul_one]
    obtain ⟨m, hM, -, hWm⟩ := h.exists_add_zsmul_mem_saturationAdjoin hWj hy0 hy1 x₀ (by rw [hWx]; exact hc0.le)
    refine ⟨_, hM, hcan _ _ ?_⟩
    rw [hψ, hWm, hWx, mul_one]
  · have hWb : W b = 0 := by rw [← hψ, hb, mul_zero]
    obtain ⟨m, hM, hM2, hWm⟩ := h.exists_add_zsmul_mem_saturationAdjoin hWj hy0 hy1 b (by rw [hWb])
    refine ⟨_, hM, _, hM2, hcan _ _ ?_, hcan _ _ ?_, by abel⟩
    · rw [hψ, hWm, hWb, mul_zero]
    · rw [hψ, map_zsmul, hy0, smul_zero, mul_zero]

lemma ConeTruncationData.eq_or_eq_functional_of_isFacetFunctional (hFk : FarkasLemma) (h : ConeTruncationData Q G φ W N Γ j) (hWj : W j = N)
    (hfac : ∀ i, IsFacetFunctional (Q : Set (Fin r → ℤ)) (φ i)) {c : ℕ} (hc : 0 < c)
    {ψ₀ : (Fin r → ℤ) →+ ℤ} (hψ : ∀ a, (c : ℤ) * ψ₀ a = W a) {x₀ : Fin r → ℤ} (hx₀ : ψ₀ x₀ = 1)
    {ψ : (Fin r → ℤ) →+ ℤ} (hψf : IsFacetFunctional (saturationAdjoin Q Γ j) ψ) :
    ψ = ψ₀ ∨ ∃ i, φ i j = 0 ∧ ψ = φ i := by
  obtain ⟨hψ0, ⟨a₁, ha₁M, ha₁⟩, hker⟩ := hψf
  have hjQ := h.hΓQ h.hj
  have hjM : j ∈ saturationAdjoin Q Γ j := mem_saturationAdjoin_of_mem_closureAddTranslates (mem_closureAddTranslates_of_mem hjQ)
  have hNq : (0 : ℚ) < N := by exact_mod_cast h.hN
  obtain ⟨t, ht⟩ : ∃ t : ℚ, t = (ψ j : ℚ) / N := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := by rw [ht]; exact div_nonneg (by exact_mod_cast hψ0 j hjM) hNq.le
  let u : (Fin r → ℤ) →+ ℚ := AddMonoidHom.mk' (fun x => (ψ x : ℚ) - t * (W x : ℚ))
    (by intro a b; simp only [map_add]; push_cast; ring)
  have hu : ∀ x, (∀ i, 0 ≤ φ i x) → 0 ≤ u x := by
    intro x hx
    have hxQ : x ∈ Q := (h.hQ x).2 hx
    have h1 := hψ0 _ (mem_saturationAdjoin_of_mem_closureAddTranslates (h.smul_sub_weight_smul_mem_closureAddTranslates hxQ))
    rw [map_sub, map_zsmul, map_zsmul, smul_eq_mul, smul_eq_mul] at h1
    have hq : (0 : ℚ) ≤ N * ψ x - W x * ψ j := by exact_mod_cast h1
    show 0 ≤ (ψ x : ℚ) - t * W x
    have : (ψ x : ℚ) - t * W x = (N * ψ x - W x * ψ j) / N := by rw [ht]; field_simp
    rw [this]; exact div_nonneg hq hNq.le
  obtain ⟨cc, hcc0, hcc⟩ := exists_nonneg_sum_eq_of_farkasLemma hFk φ u hu
  have hdec : ∀ x, (ψ x : ℚ) = t * W x + ∑ i, cc i * φ i x := by
    intro x; have := hcc x; simp only [u, AddMonoidHom.mk'_apply] at this; linarith
  have hφj : ∀ i, (0 : ℚ) ≤ φ i j := fun i => by exact_mod_cast (h.hQ j).1 hjQ i
  have hsumj : ∑ i, cc i * (φ i j : ℚ) = 0 := by
    have h1 := hdec j
    have h2 : t * (W j : ℚ) = ψ j := by rw [ht, hWj]; push_cast; field_simp
    linarith
  have htermj : ∀ i, cc i * (φ i j : ℚ) = 0 := fun i =>
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (hcc0 i) (hφj i))).mp hsumj i
      (Finset.mem_univ i)
  have hφj0 : ∀ i, cc i ≠ 0 → φ i j = 0 := fun i hi => by
    have := htermj i; rcases mul_eq_zero.mp this with h1 | h1
    · exact absurd h1 hi
    · exact_mod_cast h1
  have hnn : ∀ i, ∀ x ∈ saturationAdjoin Q Γ j, 0 ≤ cc i * (φ i x : ℚ) := fun i x hx => by
    by_cases hi : cc i = 0
    · rw [hi, zero_mul]
    · exact mul_nonneg (hcc0 i) (by exact_mod_cast h.functional_nonneg_of_mem_saturationAdjoin (hφj0 i hi) hx)
  have hnW : ∀ x ∈ saturationAdjoin Q Γ j, 0 ≤ t * (W x : ℚ) := fun x hx =>
    mul_nonneg ht0 (by exact_mod_cast h.weight_nonneg_of_mem_saturationAdjoin hWj hx)
  have hK : ∀ x ∈ saturationAdjoin Q Γ j, ψ x = 0 → t * (W x : ℚ) = 0 ∧ ∀ i, cc i * (φ i x : ℚ) = 0 := by
    intro x hx hψx
    have h1 := hdec x
    rw [hψx, Int.cast_zero] at h1
    have hs : 0 ≤ ∑ i, cc i * (φ i x : ℚ) := Finset.sum_nonneg fun i _ => hnn i x hx
    have hW0 := hnW x hx
    have hs0 : ∑ i, cc i * (φ i x : ℚ) = 0 := by linarith
    exact ⟨by linarith, fun i => (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hnn i x hx)).mp hs0 i
      (Finset.mem_univ i)⟩
  have hK' : ∀ b, ψ b = 0 → t * (W b : ℚ) = 0 ∧ ∀ i, cc i * (φ i b : ℚ) = 0 := by
    intro b hb
    obtain ⟨p, hp, q, hq, hp0, hq0, rfl⟩ := hker b hb
    obtain ⟨h1, h2⟩ := hK p hp hp0
    obtain ⟨h3, h4⟩ := hK q hq hq0
    refine ⟨by rw [map_sub]; push_cast; linarith, fun i => ?_⟩
    rw [map_sub]; push_cast; linarith [h2 i, h4 i]
  have hprop : ∀ x, t * (W x : ℚ) = ψ x * (t * W a₁) ∧ ∀ i, cc i * (φ i x : ℚ) = ψ x * (cc i * φ i a₁) := by
    intro x
    obtain ⟨h1, h2⟩ := hK' (x - ψ x • a₁) (by rw [map_sub, map_zsmul, ha₁, smul_eq_mul, mul_one, sub_self])
    refine ⟨?_, fun i => ?_⟩
    · rw [map_sub, map_zsmul, smul_eq_mul] at h1; push_cast at h1; linarith
    · have := h2 i; rw [map_sub, map_zsmul, smul_eq_mul] at this; push_cast at this; linarith
  by_cases htz : t = 0
  · right
    have h1 := hdec a₁
    rw [ha₁, htz, zero_mul, zero_add, Int.cast_one] at h1
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h1 ▸ one_ne_zero : ∑ i, cc i * (φ i a₁ : ℚ) ≠ 0)
    have hci : cc i ≠ 0 := fun h0 => hi (by rw [h0, zero_mul])
    have hij := hφj0 i hci
    have hlin : ∀ x, φ i x = ψ x * φ i a₁ := by
      intro x
      have := (hprop x).2 i
      have : (φ i x : ℚ) = ψ x * φ i a₁ := by
        apply mul_left_cancel₀ hci; rw [this]; ring
      exact_mod_cast this
    obtain ⟨bi, hbiQ, hbi⟩ := (hfac i).2.1
    have hm := eq_one_of_mul_eq_one_of_nonneg (h.functional_nonneg_of_mem_saturationAdjoin hij ha₁M) (by rw [← hlin, hbi])
    refine ⟨i, hij, AddMonoidHom.ext fun x => ?_⟩
    rw [hlin x, hm, mul_one]
  · left
    have hlin : ∀ x, W x = ψ x * W a₁ := by
      intro x
      have := (hprop x).1
      have : (W x : ℚ) = ψ x * W a₁ := by
        apply mul_left_cancel₀ htz; rw [this]; ring
      exact_mod_cast this
    have hc0 : (0 : ℤ) < c := by exact_mod_cast hc
    have hm0 : 0 ≤ ψ₀ a₁ := by
      have := h.weight_nonneg_of_mem_saturationAdjoin hWj ha₁M
      rw [← hψ] at this; exact (mul_nonneg_iff_of_pos_left hc0).mp this
    have hlin0 : ∀ x, ψ₀ x = ψ x * ψ₀ a₁ := by
      intro x
      apply mul_left_cancel₀ hc0.ne'
      rw [hψ, hlin, ← hψ]; ring
    have hm := eq_one_of_mul_eq_one_of_nonneg hm0 (by rw [← hlin0, hx₀])
    exact AddMonoidHom.ext fun x => by rw [hlin0 x, hm, mul_one]

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.ConeTruncation

end PrimitiveFacetWeight

section TruncationVertices

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.ConeTruncation

variable {r : ℕ} {ι : Type} [Fintype ι]

noncomputable def intWeightAddHom (φ : ι → ((Fin r → ℤ) →+ ℤ)) (w : ι → ℚ)
    (hZ : ∀ a, ∃ z : ℤ, ∑ i, w i * (φ i a : ℚ) = z) : (Fin r → ℤ) →+ ℤ where
  toFun a := Classical.choose (hZ a)
  map_zero' := by
    show Classical.choose (hZ 0) = 0
    have h := Classical.choose_spec (hZ 0)
    have h0 : ∑ i, w i * (φ i 0 : ℚ) = 0 := by simp
    have h1 : ((Classical.choose (hZ 0) : ℤ) : ℚ) = 0 := h.symm.trans h0
    exact_mod_cast h1
  map_add' a b := by
    have h1 := Classical.choose_spec (hZ (a + b))
    have h2 := Classical.choose_spec (hZ a)
    have h3 := Classical.choose_spec (hZ b)
    have : ((Classical.choose (hZ (a + b)) : ℤ) : ℚ) = Classical.choose (hZ a) + Classical.choose (hZ b) := by
      rw [← h1, ← h2, ← h3]; simp [mul_add, Finset.sum_add_distrib]
    exact_mod_cast this

lemma intCast_intWeightAddHom_apply (φ : ι → ((Fin r → ℤ) →+ ℤ)) (w : ι → ℚ)
    (hZ : ∀ a, ∃ z : ℤ, ∑ i, w i * (φ i a : ℚ) = z) (a : Fin r → ℤ) :
    ((intWeightAddHom φ w hZ a : ℤ) : ℚ) = ∑ i, w i * (φ i a : ℚ) := (Classical.choose_spec (hZ a)).symm

lemma exists_primitive_divisor_of_pos (W : (Fin r → ℤ) →+ ℤ) (x : Fin r → ℤ) (hx : 0 < W x) :
    ∃ c : ℕ, 0 < c ∧ ∃ ψ₀ : (Fin r → ℤ) →+ ℤ, (∀ a, (c : ℤ) * ψ₀ a = W a) ∧ ∃ x₀, ψ₀ x₀ = 1 := by
  classical
  have hex : ∃ n : ℕ, 0 < n ∧ ∃ y, W y = n := ⟨(W x).toNat, by omega, x, by omega⟩
  obtain ⟨c, hcdef⟩ : ∃ c, c = Nat.find hex := ⟨_, rfl⟩
  obtain ⟨hc, y₀, hy₀⟩ := hcdef ▸ Nat.find_spec hex
  have hdvd : ∀ a, (c : ℤ) ∣ W a := by
    intro a
    have hmod := Int.emod_nonneg (W a) (by omega : (c : ℤ) ≠ 0)
    have hlt := Int.emod_lt_of_pos (W a) (by omega : (0 : ℤ) < c)
    have hval : W (a - (W a / c) • y₀) = W a % c := by
      rw [map_sub, map_zsmul, hy₀, smul_eq_mul, Int.emod_def]; ring
    by_contra hnd
    have hpos : 0 < W a % c := lt_of_le_of_ne hmod (fun h => hnd (Int.dvd_of_emod_eq_zero h.symm))
    have hmin := Nat.find_min hex (m := (W a % c).toNat) (by rw [← hcdef]; omega)
    exact hmin ⟨by omega, _, by rw [hval]; omega⟩
  refine ⟨c, hc, AddMonoidHom.mk' (fun a => W a / c)
    (fun a b => by simp only [map_add]; exact Int.add_ediv_of_dvd_left (hdvd a)),
    fun a => Int.mul_ediv_cancel' (hdvd a), y₀, ?_⟩
  show W y₀ / c = 1
  rw [hy₀]; exact Int.ediv_self (by omega)

def truncationVertices (Q : AddSubmonoid (Fin r → ℤ)) (G : Finset (Fin r → ℤ)) (W : (Fin r → ℤ) →+ ℤ) (N : ℕ) :
    Set (Fin r → ℤ) :=
  ((fun l => ((N : ℤ) / W l) • l) '' {l | l ∈ G ∧ 0 < W l}) ∪
    {g | g ∈ Q ∧ (N : ℤ) ≤ W g ∧ ∃ f : (Fin r → ℤ) → ℕ, (∀ x, f x ≤ N) ∧ g = ∑ a ∈ G, f a • a}

lemma truncationVertices_finite (Q : AddSubmonoid (Fin r → ℤ)) (G : Finset (Fin r → ℤ)) (W : (Fin r → ℤ) →+ ℤ) (N : ℕ) :
    (truncationVertices Q G W N).Finite := by
  refine Set.Finite.union (Set.Finite.image _ (G.finite_toSet.subset fun l hl => hl.1)) ?_
  refine (Set.finite_range (fun h : G → Fin (N + 1) => ∑ a : G, ((h a : ℕ)) • (a : Fin r → ℤ))).subset ?_
  rintro g ⟨-, -, f, hf, rfl⟩
  refine ⟨fun a => ⟨f a, Nat.lt_succ_of_le (hf a)⟩, ?_⟩
  exact Finset.sum_coe_sort G (fun a => f a • a)

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.ConeTruncation

end TruncationVertices

section TruncationVerticesGenerate

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.ConeTruncation

variable {r : ℕ} {ι : Type} [Fintype ι]
variable {Q : AddSubmonoid (Fin r → ℤ)} {G : Finset (Fin r → ℤ)} {φ : ι → ((Fin r → ℤ) →+ ℤ)}
  {W : (Fin r → ℤ) →+ ℤ} {N : ℕ}

lemma mem_of_mem_generators (hG : AddSubmonoid.closure (G : Set (Fin r → ℤ)) = Q) {l : Fin r → ℤ} (hl : l ∈ G) : l ∈ Q :=
  hG ▸ AddSubmonoid.subset_closure (Finset.mem_coe.mpr hl)

lemma coneTruncationData_truncationVertices (hG : AddSubmonoid.closure (G : Set (Fin r → ℤ)) = Q) (hQ : ∀ a, a ∈ Q ↔ ∀ i, 0 ≤ φ i a)
    (hW : ∀ a ∈ Q, 0 ≤ W a) (hN : 0 < N) (hdiv : ∀ l ∈ G, 0 < W l → W l ∣ (N : ℤ)) {j : Fin r → ℤ}
    (hj : j ∈ truncationVertices Q G W N) : ConeTruncationData Q G φ W N (truncationVertices Q G W N) j := by
  refine ⟨hG, hQ, hW, hN, ?_, ?_, ?_, hj⟩
  · rintro g (⟨l, ⟨hlG, hlpos⟩, rfl⟩ | hg)
    · exact zsmul_mem_of_nonneg (Int.ediv_nonneg (Nat.cast_nonneg _) hlpos.le) (mem_of_mem_generators hG hlG)
    · exact hg.1
  · rintro g (⟨l, ⟨hlG, hlpos⟩, rfl⟩ | hg)
    · rw [map_zsmul, smul_eq_mul, Int.ediv_mul_cancel (hdiv l hlG hlpos)]
    · exact hg.2.1
  · intro l hl hpos
    exact ⟨_, Or.inl ⟨l, ⟨hl, hpos⟩, rfl⟩, by rw [smul_smul, Int.mul_ediv_cancel' (hdiv l hl hpos)]⟩

lemma exists_mem_truncationVertices_sub_mem (hG : AddSubmonoid.closure (G : Set (Fin r → ℤ)) = Q) (hW : ∀ a ∈ Q, 0 ≤ W a)
    {a : Fin r → ℤ} (ha : a ∈ Q) (haN : (N : ℤ) ≤ W a) : ∃ g ∈ truncationVertices Q G W N, a - g ∈ Q := by
  classical
  rw [← hG] at ha
  obtain ⟨f, -, hf⟩ := AddSubmonoid.mem_closure_finset.mp ha
  obtain ⟨g, hgdef⟩ : ∃ g, g = ∑ x ∈ G, min (f x) N • x := ⟨_, rfl⟩
  have hsplit : a = g + ∑ x ∈ G, (f x - min (f x) N) • x := by
    rw [← hf, hgdef, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← add_smul, Nat.add_sub_cancel' (min_le_left _ _)]
  have hgQ : g ∈ Q := by
    rw [hgdef]; exact sum_mem fun x hx => AddSubmonoid.nsmul_mem _ (mem_of_mem_generators hG hx) _
  have hWg : (N : ℤ) ≤ W g := by
    have hWgs : W g = ∑ x ∈ G, ((min (f x) N : ℕ) : ℤ) * W x := by
      rw [hgdef, map_sum]; exact Finset.sum_congr rfl fun x _ => by rw [map_nsmul, nsmul_eq_mul]
    have hWa : W a = ∑ x ∈ G, ((f x : ℕ) : ℤ) * W x := by
      rw [← hf, map_sum]; exact Finset.sum_congr rfl fun x _ => by rw [map_nsmul, nsmul_eq_mul]
    by_cases hbig : ∃ l ∈ G, 0 < W l ∧ N < f l
    · obtain ⟨l, hl, hWl, hfl⟩ := hbig
      have := Finset.single_le_sum (f := fun x => ((min (f x) N : ℕ) : ℤ) * W x)
        (fun x hx => mul_nonneg (by positivity) (hW x (mem_of_mem_generators hG hx))) hl
      rw [hWgs]; rw [min_eq_right hfl.le] at this; nlinarith
    · push Not at hbig
      rw [hWgs]; rw [hWa] at haN
      have : ∑ x ∈ G, ((min (f x) N : ℕ) : ℤ) * W x = ∑ x ∈ G, ((f x : ℕ) : ℤ) * W x := by
        refine Finset.sum_congr rfl fun x hx => ?_
        rcases (hW x (mem_of_mem_generators hG hx)).lt_or_eq with hpos | h0
        · rw [min_eq_left (hbig x hx hpos)]
        · rw [← h0, mul_zero, mul_zero]
      rw [this]; exact haN
  refine ⟨g, Or.inr ⟨hgQ, hWg, fun x => min (f x) N, fun x => min_le_right _ _, hgdef⟩, ?_⟩
  rw [hsplit, add_sub_cancel_left]
  exact sum_mem fun x hx => AddSubmonoid.nsmul_mem _ (mem_of_mem_generators hG hx) _

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.ConeTruncation

end TruncationVerticesGenerate

section StarSubdivisionNormalFan

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels

open Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.ConeTruncation in
theorem starSubdivisionNormalFan_of_farkasLemma (hFk : FarkasLemma) : StarSubdivisionNormalFan := by
  intro r Q ι _ φ w hFG hQ _ _ hfac hw hsupp _ hZ
  classical
  obtain ⟨W, hWdef⟩ : ∃ W, W = intWeightAddHom φ w hZ := ⟨_, rfl⟩
  have hWs : ∀ a, (W a : ℚ) = ∑ i, w i * (φ i a : ℚ) := fun a => by
    rw [hWdef]; exact intCast_intWeightAddHom_apply φ w hZ a
  have hW : ∀ a ∈ Q, 0 ≤ W a := by
    intro a ha
    have : (0 : ℚ) ≤ W a := by
      rw [hWs]
      exact Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (by exact_mod_cast (hQ a).1 ha i)
    exact_mod_cast this
  obtain ⟨i₀, hi₀⟩ : ∃ i, 0 < w i :=
    Set.nonempty_of_ncard_ne_zero (s := {i | 0 < w i}) (by omega)
  obtain ⟨x, hxQ, hx1⟩ := (hfac i₀).2.1
  have hWx : 0 < W x := by
    have h1 : w i₀ * (φ i₀ x : ℚ) ≤ ∑ i, w i * (φ i x : ℚ) :=
      Finset.single_le_sum (f := fun i => w i * (φ i x : ℚ))
        (fun i _ => mul_nonneg (hw i) (by exact_mod_cast (hQ x).1 hxQ i)) (Finset.mem_univ i₀)
    rw [hx1, ← hWs] at h1
    have : (0 : ℚ) < W x := by push_cast at h1; linarith
    exact_mod_cast this
  obtain ⟨c, hc, ψ₀, hψ, x₀, hx₀⟩ := exists_primitive_divisor_of_pos W x hWx
  obtain ⟨G, hG⟩ := hFG
  refine ⟨∏ l ∈ G, max (W l).toNat 1, Finset.prod_pos fun l _ => by omega, c, hc, ψ₀,
    fun a => by rw [← hWs, ← hψ]; push_cast; ring, ?_⟩
  intro N hN hN₀
  have hdiv : ∀ l ∈ G, 0 < W l → W l ∣ (N : ℤ) := by
    intro l hl hpos
    have h1 : max (W l).toNat 1 ∣ N := (Finset.dvd_prod_of_mem _ hl).trans hN₀
    rw [max_eq_left (by omega)] at h1
    have h2 : ((W l).toNat : ℤ) ∣ (N : ℤ) := by exact_mod_cast h1
    rwa [Int.toNat_of_nonneg hpos.le] at h2
  refine ⟨truncationVertices Q G W N, truncationVertices_finite Q G W N, fun g hg => ?_, fun a ha haN => ?_, ?_⟩
  · have h := coneTruncationData_truncationVertices (φ := φ) hG hQ hW hN hdiv hg
    refine ⟨h.hΓQ hg, ?_⟩
    rw [← hWs]; exact_mod_cast h.hΓN g hg
  · refine exists_mem_truncationVertices_sub_mem hG hW ha ?_
    rw [← hWs] at haN; exact_mod_cast haN
  · intro j hj F hF hFQ
    have h := coneTruncationData_truncationVertices (φ := φ) hG hQ hW hN hdiv hj
    have hWj := h.weight_eq_of_isFace hF hFQ
    obtain ⟨b, hbQ, hb⟩ := h.exists_mem_functional_eq_zero_iff hF.1
    have hM : ∀ {a}, a ∈ Q → a ∈ saturationAdjoin Q (truncationVertices Q G W N) j := fun ha => mem_saturationAdjoin_of_mem_closureAddTranslates (mem_closureAddTranslates_of_mem ha)
    have hnot : ¬ {i | 0 < w i} ⊆ {i | φ i j = 0 ∧ ∀ a ∈ F, φ i a = 0} := by
      intro hsub
      have h0 : (W j : ℚ) = 0 := by
        rw [hWs]; refine Finset.sum_eq_zero fun i _ => ?_
        rcases (hw i).lt_or_eq with hpos | h0
        · rw [(hsub hpos).1]; simp
        · rw [← h0, zero_mul]
      have hN0 : (0 : ℤ) < N := by exact_mod_cast hN
      have : W j = 0 := by exact_mod_cast h0
      omega
    have hbpos : 0 < ψ₀ b := by
      obtain ⟨i, hi, hiS⟩ := Set.not_subset.mp hnot
      have hφb : 0 < φ i b :=
        lt_of_le_of_ne ((hQ b).1 hbQ i) (fun h0 => hiS ((hb i).1 h0.symm))
      have h1 : w i * (φ i b : ℚ) ≤ ∑ k, w k * (φ k b : ℚ) :=
        Finset.single_le_sum (f := fun k => w k * (φ k b : ℚ))
          (fun k _ => mul_nonneg (hw k) (by exact_mod_cast (hQ b).1 hbQ k)) (Finset.mem_univ i)
      rw [← hWs, ← hψ] at h1
      have h2 : (0 : ℚ) < w i * φ i b := mul_pos hi (by exact_mod_cast hφb)
      have h3 : (0 : ℤ) < c * ψ₀ b := by
        have : (0 : ℚ) < ((c * ψ₀ b : ℤ) : ℚ) := by linarith
        exact_mod_cast this
      by_contra hn; push Not at hn
      have : (c : ℤ) * ψ₀ b ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hn
      omega
    have hfacS : ∀ i, (φ i j = 0 ∧ ∀ a ∈ F, φ i a = 0) →
        IsFacetFunctional (saturationAdjoin Q (truncationVertices Q G W N) j) (φ i) := by
      intro i hi
      obtain ⟨-, ⟨a, haQ, ha1⟩, hk⟩ := hfac i
      refine ⟨fun y hy => h.functional_nonneg_of_mem_saturationAdjoin hi.1 hy, ⟨a, hM haQ, ha1⟩, fun b' hb' => ?_⟩
      obtain ⟨a₁, h1, a₂, h2, e1, e2, e3⟩ := hk b' hb'
      exact ⟨a₁, hM h1, a₂, hM h2, e1, e2, e3⟩
    refine ⟨{i | φ i j = 0 ∧ ∀ a ∈ F, φ i a = 0}, hnot, ⟨b, hbQ, hb⟩, fun i hi => hi.1,
      ⟨b, hM hbQ, fun i hi => (hb i).2 hi, hbpos⟩, h.isFacetFunctional_primitiveWeight hWj hfac hc hψ hx₀, fun a ha => ?_,
      fun i hi => ⟨hfacS i hi, hi.2⟩, fun ψ hψf hψF => ?_, fun ψ hψf hψS => ?_⟩
    · have := h.weight_eq_zero_of_mem_face hWj hF hFQ ha
      rw [← hψ] at this
      exact (mul_eq_zero.mp this).resolve_left (by exact_mod_cast hc.ne')
    · rcases h.eq_or_eq_functional_of_isFacetFunctional hFk hWj hfac hc hψ hx₀ hψf with h1 | ⟨i, hij, rfl⟩
      · exact Or.inl h1
      · exact Or.inr ⟨i, ⟨hij, hψF⟩, rfl⟩
    · rcases h.eq_or_eq_functional_of_isFacetFunctional hFk hWj hfac hc hψ hx₀ hψf with rfl | ⟨i, hij, rfl⟩
      · exfalso
        have := hψS b (hM hbQ) (fun i hi => (hb i).2 hi)
        omega
      · exact ⟨i, ⟨hij, fun a ha => hψS a (hF.1 ha) (fun k hk => hk.2 a ha)⟩, rfl⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels

end StarSubdivisionNormalFan
