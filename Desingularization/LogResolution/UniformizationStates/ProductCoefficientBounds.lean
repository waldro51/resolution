import Desingularization.LogResolution.UniformizationStates.TensorSpectrumConditions
import Desingularization.LogResolution.UniformizationStates.TensorSpectrumConnectedTower
import Desingularization.LogResolution.UniformizationStates.IsometricAmalgamation

section GeneratorTensorMatrix

open scoped TensorProduct
open Polynomial

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.FiberPoints

section
variable {C B K N' : Type u} [Field C] [Field B] [Field K] [Field N'] [Algebra C B] [Algebra C K]
  [Algebra B K] [IsScalarTower C B K] [Algebra C N']

variable (C N') in
noncomputable abbrev tensorInclusion : B ⊗[C] N' →ₐ[C] K ⊗[C] N' :=
  Algebra.TensorProduct.map (IsScalarTower.toAlgHom C B K) (AlgHom.id C N')

variable (C N') in
noncomputable abbrev generatorTensor (pb : PowerBasis B K) : K ⊗[C] N' := pb.gen ⊗ₜ (1 : N')

theorem exists_eq_sum_mul_generatorTensor_pow (pb : PowerBasis B K) (t : K ⊗[C] N') :
    ∃ a : Fin pb.dim → B ⊗[C] N', t = ∑ k, tensorInclusion C N' (a k) * generatorTensor C N' pb ^ (k : ℕ) := by
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, by simp⟩
  | tmul u m =>
    refine ⟨fun k => pb.basis.repr u k ⊗ₜ m, ?_⟩
    conv_lhs => rw [← pb.basis.sum_repr u]
    rw [TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [PowerBasis.coe_basis, Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_mul_tmul,
      Algebra.smul_def]
  | add s t hs ht =>
    obtain ⟨a, rfl⟩ := hs
    obtain ⟨b, rfl⟩ := ht
    exact ⟨a + b, by simp [add_mul, Finset.sum_add_distrib]⟩

noncomputable def mulMatrix (pb : PowerBasis B K) (h : K ⊗[C] N') :
    Matrix (Fin pb.dim) (Fin pb.dim) (B ⊗[C] N') :=
  fun k i => Classical.choose (exists_eq_sum_mul_generatorTensor_pow pb (h * generatorTensor C N' pb ^ (i : ℕ))) k

theorem mul_generatorTensor_pow_eq_sum_mulMatrix (pb : PowerBasis B K) (h : K ⊗[C] N') (i : Fin pb.dim) :
    h * generatorTensor C N' pb ^ (i : ℕ) = ∑ k, tensorInclusion C N' (mulMatrix pb h k i) * generatorTensor C N' pb ^ (k : ℕ) :=
  Classical.choose_spec (exists_eq_sum_mul_generatorTensor_pow pb (h * generatorTensor C N' pb ^ (i : ℕ)))

theorem charpoly_map_mulMatrix_eq_prod {Ω : Type u} [Field Ω] (pb : PowerBasis B K) (h : K ⊗[C] N')
    (ψ : B ⊗[C] N' →+* Ω) (ρ : Fin pb.dim → Ω) (hρ : Function.Injective ρ)
    (φ : Fin pb.dim → (K ⊗[C] N' →+* Ω)) (hφι : ∀ j r, φ j (tensorInclusion C N' r) = ψ r)
    (hφΘ : ∀ j, φ j (generatorTensor C N' pb) = ρ j) :
    (mulMatrix pb h).charpoly.map ψ = ∏ j, (X - Polynomial.C (φ j h)) := by
  set V := Matrix.vandermonde ρ
  have hV : IsUnit V.det := (Matrix.det_vandermonde_ne_zero_iff.mpr hρ).isUnit
  have key : V * (mulMatrix pb h).map ψ = Matrix.diagonal (fun j => φ j h) * V := by
    ext j i
    rw [Matrix.diagonal_mul]
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.vandermonde_apply, V]
    have := congrArg (φ j) (mul_generatorTensor_pow_eq_sum_mulMatrix pb h i)
    simp only [map_mul, map_sum, map_pow, hφι, hφΘ] at this
    rw [this]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  have e : (mulMatrix pb h).map ψ = V⁻¹ * (Matrix.diagonal (fun j => φ j h) * V) := by
    rw [← key, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hV, Matrix.one_mul]
  rw [← Matrix.charpoly_map, e, Matrix.charpoly_mul_comm, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hV,
    Matrix.mul_one, Matrix.charpoly_diagonal]

end
end Desingularization.LogResolution.AlgClosedValuedFields.FiberPoints

end GeneratorTensorMatrix

section ProductCoefficientBounds

open Polynomial

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.FiberPoints

section
open Finset

variable {Ω : Type*} [NormedField Ω] [IsUltrametricDist Ω] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem prod_lt_pow_card {s : Finset ι} (hs : s.Nonempty) {f : ι → ℝ} {δ : ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i ∧ f i < δ) : ∏ i ∈ s, f i < δ ^ s.card := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using (hf a (by simp)).2
  | cons a t ha ht ih =>
    rw [prod_cons, card_cons, pow_succ']
    have ha' := hf a (mem_cons_self a t)
    have hrest := ih fun i hi => hf i (mem_cons_of_mem hi)
    have hδ : 0 < δ := lt_of_le_of_lt ha'.1 ha'.2
    calc f a * ∏ i ∈ t, f i ≤ f a * δ ^ t.card := mul_le_mul_of_nonneg_left hrest.le ha'.1
      _ < δ * δ ^ t.card := mul_lt_mul_of_pos_right ha'.2 (pow_pos hδ _)

theorem coeff_prod_X_add_C_eq_sum_powersetCard (s : ι → Ω) {k : ℕ} (hk : k ≤ Fintype.card ι) :
    (∏ i, (X + Polynomial.C (s i))).coeff k =
      ∑ t ∈ (univ : Finset ι).powersetCard (Fintype.card ι - k), ∏ i ∈ t, s i := by
  rw [Finset.prod_X_add_C_coeff _ _ (by simpa using hk), card_univ]

theorem norm_coeff_zero_prod_X_add_C (s : ι → Ω) :
    ‖(∏ i, (X + Polynomial.C (s i))).coeff 0‖ = ∏ i, ‖s i‖ := by
  rw [coeff_prod_X_add_C_eq_sum_powersetCard s (Nat.zero_le _), Nat.sub_zero, ← card_univ, powersetCard_self, sum_singleton,
    norm_prod]

theorem norm_coeff_mul_pow_le_norm_coeff_zero (s : ι → Ω) {δ : ℝ} (hδ : 0 < δ) (hs : ∀ i, δ ≤ ‖s i‖) {k : ℕ}
    (hk : k ≤ Fintype.card ι) :
    ‖(∏ i, (X + Polynomial.C (s i))).coeff k‖ * δ ^ k ≤ ‖(∏ i, (X + Polynomial.C (s i))).coeff 0‖ := by
  rw [norm_coeff_zero_prod_X_add_C, ← le_div_iff₀ (pow_pos hδ k), coeff_prod_X_add_C_eq_sum_powersetCard s hk]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (div_nonneg (prod_nonneg fun i _ => norm_nonneg _) (pow_pos hδ k).le) fun t ht => ?_
  rw [mem_powersetCard] at ht
  rw [le_div_iff₀ (pow_pos hδ k), norm_prod]
  have hc : tᶜ.card = k := by rw [card_compl, ht.2]; omega
  calc (∏ i ∈ t, ‖s i‖) * δ ^ k = (∏ i ∈ t, ‖s i‖) * ∏ i ∈ tᶜ, δ := by
        rw [prod_const, hc]
    _ ≤ (∏ i ∈ t, ‖s i‖) * ∏ i ∈ tᶜ, ‖s i‖ :=
        mul_le_mul_of_nonneg_left (prod_le_prod (fun _ _ => hδ.le) fun i _ => hs i)
          (prod_nonneg fun i _ => norm_nonneg _)
    _ = ∏ i, ‖s i‖ := prod_mul_prod_compl t _

theorem prod_norm_lt_of_card_eq_of_ne (s : ι → Ω) {δ : ℝ} (hδ : 0 < δ) {T₀ t : Finset ι}
    (hT : ∀ i, i ∈ T₀ ↔ δ ≤ ‖s i‖) (hc : t.card = T₀.card) (hne : t ≠ T₀) :
    ∏ i ∈ t, ‖s i‖ < ∏ i ∈ T₀, ‖s i‖ := by
  rw [← prod_inter_mul_prod_sdiff t T₀, ← prod_inter_mul_prod_sdiff T₀ t, inter_comm T₀ t]
  have hpos : 0 < ∏ i ∈ t ∩ T₀, ‖s i‖ :=
    prod_pos fun i hi => lt_of_lt_of_le hδ ((hT i).1 (mem_inter.1 hi).2)
  refine mul_lt_mul_of_pos_left ?_ hpos
  have hne' : (t \ T₀).Nonempty := by
    rw [nonempty_iff_ne_empty, Ne, sdiff_eq_empty_iff_subset]
    exact fun hs => hne (eq_of_subset_of_card_le hs hc.ge)
  have hcard : (t \ T₀).card = (T₀ \ t).card := by
    have h1 := card_sdiff_add_card_inter t T₀
    have h2 := card_sdiff_add_card_inter T₀ t
    rw [inter_comm] at h2; omega
  calc ∏ i ∈ t \ T₀, ‖s i‖ < δ ^ (t \ T₀).card :=
        prod_lt_pow_card hne' fun i hi => ⟨norm_nonneg _, by
          have := (mem_sdiff.1 hi).2; rw [hT] at this; exact not_le.1 this⟩
    _ = ∏ i ∈ T₀ \ t, δ := by rw [prod_const, hcard]
    _ ≤ ∏ i ∈ T₀ \ t, ‖s i‖ :=
        prod_le_prod (fun _ _ => hδ.le) fun i hi => (hT i).1 (mem_sdiff.1 hi).1

theorem exists_norm_coeff_zero_lt_norm_coeff_mul_pow (s : ι → Ω) {δ : ℝ} (hδ : 0 < δ) (h : ∃ i, ‖s i‖ < δ) :
    ∃ k, 0 < k ∧ k ≤ Fintype.card ι ∧ ‖(∏ i, (X + Polynomial.C (s i))).coeff 0‖ <
      ‖(∏ i, (X + Polynomial.C (s i))).coeff k‖ * δ ^ k := by
  classical
  set S := univ.filter fun i => ‖s i‖ < δ
  set T₀ := Sᶜ
  have hT : ∀ i, i ∈ T₀ ↔ δ ≤ ‖s i‖ := fun i => by simp [T₀, S]
  obtain ⟨i₀, hi₀⟩ := h
  have hS : S.Nonempty := ⟨i₀, by simp [S, hi₀]⟩
  have hk : S.card ≤ Fintype.card ι := card_le_univ S
  refine ⟨S.card, hS.card_pos, hk, ?_⟩
  have hT0 : T₀.card = Fintype.card ι - S.card := card_compl S
  have hqT : 0 < ∏ i ∈ T₀, ‖s i‖ := prod_pos fun i hi => lt_of_lt_of_le hδ ((hT i).1 hi)
  have hmem : T₀ ∈ (univ : Finset ι).powersetCard (Fintype.card ι - S.card) := by
    rw [mem_powersetCard]; exact ⟨subset_univ _, hT0⟩
  have hrest : ‖∑ t ∈ ((univ : Finset ι).powersetCard (Fintype.card ι - S.card)).erase T₀,
      ∏ i ∈ t, s i‖ < ∏ i ∈ T₀, ‖s i‖ := by
    rcases (((univ : Finset ι).powersetCard (Fintype.card ι - S.card)).erase T₀).eq_empty_or_nonempty
      with he | hne
    · rw [he, sum_empty, norm_zero]; exact hqT
    · obtain ⟨t, ht, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hne
        (fun t => ∏ i ∈ t, s i)
      refine lt_of_le_of_lt hle ?_
      rw [norm_prod]
      obtain ⟨htT, htP⟩ := mem_erase.1 ht
      rw [mem_powersetCard] at htP
      exact prod_norm_lt_of_card_eq_of_ne s hδ hT (htP.2.trans hT0.symm) htT
  have hck : ‖(∏ i, (X + Polynomial.C (s i))).coeff S.card‖ = ∏ i ∈ T₀, ‖s i‖ := by
    rw [coeff_prod_X_add_C_eq_sum_powersetCard s hk, ← add_sum_erase _ _ hmem]
    have hn : ‖∏ i ∈ T₀, s i‖ = ∏ i ∈ T₀, ‖s i‖ := norm_prod _ _
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
      (by rw [hn]; exact (ne_of_lt hrest).symm), hn]
    exact max_eq_left hrest.le
  rw [hck, norm_coeff_zero_prod_X_add_C, ← prod_mul_prod_compl S, mul_comm]
  refine mul_lt_mul_of_pos_left ?_ hqT
  exact prod_lt_pow_card hS fun i hi => ⟨norm_nonneg _, by simpa [S] using hi⟩

end
end Desingularization.LogResolution.AlgClosedValuedFields.FiberPoints

end ProductCoefficientBounds
