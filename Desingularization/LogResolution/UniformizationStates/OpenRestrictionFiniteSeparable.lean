module

public import Desingularization.LogResolution.UniformizationStates.TensorSpectrumConditions
public import Desingularization.LogResolution.UniformizationStates.TensorSpectrumConnectedTower
public import Desingularization.LogResolution.UniformizationStates.IsometricAmalgamation
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.RingTheory.Polynomial.Vieta

@[expose] public section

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
        mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun _ _ => hδ.le) fun i _ => hs i)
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
        prod_le_prod₀ (fun _ _ => hδ.le) fun i hi => (hT i).1 (mem_sdiff.1 hi).1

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

section FiberPoints

open scoped TensorProduct
open Polynomial

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.FiberPoints

open Desingularization.LogResolution.AlgClosedValuedFields.TowerConnectedness

section

theorem norm_map_eq_of_norm_algebraMap_eq {B K Ω : Type u} [NormedField B] [IsUltrametricDist B] [CompleteSpace B]
    [NormedField K] [NormedAlgebra B K] [FiniteDimensional B K] [NormedField Ω]
    (hB : ∃ c : B, c ≠ 0 ∧ ‖c‖ < 1) (f : K →+* Ω) (hf : ∀ b, ‖f (algebraMap B K b)‖ = ‖b‖)
    (a : K) : ‖f a‖ = ‖a‖ := by
  obtain ⟨c, hc0, hc1⟩ := hB
  letI : NontriviallyNormedField B :=
    { ‹NormedField B› with
      non_trivial := ⟨c⁻¹, by
        rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.2 hc0)).2 hc1⟩ }
  have : Algebra.IsAlgebraic B K := Algebra.IsAlgebraic.of_finite B K
  have h1 := spectralNorm_unique_field_norm_ext (K := B) (L := K)
    (f := (NormedField.toAbsoluteValue Ω).comp f.injective) hf a
  have h2 := spectralNorm_unique_field_norm_ext (K := B) (L := K)
    (f := NormedField.toAbsoluteValue K) (fun b => norm_algebraMap' K b) a
  exact h1.trans h2.symm

end

section
variable {B K Ω : Type u} [Field B] [Field K] [Algebra B K] [Field Ω]

noncomputable def liftOfRoot (pb : PowerBasis B K) (β : B →+* Ω) (z : Ω)
    (hz : (minpoly B pb.gen).eval₂ β z = 0) : K →+* Ω :=
  letI := β.toAlgebra
  (pb.lift z (by rw [Polynomial.aeval_def]; exact hz)).toRingHom

theorem liftOfRoot_algebraMap (pb : PowerBasis B K) (β : B →+* Ω) (z : Ω)
    (hz : (minpoly B pb.gen).eval₂ β z = 0) (b : B) : liftOfRoot pb β z hz (algebraMap B K b) = β b := by
  letI := β.toAlgebra
  exact (pb.lift z (by rw [Polynomial.aeval_def]; exact hz)).commutes b

theorem liftOfRoot_gen (pb : PowerBasis B K) (β : B →+* Ω) (z : Ω)
    (hz : (minpoly B pb.gen).eval₂ β z = 0) : liftOfRoot pb β z hz pb.gen = z := by
  letI := β.toAlgebra
  exact pb.lift_gen z _

end

section
variable {C B K N' : Type u} [NormedField C] [NormedField B] [NormedField K] [NormedField N']
  [IsUltrametricDist B] [IsUltrametricDist K] [IsUltrametricDist N'] [NormedAlgebra C B]
  [NormedAlgebra C K] [NormedAlgebra B K] [IsScalarTower C B K] [NormedAlgebra C N']

structure IsFiberPoints (pb : PowerBasis B K) (x : B ⊗[C] N' → ℝ) {Ω : Type u} [NormedField Ω]
    (ψ : B ⊗[C] N' →+* Ω) (ρ : Fin pb.dim → Ω) (φ : Fin pb.dim → (K ⊗[C] N' →+* Ω)) : Prop where
  hψ : ∀ r, ‖ψ r‖ = x r
  inj : Function.Injective ρ
  hι : ∀ j r, φ j (tensorInclusion C N' r) = ψ r
  gen : ∀ j, φ j (generatorTensor C N' pb) = ρ j
  iso : ∀ j a, ‖φ j (a ⊗ₜ 1)‖ = ‖a‖
  fac : (minpoly B pb.gen).map (ψ.comp Algebra.TensorProduct.includeLeftRingHom) =
    ∏ j, (X - Polynomial.C (ρ j))

theorem exists_isFiberPoints [CompleteSpace B] [FiniteDimensional B K] [Algebra.IsSeparable B K]
    (hB : ∃ c : B, c ≠ 0 ∧ ‖c‖ < 1) (pb : PowerBasis B K) {x : B ⊗[C] N' → ℝ}
    (hx : x ∈ tensorSpectrum C B N') :
    ∃ (Ω : Type u) (_ : NormedField Ω) (_ : IsUltrametricDist Ω) (_ : CompleteSpace Ω)
      (_ : IsAlgClosed Ω) (ψ : B ⊗[C] N' →+* Ω) (ρ : Fin pb.dim → Ω)
      (φ : Fin pb.dim → (K ⊗[C] N' →+* Ω)), IsFiberPoints pb x ψ ρ φ := by
  classical
  have hx' := isMultiplicativeUltrametricSeminorm_of_mem_tensorSpectrum hx
  letI : NormedField (FractionRing ((B ⊗[C] N') ⧸ kerIdeal x hx')) := instNormedFieldFractionField hx'
  haveI : IsUltrametricDist (FractionRing ((B ⊗[C] N') ⧸ kerIdeal x hx')) := instIsUltrametricDistFractionField hx'
  obtain ⟨Ω, _, _, _, _, f, hf⟩ := existsIsometricCompleteAlgClosed (FractionRing ((B ⊗[C] N') ⧸ kerIdeal x hx'))
  let ψ := f.comp (toResidueField hx')
  have hψ : ∀ r, ‖ψ r‖ = x r := fun r => by simp [ψ, hf, norm_toResidueField]
  let β := ψ.comp Algebra.TensorProduct.includeLeftRingHom
  have hβ : ∀ b, ‖β b‖ = ‖b‖ := by intro b; simp [β, hψ, apply_tmul_of_mem_tensorSpectrum hx]
  have hsep : ((minpoly B pb.gen).map β).Separable :=
    Polynomial.Separable.map (Algebra.IsSeparable.isSeparable B pb.gen)
  have hspl : ((minpoly B pb.gen).map β).Splits := IsAlgClosed.splits _
  have hcard : ((minpoly B pb.gen).map β).roots.toFinset.card = pb.dim := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hsep), ← hspl.natDegree_eq_card_roots,
      natDegree_map, pb.natDegree_minpoly]
  let e := ((minpoly B pb.gen).map β).roots.toFinset.equivFin
  let ρ : Fin pb.dim → Ω := fun j => (e.symm (Fin.cast hcard.symm j) : Ω)
  have hρ : ∀ j, (minpoly B pb.gen).eval₂ β (ρ j) = 0 := by
    intro j
    have := (e.symm (Fin.cast hcard.symm j)).2
    rw [Multiset.mem_toFinset, mem_roots', IsRoot, eval_map] at this
    exact this.2
  have hcomp : ∀ j, (liftOfRoot pb β (ρ j) (hρ j)).comp (algebraMap C K) =
      (ψ.comp (Algebra.TensorProduct.includeRight : N' →ₐ[C] B ⊗[C] N').toRingHom).comp
        (algebraMap C N') := by
    intro j
    ext c
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Algebra.TensorProduct.includeRight_apply]
    rw [IsScalarTower.algebraMap_apply C B K, liftOfRoot_algebraMap]
    simp only [β, RingHom.comp_apply, Algebra.TensorProduct.includeLeftRingHom_apply]
    rw [algebraMap_tmul_one_eq_one_tmul_algebraMap]
  let φ : Fin pb.dim → (K ⊗[C] N' →+* Ω) := fun j => tensorProductLift (liftOfRoot pb β (ρ j) (hρ j))
    (ψ.comp (Algebra.TensorProduct.includeRight : N' →ₐ[C] B ⊗[C] N').toRingHom) (hcomp j)
  refine ⟨Ω, inferInstance, inferInstance, inferInstance, inferInstance, ψ, ρ, φ,
    ⟨hψ, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro a b hab
    have := e.symm.injective (Subtype.ext hab)
    simpa using this
  · intro j r
    have h : (φ j).comp (tensorInclusion C N' : B ⊗[C] N' →ₐ[C] K ⊗[C] N').toRingHom = ψ := by
      refine tensorProduct_ringHom_ext fun b m => ?_
      simp only [φ, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Algebra.TensorProduct.map_tmul, IsScalarTower.coe_toAlgHom', AlgHom.coe_id, id_eq,
        tensorProductLift_tmul, liftOfRoot_algebraMap, Algebra.TensorProduct.includeRight_apply]
      simp only [β, RingHom.comp_apply, Algebra.TensorProduct.includeLeftRingHom_apply, ← map_mul,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    exact RingHom.congr_fun h r
  · intro j
    simp [φ, tensorProductLift_tmul, liftOfRoot_gen, ← Algebra.TensorProduct.one_def]
  · intro j a
    simp only [φ, tensorProductLift_tmul, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Algebra.TensorProduct.includeRight_apply, map_one, mul_one]
    exact norm_map_eq_of_norm_algebraMap_eq hB _ (fun b => by rw [liftOfRoot_algebraMap, hβ]) a
  · change (minpoly B pb.gen).map β = _
    rw [hspl.eq_prod_roots_of_monic ((minpoly.monic (Algebra.IsIntegral.isIntegral pb.gen)).map β)]
    rw [← (nodup_roots hsep).dedup, ← Multiset.toFinset_val, ← Finset.prod_eq_multiset_prod,
      ← Finset.prod_coe_sort]
    exact (Fintype.prod_equiv ((finCongr hcard.symm).trans e.symm) _ _ (fun j => rfl)).symm

end
end Desingularization.LogResolution.AlgClosedValuedFields.FiberPoints

end FiberPoints

section FiberPointNorms

open scoped TensorProduct
open Polynomial

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.FiberPoints

open Desingularization.LogResolution.AlgClosedValuedFields.TowerConnectedness

section
variable {R : Type u} [CommRing R] {x : R → ℝ} (hx : IsMultiplicativeUltrametricSeminorm x)

theorem exists_isometric_factorization_fractionRing {S : Type u} [NormedField S] (φ : R →+* S) (hφ : ∀ r, ‖φ r‖ = x r) :
    ∃ θ : FractionRing (R ⧸ kerIdeal x hx) →+* S, (∀ r, θ (toResidueField hx r) = φ r) ∧ ∀ q, ‖θ q‖ = fractionFieldValue hx q := by
  let φb : R ⧸ kerIdeal x hx →+* S :=
    Ideal.Quotient.lift _ φ (fun a ha => by rw [← norm_eq_zero, hφ]; exact ha)
  have hinj : Function.Injective φb := by
    rw [injective_iff_map_eq_zero]
    intro d hd
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective d
    rw [Ideal.Quotient.lift_mk] at hd
    rw [Ideal.Quotient.eq_zero_iff_mem, mem_kerIdeal, ← hφ, hd, norm_zero]
  let θ : FractionRing (R ⧸ kerIdeal x hx) →+* S := IsFractionRing.lift hinj
  have hθι : ∀ t, θ (toResidueField hx t) = φ t := by
    intro t
    simp only [θ, toResidueField, RingHom.comp_apply, IsFractionRing.lift_algebraMap, φb, Ideal.Quotient.lift_mk]
  refine ⟨θ, hθι, fun q => ?_⟩
  letI := instNormedFieldFractionField hx
  obtain ⟨a, b, -, rfl⟩ := exists_eq_toResidueField_div hx q
  rw [← norm_eq_fractionFieldValue, map_div₀, hθι, hθι, norm_div, norm_div, hφ, hφ, norm_toResidueField, norm_toResidueField]

end

section
variable {C B K N' : Type u} [NormedField C] [NormedField B] [NormedField K] [NormedField N']
  [IsUltrametricDist B] [IsUltrametricDist K] [IsUltrametricDist N'] [NormedAlgebra C B]
  [NormedAlgebra C K] [NormedAlgebra B K] [IsScalarTower C B K] [NormedAlgebra C N']
  {pb : PowerBasis B K} {x : B ⊗[C] N' → ℝ} {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
  {ψ : B ⊗[C] N' →+* Ω} {ρ : Fin pb.dim → Ω} {φ : Fin pb.dim → (K ⊗[C] N' →+* Ω)}

theorem norm_mem_tensorSpectrum_of_isFiberPoints (hx : x ∈ tensorSpectrum C B N') (hP : IsFiberPoints pb x ψ ρ φ) (j : Fin pb.dim) :
    (fun t => ‖φ j t‖) ∈ tensorSpectrum C K N' := by
  refine mem_tensorSpectrum_of_ringHom (φ j) fun a m => ?_
  have e : (a ⊗ₜ[C] m : K ⊗[C] N') = (a ⊗ₜ 1) * tensorInclusion C N' ((1 : B) ⊗ₜ m) := by
    simp [Algebra.TensorProduct.tmul_mul_tmul]
  rw [e, map_mul, norm_mul, hP.iso, hP.hι, hP.hψ, apply_tmul_of_mem_tensorSpectrum hx, norm_one, one_mul]

theorem restrictTensor_norm_of_isFiberPoints (hP : IsFiberPoints pb x ψ ρ φ) (j : Fin pb.dim) :
    restrictTensor C B K N' (fun t => ‖φ j t‖) = x := by
  funext r
  exact (congrArg norm (hP.hι j r)).trans (hP.hψ r)

theorem exists_eq_norm_of_isFiberPoints (hx : x ∈ tensorSpectrum C B N') (hP : IsFiberPoints pb x ψ ρ φ) {y : K ⊗[C] N' → ℝ}
    (hy : y ∈ tensorSpectrum C K N') (hyx : restrictTensor C B K N' y = x) : ∃ j, y = fun t => ‖φ j t‖ := by
  have hx' := isMultiplicativeUltrametricSeminorm_of_mem_tensorSpectrum hx
  have hy' := isMultiplicativeUltrametricSeminorm_of_mem_tensorSpectrum hy
  letI := instNormedFieldFractionField hx'
  haveI := instIsUltrametricDistFractionField hx'
  letI := instNormedFieldFractionField hy'
  haveI := instIsUltrametricDistFractionField hy'
  obtain ⟨g₂, hg₂ι, hg₂⟩ := exists_isometric_factorization_fractionRing hx' ψ hP.hψ
  obtain ⟨g₁, hg₁ι, hg₁⟩ := exists_isometric_factorization_fractionRing hx' ((toResidueField hy').comp (tensorInclusion C N').toRingHom) (fun r => by
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, norm_toResidueField]
    exact congrFun hyx r)
  obtain ⟨S, _, _, _, _, f₁, f₂, hf₁, hf₂, hc⟩ :=
    amalgamationProperty _ _ _ g₁ g₂ (fun q => ⟨(hg₁ q).trans (norm_eq_fractionFieldValue hx' q).symm,
      (hg₂ q).trans (norm_eq_fractionFieldValue hx' q).symm⟩)
  let Φ := f₁.comp (toResidueField hy')
  have hΦι : ∀ r, Φ (tensorInclusion C N' r) = f₂ (ψ r) := by
    intro r
    have := RingHom.congr_fun hc (toResidueField hx' r)
    simp only [RingHom.comp_apply, hg₁ι, hg₂ι, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this
    exact this
  have hroot : ((minpoly B pb.gen).map ((f₂.comp ψ).comp
      Algebra.TensorProduct.includeLeftRingHom)).eval (Φ (generatorTensor C N' pb)) = 0 := by
    rw [eval_map]
    have e1 : (f₂.comp ψ).comp Algebra.TensorProduct.includeLeftRingHom =
        (Φ.comp Algebra.TensorProduct.includeLeftRingHom).comp (algebraMap B K) := by
      ext b
      simp only [RingHom.comp_apply, Algebra.TensorProduct.includeLeftRingHom_apply, ← hΦι]
      simp
    have e2 : Φ (generatorTensor C N' pb) = (Φ.comp Algebra.TensorProduct.includeLeftRingHom) pb.gen := rfl
    rw [e1, e2, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def, minpoly.aeval, map_zero]
  rw [show (f₂.comp ψ).comp Algebra.TensorProduct.includeLeftRingHom =
      f₂.comp (ψ.comp Algebra.TensorProduct.includeLeftRingHom) from rfl, ← Polynomial.map_map,
    hP.fac, Polynomial.map_prod, eval_prod, Finset.prod_eq_zero_iff] at hroot
  obtain ⟨j, -, hj⟩ := hroot
  simp only [Polynomial.map_sub, map_X, map_C, eval_sub, eval_X, eval_C, sub_eq_zero] at hj
  refine ⟨j, ?_⟩
  have hΦ : ∀ t, Φ t = f₂ (φ j t) := by
    intro t
    obtain ⟨a, rfl⟩ := exists_eq_sum_mul_generatorTensor_pow pb t
    simp only [map_sum, map_mul, map_pow, hΦι, hP.hι, hP.gen, hj]
  funext t
  rw [← norm_toResidueField hy' t, ← hf₁, ← hf₂]
  exact congrArg norm (hΦ t)

end
end Desingularization.LogResolution.AlgClosedValuedFields.FiberPoints

end FiberPointNorms

section IrreducibleEvalNorm

open scoped TensorProduct
open Polynomial

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.FiberPoints

open Desingularization.LogResolution.AlgClosedValuedFields.TowerConnectedness Finset

section
variable {L Ω : Type u} [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L]
  [NormedField Ω]

theorem norm_eval₂_eq_of_irreducible (i : L →+* Ω) (hi : ∀ c, ‖i c‖ = ‖c‖) {P : L[X]} (hP : Irreducible P) {a b : Ω}
    (ha : P.eval₂ i a = 0) (hb : P.eval₂ i b = 0) (Q : L[X]) :
    ‖Q.eval₂ i a‖ = ‖Q.eval₂ i b‖ := by
  haveI : Fact (Irreducible P) := ⟨hP⟩
  haveI : FiniteDimensional L (AdjoinRoot P) := (AdjoinRoot.powerBasis hP.ne_zero).finite
  haveI : Algebra.IsAlgebraic L (AdjoinRoot P) := Algebra.IsAlgebraic.of_finite L _
  have key : ∀ z : Ω, ∀ hz : P.eval₂ i z = 0,
      ‖Q.eval₂ i z‖ = spectralNorm L (AdjoinRoot P) (AdjoinRoot.mk P Q) := by
    intro z hz
    have h1 := spectralNorm_unique_field_norm_ext (K := L) (L := AdjoinRoot P)
      (f := (NormedField.toAbsoluteValue Ω).comp (AdjoinRoot.lift i z hz).injective)
      (fun c => by
        show ‖AdjoinRoot.lift i z hz (algebraMap L (AdjoinRoot P) c)‖ = ‖c‖
        rw [AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of, hi])
      (AdjoinRoot.mk P Q)
    rw [← h1]
    show ‖Q.eval₂ i z‖ = ‖AdjoinRoot.lift i z hz (AdjoinRoot.mk P Q)‖
    rw [AdjoinRoot.lift_mk]
  rw [key a ha, key b hb]

end

theorem exists_eq_div_of_mem_closure_range {R Ω : Type u} [CommRing R] [Field Ω] (ψ : R →+* Ω) {q : Ω}
    (hq : q ∈ Subfield.closure (Set.range ψ)) : ∃ a b, ψ b ≠ 0 ∧ q = ψ a / ψ b := by
  rw [Subfield.mem_closure_iff] at hq
  obtain ⟨y, hy, z, hz, rfl⟩ := hq
  have hr : Subring.closure (Set.range ψ) = ψ.range := by
    rw [← RingHom.coe_range, Subring.closure_eq]
  rw [hr] at hy hz
  obtain ⟨a, rfl⟩ := hy
  obtain ⟨b, rfl⟩ := hz
  by_cases hb : ψ b = 0
  · exact ⟨0, 1, by simp, by simp [hb]⟩
  · exact ⟨a, b, hb, rfl⟩

end Desingularization.LogResolution.AlgClosedValuedFields.FiberPoints

end IrreducibleEvalNorm

section SeparatingFiberPoints

open scoped TensorProduct
open Polynomial

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.FiberPoints

open Desingularization.LogResolution.AlgClosedValuedFields.TowerConnectedness Finset

section
variable {C B K N' : Type u} [NormedField C] [NormedField B] [NormedField K] [NormedField N']
  [IsUltrametricDist B] [IsUltrametricDist K] [IsUltrametricDist N'] [NormedAlgebra C B]
  [NormedAlgebra C K] [NormedAlgebra B K] [IsScalarTower C B K] [NormedAlgebra C N']
  {pb : PowerBasis B K} {x : B ⊗[C] N' → ℝ} {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
  [CompleteSpace Ω] {ψ : B ⊗[C] N' →+* Ω} {ρ : Fin pb.dim → Ω} {φ : Fin pb.dim → (K ⊗[C] N' →+* Ω)}

theorem exists_separating_of_isFiberPoints (hB : ∃ c : B, c ≠ 0 ∧ ‖c‖ < 1) (hx : x ∈ tensorSpectrum C B N') (hP : IsFiberPoints pb x ψ ρ φ)
    (j₀ : Fin pb.dim) : ∃ (h : K ⊗[C] N') (δ : ℝ), ‖φ j₀ h‖ < δ ∧
      ∀ j, ‖φ j h‖ ≤ δ → (fun t => ‖φ j t‖) = fun t => ‖φ j₀ t‖ := by
  classical
  set Lsub := (Subfield.closure (Set.range ψ)).topologicalClosure
  have hFL : ∀ r, ψ r ∈ Lsub := fun r =>
    Subfield.le_topologicalClosure _ (Subfield.subset_closure ⟨r, rfl⟩)
  haveI : CompleteSpace Lsub := (Subfield.isClosed_topologicalClosure _).completeSpace_coe
  obtain ⟨c, hc0, hc1⟩ := hB
  letI : NontriviallyNormedField Lsub :=
    { (inferInstance : NormedField Lsub) with
      non_trivial := ⟨⟨ψ (c⁻¹ ⊗ₜ 1), hFL _⟩, by
        show 1 < ‖ψ (c⁻¹ ⊗ₜ 1)‖
        rw [hP.hψ, apply_tmul_of_mem_tensorSpectrum hx, norm_one, mul_one, norm_inv]
        exact (one_lt_inv₀ (norm_pos_iff.2 hc0)).2 hc1⟩ }
  let ψ' : B ⊗[C] N' →+* Lsub := ψ.codRestrict Lsub hFL
  have hroot : ∀ j, ((minpoly B pb.gen).map (ψ'.comp Algebra.TensorProduct.includeLeftRingHom)).eval₂
      Lsub.subtype (ρ j) = 0 := by
    intro j
    rw [eval₂_map]
    have e : Lsub.subtype.comp (ψ'.comp Algebra.TensorProduct.includeLeftRingHom) =
        ψ.comp Algebra.TensorProduct.includeLeftRingHom := rfl
    rw [e, ← eval_map, hP.fac, eval_prod]
    exact prod_eq_zero (mem_univ j) (by simp)
  have hint : IsIntegral Lsub (ρ j₀) :=
    ⟨_, (minpoly.monic pb.isIntegral_gen).map _, hroot j₀⟩
  set P := minpoly Lsub (ρ j₀)
  have hPirr : Irreducible P := minpoly.irreducible hint
  have hP0 : P.eval₂ Lsub.subtype (ρ j₀) = 0 := minpoly.aeval Lsub (ρ j₀)
  have hpt : ∀ j, P.eval₂ Lsub.subtype (ρ j) = 0 → (fun t => ‖φ j t‖) = fun t => ‖φ j₀ t‖ := by
    intro j hj
    funext t
    obtain ⟨a, rfl⟩ := exists_eq_sum_mul_generatorTensor_pow pb t
    have e : ∀ j', φ j' (∑ k, tensorInclusion C N' (a k) * generatorTensor C N' pb ^ (k : ℕ)) =
        (∑ k, Polynomial.C (ψ' (a k)) * X ^ (k : ℕ)).eval₂ Lsub.subtype (ρ j') := by
      intro j'
      simp only [map_sum, map_mul, map_pow, hP.hι, hP.gen, eval₂_finsetSum, eval₂_mul, eval₂_C,
        eval₂_X_pow]
      rfl
    rw [e, e]
    exact norm_eval₂_eq_of_irreducible Lsub.subtype (fun _ => rfl) hPirr hj hP0 _
  let f : Fin pb.dim → ℝ := fun j =>
    if P.eval₂ Lsub.subtype (ρ j) = 0 then 1 else ‖P.eval₂ Lsub.subtype (ρ j)‖
  set ε := univ.inf' ⟨j₀, mem_univ _⟩ f with hεdef
  have hε : 0 < ε := by
    obtain ⟨j, -, hj1⟩ := exists_mem_eq_inf' (⟨j₀, mem_univ _⟩ : (univ : Finset (Fin pb.dim)).Nonempty) f
    rw [hεdef, hj1]
    by_cases h : P.eval₂ Lsub.subtype (ρ j) = 0
    · simp [f, h]
    · simp only [f, h, if_false]; exact norm_pos_iff.2 h
  have hεle : ∀ j, P.eval₂ Lsub.subtype (ρ j) ≠ 0 → ε ≤ ‖P.eval₂ Lsub.subtype (ρ j)‖ := by
    intro j hj
    have := inf'_le f (mem_univ j)
    simpa [f, hj] using this
  set d := P.natDegree
  set M : ℝ := 1 + ∑ j, ‖ρ j‖
  have hM1 : 1 ≤ M := le_add_of_nonneg_right (sum_nonneg fun j _ => norm_nonneg _)
  have hMρ : ∀ j, ‖ρ j‖ ≤ M := fun j =>
    (single_le_sum (fun j _ => norm_nonneg (ρ j)) (mem_univ j)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hMd : 0 < M ^ d := pow_pos (lt_of_lt_of_le one_pos hM1) d
  set η := ε / (4 * M ^ d)
  have hη : 0 < η := div_pos hε (by positivity)
  have happ : ∀ i, ∃ a b : B ⊗[C] N', ψ b ≠ 0 ∧ ‖(P.coeff i : Ω) - ψ a / ψ b‖ < η := by
    intro i
    have hmem : (P.coeff i : Ω) ∈ closure ((Subfield.closure (Set.range ψ) : Subfield Ω) : Set Ω) :=
      (P.coeff i).2
    obtain ⟨q, hq, hdist⟩ := Metric.mem_closure_iff.1 hmem η hη
    obtain ⟨a, b, hb, rfl⟩ := exists_eq_div_of_mem_closure_range ψ hq
    exact ⟨a, b, hb, by rw [← dist_eq_norm]; exact hdist⟩
  choose a b hb happ using happ
  set s := range (d + 1)
  set bb := ∏ i ∈ s, b i
  have hbb : ψ bb ≠ 0 := by rw [map_prod]; exact prod_ne_zero_iff.2 fun i _ => hb i
  let h : K ⊗[C] N' := ∑ i ∈ s, tensorInclusion C N' (a i * ∏ k ∈ s.erase i, b k) * generatorTensor C N' pb ^ i
  have hφh : ∀ j, φ j h = ψ bb * ∑ i ∈ s, ψ (a i) / ψ (b i) * ρ j ^ i := by
    intro j
    rw [show ψ bb = ∏ k ∈ s, ψ (b k) from map_prod ψ b s, mul_sum]
    simp only [h, map_sum, map_mul, map_pow, hP.hι, hP.gen, map_prod]
    refine sum_congr rfl fun i hi => ?_
    rw [← mul_prod_erase s (fun k => ψ (b k)) hi]
    have := hb i
    field_simp
  have hPρ : ∀ j, P.eval₂ Lsub.subtype (ρ j) = ∑ i ∈ s, (P.coeff i : Ω) * ρ j ^ i := fun j => by
    rw [eval₂_eq_sum_range]; rfl
  have herr : ∀ j, ‖∑ i ∈ s, ψ (a i) / ψ (b i) * ρ j ^ i - P.eval₂ Lsub.subtype (ρ j)‖ ≤ ε / 4 := by
    intro j
    rw [hPρ, ← sum_sub_distrib]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi => ?_
    rw [← sub_mul, norm_mul, norm_pow, norm_sub_rev]
    have hi' : i ≤ d := Nat.lt_succ_iff.1 (mem_range.1 hi)
    have h1 : ‖ρ j‖ ^ i ≤ M ^ d :=
      (pow_le_pow_left₀ (norm_nonneg _) (hMρ j) i).trans (pow_le_pow_right₀ hM1 hi')
    calc ‖(P.coeff i : Ω) - ψ (a i) / ψ (b i)‖ * ‖ρ j‖ ^ i ≤ η * M ^ d :=
          mul_le_mul (happ i).le h1 (by positivity) hη.le
      _ = ε / 4 := by simp only [η]; field_simp
  have hψbb : 0 < ‖ψ bb‖ := norm_pos_iff.2 hbb
  refine ⟨h, ‖ψ bb‖ * (ε / 2), ?_, fun j hj => hpt j (by_contra fun hne => ?_)⟩
  · rw [hφh, norm_mul]
    have := herr j₀
    rw [hP0, sub_zero] at this
    exact mul_lt_mul_of_pos_left (lt_of_le_of_lt this (by linarith)) hψbb
  · have hge := hεle j hne
    have hS : ‖∑ i ∈ s, ψ (a i) / ψ (b i) * ρ j ^ i‖ = ‖P.eval₂ Lsub.subtype (ρ j)‖ := by
      have hlt : ‖∑ i ∈ s, ψ (a i) / ψ (b i) * ρ j ^ i - P.eval₂ Lsub.subtype (ρ j)‖ <
          ‖P.eval₂ Lsub.subtype (ρ j)‖ := by have := herr j; linarith
      rw [← add_sub_cancel (P.eval₂ Lsub.subtype (ρ j)) (∑ i ∈ s, ψ (a i) / ψ (b i) * ρ j ^ i),
        IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne', max_eq_left hlt.le]
    rw [hφh, norm_mul, hS] at hj
    have := mul_le_mul_of_nonneg_left hge hψbb.le
    nlinarith

end
end Desingularization.LogResolution.AlgClosedValuedFields.FiberPoints

end SeparatingFiberPoints

section OpenRestrictionFiniteSeparable

open scoped TensorProduct
open Polynomial Desingularization.LogResolution.AlgClosedValuedFields.TowerConnectedness Desingularization.LogResolution.AlgClosedValuedFields.FiberPoints

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields

theorem openRestrictionOfFiniteSeparable : OpenRestrictionOfFiniteSeparable.{u} := by
  intro C B K N' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hB y₀ hy₀ W hW hy₀W
  classical
  let pb : PowerBasis B K := Field.powerBasisOfFiniteOfSeparable B K
  have hx₀ : restrictTensor C B K N' y₀ ∈ tensorSpectrum C B N' :=
    comp_tensorMapLeft_mem_tensorSpectrum (IsScalarTower.toAlgHom C B K) (fun a => by simp [norm_algebraMap']) hy₀
  obtain ⟨Ω, _, _, _, _, ψ, ρ, φ, hP⟩ := exists_isFiberPoints hB pb hx₀
  obtain ⟨j₀, hj₀⟩ := exists_eq_norm_of_isFiberPoints hx₀ hP hy₀ rfl
  obtain ⟨h, δ, hδ0, hsep⟩ := exists_separating_of_isFiberPoints hB hx₀ hP j₀
  have hδ : 0 < δ := lt_of_le_of_lt (norm_nonneg _) hδ0
  set χ := (mulMatrix pb h).charpoly
  have hprod : ∀ {Ω' : Type u} [NormedField Ω'] {ψ' : B ⊗[C] N' →+* Ω'} {ρ' : Fin pb.dim → Ω'}
      {φ' : Fin pb.dim → (K ⊗[C] N' →+* Ω')} {x : B ⊗[C] N' → ℝ}, IsFiberPoints pb x ψ' ρ' φ' →
      ∀ k, ‖(∏ j, (X + Polynomial.C (-φ' j h))).coeff k‖ = x (χ.coeff k) := by
    intro Ω' _ ψ' ρ' φ' x hP' k
    have e : ∏ j, (X + Polynomial.C (-φ' j h)) = χ.map ψ' := by
      rw [charpoly_map_mulMatrix_eq_prod pb h ψ' ρ' hP'.inj φ' hP'.hι hP'.gen]
      simp [sub_eq_add_neg]
    rw [e, coeff_map, hP'.hψ]
  let O : Set (B ⊗[C] N' → ℝ) :=
    {x | ∃ k, 0 < k ∧ k ≤ pb.dim ∧ x (χ.coeff 0) < x (χ.coeff k) * δ ^ k}
  have hO : IsOpen O := by
    have e : O = ⋃ k ∈ {k : ℕ | 0 < k ∧ k ≤ pb.dim},
        {x : B ⊗[C] N' → ℝ | x (χ.coeff 0) < x (χ.coeff k) * δ ^ k} := by
      ext x; simp [O, and_assoc]
    rw [e]
    exact isOpen_biUnion fun k _ =>
      isOpen_lt (continuous_apply _) ((continuous_apply _).mul continuous_const)
  let π : (K ⊗[C] N' → ℝ) → (B ⊗[C] N' → ℝ) := restrictTensor C B K N'
  have hπ : Continuous π := continuous_pi fun t => continuous_apply _
  let Z := tensorSpectrum C K N' ∩ {y | y h ≤ δ} ∩ Wᶜ
  have hZ : IsCompact Z := isCompact_tensorSpectrum.of_isClosed_subset
    ((isClosed_tensorSpectrum.inter (isClosed_le (continuous_apply h) continuous_const)).inter
      hW.isClosed_compl) (fun y hy => hy.1.1)
  have hZi : IsClosed (π '' Z) := (hZ.image hπ).isClosed
  refine ⟨O ∩ (π '' Z)ᶜ, hO.inter hZi.isOpen_compl, ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨k, hk0, hkn, hk⟩ := exists_norm_coeff_zero_lt_norm_coeff_mul_pow (fun j => -φ j h) hδ ⟨j₀, by simpa using hδ0⟩
    rw [hprod hP, hprod hP] at hk
    exact ⟨k, hk0, by simpa using hkn, hk⟩
  · rintro ⟨y, ⟨⟨hy, hyh⟩, hyW⟩, hyx⟩
    obtain ⟨j, rfl⟩ := exists_eq_norm_of_isFiberPoints hx₀ hP hy hyx
    rw [hsep j hyh, ← hj₀] at hyW
    exact hyW hy₀W
  · rintro x ⟨⟨⟨k, hk0, hkn, hk⟩, hxZ⟩, hx⟩
    obtain ⟨Ω', _, _, _, _, ψ', ρ', φ', hP'⟩ := exists_isFiberPoints hB pb hx
    have hex : ∃ j, ‖φ' j h‖ < δ := by
      by_contra hne
      push Not at hne
      have := norm_coeff_mul_pow_le_norm_coeff_zero (fun j => -φ' j h) hδ (fun j => by simpa using hne j)
        (k := k) (by simpa using hkn)
      rw [hprod hP', hprod hP'] at this
      linarith
    obtain ⟨j, hj⟩ := hex
    refine ⟨fun t => ‖φ' j t‖, ⟨?_, norm_mem_tensorSpectrum_of_isFiberPoints hx hP' j⟩, restrictTensor_norm_of_isFiberPoints hP' j⟩
    by_contra hW'
    exact hxZ ⟨_, ⟨⟨norm_mem_tensorSpectrum_of_isFiberPoints hx hP' j, hj.le⟩, hW'⟩, restrictTensor_norm_of_isFiberPoints hP' j⟩

end Desingularization.LogResolution.AlgClosedValuedFields

end OpenRestrictionFiniteSeparable
