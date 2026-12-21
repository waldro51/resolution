module

public import Desingularization.LogResolution.TorusFamilies.ComapSpec

@[expose] public section

section WeightGenerators

namespace Desingularization.LogResolution.Torification.LaurentEvaluation
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra LaurentPolynomial
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {ι : Type*} [Fintype ι]

theorem prod_zpow_eq_zpow_sum {x : K'} (hx : x ≠ 0) (s : Finset ι) (e : ι → ℤ) :
    ∏ t ∈ s, x ^ e t = x ^ (∑ t ∈ s, e t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hx]

theorem prod_pow_eq_map_mul_zpow (i : K →ₐ[k] K') {μ : K'} (hμ : μ ≠ 0) {h : ι → K'} {η : ι → K} {d : ι → ℤ}
    (hh : ∀ t, h t = i (η t) * μ ^ d t) (a : ι → ℕ) :
    ∏ t, h t ^ a t = i (∏ t, η t ^ a t) * μ ^ (∑ t, (a t : ℤ) * d t) := by
  simp_rw [hh, mul_pow, Finset.prod_mul_distrib, map_prod, map_pow]
  congr 1
  rw [← prod_zpow_eq_zpow_sum hμ]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [← zpow_natCast, ← zpow_mul, mul_comm]

def weightZeroRatio (h : ι → K') (d : ι → ℤ) (u : K') (M : ℕ) (t : ι) : K' := h t ^ M * u ^ (-d t)

def weightGenerators (h : ι → K') (d : ι → ℤ) (u : K') (M : ℕ) (l : ℤ) : Set K' :=
  {x | ∃ r : ι → ℕ, (∀ t, r t < M) ∧ (M : ℤ) ∣ l - ∑ t, (r t : ℤ) * d t ∧
    x = u ^ ((l - ∑ t, (r t : ℤ) * d t) / M) * ∏ t, h t ^ r t}

theorem weightGenerators_finite (h : ι → K') (d : ι → ℤ) (u : K') (M : ℕ) (l : ℤ) : (weightGenerators h d u M l).Finite := by
  classical
  refine (Set.finite_range fun r : ι → Fin M =>
    u ^ ((l - ∑ t, ((r t : ℕ) : ℤ) * d t) / M) * ∏ t, h t ^ (r t : ℕ)).subset ?_
  rintro x ⟨r, hr, -, rfl⟩
  exact ⟨fun t => ⟨r t, hr t⟩, rfl⟩

theorem dvd_and_prod_pow_eq_weightZeroRatio_mul {h : ι → K'} {d : ι → ℤ} {u : K'} (hu0 : u ≠ 0) {M : ℕ} (hM : 0 < M) (α : ι → ℕ) (l : ℤ)
    (hw : ∑ t, (α t : ℤ) * d t = l) :
    (M : ℤ) ∣ l - ∑ t, ((α t % M : ℕ) : ℤ) * d t ∧
    ∏ t, h t ^ α t = (∏ t, weightZeroRatio h d u M t ^ (α t / M)) *
      (u ^ ((l - ∑ t, ((α t % M : ℕ) : ℤ) * d t) / M) * ∏ t, h t ^ (α t % M)) := by
  have key : l - ∑ t, ((α t % M : ℕ) : ℤ) * d t = M * ∑ t, ((α t / M : ℕ) : ℤ) * d t := by
    rw [← hw, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    have h1 : ((α t : ℕ) : ℤ) = M * ((α t / M : ℕ) : ℤ) + ((α t % M : ℕ) : ℤ) := by
      exact_mod_cast (Nat.div_add_mod (α t) M).symm
    rw [h1]; ring
  have hM' : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
  refine ⟨⟨_, key⟩, ?_⟩
  rw [key, Int.mul_ediv_cancel_left _ hM']
  have ht : ∀ t, h t ^ α t = weightZeroRatio h d u M t ^ (α t / M) * u ^ (((α t / M : ℕ) : ℤ) * d t) *
      h t ^ (α t % M) := by
    intro t
    have e1 : weightZeroRatio h d u M t * u ^ d t = h t ^ M := by
      rw [weightZeroRatio, mul_assoc, ← zpow_add₀ hu0, neg_add_cancel, zpow_zero, mul_one]
    conv_lhs => rw [← Nat.div_add_mod (α t) M]
    rw [pow_add, pow_mul, ← e1, mul_pow, ← zpow_natCast (u ^ d t), ← zpow_mul, mul_comm (d t)]
  simp_rw [ht, Finset.prod_mul_distrib]
  rw [prod_zpow_eq_zpow_sum hu0]
  ring

end Desingularization.LogResolution.Torification.LaurentEvaluation

end WeightGenerators

section WeightGeneratorsSpan

namespace Desingularization.LogResolution.Torification.LaurentEvaluation
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra LaurentPolynomial
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {ι : Type*} [Fintype ι]

theorem mem_span_weightGenerators (i : K →ₐ[k] K') (μ : K') (hμ : μ ≠ 0) (ht : Transcendental i.fieldRange μ)
    {h : ι → K'} {η : ι → K} {d : ι → ℤ} (hh : ∀ t, h t = i (η t) * μ ^ d t)
    {M : ℕ} (hM : 0 < M) {u : K'} (hu0 : u ≠ 0) (l : ℤ) (F : K)
    (hf : i F * μ ^ l ∈ Algebra.adjoin k (Set.range h)) (B : Subalgebra k K')
    (hB : ∀ t, weightZeroRatio h d u M t ∈ B) : i F * μ ^ l ∈ Submodule.span B (weightGenerators h d u M l) := by
  classical
  rw [Algebra.adjoin_range_eq_range_aeval] at hf
  obtain ⟨p, hp⟩ := hf
  let w : (ι →₀ ℕ) → ℤ := fun α => ∑ t, (α t : ℤ) * d t
  let g : (ι →₀ ℕ) → K := fun α => algebraMap k K (p.coeff α) * ∏ t, η t ^ α t
  have hterm : ∀ α : ι →₀ ℕ, algebraMap k K' (p.coeff α) * ∏ t, h t ^ α t = i (g α) * μ ^ (w α) := by
    intro α
    rw [prod_pow_eq_map_mul_zpow i hμ hh, map_mul, AlgHom.commutes]
    ring
  have hsum : laurentEval i μ hμ (∑ α ∈ p.support, AddMonoidAlgebra.single (w α) (g α)) =
      laurentEval i μ hμ (AddMonoidAlgebra.single l F) := by
    rw [map_sum, laurentEval_single]
    simp_rw [laurentEval_single]
    rw [← hp]
    change _ = MvPolynomial.eval₂ (algebraMap k K') h p
    rw [MvPolynomial.eval₂_eq']
    exact Finset.sum_congr rfl fun α _ => (hterm α).symm
  have heq := laurentEval_injective i μ hμ ht hsum
  have hF : F = ∑ α ∈ p.support, if w α = l then g α else 0 := by
    have := congrArg (fun x : K[T;T⁻¹] => x.coeff l) heq
    simp only [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply] at this
    rw [this, if_pos trivial]
  have hval : i F * μ ^ l = ∑ α ∈ p.support,
      if w α = l then algebraMap k K' (p.coeff α) * ∏ t, h t ^ α t else 0 := by
    rw [hF, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ => ?_
    split_ifs with hα
    · rw [hterm, hα]
    · simp
  rw [hval]
  refine Submodule.sum_mem _ fun α _ => ?_
  split_ifs with hα
  · obtain ⟨hdvd, hfac⟩ := dvd_and_prod_pow_eq_weightZeroRatio_mul (h := h) hu0 hM α l hα
    rw [hfac]
    have hP : algebraMap k K' (p.coeff α) * ∏ t, weightZeroRatio h d u M t ^ (α t / M) ∈ B :=
      B.mul_mem (B.algebraMap_mem _) (Subalgebra.prod_mem _ fun t _ => B.pow_mem (hB t) _)
    have e : algebraMap k K' (p.coeff α) * ((∏ t, weightZeroRatio h d u M t ^ (α t / M)) *
        (u ^ ((l - ∑ t, ((α t % M : ℕ) : ℤ) * d t) / M) * ∏ t, h t ^ (α t % M))) =
        (⟨_, hP⟩ : B) • (u ^ ((l - ∑ t, ((α t % M : ℕ) : ℤ) * d t) / M) * ∏ t, h t ^ (α t % M)) := by
      rw [Subalgebra.smul_def]; simp only; ring
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨fun t => α t % M, fun t => Nat.mod_lt _ hM, hdvd, rfl⟩)
  · exact Submodule.zero_mem _

end Desingularization.LogResolution.Torification.LaurentEvaluation

end WeightGeneratorsSpan

section WeightedAdjoin

namespace Desingularization.LogResolution.Torification.LaurentEvaluation
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra LaurentPolynomial
universe u
variable {k : Type u} [Field k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem exists_finset_weighted_adjoin_eq (i : K →ₐ[k] K') (μ : K') (hμ : μ ≠ 0) {E : Subalgebra k K'} (hinv : IsPowerInvariant i μ E)
    (hfg : E.FG) : ∃ H : Finset K', (∀ x ∈ H, x ∈ E ∧ ∃ η : K, ∃ m : ℤ, x = i η * μ ^ m) ∧
      Algebra.adjoin k (H : Set K') = E := by
  classical
  obtain ⟨T, hT⟩ := hfg
  have hTE : ∀ t ∈ T, t ∈ E := fun t ht => hT ▸ Algebra.subset_adjoin ht
  choose φ hφ hφE using fun t : T => exists_laurentEval_eq_and_single_mem i μ hμ hinv (hTE t.1 t.2)
  let H : Finset K' := Finset.univ.biUnion fun t : T =>
    (φ t).coeff.support.image fun m => laurentEval i μ hμ (AddMonoidAlgebra.single m ((φ t).coeff m))
  refine ⟨H, fun x hx => ?_, le_antisymm (Algebra.adjoin_le fun x hx => ?_) ?_⟩
  · obtain ⟨t, -, hx⟩ := Finset.mem_biUnion.1 hx
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨hφE t m, _, m, laurentEval_single _ _ _ _ _⟩
  · obtain ⟨t, -, hx⟩ := Finset.mem_biUnion.1 hx
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hx
    exact hφE t m
  · rw [← hT]
    refine Algebra.adjoin_le fun t ht => ?_
    have e := hφ ⟨t, ht⟩
    simp only at e
    rw [SetLike.mem_coe, ← e, laurentEval_eq_sum_single]
    refine Subalgebra.sum_mem _ fun m hm => Algebra.subset_adjoin ?_
    exact Finset.mem_biUnion.2 ⟨⟨t, ht⟩, Finset.mem_univ _, Finset.mem_image_of_mem _ hm⟩

variable {ι : Type*} [Fintype ι]

theorem exists_eq_map_mul_zpow_of_mem_weightGenerators (i : K →ₐ[k] K') {μ : K'} (hμ : μ ≠ 0) {h : ι → K'} {η : ι → K} {d : ι → ℤ}
    (hh : ∀ t, h t = i (η t) * μ ^ d t) (M : ℕ) (c : K) (l : ℤ) {z : K'}
    (hz : z ∈ weightGenerators h d (μ ^ M * i c) M l) : ∃ g, z = i g * μ ^ l := by
  obtain ⟨r, -, hdvd, rfl⟩ := hz
  have he := Int.mul_ediv_cancel' hdvd
  set e := (l - ∑ t, (r t : ℤ) * d t) / M
  refine ⟨c ^ e * ∏ t, η t ^ r t, ?_⟩
  rw [prod_pow_eq_map_mul_zpow i hμ hh r, mul_zpow, ← zpow_natCast μ M, ← zpow_mul, map_mul, map_zpow₀]
  have hl : l = (M : ℤ) * e + ∑ t, (r t : ℤ) * d t := by omega
  rw [hl, zpow_add₀ hμ]
  ring

theorem weightGenerators_subset {h : ι → K'} {d : ι → ℤ} {E : Subalgebra k K'} (hE : ∀ t, h t ∈ E) {u : K'}
    (hu : Desingularization.LogRegularModels.IsUnitIn E u) (M : ℕ) (l : ℤ) : weightGenerators h d u M l ⊆ E := by
  rintro z ⟨r, -, -, rfl⟩
  exact E.mul_mem (zpow_mem_of_isUnitIn hu _) (Subalgebra.prod_mem _ fun t _ => E.pow_mem (hE t) _)

theorem mem_of_mem_span_of_subset {B : Subalgebra k K'} {S : Set K'} (hS : S ⊆ B) {x : K'}
    (hx : x ∈ Submodule.span B S) : x ∈ B := by
  induction hx using Submodule.span_induction with
  | mem x h => exact hS h
  | zero => exact B.zero_mem
  | add x y _ _ a b => exact B.add_mem a b
  | smul b x _ a => rw [Subalgebra.smul_def]; exact B.mul_mem b.2 a

theorem mem_span_of_le {B R : Subalgebra k K'} (hle : B ≤ R) {S : Set K'} {x : K'}
    (hx : x ∈ Submodule.span B S) : x ∈ Submodule.span R S := by
  induction hx using Submodule.span_induction with
  | mem x h => exact Submodule.subset_span h
  | zero => exact Submodule.zero_mem _
  | add x y _ _ a b => exact Submodule.add_mem _ a b
  | smul b x _ a =>
    have : b • x = (⟨b, hle b.2⟩ : R) • x := by simp [Subalgebra.smul_def]
    rw [this]; exact Submodule.smul_mem _ _ a

end Desingularization.LogResolution.Torification.LaurentEvaluation

end WeightedAdjoin

section WeightZeroRatio

namespace Desingularization.LogResolution.Torification.LaurentEvaluation
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra LaurentPolynomial
universe u
variable {k : Type u} [Field k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {ι : Type*} [Fintype ι]

theorem weightZeroRatio_eq (i : K →ₐ[k] K') {μ : K'} (hμ : μ ≠ 0) {h : ι → K'} {η : ι → K} {d : ι → ℤ}
    (hh : ∀ t, h t = i (η t) * μ ^ d t) (M : ℕ) (c : K) (t : ι) :
    weightZeroRatio h d (μ ^ M * i c) M t = i (η t ^ M * c ^ (-d t)) := by
  simp only [weightZeroRatio]
  rw [hh t]
  exact pow_mul_pow_mul_zpow_eq_map i hμ _ _ _ _

theorem weightZeroRatio_mem {h : ι → K'} {d : ι → ℤ} {E : Subalgebra k K'} (hE : ∀ t, h t ∈ E) {u : K'}
    (hu : Desingularization.LogRegularModels.IsUnitIn E u) (M : ℕ) (t : ι) : weightZeroRatio h d u M t ∈ E :=
  E.mul_mem (E.pow_mem (hE t) _) (zpow_mem_of_isUnitIn hu _)

theorem fg_comap (i : K →ₐ[k] K') (μ : K') (hμ : μ ≠ 0) (ht : Transcendental i.fieldRange μ)
    {h : ι → K'} {η : ι → K} {d : ι → ℤ} (hh : ∀ t, h t = i (η t) * μ ^ d t)
    {E : Subalgebra k K'} (hE : Algebra.adjoin k (Set.range h) = E) {M : ℕ} (hM : 0 < M) {c : K}
    (hu : Desingularization.LogRegularModels.IsUnitIn E (μ ^ M * i c)) : (E.comap i).FG := by
  have hhE : ∀ t, h t ∈ E := fun t => hE ▸ Algebra.subset_adjoin ⟨t, rfl⟩
  let S : Set K' := weightGenerators h d (μ ^ M * i c) M 0 ∪ Set.range (weightZeroRatio h d (μ ^ M * i c) M)
  have hSr : S ⊆ Set.range i := by
    rintro z (hz | ⟨t, rfl⟩)
    · obtain ⟨g, rfl⟩ := exists_eq_map_mul_zpow_of_mem_weightGenerators i hμ hh M c 0 hz
      exact ⟨g, by simp⟩
    · exact ⟨_, (weightZeroRatio_eq i hμ hh M c t).symm⟩
  have hSE : S ⊆ E := by
    rintro z (hz | ⟨t, rfl⟩)
    · exact weightGenerators_subset hhE hu M 0 hz
    · exact weightZeroRatio_mem hhE hu M t
  rw [Subalgebra.fg_def]
  refine ⟨i ⁻¹' S, ((weightGenerators_finite _ _ _ _ _).union (Set.finite_range _)).preimage i.injective.injOn,
    le_antisymm (Algebra.adjoin_le fun x hx => hSE hx) ?_⟩
  intro x hx
  have hx' : i x ∈ E := hx
  have h1 : i x * μ ^ (0 : ℤ) ∈ Algebra.adjoin k (Set.range h) := by
    rw [hE, zpow_zero, mul_one]
    exact hx'
  have h2 := mem_span_weightGenerators i μ hμ ht hh hM hu.2.1 0 x h1 (Algebra.adjoin k S)
    (fun t => Algebra.subset_adjoin (Or.inr ⟨t, rfl⟩))
  rw [zpow_zero, mul_one] at h2
  have h3 : i x ∈ Algebra.adjoin k S :=
    mem_of_mem_span_of_subset (fun z hz => Algebra.subset_adjoin (Or.inl hz)) h2
  rw [← Set.image_preimage_eq_of_subset hSr, ← AlgHom.map_adjoin] at h3
  obtain ⟨x', hx'', hxx⟩ := Subalgebra.mem_map.1 h3
  rw [← i.injective hxx]
  exact hx''

theorem exists_finite_spanIn_weight_eq (hb : LocalizationAxioms k) (i : K →ₐ[k] K') (μ : K') (hμ : μ ≠ 0)
    (ht : Transcendental i.fieldRange μ) {E : Subalgebra k K'} (hinv : IsPowerInvariant i μ E)
    {h : ι → K'} {η : ι → K} {d : ι → ℤ} (hh : ∀ t, h t = i (η t) * μ ^ d t)
    (hE : Algebra.adjoin k (Set.range h) = E) {M : ℕ} (hM : 0 < M) {c : K}
    (hu : Desingularization.LogRegularModels.IsUnitIn E (μ ^ M * i c)) (l : ℤ) :
    ∃ S : Set K', S.Finite ∧ S ⊆ E ∧ (∀ f ∈ S, HasPowerWeight i μ l f) ∧
      ∀ R' ∈ Desingularization.LogRegularModels.spec E, Desingularization.LogRegularModels.spanIn R' {f | f ∈ R' ∧ HasPowerWeight i μ l f} = Desingularization.LogRegularModels.spanIn R' S := by
  have hhE : ∀ t, h t ∈ E := fun t => hE ▸ Algebra.subset_adjoin ⟨t, rfl⟩
  refine ⟨weightGenerators h d (μ ^ M * i c) M l, weightGenerators_finite _ _ _ _ _, weightGenerators_subset hhE hu M l,
    fun f hf => exists_eq_map_mul_zpow_of_mem_weightGenerators i hμ hh M c l hf, fun R' hR => ?_⟩
  obtain ⟨-, hle, -⟩ := hb.spec_iff.1 hR
  unfold Desingularization.LogRegularModels.spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro f ⟨hfR, F, rfl⟩
    obtain ⟨D, -, h2, h3⟩ := exists_isUnitIn_map_mul_mem_of_mem_spec hb i μ ht hinv hM hu hR l F hfR
    have h4 : i (F * D) * μ ^ l ∈ Algebra.adjoin k (Set.range h) := by
      rw [hE, map_mul, show i F * i D * μ ^ l = i F * μ ^ l * i D by ring]
      exact h2
    have h5 := mem_span_of_le hle (mem_span_weightGenerators i μ hμ ht hh hM hu.2.1 l (F * D) h4 E
      (fun t => weightZeroRatio_mem hhE hu M t))
    have e : i F * μ ^ l = (⟨(i D)⁻¹, h3.2.2⟩ : R') • (i (F * D) * μ ^ l) := by
      rw [Subalgebra.smul_def, map_mul]
      calc i F * μ ^ l = i F * μ ^ l * (i D * (i D)⁻¹) := by rw [mul_inv_cancel₀ h3.2.1, mul_one]
        _ = _ := by simp only; ring
    rw [e]
    exact Submodule.smul_mem _ _ h5
  · exact Submodule.span_mono fun z hz => ⟨hle (weightGenerators_subset hhE hu M l hz), exists_eq_map_mul_zpow_of_mem_weightGenerators i hμ hh M c l hz⟩

end Desingularization.LogResolution.Torification.LaurentEvaluation

end WeightZeroRatio
