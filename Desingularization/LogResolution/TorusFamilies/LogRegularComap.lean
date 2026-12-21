import Desingularization.LogResolution.TorusFamilies.TorificCharts

section SpanInRadical

open scoped BigOperators Pointwise
namespace Desingularization.LogResolution.Torification.TorificationPreservesGood
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.FrameTowers
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mem_spanIn_singleton {R : Subalgebra k K} {x y : K} :
    x ∈ Desingularization.LogRegularModels.spanIn R {y} ↔ ∃ r ∈ R, x = r * y := by
  unfold Desingularization.LogRegularModels.spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r, rfl⟩; exact ⟨r, r.2, rfl⟩
  · rintro ⟨r, hr, rfl⟩; exact ⟨⟨r, hr⟩, rfl⟩

theorem mem_radical_singleton {R : Subalgebra k K} {x y : K} :
    x ∈ Desingularization.LogRegularModels.radical R {y} ↔ x ∈ R ∧ ∃ n : ℕ, ∃ r ∈ R, x ^ n = r * y := by
  unfold Desingularization.LogRegularModels.radical; simp only [Set.mem_ofPred_eq, mem_spanIn_singleton]

theorem mem_radical_trans {R : Subalgebra k K} {x y z : K} (h1 : x ∈ Desingularization.LogRegularModels.radical R {y}) (h2 : y ∈ Desingularization.LogRegularModels.radical R {z}) :
    x ∈ Desingularization.LogRegularModels.radical R {z} := by
  rw [mem_radical_singleton] at *
  obtain ⟨hx, n, r, hr, e⟩ := h1
  obtain ⟨_, m, s, hs, e'⟩ := h2
  refine ⟨hx, n * m, r ^ m * s, R.mul_mem (R.pow_mem hr m) hs, ?_⟩
  rw [pow_mul, e, mul_pow, e']; ring

theorem mem_radical_of_le {R R' : Subalgebra k K} (h : R ≤ R') {x y : K} (h1 : x ∈ Desingularization.LogRegularModels.radical R {y}) :
    x ∈ Desingularization.LogRegularModels.radical R' {y} := by
  rw [mem_radical_singleton] at *
  obtain ⟨hx, n, r, hr, e⟩ := h1
  exact ⟨h hx, n, r, h hr, e⟩

theorem mem_radical_singleton_self {R : Subalgebra k K} {x : K} (hx : x ∈ R) : x ∈ Desingularization.LogRegularModels.radical R {x} :=
  mem_radical_singleton.2 ⟨hx, 1, 1, R.one_mem, by ring⟩

theorem radical_singleton_eq_of_mem {R : Subalgebra k K} {y z : K} (h1 : y ∈ Desingularization.LogRegularModels.radical R {z}) (h2 : z ∈ Desingularization.LogRegularModels.radical R {y}) :
    Desingularization.LogRegularModels.radical R {y} = Desingularization.LogRegularModels.radical R {z} := by
  ext x; exact ⟨fun h => mem_radical_trans h h1, fun h => mem_radical_trans h h2⟩

theorem spanIn_spanIn {R R' : Subalgebra k K} (h : R ≤ R') (S : Set K) :
    Desingularization.LogRegularModels.spanIn R' (Desingularization.LogRegularModels.spanIn R S) = Desingularization.LogRegularModels.spanIn R' S := by
  unfold Desingularization.LogRegularModels.spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    intro x hx
    refine Submodule.span_induction (fun y hy => Submodule.subset_span hy) (Submodule.zero_mem _)
      (fun _ _ _ _ => Submodule.add_mem _) (fun r y _ hy => ?_) hx
    have : r • y = (⟨r, h r.2⟩ : R') • y := rfl
    rw [this]; exact Submodule.smul_mem _ _ hy
  · exact Submodule.span_mono Submodule.subset_span

theorem radical_spanIn (R : Subalgebra k K) (S : Set K) : Desingularization.LogRegularModels.radical R (Desingularization.LogRegularModels.spanIn R S) = Desingularization.LogRegularModels.radical R S := by
  unfold Desingularization.LogRegularModels.radical; rw [spanIn_spanIn le_rfl]

theorem div_mem_of_mem_spanIn {R R₃ : Subalgebra k K} (h : R ≤ R₃) {c : K} {S : Set K} (hS : ∀ s ∈ S, s / c ∈ R₃) :
    ∀ f ∈ Desingularization.LogRegularModels.spanIn R S, f / c ∈ R₃ := by
  intro f hf
  refine Submodule.span_induction (p := fun f _ => f / c ∈ R₃) (fun y hy => hS y hy) (by simp)
    (fun x y _ _ hx hy => by rw [add_div]; exact R₃.add_mem hx hy) (fun r x _ hx => ?_) hf
  rw [Subalgebra.smul_def, smul_eq_mul, mul_div_assoc]; exact R₃.mul_mem (h r.2) hx

theorem le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ Desingularization.LogRegularModels.spec A) : A ≤ R := by
  obtain ⟨p, _, rfl⟩ := h; exact fun x hx => Algebra.subset_adjoin (Or.inl hx)

theorem isIntegral_of_ringHom {B C : Type*} [CommRing B] [CommRing C] [Algebra B K] [Algebra C K] (f : B →+* C)
    (hf : ∀ b, algebraMap C K (f b) = algebraMap B K b) {x : K} (hx : IsIntegral B x) : IsIntegral C x := by
  obtain ⟨p, hp, he⟩ := hx
  refine ⟨p.map f, hp.map f, ?_⟩
  rw [Polynomial.eval₂_map]
  have : (algebraMap C K).comp f = algebraMap B K := RingHom.ext hf
  rw [this]; exact he

theorem isIntegral_mono {A B : Subalgebra k K} (h : A ≤ B) {x : K} (hx : IsIntegral A x) : IsIntegral B x :=
  isIntegral_of_ringHom (Subalgebra.inclusion h).toRingHom (fun _ => rfl) hx

theorem isIntegral_of_mem {A : Subalgebra k K} {x : K} (hx : x ∈ A) : IsIntegral A x :=
  isIntegral_algebraMap (R := A) (A := K) (x := ⟨x, hx⟩)

theorem le_normalization (A : Subalgebra k K) : A ≤ Desingularization.LogRegularModels.normalization A := fun _ hx =>
  Algebra.subset_adjoin (isIntegral_of_mem hx)

theorem isIntegral_of_mem_normalization {A : Subalgebra k K} {x : K} (hx : x ∈ Desingularization.LogRegularModels.normalization A) : IsIntegral A x := by
  induction hx using Algebra.adjoin_induction with
  | mem y hy => exact hy
  | algebraMap r => exact isIntegral_of_mem (A.algebraMap_mem r)
  | add y z _ _ hy hz => exact hy.add hz
  | mul y z _ _ hy hz => exact hy.mul hz

theorem mem_normalization_of_isIntegral (A : Subalgebra k K) {x : K} (hx : IsIntegral (Desingularization.LogRegularModels.normalization A) x) : x ∈ Desingularization.LogRegularModels.normalization A := by
  have h1 : ∀ y ∈ Desingularization.LogRegularModels.normalization A, y ∈ integralClosure A K := fun y hy => isIntegral_of_mem_normalization hy
  let f : Desingularization.LogRegularModels.normalization A →+* integralClosure A K :=
    { toFun := fun b => ⟨b.1, h1 b.1 b.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hx' : IsIntegral (integralClosure A K) x := isIntegral_of_ringHom f (fun _ => rfl) hx
  exact Algebra.subset_adjoin (isIntegral_trans (R := A) x hx')

theorem normalization_le {X R : Subalgebra k K} (h : X ≤ R) (hR : ∀ x, IsIntegral R x → x ∈ R) : Desingularization.LogRegularModels.normalization X ≤ R :=
  Algebra.adjoin_le fun x hx => hR x (isIntegral_mono h hx)

theorem mem_of_pow_mem_of_mem_spec (hB : LocalizationAxioms k) {A R : Subalgebra k K} (hA : ∀ x, IsIntegral A x → x ∈ A) (hR : R ∈ Desingularization.LogRegularModels.spec A)
    {y : K} {n : ℕ} (hn : 0 < n) (hy : y ^ n ∈ R) : y ∈ R := by
  obtain ⟨_, hl⟩ := (hB.spec_iff).1 hR
  obtain ⟨a, ha, b, hb, hu, e⟩ := hl.2 _ hy
  have hb0 : b ≠ 0 := hu.2.1
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have e2 : (b * y) ^ (m + 1) = a * b ^ m := by
    rw [mul_pow, e, pow_succ]; field_simp
  have hby : b * y ∈ A := hA _ (IsIntegral.of_pow hn (by rw [e2]; exact isIntegral_of_mem (A.mul_mem ha (A.pow_mem hb m))))
  have : y = (b * y) * b⁻¹ := by field_simp
  rw [this]; exact R.mul_mem (hl.1 hby) hu.2.2

end
end Desingularization.LogResolution.Torification.TorificationPreservesGood

end SpanInRadical

section CharacterArithmetic

open scoped BigOperators Pointwise
namespace Desingularization.LogResolution.Torification.TorificationPreservesGood
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.FrameTowers
universe u

section
variable {K : Type*} [Field K] {Λ : Type} [AddCommGroup Λ] {χ : Λ → K}
  (h0 : χ 0 = 1) (hm : ∀ x y, χ (x + y) = χ x * χ y)
include h0 hm

theorem character_nsmul (x : Λ) (n : ℕ) : χ (n • x) = χ x ^ n := by
  induction n with
  | zero => simp [h0]
  | succ n ih => rw [succ_nsmul, hm, ih, pow_succ]

theorem character_ne_zero (x : Λ) : χ x ≠ 0 := by
  intro h
  have := hm x (-x)
  rw [add_neg_cancel, h0, h, zero_mul] at this
  exact one_ne_zero this

theorem character_neg (x : Λ) : χ (-x) = (χ x)⁻¹ := by
  have := hm x (-x)
  rw [add_neg_cancel, h0] at this
  exact eq_inv_of_mul_eq_one_right this.symm

theorem character_sub (x y : Λ) : χ (x - y) = χ x / χ y := by
  rw [sub_eq_add_neg, hm, character_neg h0 hm, div_eq_mul_inv]

theorem character_zsmul (x : Λ) (n : ℤ) : χ (n • x) = χ x ^ n := by
  cases n with
  | ofNat n => rw [Int.ofNat_eq_natCast, natCast_zsmul, zpow_natCast, character_nsmul h0 hm]
  | negSucc n => rw [negSucc_zsmul, character_neg h0 hm, character_nsmul h0 hm, zpow_negSucc]

theorem character_mem_of_mem_closure {k : Type*} [Field k] [Algebra k K] {R : Subalgebra k K} {T : Set Λ}
    (hT : ∀ t ∈ T, χ t ∈ R) {x : Λ} (hx : x ∈ AddSubmonoid.closure T) : χ x ∈ R := by
  induction hx using AddSubmonoid.closure_induction with
  | mem y hy => exact hT y hy
  | zero => rw [h0]; exact R.one_mem
  | add y z _ _ hy hz => rw [hm]; exact R.mul_mem hy hz
end

theorem exists_finite_generating_of_isSplitWithOrderUnit {Λ : Type} [AddCommGroup Λ] {Q' : Set Λ} {a₀ : Λ} (h : IsSplitWithOrderUnit Q' a₀) :
    ∃ G : Set Λ, G.Finite ∧ G ⊆ Q' ∧ Q' ⊆ AddSubmonoid.closure G := by
  obtain ⟨r, f, ψ, Q'', ⟨G'', hG''⟩, -, -, hmem, -⟩ := h
  let φ₁ : (Fin r → ℤ) →+ Λ := ψ.symm.toAddMonoidHom.comp (AddMonoidHom.inl _ _)
  let φ₂ : (Fin f → ℤ) →+ Λ := ψ.symm.toAddMonoidHom.comp (AddMonoidHom.inr _ _)
  refine ⟨φ₁ '' G'' ∪ Set.range (fun j => φ₂ (Pi.single j 1)),
    (G''.finite_toSet.image _).union (Set.finite_range _), ?_, ?_⟩
  · rintro x (⟨a, ha, rfl⟩ | ⟨j, rfl⟩)
    · rw [hmem]
      have : ψ (φ₁ a) = (a, 0) := by simp [φ₁]
      rw [this]
      exact ⟨hG'' ▸ AddSubmonoid.subset_closure ha, fun _ => le_rfl⟩
    · rw [hmem]
      have : ψ (φ₂ (Pi.single j 1)) = (0, Pi.single j 1) := by simp [φ₂]
      rw [this]
      refine ⟨Q''.zero_mem, fun j' => ?_⟩
      by_cases hj : j' = j
      · subst hj; simp
      · simp [hj]
  · intro x hx
    rw [hmem] at hx
    obtain ⟨ha, hb⟩ := hx
    have hx : x = φ₁ (ψ x).1 + φ₂ (ψ x).2 := by
      apply ψ.injective; simp [φ₁, φ₂]
    rw [hx]
    refine AddSubmonoid.add_mem _ ?_ ?_
    · rw [← hG''] at ha
      generalize (ψ x).1 = a at ha ⊢
      induction ha using AddSubmonoid.closure_induction with
      | mem y hy => exact AddSubmonoid.subset_closure (Or.inl ⟨y, hy, rfl⟩)
      | zero => rw [map_zero]; exact AddSubmonoid.zero_mem _
      | add y z _ _ hy hz => rw [map_add]; exact AddSubmonoid.add_mem _ hy hz
    · rw [← Finset.univ_sum_single (ψ x).2, map_sum]
      refine AddSubmonoid.sum_mem _ fun j _ => ?_
      obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (hb j)
      have : (Pi.single j ((ψ x).2 j) : Fin f → ℤ) = n • Pi.single j 1 := by
        rw [hn]; ext j'; by_cases h : j' = j <;> simp [h]
      rw [this, map_nsmul]
      exact (AddSubmonoid.closure _).nsmul_mem (AddSubmonoid.subset_closure (Set.mem_union_right _ (Set.mem_range_self (f := fun j => φ₂ (Pi.single j 1)) j))) n

end Desingularization.LogResolution.Torification.TorificationPreservesGood

end CharacterArithmetic

section AdjoinCharacters

open scoped BigOperators Pointwise
namespace Desingularization.LogResolution.Torification.TorificationPreservesGood
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.FrameTowers
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

def adjoinCharacters (i : K →ₐ[k] K') (A₀ : Subalgebra k K) {Λ : Type} (χ : Λ → K') (Q : Set Λ) : Subalgebra k K' :=
  Algebra.adjoin k (i '' (A₀ : Set K) ∪ χ '' Q)

theorem map_mem_adjoinCharacters (i : K →ₐ[k] K') {A₀ : Subalgebra k K} {Λ : Type} (χ : Λ → K') (Q : Set Λ) {a : K}
    (ha : a ∈ A₀) : i a ∈ adjoinCharacters i A₀ χ Q := Algebra.subset_adjoin (Or.inl ⟨a, ha, rfl⟩)

theorem character_mem_adjoinCharacters (i : K →ₐ[k] K') (A₀ : Subalgebra k K) {Λ : Type} (χ : Λ → K') {Q : Set Λ} {x : Λ}
    (hx : x ∈ Q) : χ x ∈ adjoinCharacters i A₀ χ Q := Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩)

theorem adjoinCharacters_fg (i : K →ₐ[k] K') {A₀ : Subalgebra k K} {Λ : Type} [AddCommGroup Λ] {χ : Λ → K'} {Q : Set Λ} {a₀ : Λ}
    (h0 : χ 0 = 1) (hm : ∀ x y, χ (x + y) = χ x * χ y) (hA : A₀.FG) (hS : IsSplitWithOrderUnit Q a₀) : (adjoinCharacters i A₀ χ Q).FG := by
  obtain ⟨G₀, hG₀⟩ := hA
  obtain ⟨G, hGf, hGQ, hQG⟩ := exists_finite_generating_of_isSplitWithOrderUnit hS
  rw [Subalgebra.fg_def]
  refine ⟨i '' (G₀ : Set K) ∪ χ '' G, ((G₀.finite_toSet.image _).union (hGf.image _)), le_antisymm ?_ ?_⟩
  · apply Algebra.adjoin_mono
    apply Set.union_subset_union
    · exact Set.image_mono (fun x hx => hG₀ ▸ Algebra.subset_adjoin hx)
    · exact Set.image_mono hGQ
  · apply Algebra.adjoin_le
    rintro _ (⟨a, ha, rfl⟩ | ⟨x, hx, rfl⟩)
    · rw [← hG₀] at ha
      have : i a ∈ (Algebra.adjoin k (G₀ : Set K)).map i := ⟨a, ha, rfl⟩
      rw [AlgHom.map_adjoin] at this
      exact Algebra.adjoin_mono Set.subset_union_left this
    · exact character_mem_of_mem_closure h0 hm (fun t ht => Algebra.subset_adjoin (Or.inr ⟨t, ht, rfl⟩)) (hQG hx)

theorem generatesField_of_adjoin_eq_top (i : K →ₐ[k] K') (μ : K') (htop : IntermediateField.adjoin k (Set.range i ∪ {μ}) = ⊤)
    (B : Subalgebra k K') (A₀ : Subalgebra k K) (hA₀ : GeneratesField A₀) (hAB : ∀ a ∈ A₀, i a ∈ B) {t : K'} (ht : t ∈ B)
    {h : K} (hμ : t = i h * μ) (ht0 : t ≠ 0) : GeneratesField B := by
  have hle : IntermediateField.adjoin k (Set.range i ∪ {μ}) ≤ IntermediateField.adjoin k (B : Set K') := by
    rw [IntermediateField.adjoin_le_iff]
    have hiF : ∀ y, i y ∈ IntermediateField.adjoin k (B : Set K') := by
      intro y
      obtain ⟨a, ha, b, hb, -, rfl⟩ := hA₀ y
      rw [map_div₀]
      exact div_mem (IntermediateField.subset_adjoin _ _ (hAB a ha)) (IntermediateField.subset_adjoin _ _ (hAB b hb))
    rintro _ (⟨y, rfl⟩ | hy)
    · exact hiF y
    · rw [Set.mem_singleton_iff.1 hy]
      have hh : i h ≠ 0 := by rintro e; rw [e, zero_mul] at hμ; exact ht0 hμ
      have : μ = t / i h := by rw [hμ]; field_simp
      rw [this]; exact div_mem (IntermediateField.subset_adjoin _ _ ht) (hiF h)
  intro x
  have hx : x ∈ IntermediateField.adjoin k (B : Set K') := hle (htop ▸ IntermediateField.mem_top)
  rw [IntermediateField.mem_adjoin_iff_div] at hx
  obtain ⟨r, hr, s, hs, rfl⟩ := hx
  rw [Algebra.adjoin_eq] at hr hs
  by_cases h0 : s = 0
  · exact ⟨0, B.zero_mem, 1, B.one_mem, one_ne_zero, by simp [h0]⟩
  · exact ⟨r, hr, s, hs, h0, rfl⟩

theorem isPowerInvariant_adjoin (i : K →ₐ[k] K') (μ : K') (hμ : μ ≠ 0) (S : Set K') (hS : ∀ f ∈ S, IsPowerHomogeneous i μ f) :
    IsPowerInvariant i μ (Algebra.adjoin k S) := by
  intro f hf
  set H := {g | g ∈ Algebra.adjoin k S ∧ IsPowerHomogeneous i μ g}
  have hHH : H * H ⊆ H := by
    rintro _ ⟨a, ⟨ha, l, g, rfl⟩, b, ⟨hb, l', g', rfl⟩, rfl⟩
    refine ⟨Subalgebra.mul_mem _ ha hb, l + l', g * g', ?_⟩
    rw [map_mul, zpow_add₀ hμ]; ring
  induction hf using Algebra.adjoin_induction with
  | mem y hy => exact Submodule.subset_span ⟨Algebra.subset_adjoin hy, hS y hy⟩
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Subalgebra.one_mem _, 0, 1, by simp⟩)
  | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
  | mul y z _ _ hy hz =>
    exact Submodule.span_mono hHH (Submodule.span_mul_span k H H ▸ Submodule.mul_mem_mul hy hz)

end
end Desingularization.LogResolution.Torification.TorificationPreservesGood

end AdjoinCharacters

section TorificChartMonoid

open scoped BigOperators Pointwise
namespace Desingularization.LogResolution.Torification.TorificationPreservesGood
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.FrameTowers
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
theorem spanIn_subset_spanIn {R₁ R₂ : Subalgebra k K} (h : R₁ ≤ R₂) {T T' : Set K} (hT : T ⊆ Desingularization.LogRegularModels.spanIn R₂ T') :
    Desingularization.LogRegularModels.spanIn R₁ T ⊆ Desingularization.LogRegularModels.spanIn R₂ T' := by
  intro x hx
  have h1 : x ∈ Desingularization.LogRegularModels.spanIn R₂ (Desingularization.LogRegularModels.spanIn R₁ T) := Submodule.subset_span hx
  rw [spanIn_spanIn h] at h1
  have h2 : Desingularization.LogRegularModels.spanIn R₂ T ⊆ Desingularization.LogRegularModels.spanIn R₂ (Desingularization.LogRegularModels.spanIn R₂ T') := fun y hy => Submodule.span_mono hT hy
  rw [spanIn_spanIn le_rfl] at h2
  exact h2 h1
end

theorem mem_torificChartMonoid_of_mem_extendedMonoid {r c M : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {wt : ExponentLattice r c →+ ℤ} {g : Fin M → ExponentLattice r c}
    {x : ExponentLattice r c} (hx : x ∈ extendedMonoid Q c) : x ∈ torificChartMonoid Q wt g :=
  ⟨1, one_pos, by rw [one_nsmul]; exact AddSubmonoid.subset_closure (Or.inl hx)⟩

theorem add_mem_torificChartMonoid {r c M : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {wt : ExponentLattice r c →+ ℤ} {g : Fin M → ExponentLattice r c}
    {x y : ExponentLattice r c} (hx : x ∈ torificChartMonoid Q wt g) (hy : y ∈ torificChartMonoid Q wt g) : x + y ∈ torificChartMonoid Q wt g := by
  obtain ⟨n, hn, hx⟩ := hx
  obtain ⟨m, hm, hy⟩ := hy
  refine ⟨n * m, Nat.mul_pos hn hm, ?_⟩
  have e1 : (n * m) • x = m • n • x := by rw [smul_smul, mul_comm]
  have e2 : (n * m) • y = n • m • y := by rw [smul_smul]
  rw [smul_add, e1, e2]
  exact AddSubmonoid.add_mem _ (AddSubmonoid.nsmul_mem _ hx m) (AddSubmonoid.nsmul_mem _ hy n)

theorem nsmul_mem_torificChartMonoid {r c M : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {wt : ExponentLattice r c →+ ℤ} {g : Fin M → ExponentLattice r c}
    {x : ExponentLattice r c} (hx : x ∈ torificChartMonoid Q wt g) (m : ℕ) : m • x ∈ torificChartMonoid Q wt g := by
  obtain ⟨n, hn, hx⟩ := hx
  exact ⟨n, hn, by rw [smul_comm]; exact AddSubmonoid.nsmul_mem _ hx m⟩

theorem mk_zero_zero_mem_extendedMonoid {r c : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (z : ℤ) : ((0, 0, z) : ExponentLattice r c) ∈ extendedMonoid Q c :=
  ⟨Q.zero_mem, fun _ => le_rfl⟩

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
  {i : K →ₐ[k] K'} {μ : K'} {M : ℕ} {g : K} {R' : Subalgebra k K'}

theorem span_torificIdeal_eq_prod {R'' : Subalgebra k K'} (h : R' ≤ R'') :
    Submodule.span R'' (torificIdeal i μ M R') = ∏ l : Fin M, Submodule.span R'' (Desingularization.LogResolution.FrameTowers.weightIdeal i μ (l : ℕ) R') := by
  rw [Submodule.prod_span]
  apply SetLike.coe_injective
  show Desingularization.LogRegularModels.spanIn R'' (Desingularization.LogRegularModels.spanIn R' _) = Desingularization.LogRegularModels.spanIn R'' _
  rw [spanIn_spanIn h]
  congr 1
  ext f
  rw [Set.mem_fintype_prod]
  constructor
  · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha, rfl⟩

theorem exists_span_weightIdeal_eq_singleton (hB : LocalizationAxioms k) {R'' : Subalgebra k K'} (hL : IsLocalSubring R'') (h : R' ≤ R'') {j : K'} (hj0 : j ≠ 0)
    (hj : Submodule.span R'' (torificIdeal i μ M R') = Submodule.span R'' {j}) (l : Fin M) :
    ∃ a, a ≠ 0 ∧ Submodule.span R'' (Desingularization.LogResolution.FrameTowers.weightIdeal i μ (l : ℕ) R') = Submodule.span R'' {a} := by
  classical
  rw [span_torificIdeal_eq_prod h, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ l)] at hj
  exact hB.princ_factor hL hj0 hj

variable (D : HomogeneousLogCoords i μ M g R')

theorem homogeneousLogCoords_character_zero : D.χ 0 = 1 := D.char.1
theorem homogeneousLogCoords_character_add : ∀ x y, D.χ (x + y) = D.χ x * D.χ y := D.char.2.1
theorem homogeneousLogCoords_character_ne_zero (x : ExponentLattice D.r D.c) : D.χ x ≠ 0 := character_ne_zero (homogeneousLogCoords_character_zero D) (homogeneousLogCoords_character_add D) x

theorem character_mem_spanIn_image {R'' : Subalgebra k K'} (h : R' ≤ R'') {l : ℤ} {S : Set (ExponentLattice D.r D.c)}
    (hS : ∀ m ∈ extendedMonoid D.Q D.c, D.wt m = l → ∃ s ∈ S, m - s ∈ extendedMonoid D.Q D.c) {m : ExponentLattice D.r D.c} (hm : m ∈ extendedMonoid D.Q D.c)
    (hw : D.wt m = l) : D.χ m ∈ Desingularization.LogRegularModels.spanIn R'' (D.χ '' S) := by
  obtain ⟨s, hs, hms⟩ := hS m hm hw
  have e : D.χ m = D.χ (m - s) * D.χ s := by rw [← homogeneousLogCoords_character_add D, sub_add_cancel]
  rw [e]
  exact Submodule.smul_mem _ (⟨D.χ (m - s), h (D.mem _ hms)⟩ : R'') (Submodule.subset_span ⟨s, hs, rfl⟩)

theorem spanIn_weightIdeal_eq {R'' : Subalgebra k K'} (h : R' ≤ R'') (l : ℕ) {S : Set (ExponentLattice D.r D.c)}
    (hS1 : ∀ s ∈ S, s ∈ extendedMonoid D.Q D.c ∧ D.wt s = l)
    (hS2 : ∀ m ∈ extendedMonoid D.Q D.c, D.wt m = l → ∃ s ∈ S, m - s ∈ extendedMonoid D.Q D.c) :
    Desingularization.LogRegularModels.spanIn R'' (Desingularization.LogResolution.FrameTowers.weightIdeal i μ l R') = Desingularization.LogRegularModels.spanIn R'' (D.χ '' S) := by
  apply subset_antisymm
  · apply spanIn_subset_spanIn le_rfl
    show Desingularization.LogRegularModels.spanIn R' _ ⊆ _
    apply spanIn_subset_spanIn h
    rintro f ⟨hf, g', rfl⟩
    have hf' := D.span l _ hf ⟨g', by rw [zpow_natCast]⟩
    refine spanIn_subset_spanIn (fun x hx => ?_) ?_ hf'
    · obtain ⟨y, hy, rfl⟩ := hx; exact h hy
    · rintro _ ⟨x, hx, hw, rfl⟩; exact character_mem_spanIn_image D h hS2 hx hw
  · refine spanIn_subset_spanIn le_rfl ?_
    rintro _ ⟨s, hs, rfl⟩
    apply Submodule.subset_span
    apply Submodule.subset_span
    obtain ⟨g', e⟩ := D.hwt s
    refine ⟨D.mem s (hS1 s hs).1, g', ?_⟩
    rw [e, (hS1 s hs).2, zpow_natCast]

theorem exists_spanIn_image_eq_singleton (hB : LocalizationAxioms k) {R'' : Subalgebra k K'} (hL : IsLocalSubring R'') (h : R' ≤ R'') {j : K'} (hj0 : j ≠ 0)
    (hj : Submodule.span R'' (torificIdeal i μ M R') = Submodule.span R'' {j}) (S : ℤ → Set (ExponentLattice D.r D.c))
    (hS1 : ∀ l, ∀ s ∈ S l, s ∈ extendedMonoid D.Q D.c ∧ D.wt s = l)
    (hS2 : ∀ l, ∀ m ∈ extendedMonoid D.Q D.c, D.wt m = l → ∃ s ∈ S l, m - s ∈ extendedMonoid D.Q D.c) (l : Fin M) :
    ∃ s ∈ S (l : ℕ), Desingularization.LogRegularModels.spanIn R'' (D.χ '' S (l : ℕ)) = Desingularization.LogRegularModels.spanIn R'' {D.χ s} := by
  obtain ⟨a, ha, e⟩ := exists_span_weightIdeal_eq_singleton hB hL h hj0 hj l
  have e2 : Desingularization.LogRegularModels.spanIn R'' (D.χ '' S (l : ℕ)) = Desingularization.LogRegularModels.spanIn R'' {a} := by
    rw [← spanIn_weightIdeal_eq D h l (hS1 _) (hS2 _)]
    unfold Desingularization.LogRegularModels.spanIn; rw [e]
  obtain ⟨t, ⟨s, hs, rfl⟩, -, e3⟩ := hB.gen_of_princ hL ha e2
  exact ⟨s, hs, e3⟩

theorem character_sub_mem_of_spanIn_eq_singleton {R'' : Subalgebra k K'} (h : R' ≤ R'') {S : Set (ExponentLattice D.r D.c)} {l : ℤ}
    (hS2 : ∀ m ∈ extendedMonoid D.Q D.c, D.wt m = l → ∃ s ∈ S, m - s ∈ extendedMonoid D.Q D.c) {s₀ : ExponentLattice D.r D.c}
    (e : Desingularization.LogRegularModels.spanIn R'' (D.χ '' S) = Desingularization.LogRegularModels.spanIn R'' {D.χ s₀}) {m : ExponentLattice D.r D.c} (hm : m ∈ extendedMonoid D.Q D.c) (hw : D.wt m = l) :
    D.χ (m - s₀) ∈ R'' := by
  have := character_mem_spanIn_image D h hS2 hm hw
  rw [e, mem_spanIn_singleton] at this
  obtain ⟨r, hr, e'⟩ := this
  rw [character_sub (homogeneousLogCoords_character_zero D) (homogeneousLogCoords_character_add D), e', mul_div_cancel_right₀ _ (homogeneousLogCoords_character_ne_zero D _)]
  exact hr

theorem character_mem_of_mem_torificChartMonoid (hB : LocalizationAxioms k) {N R'' : Subalgebra k K'} (hN : ∀ x, IsIntegral N x → x ∈ N) (hR : R'' ∈ Desingularization.LogRegularModels.spec N)
    (h : R' ≤ R'') (gl : Fin M → ExponentLattice D.r D.c)
    (hg : ∀ l : Fin M, ∀ m ∈ extendedMonoid D.Q D.c, D.wt m = (l : ℕ) → D.χ (m - gl l) ∈ R'')
    {x : ExponentLattice D.r D.c} (hx : x ∈ torificChartMonoid D.Q D.wt gl) : D.χ x ∈ R'' := by
  obtain ⟨n, hn, hx⟩ := hx
  have : D.χ (n • x) ∈ R'' := character_mem_of_mem_closure (homogeneousLogCoords_character_zero D) (homogeneousLogCoords_character_add D) (by
    rintro t (ht | ⟨l, m, hm, hw, rfl⟩)
    · exact h (D.mem t ht)
    · exact hg l m hm hw) hx
  rw [character_nsmul (homogeneousLogCoords_character_zero D) (homogeneousLogCoords_character_add D)] at this
  exact mem_of_pow_mem_of_mem_spec hB hN hR hn this

end
end Desingularization.LogResolution.Torification.TorificationPreservesGood

end TorificChartMonoid

section LogRegularTorificChart

open scoped BigOperators Pointwise
namespace Desingularization.LogResolution.Torification.TorificationPreservesGood
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.FrameTowers
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
  {i : K →ₐ[k] K'} {μ : K'} {M : ℕ} {g : K} {R' : Subalgebra k K'}

theorem isUnitIn_of_dominates {R₃ R'' : Subalgebra k K'} (hd : Desingularization.LogRegularModels.Dominates R'' R₃) {u : K'} (hu : u ∈ R₃)
    (hu' : Desingularization.LogRegularModels.IsUnitIn R'' u) : Desingularization.LogRegularModels.IsUnitIn R₃ u := by
  by_contra hn
  exact (hd.2 ⟨hu, hn⟩).2 hu'

end
end Desingularization.LogResolution.Torification.TorificationPreservesGood

end LogRegularTorificChart

section LogRegularComap

open scoped BigOperators Pointwise
namespace Desingularization.LogResolution.Torification.TorificationPreservesGood
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.FrameTowers
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem zpow_mem_of_mem_of_inv_mem {S : Subalgebra k K'} {u : K'} (hu : u ∈ S) (hu' : u⁻¹ ∈ S) (n : ℤ) : u ^ n ∈ S := by
  cases n with
  | ofNat n => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact S.pow_mem hu n
  | negSucc n => rw [zpow_negSucc, ← inv_pow]; exact S.pow_mem hu' _

theorem mem_radical_comap_of_map_mem_radical (i : K →ₐ[k] K') {R : Subalgebra k K'} {x y : K} (hy : y ≠ 0) (h : i x ∈ Desingularization.LogRegularModels.radical R {i y}) :
    x ∈ Desingularization.LogRegularModels.radical (R.comap i) {y} := by
  rw [mem_radical_singleton] at h ⊢
  obtain ⟨hx, n, r, hr, e⟩ := h
  have hiy : i y ≠ 0 := by rw [ne_eq, map_eq_zero]; exact hy
  refine ⟨hx, n, x ^ n / y, ?_, by rw [div_mul_cancel₀ _ hy]⟩
  show i (x ^ n / y) ∈ R
  rw [map_div₀, map_pow, e, mul_div_cancel_right₀ _ hiy]; exact hr

theorem apply_zero_zero_eq_mul_apply_zero_zero_one {r c : ℕ} (wt : ExponentLattice r c →+ ℤ) (z : ℤ) : wt ((0, 0, z) : ExponentLattice r c) = z * wt (0, 0, 1) := by
  have : ((0, 0, z) : ExponentLattice r c) = z • ((0, 0, 1) : ExponentLattice r c) := by ext <;> simp
  rw [this, map_zsmul, smul_eq_mul]

end
end Desingularization.LogResolution.Torification.TorificationPreservesGood

end LogRegularComap
