module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.DescentIdeal

@[expose] public section

section LocalUnitsAndSpans

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.NormalizedAdjoinUnit
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

lemma mem_spanIn_singleton {R : Subalgebra k K} {x y : K} : x ∈ spanIn R {y} ↔ ∃ r ∈ R, x = r * y := by
  unfold spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, by rw [Subalgebra.smul_def, smul_eq_mul]⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨⟨r, hr⟩, by rw [Subalgebra.smul_def, smul_eq_mul]⟩

lemma subset_spanIn {R : Subalgebra k K} {T : Set K} : T ⊆ spanIn R T := fun _ h => Submodule.subset_span h

lemma spanIn_subset_of_subset_spanIn {R : Subalgebra k K} {T T' : Set K} (h : T ⊆ spanIn R T') : spanIn R T ⊆ spanIn R T' := by
  unfold spanIn at *
  exact Submodule.span_le.mpr h

lemma spanIn_mono {R : Subalgebra k K} {T T' : Set K} (h : T ⊆ T') : spanIn R T ⊆ spanIn R T' :=
  spanIn_subset_of_subset_spanIn (h.trans subset_spanIn)

lemma zero_mem_spanIn {R : Subalgebra k K} {T : Set K} : (0 : K) ∈ spanIn R T := Submodule.zero_mem _

lemma add_mem_spanIn {R : Subalgebra k K} {T : Set K} {x y : K} (hx : x ∈ spanIn R T) (hy : y ∈ spanIn R T) :
    x + y ∈ spanIn R T := Submodule.add_mem _ hx hy

lemma mul_mem_spanIn {R : Subalgebra k K} {T : Set K} {r x : K} (hr : r ∈ R) (hx : x ∈ spanIn R T) :
    r * x ∈ spanIn R T := by
  have : (⟨r, hr⟩ : R) • x ∈ Submodule.span R T := Submodule.smul_mem _ _ hx
  rwa [Subalgebra.smul_def, smul_eq_mul] at this

lemma spanIn_induction {R : Subalgebra k K} {T : Set K} {p : K → Prop} (h0 : p 0) (hT : ∀ x ∈ T, p x)
    (hadd : ∀ x y, p x → p y → p (x + y)) (hmul : ∀ r ∈ R, ∀ x, p x → p (r * x)) {x : K}
    (hx : x ∈ spanIn R T) : p x := by
  unfold spanIn at hx
  induction hx using Submodule.span_induction with
  | mem x h => exact hT x h
  | zero => exact h0
  | add x y _ _ hx hy => exact hadd x y hx hy
  | smul r x _ hx =>
    rw [Subalgebra.smul_def, smul_eq_mul]
    exact hmul r r.2 x hx

lemma spanIn_subset_spanIn_of_le {R S : Subalgebra k K} (hRS : R ≤ S) {T T' : Set K} (h : T ⊆ spanIn S T') :
    spanIn R T ⊆ spanIn S T' := fun x hx =>
  spanIn_induction zero_mem_spanIn h (fun _ _ => add_mem_spanIn)
    (fun r hr _ hx => mul_mem_spanIn (hRS hr) hx) hx

lemma spanIn_spanIn {R S : Subalgebra k K} (hRS : R ≤ S) {T : Set K} : spanIn S (spanIn R T) = spanIn S T := by
  apply Set.Subset.antisymm
  · exact spanIn_subset_of_subset_spanIn (spanIn_subset_spanIn_of_le hRS subset_spanIn)
  · exact spanIn_mono subset_spanIn

lemma spanIn_union_subset {R : Subalgebra k K} {T T' U : Set K} (h : T ⊆ spanIn R U) (h' : T' ⊆ spanIn R U) :
    spanIn R (T ∪ T') ⊆ spanIn R U := spanIn_subset_of_subset_spanIn (Set.union_subset h h')

lemma dominates_trans {R S T : Subalgebra k K} (h1 : Dominates R S) (h2 : Dominates S T) : Dominates R T :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

lemma dominates_refl (R : Subalgebra k K) : Dominates R R := ⟨le_rfl, le_rfl⟩

lemma isUnitIn_comap_iff (i : K →ₐ[k] K') {R' : Subalgebra k K'} {x : K} : IsUnitIn (R'.comap i) x ↔ IsUnitIn R' (i x) := by
  unfold IsUnitIn
  rw [Subalgebra.mem_comap, Subalgebra.mem_comap, map_inv₀, map_ne_zero]

lemma isLocalSubalgebra_comap (i : K →ₐ[k] K') {R' : Subalgebra k K'} (h : IsLocalSubalgebra R') : IsLocalSubalgebra (R'.comap i) := by
  intro x hx
  rw [isUnitIn_comap_iff, isUnitIn_comap_iff, map_sub, map_one]
  exact h (i x) hx

lemma isNormal_comap (i : K →ₐ[k] K') {R' : Subalgebra k K'} (h : IsNormal R') : IsNormal (R'.comap i) := by
  intro x hx
  let φ : (R'.comap i) →+* R' :=
    (i.toRingHom.comp (R'.comap i).val.toRingHom).codRestrict R' (fun y => y.2)
  have hφ : (algebraMap R' K').comp φ = i.toRingHom.comp (algebraMap (R'.comap i) K) := by
    ext y; rfl
  have := IsIntegral.map_of_comp_eq φ i.toRingHom hφ hx
  exact h _ this

lemma span_singleton_mul_span_singleton {S : Subalgebra k K} (g f : K) :
    (Submodule.span S {g} * Submodule.span S {f} : Submodule S K) = Submodule.span S {g * f} := by
  rw [Submodule.span_mul_span, Set.singleton_mul_singleton]

lemma le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ spec A) : A ≤ R := by
  obtain ⟨p, _, rfl⟩ := h
  intro x hx
  exact Algebra.subset_adjoin (Or.inl hx)

lemma le_normalization (C : Subalgebra k K) : C ≤ GlobalPresentations.normalization C := by
  intro x hx
  exact Algebra.subset_adjoin (show IsIntegral C x from isIntegral_algebraMap (x := (⟨x, hx⟩ : C)))

lemma mem_of_mem_spec_normalization_adjoin {T : Set K} {R : Subalgebra k K} (h : R ∈ spec (GlobalPresentations.normalization (Algebra.adjoin k T)))
    {x : K} (hx : x ∈ T) : x ∈ R :=
  le_of_mem_spec h (le_normalization _ (Algebra.subset_adjoin hx))

lemma mem_map_iff (i : K →ₐ[k] K') {R : Subalgebra k K} {x : K} : i x ∈ R.map i ↔ x ∈ R := by
  rw [Subalgebra.mem_map]
  constructor
  · rintro ⟨y, hy, he⟩
    rwa [← i.toRingHom.injective he]
  · intro hx
    exact ⟨x, hx, rfl⟩

lemma isUnitIn_map_iff (i : K →ₐ[k] K') {R : Subalgebra k K} {x : K} : IsUnitIn (R.map i) (i x) ↔ IsUnitIn R x := by
  unfold IsUnitIn
  rw [← map_inv₀, mem_map_iff, mem_map_iff, map_ne_zero]

lemma dominates_comap_of_dominates_map (i : K →ₐ[k] K') {R' : Subalgebra k K'} {R : Subalgebra k K}
    (h : Dominates R' (R.map i)) : Dominates (R'.comap i) R := by
  refine ⟨fun x hx => id (h.1 ((mem_map_iff i).mpr hx)), ?_⟩
  rintro x ⟨hx, hu⟩
  have : i x ∈ nonUnitsIn R' := h.2 ⟨(mem_map_iff i).mpr hx, fun h' => hu ((isUnitIn_map_iff i).mp h')⟩
  exact ⟨id this.1, fun h' => this.2 ((isUnitIn_comap_iff i).mp h')⟩

theorem zpow_mem_of_inv_mem {S : Subalgebra k K'} {v : K'} (h1 : v ∈ S) (h2 : v⁻¹ ∈ S) (n : ℤ) : v ^ n ∈ S := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast]
    exact S.pow_mem h1 m
  · rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact S.pow_mem h2 m

theorem pow_mul_zpow_neg_eq_zpow_neg_mul_pow (y c μ : K') (M : ℕ) (e : ℤ) (hμ : μ ≠ 0) :
    y ^ M * c ^ (-e) = (μ ^ M * c) ^ (-e) * (y * μ ^ e) ^ M := by
  rw [mul_zpow, mul_pow, ← zpow_natCast (μ ^ e), ← zpow_mul, ← zpow_natCast μ M, ← zpow_mul]
  have : μ ^ ((M : ℤ) * -e) * μ ^ (e * (M : ℤ)) = 1 := by
    rw [← zpow_add₀ hμ]; ring_nf; simp
  calc y ^ M * c ^ (-e) = (μ ^ ((M : ℤ) * -e) * μ ^ (e * (M : ℤ))) * (c ^ (-e) * y ^ M) := by
        rw [this]; ring
    _ = _ := by ring

lemma isUnitIn_mul {R : Subalgebra k K} {x y : K} (hx : IsUnitIn R x) (hy : IsUnitIn R y) : IsUnitIn R (x * y) :=
  ⟨R.mul_mem hx.1 hy.1, mul_ne_zero hx.2.1 hy.2.1, by rw [mul_inv]; exact R.mul_mem hx.2.2 hy.2.2⟩

lemma isUnitIn_inv {R : Subalgebra k K} {x : K} (hx : IsUnitIn R x) : IsUnitIn R x⁻¹ :=
  ⟨hx.2.2, inv_ne_zero hx.2.1, by rw [inv_inv]; exact hx.1⟩

lemma isUnitIn_div_of_spanIn_eq {R : Subalgebra k K} {x y : K} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : spanIn R {x} = spanIn R {y}) : IsUnitIn R (x / y) := by
  have h1 : x ∈ spanIn R {y} := by rw [← h]; exact Submodule.subset_span rfl
  have h2 : y ∈ spanIn R {x} := by rw [h]; exact Submodule.subset_span rfl
  obtain ⟨r, hr, he⟩ := mem_spanIn_singleton.mp h1
  obtain ⟨s, hs, he'⟩ := mem_spanIn_singleton.mp h2
  refine ⟨?_, div_ne_zero hx hy, ?_⟩
  · have : x / y = r := by rw [he, mul_div_cancel_right₀ r hy]
    rw [this]
    exact hr
  · have : (x / y)⁻¹ = s := by rw [inv_div, he', mul_div_cancel_right₀ s hx]
    rw [this]
    exact hs

lemma spanIn_eq_spanIn_singleton_of_mem {R : Subalgebra k K} {S : Set K} {f : K} (hf : f ∈ S)
    (h : ∀ x ∈ S, x ∈ spanIn R {f}) : spanIn R S = spanIn R {f} := by
  unfold spanIn
  congr 1
  apply le_antisymm
  · exact Submodule.span_le.mpr h
  · exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (Submodule.subset_span hf))

lemma dominates_map_of_dominates_comap (i : K →ₐ[k] K') {R' : Subalgebra k K'} {R : Subalgebra k K}
    (h : Dominates (R'.comap i) R) : Dominates R' (R.map i) := by
  refine ⟨?_, ?_⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.mp hy
    exact id (h.1 hx)
  · rintro y ⟨hy, hu⟩
    obtain ⟨x, hx, rfl⟩ := Subalgebra.mem_map.mp hy
    have : x ∈ nonUnitsIn (R'.comap i) := h.2 ⟨hx, fun h' => hu ((isUnitIn_map_iff i).mpr h')⟩
    exact ⟨id this.1, fun h' => this.2 ((isUnitIn_comap_iff i).mpr h')⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.NormalizedAdjoinUnit

end LocalUnitsAndSpans

section NormalizationMonotonicity

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.NormalizedAdjoinUnit
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

lemma isIntegral_of_le (hB : SubalgebraSpecProperties k) {X Y : Subalgebra k K} (h : X ≤ Y) {x : K} (hx : IsIntegral X x) :
    IsIntegral Y x := by
  rw [hB.normal_val] at hx ⊢
  exact fun O hO hYO => hx O hO (h.trans hYO)

lemma normalization_le (hB : SubalgebraSpecProperties k) {X L : Subalgebra k K} (hL : IsNormal L) (h : X ≤ L) :
    GlobalPresentations.normalization X ≤ L := by
  refine Algebra.adjoin_le ?_
  intro x hx
  exact hL x (isIntegral_of_le hB h hx)

lemma normalization_mono (hB : SubalgebraSpecProperties k) {X Y : Subalgebra k K} (h : X ≤ Y) :
    GlobalPresentations.normalization X ≤ GlobalPresentations.normalization Y := by
  refine Algebra.adjoin_le ?_
  intro x hx
  exact Algebra.subset_adjoin (isIntegral_of_le hB h hx)

lemma isNormal_normalization (hB : SubalgebraSpecProperties k) (X : Subalgebra k K) : IsNormal (GlobalPresentations.normalization X) := by
  intro x hx
  apply Algebra.subset_adjoin
  show IsIntegral X x
  rw [hB.normal_val] at hx ⊢
  intro O hO hXO
  apply hx O hO
  refine Algebra.adjoin_le ?_
  intro y hy
  have hy' : IsIntegral X y := hy
  rw [hB.normal_val] at hy'
  exact hy' O hO hXO

lemma normalization_eq_self (hB : SubalgebraSpecProperties k) {C : Subalgebra k K} (hC : IsNormal C) : GlobalPresentations.normalization C = C :=
  le_antisymm (normalization_le hB hC le_rfl) (le_normalization C)

lemma isUnitIn_of_dominates {R' L : Subalgebra k K} (hd : Dominates R' L) {b : K} (hb : b ∈ L) (hu : IsUnitIn R' b) :
    IsUnitIn L b := by
  by_contra hn
  exact (hd.2 ⟨hb, hn⟩).2 hu

lemma le_of_mem_spec_of_dominates (hB : SubalgebraSpecProperties k) {A R R' L : Subalgebra k K} (hR : R ∈ spec A) (hAL : A ≤ L)
    (hd : Dominates R' L) (hRR' : R ≤ R') : R ≤ L := by
  obtain ⟨-, -, hfr⟩ := hB.spec_iff.mp hR
  intro x hx
  obtain ⟨a, ha, b, hb, hU, rfl⟩ := hfr x hx
  have hU' : IsUnitIn R' b := ⟨hRR' hU.1, hU.2.1, hRR' hU.2.2⟩
  have hUL := isUnitIn_of_dominates hd (hAL hb) hU'
  rw [div_eq_mul_inv]
  exact L.mul_mem (hAL ha) hUL.2.2

lemma mem_of_pow_mem_of_isNormal {L : Subalgebra k K} (hL : IsNormal L) {x : K} {n : ℕ} (hn : 0 < n) (h : x ^ n ∈ L) : x ∈ L := by
  apply hL
  have hI : IsIntegral L (x ^ n) := isIntegral_algebraMap (R := L) (A := K) (x := ⟨_, h⟩)
  exact IsIntegral.of_pow hn hI

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.NormalizedAdjoinUnit

end NormalizationMonotonicity

section PrincipalProductSpans

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.NormalizedAdjoinUnit
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

lemma exists_of_mem_normalizedBlowup (hB : SubalgebraSpecProperties k) {W : BirationalSpace k K} {J : IdealSheaf k K}
    {R' : Subalgebra k K} (h : R' ∈ normalizedBlowup W J) : ∃ R ∈ W, Dominates R' R ∧ BirationalSubalgebras.IsLocalSubalgebra R' ∧ ∃ j ∈ J R, j ≠ 0 := by
  obtain ⟨R, hR, j, hj, hj0, A, -, hA, hd⟩ := h
  exact ⟨R, hR, hd, (hB.spec_iff.mp hA).1, j, hj, hj0⟩

lemma spanIn_pullback {W : BirationalSpace k K} {J : IdealSheaf k K} {R : Subalgebra k K} : spanIn R (pullback W J R) = pullback W J R := by
  unfold pullback
  exact spanIn_spanIn le_rfl

lemma spanIn_union_eq_right_of_subset {R : Subalgebra k K} {X Y : Set K} (hY : spanIn R Y = Y) (hX : X ⊆ Y) :
    spanIn R (X ∪ Y) = Y := by
  apply Set.Subset.antisymm
  · have hYs : Y ⊆ spanIn R Y := subset_spanIn
    have h := spanIn_union_subset (R := R) (U := Y) (hX.trans hYs) hYs
    rw [hY] at h
    exact h
  · exact fun y hy => spanIn_mono Set.subset_union_right (subset_spanIn hy)

lemma spanIn_union_eq_left_of_subset {R : Subalgebra k K} {X Y : Set K} (hY : spanIn R Y = Y) (hX : X ⊆ Y) :
    spanIn R (Y ∪ X) = Y := by
  rw [Set.union_comm]
  exact spanIn_union_eq_right_of_subset hY hX

lemma spanIn_products_eq_span_mul {R : Subalgebra k K} {I J : Set K} :
    spanIn R {f | ∃ a ∈ I, ∃ b ∈ J, f = a * b} =
      ((Submodule.span R I * Submodule.span R J : Submodule R K) : Set K) := by
  rw [Submodule.span_mul_span]
  unfold spanIn
  congr 2
  ext f
  simp only [Set.mem_ofPred_eq, Set.mem_mul]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩

lemma exists_spanIn_eq_singleton_of_products_principal (hB : SubalgebraSpecProperties k) {R : Subalgebra k K} (hR : IsLocalSubalgebra R) {I J : Set K} {g : K} (hg : g ≠ 0)
    (h : spanIn R {f | ∃ a ∈ I, ∃ b ∈ J, f = a * b} = spanIn R {g}) :
    ∃ a, a ≠ 0 ∧ spanIn R I = spanIn R {a} := by
  rw [spanIn_products_eq_span_mul] at h
  have h' : (Submodule.span R I * Submodule.span R J : Submodule R K) = Submodule.span R {g} :=
    SetLike.coe_set_eq.mp h
  obtain ⟨a, ha, hI⟩ := hB.princ_factor hR hg h'
  exact ⟨a, ha, by unfold spanIn; rw [hI]⟩
end

section
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

lemma exists_pullback_eq_spanIn_singleton_of_mem_quotientOpen (hB : SubalgebraSpecProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) {A : LocalizedFrame k} {N M : ℕ} {a b : IdealSheaf k A.K}
    (hs : IsCoherentIdeal A.space (quotientCenterIdeal A N M a b)) {R₀ : Subalgebra k A.K} (hR₀ : R₀ ∈ quotientOpen A N M a b) :
    ∃ f₀ g₀ : A.K, f₀ ≠ 0 ∧ g₀ ≠ 0 ∧ pullback A.space a R₀ = spanIn R₀ {f₀} ∧ pullback A.space b R₀ = spanIn R₀ {g₀} := by
  obtain ⟨hnbl, hab, hπ⟩ := hR₀
  obtain ⟨R, hR, hd, hl, j, hj, hj0⟩ := exists_of_mem_normalizedBlowup hB hnbl
  obtain ⟨-, -, hpr, -⟩ := hN.var A.F.var hs
  obtain ⟨t, ht⟩ := hpr R₀ hnbl
  have hex : ∃ R ∈ A.space, Dominates R₀ R := ⟨R, hR, hd⟩
  have hjp : j ∈ pullback A.space (quotientCenterIdeal A N M a b) R₀ := subset_spanIn ⟨R, hR, hd, hj⟩
  have ht0 : t ≠ 0 := by
    rintro rfl
    rw [ht] at hjp
    obtain ⟨r, -, hr⟩ := mem_spanIn_singleton.mp hjp
    exact hj0 (by rw [hr, mul_zero])
  have e1 := (hI.pull_ops (I := addIdeal a b) (J := addIdeal a (mulIdeal (powIdeal A.boundaryIdeal (N * M)) b)) A.F.var hl hex).1
  have e2 := (hI.pull_ops (I := a) (J := b) A.F.var hl hex).2.1
  have e3 := (hI.pull_ops (I := a) (J := mulIdeal (powIdeal A.boundaryIdeal (N * M)) b) A.F.var hl hex).2.1
  have e4 := (hI.pull_ops (I := powIdeal A.boundaryIdeal (N * M)) (J := b) A.F.var hl hex).1
  have e5 := (hI.pull_ops (I := A.boundaryIdeal) (J := b) A.F.var hl hex).2.2 (N * M)
  have e6 : pullback A.space A.boundaryIdeal R₀ = A.boundaryIdeal R₀ :=
    hI.pull_pull A.F.var A.F.var (fun R' hR' => ⟨R', hR', dominates_refl R'⟩) hl hex
  have hP1 : pullback A.space (addIdeal a b) R₀ = pullback A.space b R₀ := by
    rw [e2]
    unfold addIdeal
    exact spanIn_union_eq_right_of_subset spanIn_pullback hab
  have hmul : pullback A.space (mulIdeal (powIdeal A.boundaryIdeal (N * M)) b) R₀ = mulIdeal (powIdeal A.boundaryIdeal (N * M)) (pullback A.space b) R₀ := by
    rw [e4]
    unfold mulIdeal
    rw [e5]
    unfold powIdeal
    rw [e6]
  have hP2 : pullback A.space (addIdeal a (mulIdeal (powIdeal A.boundaryIdeal (N * M)) b)) R₀ = pullback A.space a R₀ := by
    rw [e3]
    unfold addIdeal
    rw [hmul]
    exact spanIn_union_eq_left_of_subset spanIn_pullback hπ
  have hs0 : pullback A.space (quotientCenterIdeal A N M a b) R₀ =
      spanIn R₀ {f | ∃ x ∈ pullback A.space b R₀, ∃ y ∈ pullback A.space a R₀, f = x * y} := by
    unfold quotientCenterIdeal
    rw [e1]
    change spanIn R₀ {f | ∃ x ∈ pullback A.space (addIdeal a b) R₀,
      ∃ y ∈ pullback A.space (addIdeal a (mulIdeal (powIdeal A.boundaryIdeal (N * M)) b)) R₀, f = x * y} = _
    rw [hP1, hP2]
  rw [hs0] at ht
  obtain ⟨g₀, hg0, hgb⟩ := exists_spanIn_eq_singleton_of_products_principal hB hl ht0 ht
  have ht' : spanIn R₀ {f | ∃ x ∈ pullback A.space a R₀, ∃ y ∈ pullback A.space b R₀, f = x * y} = spanIn R₀ {t} := by
    rw [← ht]
    congr 1
    ext f
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      exact ⟨y, hy, x, hx, mul_comm x y⟩
    · rintro ⟨x, hx, y, hy, rfl⟩
      exact ⟨y, hy, x, hx, mul_comm x y⟩
  obtain ⟨f₀, hf0, hfa⟩ := exists_spanIn_eq_singleton_of_products_principal hB hl ht0 ht'
  refine ⟨f₀, g₀, hf0, hg0, ?_, ?_⟩
  · rw [← hfa]
    exact spanIn_pullback.symm
  · rw [← hgb]
    exact spanIn_pullback.symm
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.NormalizedAdjoinUnit

end PrincipalProductSpans

section SingleGeneratorCharts

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.NormalizedAdjoinUnit
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

lemma isOpenIn_self (hV : VarietyProperties k) {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) : IsOpenIn W W :=
  ⟨subset_refl _, fun _ hR => hV.pt hW hR⟩

lemma liesOver_normalizedBlowup (hB : SubalgebraSpecProperties k) (W : BirationalSpace k K) (J : IdealSheaf k K) : LiesOver (normalizedBlowup W J) W :=
  fun _ h => let ⟨R, hR, hd, _⟩ := exists_of_mem_normalizedBlowup hB h; ⟨R, hR, hd⟩

lemma div_mem_of_mem_spanIn_singleton {R : Subalgebra k K} {t f : K} (hf : f ≠ 0) (h : t ∈ spanIn R {f}) : t / f ∈ R := by
  obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton.mp h
  rwa [mul_div_cancel_right₀ r hf]

lemma exists_single_generator_of_principal_at (hB : SubalgebraSpecProperties k) {C₀ R₀ : Subalgebra k K} (hR₀ : R₀ ∈ spec C₀) {J : IdealSheaf k K} {Sa : Set K}
    (hSa : Sa ⊆ C₀) (hgen : ∀ R ∈ spec C₀, J R = spanIn R Sa) {f' : K} (hf' : f' ≠ 0)
    (hp : J R₀ = spanIn R₀ {f'}) :
    ∃ f ∈ Sa, f ≠ 0 ∧ (∀ t ∈ Sa, t / f ∈ R₀) ∧
      ∀ C : Subalgebra k K, C₀ ≤ C → (∀ t ∈ Sa, t / f ∈ C) → ∀ R ∈ spec C, R ∈ spec C₀ → J R = spanIn R {f} := by
  have hl : IsLocalSubalgebra R₀ := (hB.spec_iff.mp hR₀).1
  obtain ⟨f, hfS, hf0, hfs⟩ := hB.gen_of_princ hl hf' ((hgen R₀ hR₀).symm.trans hp)
  refine ⟨f, hfS, hf0, fun t ht => div_mem_of_mem_spanIn_singleton hf0 (hfs ▸ subset_spanIn ht), ?_⟩
  intro C hC hq R hRC hR0
  rw [hgen R hR0]
  refine spanIn_eq_spanIn_singleton_of_mem hfS fun t ht => ?_
  rw [mem_spanIn_singleton]
  exact ⟨t / f, le_of_mem_spec hRC (hq t ht), (div_mul_cancel₀ t hf0).symm⟩
end

section
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

lemma exists_affineChart_isGeneratedOn_pullback (hB : SubalgebraSpecProperties k) (hI : IdealSheafProperties k) (hV : VarietyProperties k) (hN : NormalizedBlowupProperties k) {A : LocalizedFrame k} {N M : ℕ} {a b : IdealSheaf k A.K}
    (ha : IsCoherentIdeal A.space a) (hb : IsCoherentIdeal A.space b) (hs : IsCoherentIdeal A.space (quotientCenterIdeal A N M a b))
    (hU : IsOpenIn (quotientOpen A N M a b) (normalizedBlowup A.space (quotientCenterIdeal A N M a b))) {R₀ : Subalgebra k A.K} (hR₀ : R₀ ∈ quotientOpen A N M a b) :
    ∃ C₁ : Subalgebra k A.K, GlobalPresentations.IsAffineChart C₁ ∧ R₀ ∈ spec C₁ ∧ spec C₁ ⊆ quotientOpen A N M a b ∧
      ∃ f₀ g₀ : A.K, f₀ ≠ 0 ∧ g₀ ≠ 0 ∧ IsGeneratedOn C₁ (pullback A.space a) {f₀} ∧ IsGeneratedOn C₁ (pullback A.space b) {g₀} := by
  obtain ⟨f', g', hf', hg', hpa, hpb⟩ := exists_pullback_eq_spanIn_singleton_of_mem_quotientOpen hB hI hN hs hR₀
  obtain ⟨C₀, hC₀, hR₀C, hC₀U⟩ := hU.2 R₀ hR₀
  have hvar := (hN.var A.F.var hs).1
  have hidl : ∀ J, IsCoherentIdeal A.space J → IsCoherentIdeal (normalizedBlowup A.space (quotientCenterIdeal A N M a b)) (pullback A.space J) := fun J hJ =>
    (hI.pull_idl A.F.var (isOpenIn_self hV hvar) (liesOver_normalizedBlowup hB _ _) hJ).1
  have hsub : spec C₀ ⊆ normalizedBlowup A.space (quotientCenterIdeal A N M a b) := hC₀U.trans hU.1
  obtain ⟨Sa, hSaf, hSaC, -, hSa⟩ := hidl a ha C₀ hC₀ hsub
  obtain ⟨Sb, hSbf, hSbC, -, hSb⟩ := hidl b hb C₀ hC₀ hsub
  obtain ⟨f₀, hfS, hf0, hfq, hfC⟩ := exists_single_generator_of_principal_at hB hR₀C hSaC hSa hf' hpa
  obtain ⟨g₀, hgS, hg0, hgq, hgC⟩ := exists_single_generator_of_principal_at hB hR₀C hSbC hSb hg' hpb
  let T : Set A.K := (fun t => t / f₀) '' Sa ∪ (fun t => t / g₀) '' Sb
  have hTf : T.Finite := (hSaf.image _).union (hSbf.image _)
  have hTR : T ⊆ R₀ := by
    rintro _ (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
    · exact hfq t ht
    · exact hgq t ht
  obtain ⟨h, hh, hhU, hTh⟩ := hB.spread hR₀C hTf hTR
  have hh0 : h ≠ 0 := hhU.2.1
  obtain ⟨hC₁, hspec⟩ := hB.away_chart hC₀ hh hh0
  have hle : C₀ ≤ localizationAway C₀ h := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hsp : ∀ R ∈ spec (localizationAway C₀ h), R ∈ spec C₀ := fun R hR => by rw [hspec] at hR; exact hR.1
  refine ⟨localizationAway C₀ h, hC₁, by rw [hspec]; exact ⟨hR₀C, hhU⟩, fun R hR => hC₀U (hsp R hR), f₀, g₀, hf0, hg0,
    ⟨Set.singleton_subset_iff.mpr (hle (hSaC hfS)), fun R hR => hfC _ hle (fun t ht => hTh (Or.inl ⟨t, ht, rfl⟩)) R hR (hsp R hR)⟩,
    ⟨Set.singleton_subset_iff.mpr (hle (hSbC hgS)), fun R hR => hgC _ hle (fun t ht => hTh (Or.inr ⟨t, ht, rfl⟩)) R hR (hsp R hR)⟩⟩
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.NormalizedAdjoinUnit

end SingleGeneratorCharts

section NormalizedUnitAdjunction

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.NormalizedAdjoinUnit
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

abbrev normalizedAdjoinUnit (i : K →ₐ[k] K') (C : Subalgebra k K) (u : K') : Subalgebra k K' :=
  GlobalPresentations.normalization (Algebra.adjoin k (i '' (C : Set K) ∪ {u, u⁻¹}))

abbrev adjoinElemAndUnit (i : K →ₐ[k] K') (C : Subalgebra k K) (μ u : K') : Subalgebra k K' :=
  Algebra.adjoin k (i '' (C : Set K) ∪ {μ, u, u⁻¹})

lemma isIntegral_adjoin_pow_mul {i : K →ₐ[k] K'} {C : Subalgebra k K} {μ : K'} {M : ℕ} (hM : 0 < M) {c : K} (hc : c ≠ 0)
    (hcinv : c⁻¹ ∈ C) : IsIntegral (Algebra.adjoin k (i '' (C : Set K) ∪ {μ ^ M * i c, (μ ^ M * i c)⁻¹})) μ := by
  have hpow : μ ^ M = (μ ^ M * i c) * i c⁻¹ := by
    rw [mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, mul_one]
  have hm : μ ^ M ∈ Algebra.adjoin k (i '' (C : Set K) ∪ {μ ^ M * i c, (μ ^ M * i c)⁻¹}) := by
    have hu : μ ^ M * i c ∈ Algebra.adjoin k (i '' (C : Set K) ∪ {μ ^ M * i c, (μ ^ M * i c)⁻¹}) :=
      Algebra.subset_adjoin (Or.inr (Or.inl rfl))
    have hci : i c⁻¹ ∈ Algebra.adjoin k (i '' (C : Set K) ∪ {μ ^ M * i c, (μ ^ M * i c)⁻¹}) :=
      Algebra.subset_adjoin (Or.inl ⟨_, hcinv, rfl⟩)
    have h1 := Subalgebra.mul_mem _ hu hci
    rw [← hpow] at h1
    exact h1
  exact IsIntegral.of_pow hM (isIntegral_algebraMap (x := (⟨_, hm⟩ : Algebra.adjoin k _)))

lemma normalizedAdjoinUnit_eq_normalization (hB : SubalgebraSpecProperties k) {i : K →ₐ[k] K'} {C : Subalgebra k K} {μ : K'} {M : ℕ} (hM : 0 < M) {c : K}
    (hc : c ≠ 0) (hcinv : c⁻¹ ∈ C) :
    normalizedAdjoinUnit i C (μ ^ M * i c) = GlobalPresentations.normalization (adjoinElemAndUnit i C μ (μ ^ M * i c)) := by
  apply le_antisymm
  · refine normalization_mono hB (Algebra.adjoin_mono ?_)
    rintro x (hx | rfl | rfl)
    · exact Or.inl hx
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  · have hle : adjoinElemAndUnit i C μ (μ ^ M * i c) ≤ normalizedAdjoinUnit i C (μ ^ M * i c) := by
      refine Algebra.adjoin_le ?_
      rintro x (hx | rfl | rfl | rfl)
      · exact le_normalization _ (Algebra.subset_adjoin (Or.inl hx))
      · exact Algebra.subset_adjoin (isIntegral_adjoin_pow_mul hM hc hcinv)
      · exact le_normalization _ (Algebra.subset_adjoin (Or.inr (Or.inl rfl)))
      · exact le_normalization _ (Algebra.subset_adjoin (Or.inr (Or.inr rfl)))
    exact normalization_le hB (isNormal_normalization hB _) hle

lemma mem_normalizedAdjoinUnit_of_pow_mul (hB : SubalgebraSpecProperties k) {i : K →ₐ[k] K'} {C : Subalgebra k K} {μ : K'} {M : ℕ} (hM : 0 < M) {c : K}
    (hc : c ≠ 0) (hcinv : c⁻¹ ∈ C) : μ ∈ normalizedAdjoinUnit i C (μ ^ M * i c) :=
  Algebra.subset_adjoin (isIntegral_adjoin_pow_mul hM hc hcinv)

lemma mem_normalizedAdjoinUnit {i : K →ₐ[k] K'} {C : Subalgebra k K} {u : K'} : u ∈ normalizedAdjoinUnit i C u :=
  le_normalization _ (Algebra.subset_adjoin (Or.inr (Or.inl rfl)))

lemma inv_mem_normalizedAdjoinUnit {i : K →ₐ[k] K'} {C : Subalgebra k K} {u : K'} : u⁻¹ ∈ normalizedAdjoinUnit i C u :=
  le_normalization _ (Algebra.subset_adjoin (Or.inr (Or.inr rfl)))

lemma apply_mem_normalizedAdjoinUnit {i : K →ₐ[k] K'} {C : Subalgebra k K} {u : K'} {x : K} (hx : x ∈ C) : i x ∈ normalizedAdjoinUnit i C u :=
  le_normalization _ (Algebra.subset_adjoin (Or.inl ⟨x, hx, rfl⟩))

lemma adjoinElemAndUnit_fg {i : K →ₐ[k] K'} {C : Subalgebra k K} (hC : C.FG) (μ u : K') : (adjoinElemAndUnit i C μ u).FG := by
  classical
  obtain ⟨s, hs⟩ := hC
  refine ⟨s.image i ∪ {μ, u, u⁻¹}, ?_⟩
  apply le_antisymm
  · refine Algebra.adjoin_le ?_
    intro x hx
    simp only [Finset.coe_union, Finset.coe_image, Finset.coe_insert, Finset.coe_singleton] at hx
    rcases hx with ⟨y, hy, rfl⟩ | hx
    · exact Algebra.subset_adjoin (Or.inl ⟨y, hs ▸ Algebra.subset_adjoin hy, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inr hx)
  · refine Algebra.adjoin_le ?_
    rintro x (⟨y, hy, rfl⟩ | hx)
    · have hy' : i y ∈ (Algebra.adjoin k (s : Set K)).map i := ⟨y, hs.symm ▸ hy, rfl⟩
      rw [AlgHom.map_adjoin] at hy'
      refine Algebra.adjoin_mono ?_ hy'
      intro z hz
      simp only [Finset.coe_union, Finset.coe_image, Finset.coe_insert, Finset.coe_singleton]
      exact Or.inl hz
    · apply Algebra.subset_adjoin
      simp only [Finset.coe_union, Finset.coe_image, Finset.coe_insert, Finset.coe_singleton]
      exact Or.inr hx
end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.NormalizedAdjoinUnit

end NormalizedUnitAdjunction
