module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.FamilyHypotheses

@[expose] public section

section DeterminedNear

open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsRoundCodimDrop
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k : Type u} [Field k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem smul_eq_coe_mul {R : Subalgebra k K} (r : R) (x : K) : r • x = (r : K) * x := rfl

theorem spanIn_spanIn_of_le {R S : Subalgebra k K} (h : R ≤ S) (T : Set K) : spanIn S (spanIn R T) = spanIn S T := by
  unfold spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span hx
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul r x _ hx =>
      have := Submodule.smul_mem _ (⟨r.1, h r.2⟩ : S) hx
      simpa [smul_eq_coe_mul] using this
  · exact Submodule.span_mono Submodule.subset_span

theorem mem_spanIn_of_mem {R : Subalgebra k K} {T : Set K} {x : K} (hx : x ∈ T) : x ∈ spanIn R T :=
  Submodule.subset_span hx

theorem spanIn_mono {R : Subalgebra k K} {T T' : Set K} (h : T ⊆ T') : spanIn R T ⊆ spanIn R T' :=
  Submodule.span_mono h

theorem spanIn_subset_of_subset {R : Subalgebra k K} {T : Set K} {S : Submodule R K} (h : T ⊆ S) : spanIn R T ⊆ S :=
  Submodule.span_le.2 h

theorem mul_mem_spanIn {R : Subalgebra k K} {T : Set K} {r x : K} (hr : r ∈ R) (hx : x ∈ spanIn R T) :
    r * x ∈ spanIn R T := by
  have := Submodule.smul_mem (Submodule.span R T) (⟨r, hr⟩ : R) hx
  exact (by simpa [smul_eq_coe_mul] using this : r * x ∈ Submodule.span R T)

theorem mem_spanIn_singleton_iff {R : Subalgebra k K} {g x : K} : x ∈ spanIn R {g} ↔ ∃ r ∈ R, x = r * g := by
  unfold spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨r, rfl⟩; exact ⟨r, r.2, rfl⟩
  · rintro ⟨r, hr, rfl⟩; exact ⟨⟨r, hr⟩, rfl⟩

theorem spanIn_mul_spanIn (R : Subalgebra k K) (S T : Set K) :
    spanIn R {f | ∃ a ∈ spanIn R S, ∃ b ∈ spanIn R T, f = a * b} = spanIn R (S * T) := by
  unfold spanIn
  rw [← Submodule.span_mul_span, Submodule.mul_eq_span_mul_set]
  congr 2
  ext f
  simp only [Set.mem_setOf_eq, Set.mem_mul]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩

theorem principalIdeal_pow (T : K) (M : ℕ) : principalIdeal (T ^ M) = powIdeal (principalIdeal T : IdealSheaf k K) M := by
  funext R
  unfold principalIdeal powIdeal spanIn
  rw [Submodule.span_eq, Submodule.span_pow, Set.singleton_pow]

theorem spanIn_union_spanIn (R : Subalgebra k K) (S T : Set K) :
    spanIn R (spanIn R S ∪ spanIn R T) = spanIn R (S ∪ T) := by
  unfold spanIn
  rw [Submodule.span_union, Submodule.span_union, Submodule.span_eq, Submodule.span_eq]

theorem setOf_exists_mul_eq_mul (S T : Set K) : {f | ∃ a ∈ S, ∃ b ∈ T, f = a * b} = S * T := by
  ext f; simp only [Set.mem_setOf_eq, Set.mem_mul]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩

section
variable {i : K →ₐ[k] K'}

theorem map_mem_map_iff {R : Subalgebra k K} {x : K} : i x ∈ R.map i ↔ x ∈ R := by
  rw [Subalgebra.mem_map]
  constructor
  · rintro ⟨y, hy, h⟩
    rwa [← (RingHom.injective i.toRingHom) h]
  · intro h; exact ⟨x, h, rfl⟩

theorem isUnitIn_map_iff {R : Subalgebra k K} {x : K} : IsUnitIn (R.map i) (i x) ↔ IsUnitIn R x := by
  unfold IsUnitIn
  rw [← map_inv₀, map_mem_map_iff, map_mem_map_iff, Ne, Ne, map_eq_zero_iff i (RingHom.injective i.toRingHom)]

theorem isUnitIn_comap_iff {z : Subalgebra k K'} {x : K} : IsUnitIn (z.comap i) x ↔ IsUnitIn z (i x) := by
  unfold IsUnitIn
  rw [Subalgebra.mem_comap, Subalgebra.mem_comap, map_inv₀, Ne, Ne,
    map_eq_zero_iff i (RingHom.injective i.toRingHom)]

theorem dominates_comap_of_dominates_map {z : Subalgebra k K'} {R : Subalgebra k K} (h : Dominates z (R.map i)) :
    Dominates (z.comap i) R := by
  refine ⟨fun x hx => h.1 ((map_mem_map_iff (i := i)).2 hx), fun x hx => ⟨h.1 ((map_mem_map_iff (i := i)).2 hx.1), ?_⟩⟩
  rw [isUnitIn_comap_iff]
  have : i x ∈ nonUnitsIn (R.map i) := ⟨(map_mem_map_iff (i := i)).2 hx.1, by rw [isUnitIn_map_iff]; exact hx.2⟩
  exact (h.2 this).2

theorem isLocalSubalgebra_comap {z : Subalgebra k K'} (hz : BirationalSubalgebras.IsLocalSubalgebra z) : BirationalSubalgebras.IsLocalSubalgebra (z.comap i) := by
  intro x hx
  rw [isUnitIn_comap_iff, isUnitIn_comap_iff, map_sub, map_one]
  exact hz (i x) hx

theorem dominates_trans {R S T : Subalgebra k K} (h1 : Dominates R S) (h2 : Dominates S T) : Dominates R T :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem eq_of_dominates_map_of_mem (hV : BirationalSubalgebras.VarietyProperties k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {R R₀ : Subalgebra k K} {z : Subalgebra k K'}
    (hR : R ∈ X) (hR₀ : R₀ ∈ X) (hz : BirationalSubalgebras.IsLocalSubalgebra z) (h : Dominates z (R.map i)) (h₀ : Dominates z (R₀.map i)) :
    R = R₀ :=
  hV.dom_eq hX hR hR₀ (isLocalSubalgebra_comap hz) (dominates_comap_of_dominates_map h) (dominates_comap_of_dominates_map h₀)

theorem pullbackIdeal_apply_eq_spanIn_image (hV : BirationalSubalgebras.VarietyProperties k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {R₀ : Subalgebra k K} {z : Subalgebra k K'}
    (hR₀ : R₀ ∈ X) (hz : BirationalSubalgebras.IsLocalSubalgebra z) (h₀ : Dominates z (R₀.map i)) (g : IdealSheaf k K) :
    pullbackIdeal i X g z = spanIn z (i '' g R₀) := by
  unfold pullbackIdeal
  congr 1
  ext h
  constructor
  · rintro ⟨R, hR, hd, f, hf, rfl⟩
    rw [eq_of_dominates_map_of_mem hV hX hR hR₀ hz hd h₀] at hf
    exact ⟨f, hf, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨R₀, hR₀, h₀, f, hf, rfl⟩
end

theorem isLocalSubalgebra_of_mem_variety (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (hV : BirationalSubalgebras.VarietyProperties k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {R : Subalgebra k K}
    (hR : R ∈ X) : BirationalSubalgebras.IsLocalSubalgebra R := by
  obtain ⟨A, -, hRA, -⟩ := hV.pt hX hR
  exact (hB.spec_iff.1 hRA).1

theorem isLocalSubalgebra_of_mem_normalizedBlowup (hB : BirationalSubalgebras.SubalgebraSpecProperties k) {W : BirationalSpace k K} {J : IdealSheaf k K} {R : Subalgebra k K} (hR : R ∈ normalizedBlowup W J) :
    BirationalSubalgebras.IsLocalSubalgebra R := by
  obtain ⟨-, -, -, -, -, A, -, hRA, -⟩ := hR
  exact (hB.spec_iff.1 hRA).1

theorem isOpenIn_self (hV : BirationalSubalgebras.VarietyProperties k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) : IsOpenIn X X :=
  ⟨le_rfl, fun _ hR => hV.pt hX hR⟩

theorem exists_ne_zero_mem_of_isCoherentIdeal (hV : BirationalSubalgebras.VarietyProperties k) (hI : BirationalSubalgebras.IdealSheafProperties k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {J : IdealSheaf k K}
    (hJ : IsCoherentIdeal X J) {R : Subalgebra k K} (hR : R ∈ X) : ∃ f ∈ J R, f ≠ 0 := by
  obtain ⟨-, -, T, -, ⟨f, hf, hf0⟩, hJR⟩ := hI.at_pt (isOpenIn_self hV hX) hJ hR
  exact ⟨f, by rw [hJR]; exact mem_spanIn_of_mem hf, hf0⟩

def IsDeterminedNear (W : BirationalSpace k K) (X : IdealSheaf k K) (z : Subalgebra k K) : Prop :=
  ∀ R' ∈ W, Dominates z R' → X z = spanIn z (X R')

theorem pullback_eq_of_isDeterminedNear (hI : BirationalSubalgebras.IdealSheafProperties k) {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) {X : IdealSheaf k K} {z R' : Subalgebra k K}
    (hR' : R' ∈ W) (hz : BirationalSubalgebras.IsLocalSubalgebra z) (hd : Dominates z R') (h : IsDeterminedNear W X z) : pullback W X z = X z := by
  rw [hI.pull_at hW hR' hz hd, h R' hR' hd]

theorem isDeterminedNear_principalIdeal (W : BirationalSpace k K) (t : K) (z : Subalgebra k K) : IsDeterminedNear W (principalIdeal t) z := by
  intro R' _ hd
  unfold principalIdeal
  rw [spanIn_spanIn_of_le hd.1]

theorem isDeterminedNear_mulIdeal {W : BirationalSpace k K} {X Y : IdealSheaf k K} {z : Subalgebra k K} (hX : IsDeterminedNear W X z) (hY : IsDeterminedNear W Y z) :
    IsDeterminedNear W (mulIdeal X Y) z := by
  intro R' hR' hd
  unfold mulIdeal
  rw [hX R' hR' hd, hY R' hR' hd, spanIn_mul_spanIn, spanIn_spanIn_of_le hd.1, setOf_exists_mul_eq_mul]

theorem isDeterminedNear_addIdeal {W : BirationalSpace k K} {X Y : IdealSheaf k K} {z : Subalgebra k K} (hX : IsDeterminedNear W X z) (hY : IsDeterminedNear W Y z) :
    IsDeterminedNear W (addIdeal X Y) z := by
  intro R' hR' hd
  unfold addIdeal
  rw [hX R' hR' hd, hY R' hR' hd, spanIn_union_spanIn, spanIn_spanIn_of_le hd.1]

theorem isDeterminedNear_pullbackIdeal (hV : BirationalSubalgebras.VarietyProperties k) {i : K →ₐ[k] K'} {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X)
    {W : BirationalSpace k K'} (hWX : ∀ R' ∈ W, ∃ R₀ ∈ X, Dominates R' (R₀.map i)) (hWl : ∀ R' ∈ W, BirationalSubalgebras.IsLocalSubalgebra R')
    {z : Subalgebra k K'} (hz : BirationalSubalgebras.IsLocalSubalgebra z) (g : IdealSheaf k K) : IsDeterminedNear W (pullbackIdeal i X g) z := by
  intro R' hR' hd
  obtain ⟨R₀, hR₀, h₀⟩ := hWX R' hR'
  rw [pullbackIdeal_apply_eq_spanIn_image hV hX hR₀ hz (dominates_trans hd h₀), pullbackIdeal_apply_eq_spanIn_image hV hX hR₀ (hWl R' hR') h₀, spanIn_spanIn_of_le hd.1]

theorem spanIn_singleton_eq_of_isUnitIn_div {z : Subalgebra k K} {f G : K} (h : IsUnitIn z (G / f)) : spanIn z {f} = spanIn z {G} := by
  obtain ⟨h1, h2, h3⟩ := h
  have hf : f ≠ 0 := by rintro rfl; simp at h2
  ext x
  rw [mem_spanIn_singleton_iff, mem_spanIn_singleton_iff]
  constructor
  · rintro ⟨r, hr, rfl⟩
    refine ⟨r * (G / f)⁻¹, z.mul_mem hr h3, ?_⟩
    have hG : G ≠ 0 := by rintro rfl; simp at h2
    field_simp
  · rintro ⟨r, hr, rfl⟩
    refine ⟨r * (G / f), z.mul_mem hr h1, ?_⟩
    field_simp

theorem isUnitIn_div_of_spanIn_eq {z : Subalgebra k K} {f G : K} (hf : f ≠ 0) (hG : G ≠ 0)
    (h : spanIn z {f} = spanIn z {G}) : IsUnitIn z (G / f) := by
  have h1 : G ∈ spanIn z {f} := by rw [h]; exact mem_spanIn_of_mem rfl
  have h2 : f ∈ spanIn z {G} := by rw [← h]; exact mem_spanIn_of_mem rfl
  obtain ⟨r, hr, hGr⟩ := mem_spanIn_singleton_iff.1 h1
  obtain ⟨r', hr', hfr⟩ := mem_spanIn_singleton_iff.1 h2
  refine ⟨by rw [hGr]; field_simp; exact hr, div_ne_zero hG hf, ?_⟩
  rw [inv_div, hfr]; field_simp; exact hr'

theorem spanIn_image_spanIn {i : K →ₐ[k] K'} {R₀ : Subalgebra k K} {z : Subalgebra k K'} (h : R₀.map i ≤ z)
    (S : Set K) : spanIn z (i '' spanIn R₀ S) = spanIn z (i '' S) := by
  apply subset_antisymm
  · apply spanIn_subset_of_subset
    rintro _ ⟨x, hx, rfl⟩
    induction hx using Submodule.span_induction with
    | mem x hx => exact mem_spanIn_of_mem ⟨x, hx, rfl⟩
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul r x _ hx =>
      rw [smul_eq_coe_mul, map_mul]
      exact mul_mem_spanIn (h ((map_mem_map_iff (i := i)).2 r.2)) hx
  · exact spanIn_mono (Set.image_mono (fun x hx => mem_spanIn_of_mem hx))

theorem pullbackIdeal_mulIdeal (hV : BirationalSubalgebras.VarietyProperties k) {i : K →ₐ[k] K'} {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {R₀ : Subalgebra k K}
    {z : Subalgebra k K'} (hR₀ : R₀ ∈ X) (hz : BirationalSubalgebras.IsLocalSubalgebra z) (h₀ : Dominates z (R₀.map i)) (a b : IdealSheaf k K) :
    pullbackIdeal i X (mulIdeal a b) z = mulIdeal (pullbackIdeal i X a) (pullbackIdeal i X b) z := by
  rw [pullbackIdeal_apply_eq_spanIn_image hV hX hR₀ hz h₀]
  unfold mulIdeal
  rw [pullbackIdeal_apply_eq_spanIn_image hV hX hR₀ hz h₀, pullbackIdeal_apply_eq_spanIn_image hV hX hR₀ hz h₀, spanIn_mul_spanIn, spanIn_image_spanIn h₀.1,
    setOf_exists_mul_eq_mul, Set.image_mul]

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsRoundCodimDrop

end DeterminedNear

section RoundIdealStability

open scoped BigOperators Pointwise
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsRoundCodimDrop
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

section
variable {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {T : B.K} {N : ℕ}

theorem exists_dominates_map_of_isCubeOneVariable (hcube : IsCubeOneVariable A B i T N) : ∀ R' ∈ B.space, ∃ R₀ ∈ A.space, Dominates R' (R₀.map i) := by
  intro R' hR'
  have h := hcube.X_eq
  change R' ∈ B.F.X at hR'
  rw [h] at hR'
  obtain ⟨R, hR, hd, -⟩ := hR'
  exact ⟨R, hR, hd⟩

theorem isDeterminedNear_pullbackIdeal_of_isCubeOneVariable (L : CommutativeAlgebraHypotheses k) (hcube : IsCubeOneVariable A B i T N) {z : Subalgebra k B.K} (hz : BirationalSubalgebras.IsLocalSubalgebra z)
    (g : IdealSheaf k A.K) : IsDeterminedNear B.space (pullbackIdeal i A.space g) z :=
  isDeterminedNear_pullbackIdeal L.var A.F.var (exists_dominates_map_of_isCubeOneVariable hcube) (fun _ hR' => isLocalSubalgebra_of_mem_variety L.base L.var B.F.var hR') hz g

theorem mem_monomials_boundaryIdeal_of_isCubeOneVariable (Fm : FamilyProperties k) (hcube : IsCubeOneVariable A B i T N) : ∀ R' ∈ B.space, T ∈ monomials B.F.π R' :=
  ((Fm.cubeProperties _ _ _ _ _ _ hcube).2.2.2.2.2.1 ()).2

theorem isStable_principalIdeal_of_isCubeOneVariable (Fm : FamilyProperties k) (hcube : IsCubeOneVariable A B i T N) : B.IsStable (principalIdeal T) :=
  ((Fm.cubeProperties _ _ _ _ _ _ hcube).2.2.2.2.2.1 ()).1

theorem isStable_pullbackIdeal_of_isCubeOneVariable (Fm : FamilyProperties k) (hcube : IsCubeOneVariable A B i T N) {g : IdealSheaf k A.K} (hg : A.IsStable g) :
    B.IsStable (pullbackIdeal i A.space g) :=
  (Fm.cubeProperties _ _ _ _ _ _ hcube).2.2.2.1 g hg

theorem isStable_principalIdeal_pow (Fm : FamilyProperties k) (C : OrderCalculus k) (hcube : IsCubeOneVariable A B i T N) (M : ℕ) : B.IsStable (principalIdeal (T ^ M)) := by
  rw [principalIdeal_pow]
  exact ((C.see.st B).2.2 _ _ (isStable_principalIdeal_of_isCubeOneVariable Fm hcube) (isStable_principalIdeal_of_isCubeOneVariable Fm hcube)).2.2 M

theorem isStable_wallIdeal (Fm : FamilyProperties k) (C : OrderCalculus k) (hcube : IsCubeOneVariable A B i T N) {a b : IdealSheaf k A.K} (ha : A.IsStable a)
    (hb : A.IsStable b) (M : ℕ) : B.IsStable (wallIdeal i A.space T M a b) := by
  have hops := (C.see.st B).2.2
  exact (hops _ _ (hops _ _ (isStable_principalIdeal_pow Fm C hcube M) (isStable_pullbackIdeal_of_isCubeOneVariable Fm hcube hb)).1 (isStable_pullbackIdeal_of_isCubeOneVariable Fm hcube ha)).2.1

theorem isStable_roundIdeal (Fm : FamilyProperties k) (C : OrderCalculus k) (hcube : IsCubeOneVariable A B i T N) {s a b c : IdealSheaf k A.K} (hs : A.IsStable s)
    (ha : A.IsStable a) (hb : A.IsStable b) (hc : A.IsStable c) (M : ℕ) : B.IsStable (roundIdeal A B i T s a b c M) := by
  have hops := (C.see.st B).2.2
  have hA := (C.see.st A).2.2
  exact (hops _ _ (isStable_pullbackIdeal_of_isCubeOneVariable Fm hcube hs) (hops _ _ (isStable_pullbackIdeal_of_isCubeOneVariable Fm hcube (hA _ _ ha (hA _ _ hb hc).1).1)
    (isStable_wallIdeal Fm C hcube ha hb M)).1).1

theorem isPrincipalAt_of_mem_normalizedBlowup_roundIdeal (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (C : OrderCalculus k) (hcube : IsCubeOneVariable A B i T N) {s a b c : IdealSheaf k A.K}
    (hs : A.IsStable s) (ha : A.IsStable a) (hb : A.IsStable b) (hc : A.IsStable c) (M : ℕ) {z : Subalgebra k B.K}
    (hz : z ∈ normalizedBlowup B.space (roundIdeal A B i T s a b c M)) :
    IsPrincipalAt (pullbackIdeal i A.space s) z ∧ IsPrincipalAt (pullbackIdeal i A.space a) z ∧ IsPrincipalAt (pullbackIdeal i A.space b) z ∧
      IsPrincipalAt (pullbackIdeal i A.space c) z ∧ IsPrincipalAt (wallIdeal i A.space T M a b) z := by
  have hz' := hz
  obtain ⟨R', hR', -, -, -, -, -, -, hd⟩ := hz'
  have hzl : BirationalSubalgebras.IsLocalSubalgebra z := isLocalSubalgebra_of_mem_normalizedBlowup L.base hz
  have hE := isDeterminedNear_pullbackIdeal_of_isCubeOneVariable L hcube hzl
  have hpull : ∀ X, IsDeterminedNear B.space X z → (IsPrincipalAt (pullback B.space X) z ↔ IsPrincipalAt X z) := by
    intro X hX
    unfold IsPrincipalAt
    rw [pullback_eq_of_isDeterminedNear L.idls B.F.var hR' hzl hd hX]
  obtain ⟨R₀, hR₀, h₀⟩ := exists_dominates_map_of_isCubeOneVariable hcube R' hR'
  have h₀' := dominates_trans hd h₀
  have hA := (C.see.st A).2.2
  have hJ := isStable_roundIdeal Fm C hcube hs ha hb hc M
  have h1 := (L.normalizedBlowup.var B.F.var hJ.1.1).2.2.1 z hz
  have hbc := (hA _ _ hb hc).1
  have habc := (hA _ _ ha hbc).1
  obtain ⟨hps, hrest⟩ := (C.cn.pr_mul hJ.1 (isStable_pullbackIdeal_of_isCubeOneVariable Fm hcube hs).1
    ((C.see.st B).2.2 _ _ (isStable_pullbackIdeal_of_isCubeOneVariable Fm hcube habc) (isStable_wallIdeal Fm C hcube ha hb M)).1.1 hz).1 h1
  obtain ⟨hpabc, hwall⟩ := (C.cn.pr_mul hJ.1 (isStable_pullbackIdeal_of_isCubeOneVariable Fm hcube habc).1
    (isStable_wallIdeal Fm C hcube ha hb M).1 hz).1 hrest
  have e1 : pullback B.space (pullbackIdeal i A.space (mulIdeal a (mulIdeal b c))) z =
      pullback B.space (mulIdeal (pullbackIdeal i A.space a) (pullbackIdeal i A.space (mulIdeal b c))) z := by
    rw [pullback_eq_of_isDeterminedNear L.idls B.F.var hR' hzl hd (hE _),
      pullback_eq_of_isDeterminedNear L.idls B.F.var hR' hzl hd (isDeterminedNear_mulIdeal (hE _) (hE _)),
      pullbackIdeal_mulIdeal L.var A.F.var hR₀ hzl h₀']
  have e2 : pullback B.space (pullbackIdeal i A.space (mulIdeal b c)) z =
      pullback B.space (mulIdeal (pullbackIdeal i A.space b) (pullbackIdeal i A.space c)) z := by
    rw [pullback_eq_of_isDeterminedNear L.idls B.F.var hR' hzl hd (hE _),
      pullback_eq_of_isDeterminedNear L.idls B.F.var hR' hzl hd (isDeterminedNear_mulIdeal (hE _) (hE _)),
      pullbackIdeal_mulIdeal L.var A.F.var hR₀ hzl h₀']
  have hpabc' : IsPrincipalAt (pullback B.space (mulIdeal (pullbackIdeal i A.space a) (pullbackIdeal i A.space (mulIdeal b c)))) z := by
    unfold IsPrincipalAt at hpabc ⊢
    rwa [← e1]
  obtain ⟨hpa, hpbc⟩ := (C.cn.pr_mul hJ.1 (isStable_pullbackIdeal_of_isCubeOneVariable Fm hcube ha).1 (isStable_pullbackIdeal_of_isCubeOneVariable Fm hcube hbc).1 hz).1 hpabc'
  have hpbc' : IsPrincipalAt (pullback B.space (mulIdeal (pullbackIdeal i A.space b) (pullbackIdeal i A.space c))) z := by
    unfold IsPrincipalAt at hpbc ⊢
    rwa [← e2]
  obtain ⟨hpb, hpc⟩ := (C.cn.pr_mul hJ.1 (isStable_pullbackIdeal_of_isCubeOneVariable Fm hcube hb).1 (isStable_pullbackIdeal_of_isCubeOneVariable Fm hcube hc).1 hz).1 hpbc'
  exact ⟨(hpull _ (hE _)).1 hps, (hpull _ (hE _)).1 hpa, (hpull _ (hE _)).1 hpb, (hpull _ (hE _)).1 hpc,
    (hpull _ (isDeterminedNear_addIdeal (isDeterminedNear_mulIdeal (isDeterminedNear_principalIdeal _ _ _) (hE _)) (hE _))).1 hwall⟩

theorem spanIn_subset_spanIn_of_subset_spanIn {R : Subalgebra k B.K} {S S' : Set B.K} (h : S ⊆ spanIn R S') : spanIn R S ⊆ spanIn R S' :=
  spanIn_subset_of_subset (S := Submodule.span R S') h

theorem ne_zero_of_pullbackIdeal_eq_spanIn_singleton (L : CommutativeAlgebraHypotheses k) (hcube : IsCubeOneVariable A B i T N) {g : IdealSheaf k A.K} (hg : IsCoherentIdeal A.space g)
    {z R₀} (hR₀ : R₀ ∈ A.space) (hzl : BirationalSubalgebras.IsLocalSubalgebra z) (h₀ : Dominates z (R₀.map i)) {f : B.K}
    (hf : pullbackIdeal i A.space g z = spanIn z {f}) : f ≠ 0 := by
  obtain ⟨x, hx, hx0⟩ := exists_ne_zero_mem_of_isCoherentIdeal L.var L.idls A.F.var hg hR₀
  have h : i x ∈ pullbackIdeal i A.space g z := by
    rw [pullbackIdeal_apply_eq_spanIn_image L.var A.F.var hR₀ hzl h₀]
    exact mem_spanIn_of_mem ⟨x, hx, rfl⟩
  rw [hf] at h
  obtain ⟨r, -, h⟩ := mem_spanIn_singleton_iff.1 h
  rintro rfl
  rw [mul_zero, map_eq_zero_iff i (RingHom.injective i.toRingHom)] at h
  exact hx0 h

theorem mulIdeal_principalIdeal_pow_pullbackIdeal_eq {z : Subalgebra k B.K} {b : IdealSheaf k A.K} {g : B.K} (M : ℕ) (hg : pullbackIdeal i A.space b z = spanIn z {g}) :
    mulIdeal (principalIdeal (T ^ M)) (pullbackIdeal i A.space b) z = spanIn z {T ^ M * g} := by
  unfold mulIdeal principalIdeal
  rw [hg, spanIn_mul_spanIn, Set.singleton_mul_singleton]

theorem wallIdeal_apply_eq_spanIn {z : Subalgebra k B.K} {a b : IdealSheaf k A.K} {f g : B.K} (M : ℕ) (hf : pullbackIdeal i A.space a z = spanIn z {f})
    (hg : pullbackIdeal i A.space b z = spanIn z {g}) : wallIdeal i A.space T M a b z = spanIn z ({T ^ M * g} ∪ {f}) := by
  unfold wallIdeal addIdeal
  rw [mulIdeal_principalIdeal_pow_pullbackIdeal_eq M hg, hf, spanIn_union_spanIn]

theorem isOnWall_iff (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (C : OrderCalculus k) (hcube : IsCubeOneVariable A B i T N) {s a b c : IdealSheaf k A.K}
    (hs : A.IsStable s) (ha : A.IsStable a) (hb : A.IsStable b) (hc : A.IsStable c) (M : ℕ) {z : Subalgebra k B.K}
    (hz : z ∈ normalizedBlowup B.space (roundIdeal A B i T s a b c M)) :
    IsOnWall i A.space T M a b z ↔ (pullback B.space (wallIdeal i A.space T M a b) z ⊆ pullback B.space (pullbackIdeal i A.space a) z ∧
      pullback B.space (wallIdeal i A.space T M a b) z ⊆ pullback B.space (mulIdeal (principalIdeal (T ^ M)) (pullbackIdeal i A.space b)) z) := by
  have hz' := hz
  obtain ⟨R', hR', -, -, -, -, -, -, hd⟩ := hz'
  have hzl : BirationalSubalgebras.IsLocalSubalgebra z := isLocalSubalgebra_of_mem_normalizedBlowup L.base hz
  have hE := isDeterminedNear_pullbackIdeal_of_isCubeOneVariable L hcube hzl
  obtain ⟨R₀, hR₀, h₀⟩ := exists_dominates_map_of_isCubeOneVariable hcube R' hR'
  have h₀' := dominates_trans hd h₀
  rw [pullback_eq_of_isDeterminedNear L.idls B.F.var hR' hzl hd (hE _),
    pullback_eq_of_isDeterminedNear L.idls B.F.var hR' hzl hd (isDeterminedNear_mulIdeal (isDeterminedNear_principalIdeal _ _ _) (hE _)),
    pullback_eq_of_isDeterminedNear (X := wallIdeal i A.space T M a b) L.idls B.F.var hR' hzl hd
      (isDeterminedNear_addIdeal (isDeterminedNear_mulIdeal (isDeterminedNear_principalIdeal _ _ _) (hE _)) (hE _))]
  obtain ⟨-, ⟨f, hf⟩, ⟨g, hg⟩, -, -⟩ := isPrincipalAt_of_mem_normalizedBlowup_roundIdeal L Fm C hcube hs ha hb hc M hz
  have hf0 := ne_zero_of_pullbackIdeal_eq_spanIn_singleton L hcube ha.1.1 hR₀ hzl h₀' hf
  have hg0 := ne_zero_of_pullbackIdeal_eq_spanIn_singleton L hcube hb.1.1 hR₀ hzl h₀' hg
  have hT0 : T ≠ 0 := (mem_monomials_boundaryIdeal_of_isCubeOneVariable Fm hcube R' hR').2.1
  constructor
  · rintro ⟨f', g', hf', hg', hu⟩
    have hsp := spanIn_singleton_eq_of_isUnitIn_div hu
    rw [wallIdeal_apply_eq_spanIn M hf' hg', hf', mulIdeal_principalIdeal_pow_pullbackIdeal_eq M hg', hsp]
    exact ⟨spanIn_subset_spanIn_of_subset_spanIn (Set.union_subset (fun x hx => mem_spanIn_of_mem hx)
        (by rw [← hsp]; exact fun x hx => mem_spanIn_of_mem hx)),
      spanIn_subset_spanIn_of_subset_spanIn (Set.union_subset (fun x hx => mem_spanIn_of_mem hx)
        (by rw [← hsp]; exact fun x hx => mem_spanIn_of_mem hx))⟩
  · rintro ⟨h1, h2⟩
    refine ⟨f, g, hf, hg, ?_⟩
    rw [wallIdeal_apply_eq_spanIn M hf hg, hf] at h1
    rw [wallIdeal_apply_eq_spanIn M hf hg, mulIdeal_principalIdeal_pow_pullbackIdeal_eq M hg] at h2
    have e : spanIn z {f} = spanIn z {T ^ M * g} :=
      subset_antisymm ((spanIn_mono Set.subset_union_right).trans h2)
        ((spanIn_mono Set.subset_union_left).trans h1)
    exact isUnitIn_div_of_spanIn_eq hf0 (mul_ne_zero (pow_ne_zero _ hT0) hg0) e

theorem dominates_top_map_top {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (j : K →ₐ[k] K') :
    Dominates (⊤ : Subalgebra k K') ((⊤ : Subalgebra k K).map j) := by
  refine ⟨le_top, fun x hx => ⟨trivial, ?_⟩⟩
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨y, -, rfl⟩ := Subalgebra.mem_map.1 hx1
  rintro ⟨-, h0, -⟩
  apply hx2
  rw [isUnitIn_map_iff]
  refine ⟨trivial, ?_, trivial⟩
  rintro rfl
  simp at h0

theorem roundSpace_isOpenIn_and_isCoveredByGradedCharts (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (C : OrderCalculus k) (hcube : IsCubeOneVariable A B i T N) {s H a b c : IdealSheaf k A.K}
    {V : BirationalSpace k A.K} {M e : ℕ} (hrad : IsRadiusFunction A s V H a b c M e) :
    IsOpenIn (roundSpace A B i T s V a b c M) (normalizedBlowup B.space (roundIdeal A B i T s a b c M)) ∧
      B.F.G.IsCoveredByGradedCharts (roundSpace A B i T s V a b c M) ∧ ⊤ ∈ roundSpace A B i T s V a b c M := by
  obtain ⟨hs, -, ha, hb, hc⟩ := hrad.st
  have hJ := isStable_roundIdeal Fm C hcube hs ha hb hc M
  have hops := (C.see.st B).2.2
  have hA := (C.see.st A).2.2
  have habc := (hA _ _ ha (hA _ _ hb hc).1).1
  have h9 := (Fm.cubeProperties _ _ _ _ _ _ hcube).2.2.2.2.2.2.2.2 s V hs.1 hrad.op hrad.inv
    (mulIdeal (pullbackIdeal i A.space (mulIdeal a (mulIdeal b c))) (wallIdeal i A.space T M a b))
    (hops _ _ (isStable_pullbackIdeal_of_isCubeOneVariable Fm hcube habc) (isStable_wallIdeal Fm C hcube ha hb M)).1.1
  dsimp only at h9
  have h2 := C.cn.opens (F := B.F) hJ.1 (isStable_pullbackIdeal_of_isCubeOneVariable Fm hcube ha).1 (isStable_wallIdeal Fm C hcube ha hb M).1
    {R ∈ normalizedBlowup B.space (roundIdeal A B i T s a b c M) | pullback B.space (wallIdeal i A.space T M a b) R ⊆ pullback B.space (pullbackIdeal i A.space a) R}
    (by simp)
  have h3 := C.cn.opens (F := B.F) hJ.1 (hops _ _ (isStable_principalIdeal_pow Fm C hcube M) (isStable_pullbackIdeal_of_isCubeOneVariable Fm hcube hb)).1.1
    (isStable_wallIdeal Fm C hcube ha hb M).1
    {R ∈ normalizedBlowup B.space (roundIdeal A B i T s a b c M) | pullback B.space (wallIdeal i A.space T M a b) R ⊆
      pullback B.space (mulIdeal (principalIdeal (T ^ M)) (pullbackIdeal i A.space b)) R} (by simp)
  have heq : roundSpace A B i T s V a b c M =
      {z ∈ normalizedBlowup B.space (roundIdeal A B i T s a b c M) | ∃ y ∈ V, Dominates z (y.map i)} ∩
      ({R ∈ normalizedBlowup B.space (roundIdeal A B i T s a b c M) | pullback B.space (wallIdeal i A.space T M a b) R ⊆ pullback B.space (pullbackIdeal i A.space a) R} ∩
       {R ∈ normalizedBlowup B.space (roundIdeal A B i T s a b c M) | pullback B.space (wallIdeal i A.space T M a b) R ⊆
         pullback B.space (mulIdeal (principalIdeal (T ^ M)) (pullbackIdeal i A.space b)) R}) := by
    ext z
    constructor
    · rintro ⟨hz, hy, hw⟩
      have := (isOnWall_iff L Fm C hcube hs ha hb hc M hz).1 hw
      exact ⟨⟨hz, hy⟩, ⟨hz, this.1⟩, ⟨hz, this.2⟩⟩
    · rintro ⟨⟨hz, hy⟩, ⟨-, h1⟩, ⟨-, h2⟩⟩
      exact ⟨hz, hy, (isOnWall_iff L Fm C hcube hs ha hb hc M hz).2 ⟨h1, h2⟩⟩
  have hi1 := (C.cn.inter hJ.1 h2.1 h2.2.1 h3.1 h3.2.1).1
  have hi2 := (C.cn.inter hJ.1 h9.1 h9.2 hi1.1 hi1.2).1
  have htop2 := h2.2.2
  have htop3 := h3.2.2
  refine ⟨by rw [heq]; exact hi2.1, by rw [heq]; exact hi2.2, ?_⟩
  exact ⟨htop2.1, ⟨⊤, hrad.top, dominates_top_map_top i⟩,
    (isOnWall_iff L Fm C hcube hs ha hb hc M htop2.1).2 ⟨htop2.2, htop3.2⟩⟩

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.ExistsRoundCodimDrop

end RoundIdealStability
