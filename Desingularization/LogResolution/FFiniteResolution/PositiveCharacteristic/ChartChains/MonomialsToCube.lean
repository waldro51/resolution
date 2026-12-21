module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ChartChains.GoodIdealOnSquareConditions

@[expose] public section

section IntegralClosureSpanMul

open scoped BigOperators Pointwise
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.PullbackRadicals
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem span_spanIn_eq_span {R O : Subalgebra k K} (hRO : R ≤ O) (I : Set K) :
    Submodule.span O (spanIn R I) = Submodule.span O I := by
  apply le_antisymm
  · rw [Submodule.span_le]
    intro x hx
    unfold spanIn at hx
    induction hx using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span hy
    | zero => exact Submodule.zero_mem _
    | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
    | smul r a _ ha =>
      have e : (r • a : K) = (⟨(r : K), hRO r.2⟩ : O) • a := rfl
      rw [e]
      exact Submodule.smul_mem _ _ ha
  · apply Submodule.span_mono
    intro x hx
    exact Submodule.subset_span hx

theorem setOf_exists_mul_eq_mul (T U : Set K) : {f | ∃ a ∈ T, ∃ b ∈ U, f = a * b} = T * U := by
  ext f
  simp only [Set.mem_mul]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩

theorem span_setOf_spanIn_mul_eq_mul {R O : Subalgebra k K} (hRO : R ≤ O) (I J : Set K) :
    Submodule.span O {f | ∃ a ∈ spanIn R I, ∃ b ∈ spanIn R J, f = a * b} =
      Submodule.span O I * Submodule.span O J := by
  rw [setOf_exists_mul_eq_mul, ← Submodule.span_mul_span, span_spanIn_eq_span hRO, span_spanIn_eq_span hRO]

theorem span_setOf_mul_eq_mul (O : Subalgebra k K) (T U : Set K) :
    Submodule.span O {f | ∃ a ∈ T, ∃ b ∈ U, f = a * b} = Submodule.span O T * Submodule.span O U := by
  rw [setOf_exists_mul_eq_mul, ← Submodule.span_mul_span]

theorem span_eq_of_integralClosureIdeal_eq (hI : IntegralClosureProperties k) {R O : Subalgebra k K} (hO : IsValuationSubalgebra O) (hRO : R ≤ O) {I T : Set K}
    (h : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R I = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R T) : Submodule.span O I = Submodule.span O T := by
  have key : ∀ {I T : Set K}, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R I = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R T → Submodule.span O I ≤ Submodule.span O T := by
    intro I T h
    rw [Submodule.span_le]
    intro x hx
    have hx' : x ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R T := by
      rw [← h]
      exact (hI.span (R := R) (I := I)).2.2.1 (Submodule.subset_span hx)
    exact (hI.val.1 hx') O hO hRO
  exact le_antisymm (key h) (key h.symm)

end

variable (k : Type u) [Field k]

theorem integralClosureIdeal_spanIn_mul_congr (hI : IntegralClosureProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] (R : Subalgebra k K) (I J T U : Set K), IsPoint R →
    Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R I = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R T → Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R J = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R U →
    Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R {f | ∃ a ∈ spanIn R I, ∃ b ∈ spanIn R J, f = a * b} = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R {f | ∃ a ∈ T, ∃ b ∈ U, f = a * b} := by
  intro K _ _ R I J T U _ hIT hJU
  ext f
  rw [hI.val, hI.val]
  refine forall_congr' fun O => forall_congr' fun hO => forall_congr' fun hRO => ?_
  show f ∈ ((Submodule.span O _ : Submodule O K) : Set K) ↔ f ∈ ((Submodule.span O _ : Submodule O K) : Set K)
  rw [span_setOf_spanIn_mul_eq_mul hRO, span_setOf_mul_eq_mul, span_eq_of_integralClosureIdeal_eq hI hO hRO hIT, span_eq_of_integralClosureIdeal_eq hI hO hRO hJU]

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.PullbackRadicals

end IntegralClosureSpanMul

section RadicalAndDomination

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.PullbackRadicals
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mem_spanIn_singleton_iff (z : Subalgebra k K) (M y : K) : y ∈ spanIn z {M} ↔ ∃ a ∈ z, y = a * M := by
  unfold spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, rfl⟩

theorem pow_mem_spanIn_singleton_iff (z : Subalgebra k K) {M x : K} (hM : M ∈ z) (hx : x ∈ z) (n : ℕ) :
    x ^ n ∈ spanIn z {M} ↔ (⟨x, hx⟩ : z) ^ n ∈ Ideal.span {(⟨M, hM⟩ : z)} := by
  rw [mem_spanIn_singleton_iff, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨a, ha, h⟩
    exact ⟨⟨a, ha⟩, Subtype.ext (by simp [h])⟩
  · rintro ⟨a, h⟩
    exact ⟨a, a.2, by simpa using (congrArg Subtype.val h).symm⟩

theorem mem_radical_iff_mem_ideal_radical (z : Subalgebra k K) {M x : K} (hM : M ∈ z) (hx : x ∈ z) :
    x ∈ radicalIn z {M} ↔ (⟨x, hx⟩ : z) ∈ (Ideal.span {(⟨M, hM⟩ : z)}).radical := by
  unfold radicalIn
  constructor
  · rintro ⟨_, n, hn⟩
    exact ⟨n, (pow_mem_spanIn_singleton_iff z hM hx n).1 hn⟩
  · rintro ⟨n, hn⟩
    exact ⟨hx, n, (pow_mem_spanIn_singleton_iff z hM hx n).2 hn⟩

theorem add_mem_radical (z : Subalgebra k K) {M x y : K} (hM : M ∈ z) (hx : x ∈ radicalIn z {M}) (hy : y ∈ radicalIn z {M}) :
    x + y ∈ radicalIn z {M} := by
  have h1 := (mem_radical_iff_mem_ideal_radical z hM hx.1).1 hx
  have h2 := (mem_radical_iff_mem_ideal_radical z hM hy.1).1 hy
  exact (mem_radical_iff_mem_ideal_radical z hM (z.add_mem hx.1 hy.1)).2 (Ideal.add_mem _ h1 h2)

theorem mul_mem_radical (z : Subalgebra k K) {M r x : K} (hM : M ∈ z) (hr : r ∈ z) (hx : x ∈ radicalIn z {M}) :
    r * x ∈ radicalIn z {M} := by
  have h1 := (mem_radical_iff_mem_ideal_radical z hM hx.1).1 hx
  exact (mem_radical_iff_mem_ideal_radical z hM (z.mul_mem hr hx.1)).2 (Ideal.mul_mem_left _ (⟨r, hr⟩ : z) h1)

theorem spanIn_subset_radical (R z : Subalgebra k K) (hRz : R ≤ z) {M : K} (hM : M ∈ z) (S : Set K)
    (hS : S ⊆ radicalIn z {M}) : spanIn R S ⊆ radicalIn z {M} := by
  intro x hx
  unfold spanIn at hx
  induction hx using Submodule.span_induction with
  | mem x h => exact hS h
  | zero =>
    exact ⟨z.zero_mem, 1, by
      rw [pow_one]
      exact (mem_spanIn_singleton_iff z M 0).2 ⟨0, z.zero_mem, by simp⟩⟩
  | add x y _ _ hx hy => exact add_mem_radical z hM hx hy
  | smul a x _ hx =>
    rw [Subalgebra.smul_def]
    exact mul_mem_radical z hM (hRz a.2) hx

theorem radical_subset_of_le {R R' : Subalgebra k K} (hle : R ≤ R') {m : K} : radicalIn R {m} ⊆ radicalIn R' {m} := by
  rintro f ⟨hf, n, hn⟩
  obtain ⟨a, ha, h⟩ := (mem_spanIn_singleton_iff R m _).1 hn
  exact ⟨hle hf, n, (mem_spanIn_singleton_iff R' m _).2 ⟨a, hle ha, h⟩⟩

theorem dominates_trans {a b c : Subalgebra k K} (h1 : Dominates a b) (h2 : Dominates b c) : Dominates a c :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem spanIn_spanIn {R O : Subalgebra k K} (h : R ≤ O) (S : Set K) :
    spanIn O (spanIn R S) = spanIn O S :=
  congrArg (fun s : Submodule O K => (s : Set K)) (span_spanIn_eq_span h S)

theorem pullback_congr {W : BirationalSpace k K} {J J' : IdealSheaf k K} (h : ∀ R ∈ W, J R = J' R) (S : Subalgebra k K) :
    pullback W J S = pullback W J' S := by
  unfold pullback
  congr 1
  ext f
  constructor
  · rintro ⟨R, hR, hd, hf⟩
    exact ⟨R, hR, hd, h R hR ▸ hf⟩
  · rintro ⟨R, hR, hd, hf⟩
    exact ⟨R, hR, hd, (h R hR).symm ▸ hf⟩
end

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem isUnitIn_comap (i : K →ₐ[k] K') (z : Subalgebra k K') {x : K} (h : IsUnitIn z (i x)) : IsUnitIn (z.comap i) x := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, fun hx => h2 (by simp [hx]), ?_⟩
  show i x⁻¹ ∈ z
  rw [map_inv₀]
  exact h3

theorem isLocalSubalgebra_comap (i : K →ₐ[k] K') (z : Subalgebra k K') (hz : IsLocalSubalgebra z) : IsLocalSubalgebra (z.comap i) := by
  intro x hx
  rcases hz (i x) hx with h | h
  · exact Or.inl (isUnitIn_comap i z h)
  · right
    apply isUnitIn_comap i z
    simpa using h

theorem isUnitIn_map_iff (i : K →ₐ[k] K') (R : Subalgebra k K) {f : K} (hf : f ∈ R) :
    IsUnitIn (R.map i) (i f) ↔ IsUnitIn R f := by
  constructor
  · rintro ⟨_, h2, h3⟩
    obtain ⟨g, hg, hgf⟩ := h3
    have hf0 : f ≠ 0 := fun h0 => h2 (by simp [h0])
    have hg' : g = f⁻¹ := by
      apply i.toRingHom.injective
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_inv₀]
      exact hgf
    exact ⟨hf, hf0, hg' ▸ hg⟩
  · rintro ⟨_, h0, hinv⟩
    exact ⟨⟨f, hf, rfl⟩, (map_ne_zero i).2 h0, ⟨f⁻¹, hinv, map_inv₀ i f⟩⟩

theorem dominates_comap_of_dominates_map (i : K →ₐ[k] K') (R : Subalgebra k K) (z : Subalgebra k K') (h : Dominates z (R.map i)) :
    Dominates (z.comap i) R := by
  refine ⟨fun x hx => h.1 ⟨x, hx, rfl⟩, ?_⟩
  rintro x ⟨hxR, hnu⟩
  have hmap : i x ∈ nonUnitsIn (R.map i) := ⟨⟨x, hxR, rfl⟩, fun hu => hnu ((isUnitIn_map_iff i R hxR).1 hu)⟩
  obtain ⟨hz1, hz2⟩ := h.2 hmap
  exact ⟨hz1, fun hu => hz2 (by
    obtain ⟨u1, u2, u3⟩ := hu
    refine ⟨u1, by simpa using u2, ?_⟩
    have h3 : i x⁻¹ ∈ z := u3
    rwa [map_inv₀] at h3)⟩

theorem dominates_map (i : K →ₐ[k] K') {y R : Subalgebra k K} (h : Dominates y R) : Dominates (y.map i) (R.map i) := by
  refine ⟨Subalgebra.map_mono h.1, ?_⟩
  rintro x ⟨hx, hnu⟩
  obtain ⟨f, hf, rfl⟩ := hx
  have hfn : f ∈ nonUnitsIn R := ⟨hf, fun hu => hnu ((isUnitIn_map_iff i R hf).2 hu)⟩
  obtain ⟨hfy, hnuy⟩ := h.2 hfn
  exact ⟨⟨f, hfy, rfl⟩, fun hu => hnuy ((isUnitIn_map_iff i y hfy).1 hu)⟩

theorem dominates_map_comap (i : K →ₐ[k] K') (z : Subalgebra k K') : Dominates z ((z.comap i).map i) := by
  refine ⟨fun x hx => by obtain ⟨f, hf, rfl⟩ := hx; exact hf, ?_⟩
  rintro x ⟨hx, hnu⟩
  obtain ⟨f, hf, rfl⟩ := hx
  exact ⟨hf, fun hu => hnu ((isUnitIn_map_iff i _ hf).2 (isUnitIn_comap i z hu))⟩

theorem map_mem_radical (i : K →ₐ[k] K') (R : Subalgebra k K) (z : Subalgebra k K') (hle : R.map i ≤ z) {n f : K}
    (hf : f ∈ radicalIn R {n}) : i f ∈ radicalIn z {i n} := by
  obtain ⟨hfR, m, hm⟩ := hf
  obtain ⟨a, ha, hafn⟩ := (mem_spanIn_singleton_iff R n _).1 hm
  refine ⟨hle ⟨f, hfR, rfl⟩, m, (mem_spanIn_singleton_iff z _ _).2 ⟨i a, hle ⟨a, ha, rfl⟩, ?_⟩⟩
  rw [← map_pow, hafn, map_mul]

theorem spanIn_image_spanIn (i : K →ₐ[k] K') {y : Subalgebra k K} {y' : Subalgebra k K'} (hle : y.map i ≤ y')
    (T : Set K) : spanIn y' (i '' spanIn y T) = spanIn y' (i '' T) := by
  unfold spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    induction hx using Submodule.span_induction with
    | mem x h => exact Submodule.subset_span ⟨x, h, rfl⟩
    | zero =>
      rw [map_zero]
      exact Submodule.zero_mem _
    | add a b _ _ ha hb =>
      rw [map_add]
      exact Submodule.add_mem _ ha hb
    | smul r a _ ha =>
      have hm : i r ∈ y' := hle (Subalgebra.mem_map.2 ⟨r, r.2, rfl⟩)
      have he : i (r • a) = (⟨i r, hm⟩ : y') • i a := map_mul i (r : K) a
      rw [he]
      exact Submodule.smul_mem _ _ ha
  · apply Submodule.span_mono
    exact Set.image_mono Submodule.subset_span
end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.PullbackRadicals

end RadicalAndDomination

section PullbackAlong

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.PullbackRadicals
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable (k : Type u) [Field k]

theorem pullback_pullbackAlong_eq_spanIn_image (hV : VarietyProperties k) (hI : IdealSheafProperties k) {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι]
    {v : ι → B.K} {N : ι → ℕ} (hc : IsCube A B i v N) (J : IdealSheaf k A.K) {R₀ y : Subalgebra k A.K} (hR₀ : R₀ ∈ A.space)
    (hy : IsLocalSubalgebra y) (hyR : Dominates y R₀) {R'₀ y' : Subalgebra k B.K} (hy' : IsLocalSubalgebra y') (hR'₀ : R'₀ ∈ B.space)
    (hy'R : Dominates y' R'₀) (hdom : Dominates y' (y.map i)) :
    pullback B.space (pullbackIdeal i A.space J) y' = spanIn y' (i '' pullback A.space J y) := by
  rw [hI.pull_at B.F.var hR'₀ hy' hy'R, hI.pull_at A.F.var hR₀ hy hyR, spanIn_image_spanIn i hdom.1]
  have huniq : ∀ R ∈ A.space, Dominates R'₀ (R.map i) → R = R₀ := by
    intro R hR hd
    exact hV.dom_eq A.F.var hR hR₀ (isLocalSubalgebra_comap i y' hy') (dominates_comap_of_dominates_map i R y' (dominates_trans hy'R hd))
      (dominates_comap_of_dominates_map i R₀ y' (dominates_trans hdom (dominates_map i hyR)))
  have hmem : R'₀ ∈ monomialCube i A.F.X A.F.π v N := hc.X_eq ▸ hR'₀
  obtain ⟨R, hR, hd, -⟩ := hmem
  have hset : {g | ∃ R ∈ A.space, Dominates R'₀ (R.map i) ∧ ∃ f ∈ J R, g = i f} = i '' J R₀ := by
    ext g
    constructor
    · rintro ⟨R1, hR1, hd1, f, hf, rfl⟩
      rw [huniq R1 hR1 hd1] at hf
      exact ⟨f, hf, rfl⟩
    · rintro ⟨f, hf, rfl⟩
      have hRR := huniq R hR hd
      rw [← hRR] at hf
      exact ⟨R, hR, hd, f, hf, rfl⟩
  unfold pullbackIdeal
  rw [hset, spanIn_spanIn hy'R.1]

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.PullbackRadicals

end PullbackAlong

section MonomialsToCube

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GoodIdealOnSquareExists
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.PullbackRadicals
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem monomialsMapToCube_of_idealSheafProperties (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hF : BallAppending.FamilyProperties k) : MonomialsMapToCube k := by
  intro A B i ι _ v N hc y' hy' hR'
  obtain ⟨R'₀, hR'₀, hy'R⟩ := hR'
  have hva : ∀ a, ∀ R' ∈ B.space, v a ∈ monomials B.F.π R' := fun a => ((hF.cubeProperties A B i ι v N hc).2.2.2.2.2.1 a).2
  refine ⟨fun a => ?_, fun y hy hR hdom => ?_⟩
  · have h0 := hva a R'₀ hR'₀
    refine ⟨hy'R.1 h0.1, h0.2.1, ?_⟩
    apply spanIn_subset_radical y' y' le_rfl (hy'R.1 h0.1)
    rintro f ⟨R', hR', hd, hf⟩
    exact radical_subset_of_le hd.1 ((hva a R' hR').2.2 hf)
  · obtain ⟨R₀, hR₀, hyR⟩ := hR
    have hkey := pullback_pullbackAlong_eq_spanIn_image k hV hI hc A.F.π hR₀ hy hyR hy' hR'₀ hy'R hdom
    have hBπ : B.boundaryIdeal y' = spanIn y' (i '' A.boundaryIdeal y) := by
      rw [← hkey]
      exact pullback_congr (fun R hR => hc.π_eq R hR) y'
    refine ⟨fun m hm => ⟨hdom.1 ⟨m, hm.1, rfl⟩, (map_ne_zero i).2 hm.2.1, ?_⟩, fun p hp => ?_⟩
    · rw [hBπ]
      apply spanIn_subset_radical y' y' le_rfl (hdom.1 ⟨m, hm.1, rfl⟩)
      rintro _ ⟨g, hg, rfl⟩
      exact map_mem_radical i y y' hdom.1 (hm.2.2 hg)
    · rw [hBπ, hp, spanIn_image_spanIn i hdom.1, Set.image_singleton]

theorem integralClosureMul_of_integralClosureProperties (hIcl : IntegralClosureProperties k) : IntegralClosureMul k :=
  fun R I J T U hR hIT hJU => PullbackRadicals.integralClosureIdeal_spanIn_mul_congr k hIcl R I J T U hR hIT hJU

theorem principalPullbackToCube_of_idealSheafProperties (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) : PrincipalPullbackToCube k := by
  intro A₀ Ac AU B ι υ _ _ ic μ iU u N jc jU hsq J _ z y' hz hzR hy'pt hy'R hdomz hpr
  obtain ⟨R, hR, hzR⟩ := hzR
  obtain ⟨R', hR', hy'R'⟩ := hy'R
  obtain ⟨g, hg⟩ := hpr
  have hy' : IsLocalSubalgebra y' := (hB.pt hy'pt).1
  have hy : IsLocalSubalgebra (z.comap iU) := isLocalSubalgebra_comap iU z hz
  have hmem : R ∈ monomialCube iU A₀.F.X A₀.F.π u N := hsq.cU.X_eq ▸ hR
  obtain ⟨R₀, hR₀, hd, -⟩ := hmem
  have hyR₀ : Dominates (z.comap iU) R₀ := dominates_comap_of_dominates_map iU R₀ z (dominates_trans hzR hd)
  have hzy : Dominates z ((z.comap iU).map iU) := dominates_map_comap iU z
  have k1 := pullback_pullbackAlong_eq_spanIn_image k hV hI hsq.cU J hR₀ hy hyR₀ hz hR hzR hzy
  have hcomp : jc.comp ic = jU.comp iU := AlgHom.ext fun f => (hsq.comm f).symm
  have hdom' : Dominates y' ((z.comap iU).map (jc.comp ic)) := by
    rw [hcomp, ← Subalgebra.map_map]
    exact dominates_trans hdomz (dominates_map jU hzy)
  have k2 := pullback_pullbackAlong_eq_spanIn_image k hV hI hsq.B0 J hR₀ hy hyR₀ hy' hR' hy'R' hdom'
  refine ⟨jU g, ?_⟩
  rw [k2, hcomp, AlgHom.coe_comp, Set.image_comp, ← spanIn_image_spanIn jU hdomz.1, ← k1, hg,
    spanIn_image_spanIn jU hdomz.1, Set.image_singleton]

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GoodIdealOnSquareExists

end MonomialsToCube
