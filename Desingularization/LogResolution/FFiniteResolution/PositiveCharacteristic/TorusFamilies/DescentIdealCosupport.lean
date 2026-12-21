module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.DescentIdeal

@[expose] public section

section ValuationSubalgebraSpans

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.DescentIdeals
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

lemma mem_spanIn_singleton {R : Subalgebra k K} {x y : K} : x ∈ spanIn R {y} ↔ ∃ r ∈ R, x = r * y := by
  unfold spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, a.2, by rw [Subalgebra.smul_def, smul_eq_mul]⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨⟨r, hr⟩, by rw [Subalgebra.smul_def, smul_eq_mul]⟩

lemma mem_spanIn_of_mem {R : Subalgebra k K} {S : Set K} {x : K} (h : x ∈ S) : x ∈ spanIn R S :=
  Submodule.subset_span h

lemma mul_mem_spanIn {R : Subalgebra k K} {S : Set K} {r x : K} (hr : r ∈ R) (h : x ∈ spanIn R S) :
    r * x ∈ spanIn R S := by
  have hs := Submodule.smul_mem (Submodule.span R S) (⟨r, hr⟩ : R) h
  rwa [Subalgebra.smul_def] at hs

lemma spanIn_spanIn_subset {R R' : Subalgebra k K} (h : R ≤ R') {S : Set K} :
    spanIn R' (spanIn R S) ⊆ spanIn R' S := by
  unfold spanIn
  intro x hx
  refine (Submodule.span_le.mpr ?_) hx
  intro y hy
  change y ∈ Submodule.span R S at hy
  induction hy using Submodule.span_induction with
  | mem z hz => exact Submodule.subset_span hz
  | zero => exact Submodule.zero_mem _
  | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
  | smul r y _ hy =>
    have e : r • y = (⟨r, h r.2⟩ : R') • y := rfl
    rw [e]
    exact Submodule.smul_mem _ _ hy

lemma apply_mem_spanIn_image (i : K →ₐ[k] K') {R : Subalgebra k K} {O : Subalgebra k K'} (h : R ≤ O.comap i) {S : Set K}
    {x : K} (hx : x ∈ spanIn R S) : i x ∈ spanIn O (i '' S) := by
  unfold spanIn at hx ⊢
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | smul r y _ hy =>
    have e : i (r • y) = i (r : K) * i y := by rw [← map_mul]; rfl
    rw [e]
    have hr : i (r : K) ∈ O := h r.2
    have hs := Submodule.smul_mem (Submodule.span O (i '' S)) (⟨i r, hr⟩ : O) hy
    rwa [Subalgebra.smul_def] at hs

lemma isUnitIn_map_iff (i : K →ₐ[k] K') {R : Subalgebra k K} {x : K} : IsUnitIn (R.map i) (i x) ↔ IsUnitIn R x := by
  have hinj : Function.Injective i := i.toRingHom.injective
  have hm : ∀ y, i y ∈ R.map i ↔ y ∈ R := fun y => by
    rw [Subalgebra.mem_map]
    exact ⟨fun ⟨z, hz, he⟩ => by rwa [← hinj he], fun hy => ⟨y, hy, rfl⟩⟩
  unfold IsUnitIn
  rw [← map_inv₀, hm, hm, map_ne_zero]

lemma isUnitIn_comap_iff (i : K →ₐ[k] K') {R' : Subalgebra k K'} {x : K} : IsUnitIn (R'.comap i) x ↔ IsUnitIn R' (i x) := by
  unfold IsUnitIn
  rw [Subalgebra.mem_comap, Subalgebra.mem_comap, map_inv₀, map_ne_zero]

lemma isValuationSubalgebra_comap (i : K →ₐ[k] K') {O : Subalgebra k K'} (hO : IsValuationSubalgebra O) : IsValuationSubalgebra (O.comap i) := by
  intro x
  rcases hO (i x) with h | h
  · exact Or.inl h
  · right
    rw [Subalgebra.mem_comap, map_inv₀]
    exact h

end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

lemma mem_of_pow_mem {O : Subalgebra k K} (hO : IsValuationSubalgebra O) {x : K} {M : ℕ} (hM : 0 < M) (hx : x ^ M ∈ O) : x ∈ O := by
  rcases hO x with h | h
  · exact h
  by_cases hx0 : x = 0
  · rw [hx0]; exact O.zero_mem
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
  have e : x = x ^ (m + 1) * x⁻¹ ^ m := by
    rw [pow_succ, inv_pow, mul_comm (x ^ m) x, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hx0), mul_one]
  rw [e]
  exact O.mul_mem hx (O.pow_mem h m)

lemma normalization_le (hB : SubalgebraSpecProperties k) {C O : Subalgebra k K} (hO : IsValuationSubalgebra O) (h : C ≤ O) : GlobalPresentations.normalization C ≤ O := by
  unfold GlobalPresentations.normalization
  rw [Algebra.adjoin_le_iff]
  intro x hx
  exact (hB.normal_val.mp hx) O hO h

lemma le_normalization (C : Subalgebra k K) : C ≤ GlobalPresentations.normalization C := by
  intro x hx
  unfold GlobalPresentations.normalization
  apply Algebra.subset_adjoin
  show IsIntegral C x
  have hi := isIntegral_algebraMap (R := C) (A := K) (x := ⟨x, hx⟩)
  exact hi

lemma le_of_mem_spec {C R : Subalgebra k K} (h : R ∈ spec C) : C ≤ R := by
  obtain ⟨p, _, rfl⟩ := h
  intro x hx
  exact Algebra.subset_adjoin (Or.inl hx)

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.DescentIdeals

end ValuationSubalgebraSpans

section WallValuationRingCenters

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.DescentIdeals
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

lemma isOpenIn_self (hV : VarietyProperties k) {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) :
    IsOpenIn W W :=
  ⟨subset_rfl, fun _ hR => hV.pt hW hR⟩

lemma pow_div_mem_of_mem_wallValuationRings (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {μ : B.K} {N M : ℕ}
    {a b : IdealSheaf k A.K} (hμ : μ ≠ 0) (hM : 0 < M) (hb : A.IsStable b) {R₀ Rc : Subalgebra k A.K}
    (hR₀ : R₀ ∈ quotientOpen A N M a b) (hRc : Rc ∈ A.space) (hloc : IsLocalSubalgebra R₀) (hd : Dominates R₀ Rc) {t : A.K}
    (ht : t ∈ A.F.π Rc) {O : Subalgebra k B.K} (hO : O ∈ wallValuationRings A B i μ M a b R₀) :
    i t ^ N / μ ∈ O := by
  obtain ⟨hOv, hle, -, hsp⟩ := hO
  have hXv : IsNormalSeparatedVariety A.space := A.F.var
  obtain ⟨-, -, T, hTf, ⟨f0, hf0T, hf00⟩, hbT⟩ := hI.at_pt (isOpenIn_self hV hXv) hb.1.1 hRc
  have hpb : pullback A.space b R₀ = spanIn R₀ (b Rc) := hI.pull_at hXv hRc hloc hd
  have hTne : (i '' T).Nonempty := ⟨i f0, f0, hf0T, rfl⟩
  obtain ⟨g, ⟨y0, hy0T, rfl⟩, hg⟩ := (hB.val hOv).2.2 (i '' T) (hTf.image _) hTne
  have hy0 : i y0 ≠ 0 := by
    intro h0
    have hmem : i f0 ∈ spanIn O {i y0} := by
      rw [← hg]
      exact mem_spanIn_of_mem ⟨f0, hf0T, rfl⟩
    rw [h0, mem_spanIn_singleton] at hmem
    obtain ⟨r, -, hr⟩ := hmem
    rw [mul_zero] at hr
    exact hf00 ((map_eq_zero_iff i i.toRingHom.injective).mp hr)
  have htπ : t ∈ A.boundaryIdeal R₀ := mem_spanIn_of_mem ⟨Rc, hRc, hd, ht⟩
  have hy0b : y0 ∈ pullback A.space b R₀ := by
    rw [hpb, hbT]
    exact mem_spanIn_of_mem (mem_spanIn_of_mem hy0T)
  have hprod : t ^ (N * M) * y0 ∈ pullback A.space a R₀ := by
    apply hR₀.2.2
    refine mem_spanIn_of_mem ⟨t ^ (N * M), ?_, y0, hy0b, rfl⟩
    exact Submodule.pow_mem_pow _ (Submodule.subset_span htπ) _
  have h1 : i (t ^ (N * M) * y0) ∈ spanIn O ((fun y => μ ^ M * i y) '' pullback A.space b R₀) := by
    rw [← hsp]
    exact mem_spanIn_of_mem ⟨_, hprod, rfl⟩
  have h4 : spanIn O (i '' b Rc) ⊆ spanIn O (i '' T) := by
    unfold spanIn
    intro x hx
    refine (Submodule.span_le.mpr ?_) hx
    rintro _ ⟨z, hz, rfl⟩
    rw [hbT] at hz
    exact apply_mem_spanIn_image i (hd.1.trans hle) hz
  have h2 : spanIn O ((fun y => μ ^ M * i y) '' pullback A.space b R₀) ⊆ spanIn O {μ ^ M * i y0} := by
    unfold spanIn
    intro x hx
    refine (Submodule.span_le.mpr ?_) hx
    rintro _ ⟨y, hy, rfl⟩
    rw [hpb] at hy
    have hy' : i y ∈ spanIn O {i y0} := by
      rw [← hg]
      exact h4 (apply_mem_spanIn_image i hle hy)
    obtain ⟨r, hr, he⟩ := mem_spanIn_singleton.mp hy'
    exact mem_spanIn_singleton.mpr ⟨r, hr, by show μ ^ M * i y = _; rw [he]; ring⟩
  obtain ⟨o, ho, he⟩ := mem_spanIn_singleton.mp (h2 h1)
  apply mem_of_pow_mem hOv hM
  have hμM : μ ^ M ≠ 0 := pow_ne_zero _ hμ
  have e : (i t ^ N / μ) ^ M = o := by
    rw [map_mul, map_pow] at he
    rw [div_pow, ← pow_mul, div_eq_iff hμM]
    apply mul_right_cancel₀ hy0
    rw [he]
    ring
  rw [e]
  exact ho

lemma exists_center_dominated_of_mem_wallValuationRings (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {μ : B.K} {N M : ℕ}
    {a b : IdealSheaf k A.K} (hc : IsCubeOneVariable A B i μ N) (hM : 0 < M) (hb : A.IsStable b) {R₀ Rc : Subalgebra k A.K}
    (hR₀ : R₀ ∈ quotientOpen A N M a b) (hRc : Rc ∈ A.space) (hloc : IsLocalSubalgebra R₀) (hd : Dominates R₀ Rc) {t : A.K}
    (ht : A.F.π Rc = spanIn Rc {t}) {O : Subalgebra k B.K} (hO : O ∈ wallValuationRings A B i μ M a b R₀) :
    ∃ R'' ∈ B.space, Dominates O R'' ∧ i t ∈ B.F.π R'' := by
  have hμ : μ ≠ 0 := hc.indep.ne_zero ()
  have hXv : IsNormalSeparatedVariety A.space := A.F.var
  have hOv := hO.1
  have hle := hO.2.1
  have hO'l : IsLocalSubalgebra (O.comap i) := (hB.val (isValuationSubalgebra_comap i hOv)).1
  obtain ⟨Rx, ⟨hRxs, hdx⟩, -⟩ := hB.centre hO'l (hd.1.trans hle)
  obtain ⟨hRxX, hRcRx⟩ := (hV.gen hXv hRc).mp hRxs
  have hπx : A.F.π Rx = spanIn Rx (A.F.π Rc) := hI.gen hXv A.F.idl hRc hRxX hRcRx
  have htRc : t ∈ A.F.π Rc := by
    rw [ht]
    exact mem_spanIn_of_mem rfl
  have htRx : t ∈ A.F.π Rx := by
    rw [hπx]
    exact mem_spanIn_of_mem htRc
  have hπxt : A.F.π Rx ⊆ spanIn Rx {t} := by
    rw [hπx, ht]
    exact spanIn_spanIn_subset hRcRx
  have htN := pow_div_mem_of_mem_wallValuationRings hB hV hI hμ hM hb hR₀ hRc hloc hd htRc hO
  let C0 : Subalgebra k B.K := Algebra.adjoin k (((Rx.map i : Subalgebra k B.K) : Set B.K) ∪
    Set.range (fun _ : Unit => μ) ∪ ⋃ a : Unit, (fun f => i f / (fun _ : Unit => μ) a) ''
      powIdeal A.F.π ((fun _ : Unit => N) a) Rx)
  have hC0 : C0 ≤ O := by
    rw [Algebra.adjoin_le_iff]
    rintro x ((hx | ⟨_, rfl⟩) | hx)
    · obtain ⟨y, hy, rfl⟩ := Subalgebra.mem_map.mp hx
      exact hdx.1 hy
    · exact hO.2.2.1
    · obtain ⟨_, f, hf, rfl⟩ := Set.mem_iUnion.mp hx
      have hf' : f ∈ spanIn Rx {t ^ N} := by
        have hle' : Submodule.span Rx (A.F.π Rx) ≤ Submodule.span Rx {t} :=
          Submodule.span_le.mpr hπxt
        have h5 := pow_le_pow_left' hle' N hf
        rw [Submodule.span_pow, Set.singleton_pow] at h5
        exact h5
      obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton.mp hf'
      show i (r * t ^ N) / μ ∈ O
      rw [map_mul, mul_div_assoc, map_pow]
      exact O.mul_mem (hdx.1 hr) htN
  have hC : GlobalPresentations.normalization C0 ≤ O := normalization_le hB hOv hC0
  obtain ⟨R'', ⟨hR''s, hdO⟩, -⟩ := hB.centre (hB.val hOv).1 hC
  have hmapR : ∀ x ∈ Rx.map i, x ∈ R'' := fun x hx =>
    le_of_mem_spec hR''s (le_normalization C0 (Algebra.subset_adjoin (Or.inl (Or.inl hx))))
  have hdom : Dominates R'' (Rx.map i) := by
    refine ⟨hmapR, ?_⟩
    rintro x ⟨hx, hxu⟩
    obtain ⟨y, hy, rfl⟩ := Subalgebra.mem_map.mp hx
    have hyn : y ∈ nonUnitsIn (O.comap i) := hdx.2 ⟨hy, fun h => hxu ((isUnitIn_map_iff i).mpr h)⟩
    refine ⟨hmapR _ hx, fun hu => hyn.2 ((isUnitIn_comap_iff i).mpr ?_)⟩
    exact ⟨hdO.1 hu.1, hu.2.1, hdO.1 hu.2.2⟩
  have hR''X : R'' ∈ B.space := by
    show R'' ∈ B.F.X
    rw [hc.X_eq]
    exact ⟨Rx, hRxX, hdom, hR''s⟩
  refine ⟨R'', hR''X, hdO, ?_⟩
  rw [hc.π_eq R'' hR''X]
  exact mem_spanIn_of_mem ⟨Rx, hRxX, hdom, t, htRx, rfl⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.DescentIdeals

end WallValuationRingCenters

section DescentIdealCosupport

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending

universe u

variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem descentIdealCosupported (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) : DescentIdeals.DescentIdealCosupported k := by
  intro A B i μ N M a b Ξ hc hM _ hb hΞ R₀ hR₀ x hx
  obtain ⟨Rc, hRc, j, -, -, A', -, hsp, hd⟩ := hR₀.1
  have hloc : IsLocalSubalgebra R₀ := (hB.spec_iff.mp hsp).1
  obtain ⟨t, ht⟩ := A.pp Rc hRc
  have hXv : IsNormalSeparatedVariety A.space := A.F.var
  have hBv : IsNormalSeparatedVariety B.space := B.F.var
  have htRc : t ∈ Rc :=
    (hI.at_pt (DescentIdeals.isOpenIn_self hV hXv) A.F.idl hRc).1 (by rw [ht]; exact DescentIdeals.mem_spanIn_of_mem rfl)
  have hcos : IsCosupportedIn B.space Ξ B.F.π := by
    intro R hR
    have hh := hΞ.1.2.2 R hR
    rwa [hI.pull_self hBv B.F.idl hR] at hh
  obtain ⟨M₀, hM₀⟩ := hI.pow_le hBv hΞ.1.1 B.F.idl hcos
  have hpow : t ^ (M₀ * M) ∈ DescentIdeals.descentIdeal A B i μ M a b Ξ R₀ := by
    refine ⟨R₀.pow_mem (hd.1 htRc) _, fun O hO => ?_⟩
    obtain ⟨R'', hR''X, hdO, hit⟩ := DescentIdeals.exists_center_dominated_of_mem_wallValuationRings hB hV hI hc hM hb hR₀ hRc hloc hd ht hO
    have h1 : i t ^ M₀ ∈ Ξ R'' :=
      hM₀ M₀ le_rfl R'' hR''X (Submodule.pow_mem_pow _ (Submodule.subset_span hit) M₀)
    have h2 : i t ^ M₀ ∈ pullback B.space Ξ O := DescentIdeals.mem_spanIn_of_mem ⟨R'', hR''X, hdO, h1⟩
    rw [map_pow, pow_mul]
    exact Submodule.pow_mem_pow _ (Submodule.subset_span h2) M
  have hx' : x ∈ spanIn R₀ {t} := by
    have e : A.boundaryIdeal R₀ = spanIn R₀ (A.F.π Rc) := hI.pull_at hXv hRc hloc hd
    have h3 : x ∈ spanIn R₀ (A.F.π Rc) := by rw [← e]; exact hx
    rw [ht] at h3
    exact DescentIdeals.spanIn_spanIn_subset hd.1 h3
  obtain ⟨r, hr, rfl⟩ := DescentIdeals.mem_spanIn_singleton.mp hx'
  refine ⟨R₀.mul_mem hr (hd.1 htRc), M₀ * M, ?_⟩
  rw [mul_pow]
  exact DescentIdeals.mul_mem_spanIn (R₀.pow_mem hr _) (DescentIdeals.mem_spanIn_of_mem hpow)

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

end DescentIdealCosupport
