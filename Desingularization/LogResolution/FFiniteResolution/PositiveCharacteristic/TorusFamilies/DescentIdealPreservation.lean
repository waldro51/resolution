module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.ValuationSubalgebraDomination
public import Mathlib.RingTheory.MvPowerSeries.Rename

@[expose] public section

section NormalizedBlowupPoints

section WallValuationRingPowerQuotients

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.StrictlyStableIntegralClosure
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.DescentIdeals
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
  apply mem_of_pow_mem_of_isValuationSubalgebra hOv hM
  have hμM : μ ^ M ≠ 0 := pow_ne_zero _ hμ
  have e : (i t ^ N / μ) ^ M = o := by
    rw [map_mul, map_pow] at he
    rw [div_pow, ← pow_mul, div_eq_iff hμM]
    apply mul_right_cancel₀ hy0
    rw [he]
    ring
  rw [e]
  exact ho

lemma exists_center_of_mem_wallValuationRings (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {μ : B.K} {N M : ℕ}
    {a b : IdealSheaf k A.K} (hc : IsCubeOneVariable A B i μ N) (hM : 0 < M) (hb : A.IsStable b) {R₀ Rc : Subalgebra k A.K}
    (hR₀ : R₀ ∈ quotientOpen A N M a b) (hRc : Rc ∈ A.space) (hloc : IsLocalSubalgebra R₀) (hd : Dominates R₀ Rc) {t : A.K}
    (ht : A.F.π Rc = spanIn Rc {t}) {O : Subalgebra k B.K} (hO : O ∈ wallValuationRings A B i μ M a b R₀) :
    ∃ R'' ∈ B.space, Dominates O R'' ∧ i t ∈ B.F.π R'' ∧ μ ∈ R'' ∧
      ∃ Rx ∈ A.space, Rx ∈ spec Rc ∧ Dominates R'' (Rx.map i) ∧ Dominates (O.comap i) Rx := by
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
  have hC : GlobalPresentations.normalization C0 ≤ O := normalization_le_of_isValuationSubalgebra hB hOv hC0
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
  refine ⟨R'', hR''X, hdO, ?_,
    le_of_mem_spec hR''s (le_normalization C0 (Algebra.subset_adjoin (Or.inl (Or.inr ⟨(), rfl⟩)))),
    Rx, hRxX, hRxs, hdom, hdx⟩
  rw [hc.π_eq R'' hR''X]
  exact mem_spanIn_of_mem ⟨Rx, hRxX, hdom, t, htRx, rfl⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.StrictlyStableIntegralClosure

end WallValuationRingPowerQuotients

section StalkSpanImages

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.StrictlyStableIntegralClosure
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

lemma spanIn_mono {R : Subalgebra k K} {S T : Set K} (h : S ⊆ T) : spanIn R S ⊆ spanIn R T :=
  Submodule.span_mono h

lemma spanIn_subset_of_subset_spanIn {R : Subalgebra k K} {S T : Set K} (h : S ⊆ spanIn R T) : spanIn R S ⊆ spanIn R T :=
  Submodule.span_le.mpr h

lemma spanIn_mono_of_le {R R' : Subalgebra k K} (h : R ≤ R') {S : Set K} : spanIn R S ⊆ spanIn R' S :=
  fun _ hx => spanIn_spanIn_subset h (mem_spanIn_of_mem hx)

lemma spanIn_spanIn_eq {R R' : Subalgebra k K} (h : R ≤ R') {S : Set K} :
    spanIn R' (spanIn R S) = spanIn R' S :=
  Set.Subset.antisymm (spanIn_spanIn_subset h) (spanIn_mono (fun _ hx => mem_spanIn_of_mem hx))

def mulLeftComp (i : K →ₐ[k] K') (c : K') : K →+ K' := (AddMonoidHom.mulLeft c).comp i.toRingHom.toAddMonoidHom

lemma mulLeftComp_apply (i : K →ₐ[k] K') (c : K') (x : K) : mulLeftComp i c x = c * i x := rfl

lemma mulLeftComp_mul (i : K →ₐ[k] K') (c : K') (r y : K) : mulLeftComp i c (r * y) = i r * mulLeftComp i c y := by
  simp only [mulLeftComp_apply, map_mul]; ring

lemma apply_mem_spanIn_image_of_semilinear (i : K →ₐ[k] K') (φ : K →+ K') (hφ : ∀ r y, φ (r * y) = i r * φ y)
    {R : Subalgebra k K} {O : Subalgebra k K'} (h : R ≤ O.comap i) {S : Set K} {x : K}
    (hx : x ∈ spanIn R S) : φ x ∈ spanIn O (φ '' S) := by
  unfold spanIn at hx ⊢
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span ⟨y, hy, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | smul r y _ hy =>
    have e : φ (r • y) = i (r : K) * φ y := by rw [← hφ]; rfl
    rw [e]
    have hr : i (r : K) ∈ O := h r.2
    have := Submodule.smul_mem (Submodule.span O (φ '' S)) (⟨i r, hr⟩ : O) hy
    rwa [Subalgebra.smul_def] at this

lemma spanIn_image_spanIn_of_semilinear (i : K →ₐ[k] K') (φ : K →+ K') (hφ : ∀ r y, φ (r * y) = i r * φ y)
    {R : Subalgebra k K} {O : Subalgebra k K'} (h : R ≤ O.comap i) {S : Set K} :
    spanIn O (φ '' spanIn R S) = spanIn O (φ '' S) := by
  apply Set.Subset.antisymm
  · apply spanIn_subset_of_subset_spanIn; rintro _ ⟨x, hx, rfl⟩; exact apply_mem_spanIn_image_of_semilinear i φ hφ h hx
  · apply spanIn_mono; rintro _ ⟨x, hx, rfl⟩; exact ⟨x, mem_spanIn_of_mem hx, rfl⟩

lemma spanIn_image_spanIn (i : K →ₐ[k] K') {R : Subalgebra k K} {O : Subalgebra k K'} (h : R ≤ O.comap i)
    {S : Set K} : spanIn O (i '' spanIn R S) = spanIn O (i '' S) :=
  spanIn_image_spanIn_of_semilinear i i.toRingHom.toAddMonoidHom (fun r y => map_mul i r y) h

lemma spanIn_image_spanIn_mul_left (i : K →ₐ[k] K') (c : K') {R : Subalgebra k K} {O : Subalgebra k K'}
    (h : R ≤ O.comap i) {S : Set K} :
    spanIn O ((fun y => c * i y) '' spanIn R S) = spanIn O ((fun y => c * i y) '' S) :=
  spanIn_image_spanIn_of_semilinear i (mulLeftComp i c) (mulLeftComp_mul i c) h

lemma isLocalSubalgebra_comap (i : K →ₐ[k] K') {R' : Subalgebra k K'} (h : IsLocalSubalgebra R') : IsLocalSubalgebra (R'.comap i) := by
  intro x hx
  rcases h (i x) hx with hu | hu
  · exact Or.inl ((isUnitIn_comap_iff i).mpr hu)
  · right; apply (isUnitIn_comap_iff i).mpr; rwa [map_sub, map_one]

end

section
variable {k : Type u} [Field k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

lemma pullback_eq_spanIn_stalk (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) {W : BirationalSpace k K} {J : IdealSheaf k K} (hW : IsNormalSeparatedVariety W)
    (hJ : IsCoherentIdeal W J) {R₀ S : Subalgebra k K} (hR₀ : R₀ ∈ W) (hS : IsLocalSubalgebra S) (hle : R₀ ≤ S) :
    pullback W J S = spanIn S (J R₀) := by
  obtain ⟨R₂, ⟨hs, hd⟩, -⟩ := hB.centre hS hle
  obtain ⟨hR₂, hle2⟩ := (hV.gen hW hR₀).mp hs
  rw [hI.pull_at hW hR₂ hS hd, hI.gen hW hJ hR₀ hR₂ hle2, spanIn_spanIn_eq hd.1]

lemma map_mem_spanIn_image_stalk (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (i : K →ₐ[k] K') {X : BirationalSpace k K} {J : IdealSheaf k K}
    (hX : IsNormalSeparatedVariety X) (hJ : IsCoherentIdeal X J) {R₀ R' : Subalgebra k K} (hR₀ : R₀ ∈ X) (hR' : R' ∈ X)
    {O : Subalgebra k K'} (hO : IsLocalSubalgebra (O.comap i)) (h0 : R₀ ≤ O.comap i) (h1 : R' ≤ O.comap i)
    {x : K} (hx : x ∈ J R') : i x ∈ spanIn O (i '' J R₀) := by
  obtain ⟨R₂, ⟨hs2, hd2⟩, -⟩ := hB.centre hO h0
  obtain ⟨R₃, ⟨hs3, hd3⟩, -⟩ := hB.centre hO h1
  obtain ⟨hR₂, hle2⟩ := (hV.gen hX hR₀).mp hs2
  obtain ⟨hR₃, hle3⟩ := (hV.gen hX hR').mp hs3
  have e : R₂ = R₃ := hV.dom_eq hX hR₂ hR₃ hO hd2 hd3
  have hx3 : x ∈ J R₃ := by rw [hI.gen hX hJ hR' hR₃ hle3]; exact mem_spanIn_of_mem hx
  rw [← e, hI.gen hX hJ hR₀ hR₂ hle2] at hx3
  exact apply_mem_spanIn_image i hd2.1 hx3

lemma spanIn_eq_spanIn_of_le (hB : SubalgebraSpecProperties k) {O R' : Subalgebra k K'} (hO : IsValuationSubalgebra O) (hd : Dominates O R') {P₁ P₂ : Set K'}
    (hP₂ : P₂.Finite) (hne : P₂.Nonempty) {ω : K'} (hω : ω ∈ P₁) (hω0 : ω ≠ 0)
    (hq : ∀ w ∈ P₁ ∪ P₂, w / ω ∈ R') (heq : spanIn O P₁ = spanIn O P₂) :
    ∀ O' : Subalgebra k K', R' ≤ O' → spanIn O' P₁ = spanIn O' P₂ := by
  obtain ⟨y, hy, hyg⟩ := (hB.val hO).2.2 P₂ hP₂ hne
  have hωy : ω ∈ spanIn O {y} := by rw [← hyg, ← heq]; exact mem_spanIn_of_mem hω
  obtain ⟨r, hr, hre⟩ := mem_spanIn_singleton.mp hωy
  have hy0 : y ≠ 0 := by rintro rfl; rw [mul_zero] at hre; exact hω0 hre
  have hyω : y / ω ∈ R' := hq y (Or.inr hy)
  have hU : IsUnitIn R' (y / ω) := by
    by_contra hn
    have := hd.2 ⟨hyω, hn⟩
    apply this.2
    refine ⟨hd.1 hyω, div_ne_zero hy0 hω0, ?_⟩
    rw [inv_div, hre, mul_div_assoc, div_self hy0, mul_one]; exact hr
  have hωy' : ω / y ∈ R' := by have := hU.2.2; rwa [inv_div] at this
  intro O' hO'
  apply Set.Subset.antisymm
  · apply spanIn_subset_of_subset_spanIn
    intro w hw
    have e : w = (w / ω * (ω / y)) * y := by field_simp
    rw [e]
    exact mul_mem_spanIn (hO' (R'.mul_mem (hq w (Or.inl hw)) hωy')) (mem_spanIn_of_mem hy)
  · apply spanIn_subset_of_subset_spanIn
    intro w hw
    have e : w = (w / ω) * ω := by field_simp
    rw [e]
    exact mul_mem_spanIn (hO' (hq w (Or.inr hw))) (mem_spanIn_of_mem hω)

lemma le_comap_of_mem_spec_normalization (i : K →ₐ[k] K') {C R : Subalgebra k K} {R' O : Subalgebra k K'}
    (hR : R ∈ spec (GlobalPresentations.normalization C)) (hC : ∀ x ∈ C, i x ∈ R') (hN : IsNormal R') (hd : Dominates O R')
    (hRO : R ≤ O.comap i) : R ≤ R'.comap i := by
  have h1 : GlobalPresentations.normalization C ≤ R'.comap i := by
    unfold GlobalPresentations.normalization
    rw [Algebra.adjoin_le_iff]
    intro x hx
    show i x ∈ R'
    let φ : C →+* R' := (i.toRingHom.comp (algebraMap C K)).codRestrict R' (fun c => hC c c.2)
    have hφ : (algebraMap R' K').comp φ = i.toRingHom.comp (algebraMap C K) := by ext; rfl
    exact hN _ (IsIntegral.map_of_comp_eq φ i.toRingHom hφ hx)
  obtain ⟨p, _, rfl⟩ := hR
  unfold localizationAt
  rw [Algebra.adjoin_le_iff]
  rintro x (hx | ⟨b, hb, rfl⟩)
  · exact h1 hx
  · have hb0 : (b : K) ≠ 0 := fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact p.zero_mem)
    have hbR : (b : K) ∈ localizationAt (GlobalPresentations.normalization C) p := Algebra.subset_adjoin (Or.inl b.2)
    have hbiR : (b : K)⁻¹ ∈ localizationAt (GlobalPresentations.normalization C) p := Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)
    have hib : i b ∈ R' := h1 b.2
    have hU : IsUnitIn R' (i b) := by
      by_contra hn
      have := hd.2 ⟨hib, hn⟩
      apply this.2
      refine ⟨hRO hbR, (map_ne_zero i).mpr hb0, ?_⟩
      rw [← map_inv₀]; exact hRO hbiR
    show i (b : K)⁻¹ ∈ R'
    rw [map_inv₀]; exact hU.2.2

lemma dominates_of_dominates_of_le {O R' R'' : Subalgebra k K'} (hd : Dominates O R') (hd2 : Dominates O R'') (hle : R'' ≤ R') :
    Dominates R' R'' := by
  refine ⟨hle, ?_⟩
  rintro x ⟨hx, hxu⟩
  refine ⟨hle hx, fun hu => (hd2.2 ⟨hx, hxu⟩).2 ⟨hd.1 hu.1, hu.2.1, hd.1 hu.2.2⟩⟩

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.StrictlyStableIntegralClosure

end StalkSpanImages

section PullbackIdealSpans

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.StrictlyStableIntegralClosure
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

lemma mul_mem_spanIn_image_mul {R : Subalgebra k K} {S : Set K} (c : K) {y : K} (hy : y ∈ spanIn R S) :
    c * y ∈ spanIn R ((fun z => c * z) '' S) := by
  unfold spanIn at hy ⊢
  induction hy using Submodule.span_induction with
  | mem z hz => exact Submodule.subset_span ⟨z, hz, rfl⟩
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [mul_add]; exact Submodule.add_mem _ hy hz
  | smul r y _ hy =>
    have e : c * (r • y) = r • (c * y) := by
      rw [Subalgebra.smul_def, Subalgebra.smul_def]; ring
    rw [e]; exact Submodule.smul_mem _ _ hy

lemma spanIn_subset_of_le {R'' O : Subalgebra k K} (h : R'' ≤ O) {G T : Set K} (hG : G ⊆ spanIn O T) :
    spanIn R'' G ⊆ spanIn O T := fun _ hx => spanIn_subset_of_subset_spanIn hG (spanIn_mono_of_le h hx)

end

variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

lemma apply_mem_pullbackIdeal (hI : IdealSheafProperties k) {A B : LocalizedFrame k} (i : A.K →ₐ[k] B.K) {J : IdealSheaf k A.K} (hJ : IsCoherentIdeal A.space J)
    {Rc Rx : Subalgebra k A.K} (hRc : Rc ∈ A.space) (hRx : Rx ∈ A.space) (hle : Rc ≤ Rx) {R'' : Subalgebra k B.K}
    (hd : Dominates R'' (Rx.map i)) {f : A.K} (hf : f ∈ J Rc) : i f ∈ pullbackIdeal i A.space J R'' := by
  have hfx : f ∈ J Rx := by
    rw [hI.gen A.F.var hJ hRc hRx hle]
    exact mem_spanIn_of_mem hf
  exact mem_spanIn_of_mem ⟨Rx, hRx, hd, f, hfx, rfl⟩

lemma pullbackIdeal_subset_spanIn_image (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) {A B : LocalizedFrame k} (i : A.K →ₐ[k] B.K) {J : IdealSheaf k A.K}
    (hJ : IsCoherentIdeal A.space J) {Rc : Subalgebra k A.K} (hRc : Rc ∈ A.space) {R'' O : Subalgebra k B.K}
    (hdO : Dominates O R'') (hOl : IsLocalSubalgebra (O.comap i)) (hRcO : Rc ≤ O.comap i) :
    pullbackIdeal i A.space J R'' ⊆ spanIn O (i '' J Rc) := by
  apply spanIn_subset_of_le hdO.1
  rintro _ ⟨R', hR', hdR', f, hf, rfl⟩
  have h1 : R' ≤ O.comap i := fun x hx =>
    hdO.1 (hdR'.1 (Subalgebra.mem_map.mpr ⟨x, hx, rfl⟩))
  exact map_mem_spanIn_image_stalk hB hV hI i A.F.var hJ hRc hR' hOl hRcO h1 hf

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.StrictlyStableIntegralClosure

end PullbackIdealSpans

section NormalizedBlowupPoints

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.StrictlyStableIntegralClosure
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem exists_normalizedBlowup_point_of_mem_wallValuationRings (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k)
    {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {μ : B.K} {N M : ℕ} {a b : IdealSheaf k A.K}
    (hc : IsCubeOneVariable A B i μ N) (hM : 0 < M) (ha : A.IsStable a) (hb : A.IsStable b) (hs : A.IsStable (quotientCenterIdeal A N M a b))
    (hJ : IsCoherentIdeal B.space (mulIdeal (pullbackIdeal i A.space (quotientCenterIdeal A N M a b)) (wallIdeal i A.space μ M a b)))
    {R : Subalgebra k A.K} (hR : R ∈ quotientOpen A N M a b) {O : Subalgebra k B.K}
    (hO : O ∈ DescentIdeals.wallValuationRings A B i μ M a b R) :
    ∃ Rs ∈ normalizedBlowup B.space (mulIdeal (pullbackIdeal i A.space (quotientCenterIdeal A N M a b)) (wallIdeal i A.space μ M a b)), Dominates O Rs ∧
      (∀ O', IsValuationSubalgebra O' → Rs ≤ O' → O' ∈ DescentIdeals.wallValuationRings A B i μ M a b R) ∧
      ∃ R'' ∈ B.space, Dominates Rs R'' ∧ ∃ Rc ∈ A.space, Dominates R Rc ∧
        ∃ Rx ∈ A.space, Rx ∈ spec Rc ∧ Dominates R'' (Rx.map i) := by
  classical
  have hXv : IsNormalSeparatedVariety A.space := A.F.var
  have hXB : IsNormalSeparatedVariety B.space := B.F.var
  obtain ⟨Rc, hRc, j, hj, hj0, E0, hE0, hRs, hdRc⟩ := hR.1
  have hRloc : IsLocalSubalgebra R := (hB.spec_iff.mp hRs).1
  have hRO : R ≤ O.comap i := hO.2.1
  obtain ⟨t, ht⟩ := A.pp Rc hRc
  obtain ⟨R'', hR''X, hdOR'', -, hμR'', Rx, hRxX, hRxs, hdR''x, -⟩ :=
    exists_center_of_mem_wallValuationRings hB hV hI hc hM hb hR hRc hRloc hdRc ht hO
  have hRcRx : Rc ≤ Rx := ((hV.gen hXv hRc).mp hRxs).2
  have hOloc : IsLocalSubalgebra O := (hB.val hO.1).1
  have hO'l : IsLocalSubalgebra (O.comap i) := isLocalSubalgebra_comap i hOloc
  have hRcO : Rc ≤ O.comap i := hdRc.1.trans hRO
  have haI : IsCoherentIdeal A.space a := ha.1.1
  have hbI : IsCoherentIdeal A.space b := hb.1.1
  have hsI : IsCoherentIdeal A.space (quotientCenterIdeal A N M a b) := hs.1.1
  obtain ⟨-, -, Ta, hTaf, ⟨fa, hfaT, hfa0⟩, haT⟩ := hI.at_pt (isOpenIn_self hV hXv) haI hRc
  obtain ⟨-, -, Tb, hTbf, ⟨fb, hfbT, -⟩, hbT⟩ := hI.at_pt (isOpenIn_self hV hXv) hbI hRc
  let Pa : Set B.K := i '' Ta
  let Pb : Set B.K := (fun y => μ ^ M * i y) '' Tb
  have hPaf : Pa.Finite := hTaf.image _
  have hPbf : Pb.Finite := hTbf.image _
  have hPane : Pa.Nonempty := ⟨i fa, fa, hfaT, rfl⟩
  have hPbne : Pb.Nonempty := ⟨μ ^ M * i fb, fb, hfbT, rfl⟩
  obtain ⟨ω, hωP, hωg⟩ := (hB.val hO.1).2.2 (Pa ∪ Pb) (hPaf.union hPbf) (hPane.mono Set.subset_union_left)
  have hω0 : ω ≠ 0 := by
    intro h
    have h1 : i fa ∈ spanIn O {ω} := by rw [← hωg]; exact mem_spanIn_of_mem (Or.inl ⟨fa, hfaT, rfl⟩)
    rw [h, mem_spanIn_singleton] at h1
    obtain ⟨r, -, hr⟩ := h1
    rw [mul_zero] at hr
    exact hfa0 ((map_eq_zero_iff i i.toRingHom.injective).mp hr)
  have hij0 : i j ≠ 0 := (map_ne_zero i).mpr hj0
  have conv : ∀ O' : Subalgebra k B.K, R ≤ O'.comap i →
      spanIn O' (i '' pullback A.space a R) = spanIn O' Pa ∧
      spanIn O' ((fun y => μ ^ M * i y) '' pullback A.space b R) = spanIn O' Pb := by
    intro O' h
    have h2 : Rc ≤ O'.comap i := hdRc.1.trans h
    constructor
    · rw [hI.pull_at hXv hRc hRloc hdRc, spanIn_image_spanIn i h, haT, spanIn_image_spanIn i h2]
    · rw [hI.pull_at hXv hRc hRloc hdRc, spanIn_image_spanIn_mul_left i _ h, hbT, spanIn_image_spanIn_mul_left i _ h2]
  have heqO : spanIn O Pa = spanIn O Pb := by
    rw [← (conv O hRO).1, ← (conv O hRO).2]; exact hO.2.2.2
  have hsQimg : ∀ f ∈ quotientCenterIdeal A N M a b Rc, i f ∈ pullbackIdeal i A.space (quotientCenterIdeal A N M a b) R'' := fun f hf =>
    apply_mem_pullbackIdeal hI i hsI hRc hRxX hRcRx hdR''x hf
  have hPw : ∀ w ∈ Pa ∪ Pb, w ∈ wallIdeal i A.space μ M a b R'' := by
    rintro w (⟨f, hf, rfl⟩ | ⟨f, hf, rfl⟩)
    · have hfa : f ∈ a Rc := by rw [haT]; exact mem_spanIn_of_mem hf
      exact mem_spanIn_of_mem (Or.inr (apply_mem_pullbackIdeal hI i haI hRc hRxX hRcRx hdR''x hfa))
    · have hfb : f ∈ b Rc := by rw [hbT]; exact mem_spanIn_of_mem hf
      refine mem_spanIn_of_mem (Or.inl (mem_spanIn_of_mem ⟨μ ^ M, ?_, i f,
        apply_mem_pullbackIdeal hI i hbI hRc hRxX hRcRx hdR''x hfb, rfl⟩))
      exact mem_spanIn_of_mem (Set.mem_singleton _)
  have hprod : ∀ x ∈ pullbackIdeal i A.space (quotientCenterIdeal A N M a b) R'', ∀ y ∈ wallIdeal i A.space μ M a b R'',
      x * y ∈ mulIdeal (pullbackIdeal i A.space (quotientCenterIdeal A N M a b)) (wallIdeal i A.space μ M a b) R'' :=
    fun x hx y hy => mem_spanIn_of_mem ⟨x, hx, y, hy, rfl⟩
  have hjR : i j ∈ pullbackIdeal i A.space (quotientCenterIdeal A N M a b) R'' := hsQimg j hj
  have hsJ : i j * ω ∈ mulIdeal (pullbackIdeal i A.space (quotientCenterIdeal A N M a b)) (wallIdeal i A.space μ M a b) R'' :=
    hprod _ hjR _ (hPw ω hωP)
  have hs0 : i j * ω ≠ 0 := mul_ne_zero hij0 hω0
  have hsq : i '' quotientCenterIdeal A N M a b Rc ⊆ spanIn O {i j} := by
    rintro _ ⟨f, hf, rfl⟩
    have hfj : f / j ∈ R := le_of_mem_spec hRs (by
      rw [hE0]; exact le_normalization _ (Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩)))
    exact mem_spanIn_singleton.mpr ⟨i (f / j), hRO hfj, by rw [← map_mul, div_mul_cancel₀ f hj0]⟩
  have hb1 : pullbackIdeal i A.space (quotientCenterIdeal A N M a b) R'' ⊆ spanIn O {i j} := fun x hx =>
    spanIn_subset_of_subset_spanIn hsq (pullbackIdeal_subset_spanIn_image hB hV hI i hsI hRc hdOR'' hO'l hRcO hx)
  have hPO : spanIn O (Pa ∪ Pb) ⊆ spanIn O {ω} := by rw [hωg]
  have ha1 : pullbackIdeal i A.space a R'' ⊆ spanIn O {ω} := by
    intro x hx
    have h1 := pullbackIdeal_subset_spanIn_image hB hV hI i haI hRc hdOR'' hO'l hRcO hx
    rw [haT, spanIn_image_spanIn i hRcO] at h1
    exact hPO (spanIn_mono Set.subset_union_left h1)
  have hb2 : ∀ y ∈ pullbackIdeal i A.space b R'', μ ^ M * y ∈ spanIn O {ω} := by
    intro y hy
    have h1 := mul_mem_spanIn_image_mul (μ ^ M) (pullbackIdeal_subset_spanIn_image hB hV hI i hbI hRc hdOR'' hO'l hRcO hy)
    rw [Set.image_image, hbT, spanIn_image_spanIn_mul_left i _ hRcO] at h1
    exact hPO (spanIn_mono Set.subset_union_right h1)
  have hw1 : wallIdeal i A.space μ M a b R'' ⊆ spanIn O {ω} := by
    apply spanIn_subset_of_le hdOR''.1
    rintro x (hx | hx)
    · apply spanIn_subset_of_le hdOR''.1 _ hx
      rintro _ ⟨c, hc', y, hy, rfl⟩
      obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton.mp hc'
      rw [mul_assoc]
      exact mul_mem_spanIn (hdOR''.1 hr) (hb2 y hy)
    · exact ha1 hx
  have hJO : mulIdeal (pullbackIdeal i A.space (quotientCenterIdeal A N M a b)) (wallIdeal i A.space μ M a b) R'' ⊆ spanIn O {i j * ω} := by
    apply spanIn_subset_of_le hdOR''.1
    rintro _ ⟨x, hx, y, hy, rfl⟩
    obtain ⟨r1, hr1, rfl⟩ := mem_spanIn_singleton.mp (hb1 hx)
    obtain ⟨r2, hr2, rfl⟩ := mem_spanIn_singleton.mp (hw1 hy)
    exact mem_spanIn_singleton.mpr ⟨r1 * r2, O.mul_mem hr1 hr2, by ring⟩
  have hE : normalizedBlowupChart R'' (mulIdeal (pullbackIdeal i A.space (quotientCenterIdeal A N M a b)) (wallIdeal i A.space μ M a b) R'') (i j * ω) ≤ O := by
    apply normalization_le_of_isValuationSubalgebra hB hO.1
    rw [Algebra.adjoin_le_iff]
    rintro x (hx | ⟨y, hy, rfl⟩)
    · exact hdOR''.1 hx
    · obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton.mp (hJO hy)
      show r * (i j * ω) / (i j * ω) ∈ O
      rw [mul_div_assoc, div_self hs0, mul_one]; exact hr
  obtain ⟨Rs, ⟨hRsE, hdORs⟩, -⟩ := hB.centre hOloc hE
  have hspan : mulIdeal (pullbackIdeal i A.space (quotientCenterIdeal A N M a b)) (wallIdeal i A.space μ M a b) R'' =
      spanIn R'' (mulIdeal (pullbackIdeal i A.space (quotientCenterIdeal A N M a b)) (wallIdeal i A.space μ M a b) R'') := by
    show spanIn R'' _ = spanIn R'' (spanIn R'' _)
    rw [spanIn_spanIn_eq le_rfl]
  have hRsN := (hN.at_pt hXB hJ hR''X hspan).mpr ⟨_, hsJ, hs0, hRsE⟩
  have hq : ∀ x ∈ mulIdeal (pullbackIdeal i A.space (quotientCenterIdeal A N M a b)) (wallIdeal i A.space μ M a b) R'', x / (i j * ω) ∈ Rs :=
    fun x hx => le_of_mem_spec hRsE (le_normalization _ (Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩)))
  have hqP : ∀ w ∈ Pa ∪ Pb, w / ω ∈ Rs := by
    intro w hw
    have := hq _ (hprod _ hjR _ (hPw w hw))
    rwa [mul_div_mul_left _ _ hij0] at this
  have hqs : ∀ f ∈ quotientCenterIdeal A N M a b Rc, i f / i j ∈ Rs := by
    intro f hf
    have := hq _ (hprod _ (hsQimg f hf) _ (hPw ω hωP))
    rwa [mul_div_mul_right _ _ hω0] at this
  have hdRsR : Dominates Rs R'' := dominates_of_dominates_of_le hdORs hdOR'' hRsN.2
  have hRsNorm : IsNormal Rs := by
    obtain ⟨Ach, hAch, hRsAch, -⟩ := hV.pt (hN.var hXB hJ).1 hRsN.1
    exact (hB.pt ⟨Ach, hAch, hRsAch⟩).2.1
  have hCR : ∀ x ∈ Algebra.adjoin k ((Rc : Set A.K) ∪ (fun f => f / j) '' quotientCenterIdeal A N M a b Rc), i x ∈ Rs := by
    intro x hx
    have hle : Algebra.adjoin k ((Rc : Set A.K) ∪ (fun f => f / j) '' quotientCenterIdeal A N M a b Rc) ≤ Rs.comap i := by
      rw [Algebra.adjoin_le_iff]
      rintro y (hy | ⟨f, hf, rfl⟩)
      · exact hRsN.2 (hdR''x.1 (Subalgebra.mem_map.mpr ⟨y, hRcRx hy, rfl⟩))
      · show i (f / j) ∈ Rs
        rw [map_div₀]; exact hqs f hf
    exact hle hx
  have hRRs : R ≤ Rs.comap i := le_comap_of_mem_spec_normalization i (by rw [← hE0]; exact hRs) hCR hRsNorm hdORs hRO
  have hwall : ∀ O' : Subalgebra k B.K, Rs ≤ O' → spanIn O' Pa = spanIn O' Pb := by
    rcases hωP with hωa | hωb
    · exact spanIn_eq_spanIn_of_le hB hO.1 hdORs hPbf hPbne hωa hω0 hqP heqO
    · intro O' hO'
      exact (spanIn_eq_spanIn_of_le hB hO.1 hdORs hPaf hPane hωb hω0 (fun w hw => hqP w (Set.union_comm _ _ ▸ hw))
        heqO.symm O' hO').symm
  refine ⟨Rs, hRsN.1, hdORs, ?_, R'', hR''X, hdRsR, Rc, hRc, hdRc, Rx, hRxX, hRxs, hdR''x⟩
  intro O' hO'v hle
  have h1 : R ≤ O'.comap i := fun x hx => hle (hRRs hx)
  refine ⟨hO'v, h1, hle (hRsN.2 hμR''), ?_⟩
  rw [(conv O' h1).1, (conv O' h1).2]
  exact hwall O' hle

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.StrictlyStableIntegralClosure

end NormalizedBlowupPoints

end NormalizedBlowupPoints

section TorusExpansions

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.StrictlyStableIntegralClosure
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending MvPowerSeries
universe u
variable {k : Type u} [Field k]

lemma ringHom_ext_of_torusGrading {K L : Type u} [Field K] [Algebra k K] [CommRing L] {j : ℕ} (G : TorusGrading k K j)
    (φ ψ : K →+* L) (h : ∀ l, ∀ f ∈ G.pc l, φ f = ψ f) : ∀ x, φ x = ψ x := by
  have hsum : ∀ x ∈ ⨆ l, G.pc l, φ x = ψ x := by
    intro x hx
    exact Submodule.iSup_induction (motive := fun x => φ x = ψ x) G.pc hx (fun l x hx => h l x hx)
      (by simp) (fun x y hx hy => by rw [map_add, map_add, hx, hy])
  intro x
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := G.frac x
  have hinv : φ b⁻¹ = ψ b⁻¹ := by
    have h1 : φ b * φ b⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hb0, map_one]
    have h2 : ψ b * ψ b⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hb0, map_one]
    rw [hsum b hb] at h1
    calc φ b⁻¹ = φ b⁻¹ * (ψ b * ψ b⁻¹) := by rw [h2, mul_one]
      _ = (ψ b * φ b⁻¹) * ψ b⁻¹ := by ring
      _ = ψ b⁻¹ := by rw [h1, one_mul]
  rw [div_eq_mul_inv, map_mul, map_mul, hsum a ha, hinv]

lemma killCompl_prod_one_add_X_pow {L : Type u} [Field L] {σ τ : Type} [Fintype σ] [Fintype τ] [DecidableEq τ] (κ : σ ↪ τ)
    (nB : τ → ℕ) (nA : σ → ℕ) (h1 : ∀ a, nB (κ a) = nA a) (h0 : ∀ b, b ∉ Set.range κ → nB b = 0) :
    killCompl (R := L) κ (∏ b, (1 + X b) ^ (nB b)) = ∏ a, (1 + X a) ^ (nA a) := by
  rw [map_prod]
  have e1 : ∏ b, killCompl (R := L) κ ((1 + X b) ^ nB b) =
      ∏ b ∈ Finset.univ.map κ, killCompl (R := L) κ ((1 + X b) ^ nB b) := by
    symm
    apply Finset.prod_subset (Finset.subset_univ _)
    intro b _ hb
    have : b ∉ Set.range κ := by
      rintro ⟨a, rfl⟩; exact hb (Finset.mem_map_of_mem κ (Finset.mem_univ a))
    rw [h0 b this, pow_zero, map_one]
  rw [e1, Finset.prod_map]
  apply Finset.prod_congr rfl
  intro a _
  rw [map_pow, map_add, map_one, killCompl_X, h1]

lemma prod_one_add_X_pow_ne_zero {L : Type u} [Field L] {σ : Type} [Fintype σ] (n : σ → ℕ) :
    (∏ a, (1 + X a) ^ (n a) : MvPowerSeries σ L) ≠ 0 := by
  intro h
  have := congrArg constantCoeff h
  simp at this

lemma exists_embedding_killCompl_torus_expansion_eq {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {μ : B.K} {N : ℕ} (hc : IsCubeOneVariable A B i μ N) :
    ∃ κ : Fin A.c.tor.N ↪ Fin B.c.tor.N, ∀ f : A.K,
      killCompl (R := B.K) κ (B.c.tor.τ (i f)) = MvPowerSeries.map i.toRingHom (A.c.tor.τ f) := by
  classical
  obtain ⟨-, -, hA, htA⟩ := A.c.isTor
  obtain ⟨-, -, hB, htB⟩ := B.c.isTor
  obtain ⟨σ, hσ⟩ := hc.wt
  let κf : Fin A.c.tor.N → Fin B.c.tor.N := fun a => Fin.cast hB.symm (σ.symm (Sum.inl (Fin.cast hA a)))
  have hκi : Function.Injective κf := by
    intro a a' h
    simp only [κf, Fin.cast_inj, Equiv.apply_eq_iff_eq, Sum.inl.injEq] at h
    exact h
  let κ : Fin A.c.tor.N ↪ Fin B.c.tor.N := ⟨κf, hκi⟩
  have hκσ : ∀ a, σ (Fin.cast hB (κ a)) = Sum.inl (Fin.cast hA a) := by
    intro a; simp [κ, κf]
  have hrest : ∀ b, b ∉ Set.range κ → σ (Fin.cast hB b) = Sum.inr () := by
    intro b hb
    rcases h : σ (Fin.cast hB b) with x | u
    · exfalso; apply hb
      refine ⟨Fin.cast hA.symm x, ?_⟩
      show Fin.cast hB.symm (σ.symm (Sum.inl (Fin.cast hA (Fin.cast hA.symm x)))) = b
      have : Fin.cast hA (Fin.cast hA.symm x) = x := by ext; simp
      rw [this, ← h, Equiv.symm_apply_apply]; ext; simp
    · rfl
  refine ⟨κ, ?_⟩
  have hhom : ∀ l, ∀ f ∈ A.F.G.pc l, killCompl (R := B.K) κ (B.c.tor.τ (i f)) =
      MvPowerSeries.map i.toRingHom (A.c.tor.τ f) := by
    intro l f hf
    let l' : Fin B.j → ℤ := fun b => Sum.elim l (fun _ : Unit => (0 : ℤ)) (σ b)
    have hf' : i f ∈ B.F.G.pc l' := by
      have := hσ l (fun _ => 0) f hf
      simpa using this
    have eB := htB l' (i f) hf'
    have eA := congrArg (MvPowerSeries.map i.toRingHom) (htA l f hf)
    have eB' := congrArg (killCompl (R := B.K) κ) eB
    have pk : ∀ s : ℤ → ℤ, s 0 = 0 →
        killCompl (R := B.K) κ (∏ b : Fin B.c.tor.N, (1 + X b) ^ (s (l' (Fin.cast hB b))).toNat) =
        ∏ a : Fin A.c.tor.N, (1 + X a) ^ (s (l (Fin.cast hA a))).toNat := by
      intro s hs
      apply killCompl_prod_one_add_X_pow
      · intro a; simp only [l', hκσ a, Sum.elim_inl]
      · intro b hb; simp only [l', hrest b hb, Sum.elim_inr, hs, Int.toNat_zero]
    have pkn := pk (fun x => -x) (by simp)
    have pkp := pk id rfl
    simp only [id] at pkp pkn
    rw [map_mul, map_mul, pkn, pkp, killCompl_C] at eB'
    simp only [map_mul, map_prod, map_pow, map_add, map_one, MvPowerSeries.map_X, MvPowerSeries.map_C] at eA
    have eA' : MvPowerSeries.map i.toRingHom (A.c.tor.τ f) *
        ∏ a : Fin A.c.tor.N, (1 + X a) ^ (-(l (Fin.cast hA a))).toNat =
        C (i f) * ∏ a : Fin A.c.tor.N, (1 + X a) ^ (l (Fin.cast hA a)).toNat := by
      simpa using eA
    have eB'' : killCompl (R := B.K) κ (B.c.tor.τ (i f)) *
        ∏ a : Fin A.c.tor.N, (1 + X a) ^ (-(l (Fin.cast hA a))).toNat =
        C (i f) * ∏ a : Fin A.c.tor.N, (1 + X a) ^ (l (Fin.cast hA a)).toNat := by
      simpa using eB'
    exact mul_right_cancel₀ (prod_one_add_X_pow_ne_zero _) (eB''.trans eA'.symm)
  intro f
  exact ringHom_ext_of_torusGrading A.F.G
    ((killCompl (R := B.K) κ).toRingHom.comp (B.c.tor.τ.toRingHom.comp i.toRingHom))
    ((MvPowerSeries.map i.toRingHom).comp A.c.tor.τ.toRingHom) hhom f

lemma exists_coeff_torus_expansion_apply_eq {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {μ : B.K} {N : ℕ} (hc : IsCubeOneVariable A B i μ N) :
    ∀ f : A.K, ∀ d, ∃ d', coeff d' (B.c.tor.τ (i f)) = i (coeff d (A.c.tor.τ f)) := by
  obtain ⟨κ, hκ⟩ := exists_embedding_killCompl_torus_expansion_eq hc
  intro f d
  refine ⟨Finsupp.embDomain κ d, ?_⟩
  have := congrArg (coeff d) (hκ f)
  rw [coeff_killCompl, MvPowerSeries.coeff_map] at this
  exact this

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.StrictlyStableIntegralClosure

end TorusExpansions

section StrictlyStableIntegralClosure

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.StrictlyStableIntegralClosure
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending MvPowerSeries
universe u

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

lemma principalIdeal_pow (μ : K) (M : ℕ) : principalIdeal (k := k) (μ ^ M) = powIdeal (principalIdeal μ) M := by
  funext R
  show spanIn R {μ ^ M} = (((Submodule.span R (spanIn R {μ})) ^ M : Submodule R K) : Set K)
  unfold spanIn
  rw [Submodule.span_eq, Submodule.span_pow, Set.singleton_pow]

lemma spanIn_pullback_powIdeal_eq (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) {W : BirationalSpace k K} {J : IdealSheaf k K} (hW : IsNormalSeparatedVariety W)
    (hJ : IsCoherentIdeal W J) {R'' Rs O' : Subalgebra k K} (hR'' : R'' ∈ W) (hRs : IsLocalSubalgebra Rs) (hd : Dominates Rs R'')
    (hO' : IsLocalSubalgebra O') (hle : Rs ≤ O') (M : ℕ) :
    spanIn O' (pullback W (powIdeal J M) Rs) = powIdeal (pullback W J) M O' := by
  rw [hI.pull_at hW hR'' hRs hd]
  show spanIn O' (spanIn Rs (((Submodule.span R'' (J R'')) ^ M : Submodule R'' K) : Set K)) =
    (((Submodule.span O' (pullback W J O')) ^ M : Submodule O' K) : Set K)
  rw [pullback_eq_spanIn_stalk hB hV hI hW hJ hR'' hO' (hd.1.trans hle), spanIn_spanIn_eq hle, Submodule.span_pow]
  unfold spanIn
  rw [Submodule.span_eq, Submodule.span_pow]
  exact spanIn_spanIn_eq (hd.1.trans hle)

lemma exists_mem_of_forall₂ {α β : Type*} {P : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ P l l')
    {x : α} (hx : x ∈ l) : ∃ y ∈ l', P x y := by
  induction h with
  | nil => simp at hx
  | cons hxy _ ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, List.mem_cons_self, hxy⟩
    · obtain ⟨y, hy, hp⟩ := ih hx
      exact ⟨y, List.mem_cons_of_mem _ hy, hp⟩

end

variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem isStrictlyStable_integralClosureIdeal_pullback_powIdeal (hN : NormalizedBlowupProperties k) (hChF : ChainProperties k) (hSt : StabilityProperties k) (hCF : CubeProperties k)
    {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {μ : B.K} {N M : ℕ} {a b : IdealSheaf k A.K} {Ξ : IdealSheaf k B.K}
    (hc : IsCubeOneVariable A B i μ N) (ha : A.IsStable a) (hb : A.IsStable b) (hs : A.IsStable (quotientCenterIdeal A N M a b)) (hΞ : B.IsStable Ξ) :
    IsCoherentIdeal B.space (mulIdeal (pullbackIdeal i A.space (quotientCenterIdeal A N M a b)) (wallIdeal i A.space μ M a b)) ∧
    IsStrictlyStable B.c (normalizedBlowup B.space (mulIdeal (pullbackIdeal i A.space (quotientCenterIdeal A N M a b)) (wallIdeal i A.space μ M a b)))
      (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal (pullback B.space (powIdeal Ξ M))) := by
  have hXB : IsNormalSeparatedVariety B.space := B.F.var
  obtain ⟨-, -, -, hpull, -, hprI, -⟩ := hCF A B i Unit (fun _ => μ) (fun _ => N) hc
  have inv : ∀ {J}, B.IsStable J → IsStable B.c B.space J := fun h => ⟨h.1.1, h.1.2.1, h.2⟩
  have hEqvX : IsEquivariant B.c B.space := (hChF.isEquivariant_and_blowup_of_isStable B.c hXB B.F.inv (inv hΞ)).1
  have ops := fun {I J : IdealSheaf k B.K} => (hSt.ops B.c hXB B.F.inv hEqvX (I := I) (J := J)).1
  have iμ : IsStable B.c B.space (principalIdeal (μ ^ M)) := by
    rw [principalIdeal_pow]; exact (ops (inv (hprI ()).1) (inv (hprI ()).1)).2.2 M
  have iw : IsStable B.c B.space (wallIdeal i A.space μ M a b) :=
    (ops (ops iμ (inv (hpull b hb))).2.1 (inv (hpull a ha))).1
  have iJ : IsStable B.c B.space (mulIdeal (pullbackIdeal i A.space (quotientCenterIdeal A N M a b)) (wallIdeal i A.space μ M a b)) :=
    (ops (inv (hpull _ hs)) iw).2.1
  have hNv := hN.var hXB iJ.1
  have hWv := hNv.1
  have hWi := hNv.2.2.2 B.F.G B.F.inv iJ.2.1
  have hEqvW := (hChF.isEquivariant_and_blowup_of_isStable B.c hXB B.F.inv iJ).2
  have iP : IsStable B.c B.space (powIdeal Ξ M) := (ops (inv hΞ) (inv hΞ)).2.2 M
  have iPW := (hSt.pullI B.c hXB B.F.inv hWv hWi hNv.2.1.1 hEqvW).1 iP
  exact ⟨iJ.1, (hSt.icl_rad B.c hWv hWi hEqvW iPW).1⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.StrictlyStableIntegralClosure

end StrictlyStableIntegralClosure

section DescentIdealPreservation

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending MvPowerSeries
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

namespace StrictlyStableIntegralClosure

theorem exists_localPresentation_lift (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {μ : B.K} {N : ℕ}
    (hc : IsCubeOneVariable A B i μ N) {R Rc Rx : Subalgebra k A.K} (hRloc : IsLocalSubalgebra R) (hRc : Rc ∈ A.space)
    (hdRc : Dominates R Rc) (hRx : Rx ∈ spec Rc) {R'' Rs : Subalgebra k B.K} (hR'' : R'' ∈ B.space)
    (hd'' : Dominates R'' (Rx.map i)) (hds : Dominates Rs R'') {p : LocalPresentation k A.K} (hp : IsMember A.c R p) :
    ∃ p', IsMember B.c Rs p' ∧ ∀ f : A.K, ∀ d, ∃ d', coeff d' (p'.τ (i f)) = i (coeff d (p.τ f)) := by
  rcases hp with rfl | ⟨m, hm, hpm⟩
  · exact ⟨B.c.tor, Or.inl rfl, exists_coeff_torus_expansion_apply_eq hc⟩
  · obtain ⟨m', hm', hlift⟩ := exists_mem_of_forall₂ hc.lifts hm
    obtain ⟨i0, rfl, R0, hR0s, hdR0⟩ := hpm
    have hR0X : R0 ∈ A.space := (m.chart i0).2.1 hR0s
    have e : R0 = Rc := hV.dom_eq A.F.var hR0X hRc hRloc hdR0 hdRc
    subst e
    have hRxs : Rx ∈ spec (m.A i0) := hB.trans hR0s hRx
    have hdc : Dominates (R''.comap i) Rx := by
      refine ⟨fun x hx => hd''.1 (Subalgebra.mem_map.mpr ⟨x, hx, rfl⟩), ?_⟩
      rintro x ⟨hx, hxu⟩
      have h1 : i x ∈ nonUnitsIn R'' :=
        hd''.2 ⟨Subalgebra.mem_map.mpr ⟨x, hx, rfl⟩, fun h => hxu ((isUnitIn_map_iff i).mp h)⟩
      exact ⟨h1.1, fun h => h1.2 ((isUnitIn_comap_iff i).mp h)⟩
    obtain ⟨p', hp', hind⟩ := (hlift R'' hR'').2 (m.p i0) ⟨i0, rfl, Rx, hRxs, hdc⟩
    obtain ⟨i1, rfl, R1, hR1, hdR1⟩ := hp'
    refine ⟨m'.p i1, Or.inr ⟨m', hm', i1, rfl, R1, hR1, dominates_trans hds hdR1⟩, ?_⟩
    obtain ⟨⟨hN, -, -, hco⟩, -⟩ := hind
    intro f d
    refine ⟨Finsupp.equivMapDomain (finCongr hN).symm d, ?_⟩
    obtain ⟨hf, he⟩ := hco ⟨f, trivial⟩ (Finsupp.equivMapDomain (finCongr hN).symm d)
    have e2 : Finsupp.equivMapDomain (finCongr hN) (Finsupp.equivMapDomain (finCongr hN).symm d) = d := by
      ext x; simp
    have e3 : (i.comp (Subalgebra.val ⊤)) ⟨f, trivial⟩ = i f := rfl
    rw [← e3, he]
    simp only [AlgHom.comp_apply, Subalgebra.coe_val, e2]

end StrictlyStableIntegralClosure

open Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.StrictlyStableIntegralClosure in
theorem descentIdealPreserved_of_chainProperties (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) (hIc : IntegralClosureProperties k) (hChF : ChainProperties k)
    (hSt : StabilityProperties k) (hCF : CubeProperties k) (hQU : QuotientOpenLiesOver k) : DescentIdeals.DescentIdealPreserved k := by
  intro A B i μ N M a b Ξ hc hM ha hb hΞ R hR p hp h hh d
  obtain ⟨hs, -, -⟩ := hQU A B i μ N M a b Ξ hc hM ha hb hΞ
  have hEqvA : IsEquivariant A.c (normalizedBlowup A.space (quotientCenterIdeal A N M a b)) :=
    (hChF.isEquivariant_and_blowup_of_isStable A.c A.F.var A.F.inv ⟨hs.1.1, hs.1.2.1, hs.2⟩).2
  refine ⟨hEqvA R hR.1 p hp h hh.1 d, ?_⟩
  intro O hO
  obtain ⟨hJ, hSI⟩ := isStrictlyStable_integralClosureIdeal_pullback_powIdeal hN hChF hSt hCF hc ha hb hs hΞ
  obtain ⟨Rs, hRsW, hdORs, hall, R'', hR''X, hdRsR'', Rc, hRc, hdRc, Rx, hRxX, hRxs, hdR''x⟩ :=
    exists_normalizedBlowup_point_of_mem_wallValuationRings hB hV hI hN hc hM ha hb hs hJ hR hO
  have hRloc : IsLocalSubalgebra R := by
    obtain ⟨_, _, _, _, _, _, _, hRs, _⟩ := hR.1
    exact (hB.spec_iff.mp hRs).1
  obtain ⟨p', hp', hco⟩ := exists_localPresentation_lift hB hV hc hRloc hRc hdRc hRxs hR''X hdR''x hdRsR'' hp
  have hXB : IsNormalSeparatedVariety B.space := B.F.var
  have hΞI : IsCoherentIdeal B.space Ξ := hΞ.1.1
  have hRsloc : IsLocalSubalgebra Rs := by
    obtain ⟨Ach, hAch, hRsAch, -⟩ := hV.pt (hN.var hXB hJ).1 hRsW
    exact (hB.pt ⟨Ach, hAch, hRsAch⟩).1
  have hih : i h ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal Rs (pullback B.space (powIdeal Ξ M) Rs) := by
    rw [hIc.val]
    intro O' hO'v hle
    rw [spanIn_pullback_powIdeal_eq hB hV hI hXB hΞI hR''X hRsloc hdRsR'' (hB.val hO'v).1 hle M]
    exact hh.2 O' (hall O' hO'v hle)
  obtain ⟨d', hd'⟩ := hco h d
  have hc1 := hSI.2 Rs hRsW p' hp' (i h) hih d'
  rw [hd'] at hc1
  have hc2 := hIc.val.mp hc1 O hO.1 hdORs.1
  rwa [spanIn_pullback_powIdeal_eq hB hV hI hXB hΞI hR''X hRsloc hdRsR'' (hB.val hO.1).1 hdORs.1 M] at hc2

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

end DescentIdealPreservation
