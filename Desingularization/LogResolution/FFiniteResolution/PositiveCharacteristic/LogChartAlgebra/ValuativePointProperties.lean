module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.IdealSheafAndIntegralClosureProperties
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.NormalizedBlowupVariety
public import Mathlib.RingTheory.Valuation.LocalSubring

@[expose] public section

section ValuativePointCenter

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ValuativePointProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem toFun_zero (w : SeminormPoint k K) : w.v 0 = 0 :=
  (w.supp 0 (zero_mem _)).2 fun hu => hu.2.1 rfl

theorem isUnitIn_of_toFun_ne_zero {w : SeminormPoint k K} {x : K} (hx : x ∈ w.R) (h : w.v x ≠ 0) : IsUnitIn w.R x := by
  by_contra hn; exact h ((w.supp x hx).2 hn)

theorem toFun_mul_toFun_inv {w : SeminormPoint k K} {x : K} (hx : IsUnitIn w.R x) : w.v x * w.v x⁻¹ = 1 := by
  rw [← w.mul _ hx.1 _ hx.2.2, mul_inv_cancel₀ hx.2.1, w.one]

theorem isLocalSubalgebra_support (w : SeminormPoint k K) : IsLocalSubalgebra w.R := by
  intro x hx
  by_contra h
  push Not at h
  have hx' : 1 - x ∈ w.R := sub_mem (one_mem _) hx
  have h1 := (w.supp x hx).2 h.1
  have h2 := (w.supp _ hx').2 h.2
  have := w.add x hx _ hx'
  rw [add_sub_cancel, w.one, h1, h2, max_self] at this
  linarith

theorem isLocalSubalgebra_of_hasCenter {w : SeminormPoint k K} {R : Subalgebra k K} (hc : w.HasCenterOn R) : IsLocalSubalgebra R := by
  intro x hx
  by_contra h
  push Not at h
  have hx' : 1 - x ∈ R := sub_mem (one_mem _) hx
  have h1 := ((hc.2 x hx).2).2 h.1
  have h2 := ((hc.2 _ hx').2).2 h.2
  have := w.add x (hc.1 hx) _ (hc.1 hx')
  rw [add_sub_cancel, w.one] at this
  have := lt_of_le_of_lt this (max_lt h1 h2)
  linarith

def centerIdeal (w : SeminormPoint k K) (A : Subalgebra k K) (hA : A ≤ w.R) (h1 : ∀ f ∈ A, w.v f ≤ 1) : Ideal A where
  carrier := {a | w.v (a : K) < 1}
  zero_mem' := by show w.v 0 < 1; rw [toFun_zero]; norm_num
  add_mem' := by
    intro a b ha hb
    show w.v ((a : K) + b) < 1
    exact lt_of_le_of_lt (w.add _ (hA a.2) _ (hA b.2)) (max_lt ha hb)
  smul_mem' := by
    intro c a ha
    show w.v ((c : K) * a) < 1
    rw [w.mul _ (hA c.2) _ (hA a.2)]
    have := h1 c c.2
    have ha' : w.v (a : K) < 1 := ha
    nlinarith [w.nonneg (c : K), w.nonneg (a : K)]

theorem centerIdeal_isPrime (w : SeminormPoint k K) (A : Subalgebra k K) (hA : A ≤ w.R) (h1 : ∀ f ∈ A, w.v f ≤ 1) :
    (centerIdeal w A hA h1).IsPrime := by
  refine Ideal.isPrime_iff.2 ⟨?_, ?_⟩
  · rw [Ideal.ne_top_iff_one]
    show ¬ w.v ((1 : A) : K) < 1
    simp [w.one]
  · intro a b hab
    have e : w.v ((a * b : A) : K) = w.v a * w.v b := w.mul _ (hA a.2) _ (hA b.2)
    have hab' : w.v ((a * b : A) : K) < 1 := hab
    by_contra hn
    push Not at hn
    have ha : ¬ w.v (a : K) < 1 := hn.1
    have hb : ¬ w.v (b : K) < 1 := hn.2
    push Not at ha hb
    rw [e] at hab'
    nlinarith

theorem exists_mem_spec_hasCenter {w : SeminormPoint k K} {A : Subalgebra k K} (hA : A ≤ w.R) (h1 : ∀ f ∈ A, w.v f ≤ 1) :
    ∃ R ∈ spec A, w.HasCenterOn R := by
  set p := centerIdeal w A hA h1
  have hp : p.IsPrime := centerIdeal_isPrime w A hA h1
  have key : ∀ x ∈ localizationAt A p, x ∈ w.R ∧ ∃ a b : A, b ∉ p ∧ x = a / b ∧ w.v x = w.v a := by
    intro x hx
    obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt hp).1 hx
    have hb1 : w.v (b : K) = 1 := by
      have : ¬ w.v (b : K) < 1 := hb
      linarith [h1 b b.2]
    have hbu : IsUnitIn w.R (b : K) := isUnitIn_of_toFun_ne_zero (hA b.2) (by rw [hb1]; norm_num)
    have hinv := toFun_mul_toFun_inv hbu
    rw [hb1, one_mul] at hinv
    refine ⟨?_, a, b, hb, rfl, ?_⟩
    · rw [div_eq_mul_inv]; exact mul_mem (hA a.2) hbu.2.2
    · rw [div_eq_mul_inv, w.mul _ (hA a.2) _ hbu.2.2, hinv, mul_one]
  refine ⟨localizationAt A p, ⟨p, hp, rfl⟩, fun x hx => (key x hx).1, fun x hx => ?_⟩
  obtain ⟨hxw, a, b, hb, rfl, hv⟩ := key x hx
  have hle : w.v ((a : K) / b) ≤ 1 := hv ▸ h1 a a.2
  refine ⟨hle, ⟨fun hlt hu => ?_, fun hn => ?_⟩⟩
  · obtain ⟨hxw', c, d, hd, hcd, hv'⟩ := key _ hu.2.2
    have h2 : w.v ((a : K) / b)⁻¹ ≤ 1 := hv' ▸ h1 c c.2
    have := toFun_mul_toFun_inv (isUnitIn_of_toFun_ne_zero hxw (by
      intro h0; have := toFun_mul_toFun_inv (⟨hxw, hu.2.1, hxw'⟩ : IsUnitIn w.R _); rw [h0, zero_mul] at this; norm_num at this))
    nlinarith [w.nonneg ((a : K) / b), w.nonneg ((a : K) / b)⁻¹]
  · by_contra hlt
    have ha1 : w.v (a : K) = 1 := by rw [← hv]; linarith
    have ha : a ∉ p := by show ¬ w.v (a : K) < 1; rw [ha1]; norm_num
    refine hn ⟨hx, div_ne_zero (coe_ne_zero_of_notMem ha) (coe_ne_zero_of_notMem hb), ?_⟩
    rw [inv_div]
    exact (mem_localizationAt hp).2 ⟨b, a, ha, rfl⟩

def integers (w : SeminormPoint k K) : Subalgebra k K where
  carrier := {f | f ∈ w.R ∧ w.v f ≤ 1}
  mul_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨mul_mem ha hb, ?_⟩
    rw [w.mul _ ha _ hb]; nlinarith [w.nonneg a, w.nonneg b]
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨add_mem ha hb, (w.add _ ha _ hb).trans (max_le ha' hb')⟩
  algebraMap_mem' := fun c => ⟨w.R.algebraMap_mem c, w.triv c⟩

theorem toFun_eq_one_of_isUnit {w : SeminormPoint k K} {f : K} (hf : f ∈ integers w) (hu : IsUnit (⟨f, hf⟩ : (integers w).toSubring)) :
    w.v f = 1 := by
  obtain ⟨g, hg⟩ := isUnit_iff_exists_inv.1 hu
  have e : f * (g : K) = 1 := congrArg Subtype.val hg
  have := w.mul _ hf.1 _ g.2.1
  rw [e, w.one] at this
  nlinarith [hf.2, g.2.2, w.nonneg f, w.nonneg (g : K)]

theorem isUnit_of_toFun_eq_one {w : SeminormPoint k K} {f : K} (hf : f ∈ integers w) (h1 : w.v f = 1) :
    IsUnit (⟨f, hf⟩ : (integers w).toSubring) := by
  have hu : IsUnitIn w.R f := isUnitIn_of_toFun_ne_zero hf.1 (by rw [h1]; norm_num)
  have hi := toFun_mul_toFun_inv hu
  rw [h1, one_mul] at hi
  refine isUnit_iff_exists_inv.2 ⟨⟨f⁻¹, hu.2.2, hi.le⟩, Subtype.ext ?_⟩
  show f * f⁻¹ = 1
  exact mul_inv_cancel₀ hu.2.1

instance instIsLocalRingIntegers (w : SeminormPoint k K) : IsLocalRing (integers w).toSubring := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  obtain ⟨f, hf⟩ := a
  by_cases h : w.v f = 1
  · exact Or.inl (isUnit_of_toFun_eq_one hf h)
  · right
    have hf' : 1 - f ∈ integers w := sub_mem (one_mem _) hf
    have := w.add f hf.1 _ hf'.1
    rw [add_sub_cancel, w.one] at this
    have hlt : w.v f < 1 := lt_of_le_of_ne hf.2 h
    have h1 : w.v (1 - f) = 1 := by
      rcases le_max_iff.1 this with h' | h' <;> [linarith; linarith [hf'.2]]
    exact isUnit_of_toFun_eq_one hf' h1

theorem exists_isValuationSubalgebra_dominates (w : SeminormPoint k K) : ∃ O, IsValuationSubalgebra O ∧ ∀ R, w.HasCenterOn R → Dominates O R := by
  obtain ⟨B, hB⟩ := (LocalSubring.mk (integers w).toSubring).exists_le_valuationSubring
  obtain ⟨h, hl⟩ := hB
  let O : Subalgebra k K :=
    { B.toSubring with algebraMap_mem' := fun c => h ((integers w).algebraMap_mem c) }
  refine ⟨O, fun x => B.mem_or_inv_mem x, fun R hc => ⟨fun x hx => h ⟨hc.1 hx, (hc.2 x hx).1⟩, ?_⟩⟩
  rintro f ⟨hfR, hn⟩
  have hlt := ((hc.2 f hfR).2).2 hn
  have hfo : f ∈ integers w := ⟨hc.1 hfR, (hc.2 f hfR).1⟩
  refine ⟨h hfo, fun hu => ?_⟩
  have hU : IsUnit (Subring.inclusion h ⟨f, hfo⟩) := by
    refine isUnit_iff_exists_inv.2 ⟨⟨f⁻¹, hu.2.2⟩, Subtype.ext ?_⟩
    show f * f⁻¹ = 1
    exact mul_inv_cancel₀ hu.2.1
  have := toFun_eq_one_of_isUnit hfo (hl.map_nonunit _ hU)
  linarith

theorem eq_of_hasCenter_of_mem {W : BirationalSpace k K} {w : SeminormPoint k K} {R R' : Subalgebra k K} (hW : IsNormalSeparatedVariety W) (hR : R ∈ W)
    (hR' : R' ∈ W) (c : w.HasCenterOn R) (c' : w.HasCenterOn R') : R = R' := by
  obtain ⟨O, hO, hd⟩ := exists_isValuationSubalgebra_dominates w
  exact hW.2 R hR R' hR' O hO (hd R c) (hd R' c')

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ValuativePointProperties

end ValuativePointCenter

section IdealNorm

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ValuativePointProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem idealNorm_eq_sSup {W : BirationalSpace k K} {J : IdealSheaf k K} {w : SeminormPoint k K} {R : Subalgebra k K} (hW : IsNormalSeparatedVariety W) (hR : R ∈ W)
    (c : w.HasCenterOn R) : idealNorm W J w = sSup (w.v '' J R) := by
  unfold idealNorm
  congr 1
  ext t
  constructor
  · rintro ⟨R', hR', c', f, hf, rfl⟩
    obtain rfl := eq_of_hasCenter_of_mem hW hR' hR c' c
    exact ⟨f, hf, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨R, hR, c, f, hf, rfl⟩

theorem idealNorm_eq_of_forall_le {W : BirationalSpace k K} {J : IdealSheaf k K} {w : SeminormPoint k K} {R : Subalgebra k K} (hW : IsNormalSeparatedVariety W) (hR : R ∈ W)
    (c : w.HasCenterOn R) {g : K} (hg : g ∈ J R) (hb : ∀ f ∈ J R, w.v f ≤ w.v g) : idealNorm W J w = w.v g := by
  rw [idealNorm_eq_sSup hW hR c]
  refine IsGreatest.csSup_eq ⟨⟨g, hg, rfl⟩, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  exact hb f hf

theorem exists_finite_spanIn_eq {W : BirationalSpace k K} {J : IdealSheaf k K} {R : Subalgebra k K} (hW : IsNormalSeparatedVariety W) (hJ : IsCoherentIdeal W J) (hR : R ∈ W) :
    ∃ S : Set K, S.Finite ∧ S ⊆ R ∧ (∃ f ∈ S, f ≠ 0) ∧ J R = spanIn R S := by
  obtain ⟨⟨s, -, -, hs, hWs⟩, -⟩ := hW
  rw [hWs] at hR
  obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hR
  have sub : spec A ⊆ W := by rw [hWs]; exact Set.subset_biUnion_of_mem (u := fun A => spec A) hA
  obtain ⟨S, hS, hSA, hne, hJS⟩ := hJ A (hs A hA) sub
  obtain ⟨p, hp, rfl⟩ := hRA
  exact ⟨S, hS, hSA.trans (Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.le_localizationAt A p), hne, hJS _ ⟨p, hp, rfl⟩⟩

theorem exists_mem_forall_toFun_le_of_spanIn {w : SeminormPoint k K} {R : Subalgebra k K} (c : w.HasCenterOn R) {S : Set K} (hS : S.Finite) (hne : S.Nonempty)
    (hSR : S ⊆ R) : ∃ g ∈ S, ∀ f ∈ spanIn R S, f ∈ R ∧ w.v f ≤ w.v g := by
  obtain ⟨g, hg, hmax⟩ := Set.exists_max_image S w.v hS hne
  exact ⟨g, hg, Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.mem_and_toFun_le_of_mem_span c hSR (w.nonneg g) hmax⟩

theorem exists_mem_isMax_idealNorm_eq_toFun {W : BirationalSpace k K} {J : IdealSheaf k K} {w : SeminormPoint k K} {R : Subalgebra k K} (hW : IsNormalSeparatedVariety W) (hJ : IsCoherentIdeal W J)
    (hR : R ∈ W) (c : w.HasCenterOn R) : ∃ g ∈ J R, ∃ S : Set K, J R = spanIn R S ∧
      (∀ f ∈ J R, f ∈ R ∧ w.v f ≤ w.v g) ∧ idealNorm W J w = w.v g := by
  obtain ⟨S, hS, hSR, ⟨f0, hf0, -⟩, hJS⟩ := exists_finite_spanIn_eq hW hJ hR
  obtain ⟨g, hg, hb⟩ := exists_mem_forall_toFun_le_of_spanIn c hS ⟨f0, hf0⟩ hSR
  have hgJ : g ∈ J R := by rw [hJS]; exact Submodule.subset_span hg
  have hb' : ∀ f ∈ J R, f ∈ R ∧ w.v f ≤ w.v g := fun f hf => hb f (hJS ▸ hf)
  exact ⟨g, hgJ, S, hJS, hb', idealNorm_eq_of_forall_le hW hR c hgJ fun f hf => (hb' f hf).2⟩

theorem exists_mem_gens_idealNorm_eq_toFun_and_le {W : BirationalSpace k K} {J : IdealSheaf k K} {w : SeminormPoint k K} {R : Subalgebra k K} {T : Set K} (hW : IsNormalSeparatedVariety W)
    (hR : R ∈ W) (c : w.HasCenterOn R) (hT : T.Finite) (hne : T.Nonempty) (hTR : T ⊆ R) (hJ : J R = spanIn R T) :
    (∃ g ∈ T, idealNorm W J w = w.v g) ∧ ∀ f ∈ J R, w.v f ≤ idealNorm W J w := by
  obtain ⟨g, hg, hb⟩ := exists_mem_forall_toFun_le_of_spanIn c hT hne hTR
  have hgJ : g ∈ J R := by rw [hJ]; exact Submodule.subset_span hg
  have e := idealNorm_eq_of_forall_le hW hR c hgJ fun f hf => (hb f (hJ ▸ hf)).2
  exact ⟨⟨g, hg, e⟩, fun f hf => e ▸ (hb f (hJ ▸ hf)).2⟩

theorem idealNorm_of_subset {V W : BirationalSpace k K} {J : IdealSheaf k K} {w : SeminormPoint k K} (hW : IsNormalSeparatedVariety W) (hVW : V ⊆ W)
    (h : ∃ R ∈ V, w.HasCenterOn R) : idealNorm V J w = idealNorm W J w := by
  obtain ⟨R, hR, c⟩ := h
  unfold idealNorm
  congr 1
  ext t
  constructor
  · rintro ⟨R', hR', c', f, hf, rfl⟩
    exact ⟨R', hVW hR', c', f, hf, rfl⟩
  · rintro ⟨R', hR', c', f, hf, rfl⟩
    obtain rfl := eq_of_hasCenter_of_mem hW hR' (hVW hR) c' c
    exact ⟨R', hR, c', f, hf, rfl⟩

theorem idealNorm_pullback_eq_of_liesOver {W W' : BirationalSpace k K} {J : IdealSheaf k K} {w : SeminormPoint k K} (hW : IsNormalSeparatedVariety W) (hW' : IsNormalSeparatedVariety W')
    (hO : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LiesOver W' W) (hJ : IsCoherentIdeal W J) (h : ∃ R ∈ W', w.HasCenterOn R) : idealNorm W' (pullback W J) w = idealNorm W J w := by
  obtain ⟨R', hR', c'⟩ := h
  obtain ⟨R, hR, hd⟩ := hO R' hR'
  have c := Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.hasCenter_of_dominates c' hd
  obtain ⟨g, hg, S, -, hb, e⟩ := exists_mem_isMax_idealNorm_eq_toFun hW hJ hR c
  rw [e]
  have hX : {f | ∃ R₀ ∈ W, Dominates R' R₀ ∧ f ∈ J R₀} ⊆ J R := by
    rintro f ⟨R₀, hR₀, hd₀, hf⟩
    obtain rfl := eq_of_hasCenter_of_mem hW hR₀ hR (Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.hasCenter_of_dominates c' hd₀) c
    exact hf
  refine idealNorm_eq_of_forall_le hW' hR' c' (Submodule.subset_span ⟨R, hR, hd, hg⟩) fun f hf => ?_
  exact (Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.mem_and_toFun_le_of_mem_span c' (fun x hx => hd.1 (hb x (hX hx)).1) (w.nonneg g)
    (fun x hx => (hb x (hX hx)).2) f hf).2

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ValuativePointProperties

end IdealNorm

section IdealNormIntegralClosure

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ValuativePointProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem idealNorm_mul_add_pow_integralClosure (hIcl : IntegralClosureProperties k) {W : BirationalSpace k K} {I J : IdealSheaf k K} {w : SeminormPoint k K} (hW : IsNormalSeparatedVariety W)
    (hI : IsCoherentIdeal W I) (hJ : IsCoherentIdeal W J) (h : ∃ R ∈ W, w.HasCenterOn R) :
    idealNorm W (mulIdeal I J) w = idealNorm W I w * idealNorm W J w ∧
    idealNorm W (Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.addIdeal I J) w = max (idealNorm W I w) (idealNorm W J w) ∧
    (∀ n, idealNorm W (powIdeal I n) w = idealNorm W I w ^ n) ∧
    idealNorm W (integralClosureIdeal I) w = idealNorm W I w ∧ 0 ≤ idealNorm W I w ∧ idealNorm W I w ≤ 1 ∧
    ∀ R ∈ W, w.HasCenterOn R → (idealNorm W I w = 1 ↔ (1 : K) ∈ I R) := by
  obtain ⟨R, hR, c⟩ := h
  obtain ⟨a, ha, SI, hIS, hbI, eI⟩ := exists_mem_isMax_idealNorm_eq_toFun hW hI hR c
  obtain ⟨b, hb, SJ, hJS, hbJ, eJ⟩ := exists_mem_isMax_idealNorm_eq_toFun hW hJ hR c
  have haR := (hbI a ha).1
  have hbR := (hbJ b hb).1
  have hva1 : w.v a ≤ 1 := (c.2 a haR).1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [eI, eJ, ← w.mul _ (c.1 haR) _ (c.1 hbR)]
    refine idealNorm_eq_of_forall_le hW hR c (Submodule.subset_span ⟨a, ha, b, hb, rfl⟩) fun f hf => ?_
    rw [w.mul _ (c.1 haR) _ (c.1 hbR)]
    refine (Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.mem_and_toFun_le_of_mem_span c ?_ (mul_nonneg (w.nonneg a) (w.nonneg b)) ?_ f hf).2
    · rintro _ ⟨x, hx, y, hy, rfl⟩; exact mul_mem (hbI x hx).1 (hbJ y hy).1
    · rintro _ ⟨x, hx, y, hy, rfl⟩
      rw [w.mul _ (c.1 (hbI x hx).1) _ (c.1 (hbJ y hy).1)]
      exact mul_le_mul (hbI x hx).2 (hbJ y hy).2 (w.nonneg _) (w.nonneg _)
  · have sub : I R ∪ J R ⊆ R := by rintro x (hx | hx); exacts [(hbI x hx).1, (hbJ x hx).1]
    rcases le_total (w.v a) (w.v b) with hab | hab
    · rw [eI, eJ, max_eq_right hab]
      refine idealNorm_eq_of_forall_le hW hR c (Submodule.subset_span (Or.inr hb)) fun f hf =>
        (Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.mem_and_toFun_le_of_mem_span c sub (w.nonneg b) ?_ f hf).2
      rintro x (hx | hx); exacts [(hbI x hx).2.trans hab, (hbJ x hx).2]
    · rw [eI, eJ, max_eq_left hab]
      refine idealNorm_eq_of_forall_le hW hR c (Submodule.subset_span (Or.inl ha)) fun f hf =>
        (Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.mem_and_toFun_le_of_mem_span c sub (w.nonneg a) ?_ f hf).2
      rintro x (hx | hx); exacts [(hbI x hx).2, (hbJ x hx).2.trans hab]
  · have hspan : ∀ y ∈ Submodule.span R (I R), y ∈ R ∧ w.v y ≤ w.v a :=
      Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.mem_and_toFun_le_of_mem_span c (fun x hx => (hbI x hx).1) (w.nonneg a) (fun x hx => (hbI x hx).2)
    have hpow : ∀ n : ℕ, ∀ f ∈ (Submodule.span R (I R)) ^ n, f ∈ R ∧ w.v f ≤ w.v a ^ n := by
      intro n
      induction n with
      | zero =>
        intro f hf
        rw [pow_zero] at hf
        obtain ⟨r, rfl⟩ := Submodule.mem_one.1 hf
        exact ⟨r.2, by rw [pow_zero]; exact (c.2 r r.2).1⟩
      | succ n ih =>
        intro f hf
        rw [pow_succ] at hf
        refine Submodule.mul_induction_on hf (fun x hx y hy => ?_) (fun x y hx hy => ?_)
        · have h1 := ih x hx
          have h2 := hspan y hy
          refine ⟨mul_mem h1.1 h2.1, ?_⟩
          rw [w.mul _ (c.1 h1.1) _ (c.1 h2.1), pow_succ]
          exact mul_le_mul h1.2 h2.2 (w.nonneg _) (pow_nonneg (w.nonneg _) _)
        · exact ⟨add_mem hx.1 hy.1, (w.add _ (c.1 hx.1) _ (c.1 hy.1)).trans (max_le hx.2 hy.2)⟩
    have hvpow : ∀ n : ℕ, w.v (a ^ n) = w.v a ^ n := by
      intro n
      induction n with
      | zero => simp [w.one]
      | succ n ih => rw [pow_succ, pow_succ, w.mul _ (c.1 (pow_mem haR n)) _ (c.1 haR), ih]
    intro n
    rw [eI, ← hvpow n]
    exact idealNorm_eq_of_forall_le hW hR c (Submodule.pow_mem_pow _ (Submodule.subset_span ha) n)
      fun f hf => hvpow n ▸ (hpow n f hf).2
  · rw [eI]
    refine idealNorm_eq_of_forall_le hW hR c (hIcl.span.2.2.1 (Submodule.subset_span ha)) fun f hf => ?_
    by_cases hfw : f ∈ w.R
    · exact hIcl.norm c (fun x hx => c.1 (hbI x hx).1) hfw hf (w.nonneg a) (fun x hx => (hbI x hx).2)
    · rw [w.junk f hfw]; exact w.nonneg a
  · rw [eI]; exact w.nonneg a
  · rw [eI]; exact hva1
  · intro R' hR' c'
    have e := eq_of_hasCenter_of_mem hW hR' hR c' c
    subst e
    rw [eI]
    constructor
    · intro h1
      have hu : IsUnitIn R' a := by
        by_contra hn
        have := ((c.2 a haR).2).2 hn
        linarith
      rw [hIS] at ha ⊢
      have e1 : (1 : K) = (⟨a⁻¹, hu.2.2⟩ : R') • a := by
        show (1 : K) = a⁻¹ * a
        rw [inv_mul_cancel₀ hu.2.1]
      rw [e1]
      exact Submodule.smul_mem _ _ ha
    · intro h1
      have := (hbI 1 h1).2
      rw [w.one] at this
      linarith

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ValuativePointProperties

end IdealNormIntegralClosure

section ValuativePointPower

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ValuativePointProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

noncomputable def rpow (w : SeminormPoint k K) (t : ℝ) (ht : 0 < t) : SeminormPoint k K where
  R := w.R
  v x := w.v x ^ t
  junk x hx := by simp only [w.junk x hx, Real.zero_rpow ht.ne']
  nonneg x := Real.rpow_nonneg (w.nonneg x) t
  one := by simp only [w.one, Real.one_rpow]
  mul x hx y hy := by simp only [w.mul x hx y hy, Real.mul_rpow (w.nonneg x) (w.nonneg y)]
  add x hx y hy := by
    have := w.add x hx y hy
    rcases le_total (w.v x) (w.v y) with h | h
    · rw [max_eq_right h] at this
      exact (Real.rpow_le_rpow (w.nonneg _) this ht.le).trans (le_max_right _ _)
    · rw [max_eq_left h] at this
      exact (Real.rpow_le_rpow (w.nonneg _) this ht.le).trans (le_max_left _ _)
  triv c := Real.rpow_le_one (w.nonneg _) (w.triv c) ht.le
  supp x hx := by rw [Real.rpow_eq_zero (w.nonneg x) ht.ne']; exact w.supp x hx

theorem rpow_hasCenter_iff (w : SeminormPoint k K) (t : ℝ) (ht : 0 < t) (R : Subalgebra k K) :
    (rpow w t ht).HasCenterOn R ↔ w.HasCenterOn R := by
  have kle : ∀ x, w.v x ^ t ≤ 1 ↔ w.v x ≤ 1 := fun x => by
    have := Real.rpow_le_rpow_iff (w.nonneg x) zero_le_one ht
    rwa [Real.one_rpow] at this
  have klt : ∀ x, w.v x ^ t < 1 ↔ w.v x < 1 := fun x => by
    have := Real.rpow_lt_rpow_iff (w.nonneg x) zero_le_one ht
    rwa [Real.one_rpow] at this
  unfold SeminormPoint.HasCenterOn
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun f hf => ?_⟩
    have := h2 f hf
    exact ⟨(kle f).1 this.1, (klt f).symm.trans this.2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun f hf => ?_⟩
    have := h2 f hf
    exact ⟨(kle f).2 this.1, (klt f).trans this.2⟩

theorem exists_isRpow_idealNorm_eq_rpow (w : SeminormPoint k K) (t : ℝ) (ht : 0 < t) : ∃ w', IsRpow w w' t ∧
    (∀ R, w'.HasCenterOn R ↔ w.HasCenterOn R) ∧ ∀ W J, IsNormalSeparatedVariety W → IsCoherentIdeal W J → idealNorm W J w' = idealNorm W J w ^ t := by
  refine ⟨rpow w t ht, ⟨rfl, fun _ => rfl⟩, rpow_hasCenter_iff w t ht, fun W J hW hJ => ?_⟩
  by_cases h : ∃ R ∈ W, w.HasCenterOn R
  · obtain ⟨R, hR, c⟩ := h
    obtain ⟨g, hg, S, -, hb, e⟩ := exists_mem_isMax_idealNorm_eq_toFun hW hJ hR c
    rw [e]
    exact idealNorm_eq_of_forall_le hW hR ((rpow_hasCenter_iff w t ht R).2 c) hg fun f hf =>
      Real.rpow_le_rpow (w.nonneg _) (hb f hf).2 ht.le
  · have e1 : ∀ w₀ : SeminormPoint k K, (∀ R, w₀.HasCenterOn R → w.HasCenterOn R) → idealNorm W J w₀ = 0 := by
      intro w₀ hw₀
      unfold idealNorm
      have : {s | ∃ R ∈ W, w₀.HasCenterOn R ∧ ∃ f ∈ J R, s = w₀.v f} = ∅ := by
        ext s
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨R, hR, c, -⟩
        exact h ⟨R, hR, hw₀ R c⟩
      rw [this, Real.sSup_empty]
    rw [e1 _ fun R c => (rpow_hasCenter_iff w t ht R).1 c, e1 w fun _ c => c, Real.zero_rpow ht.ne']

theorem mem_iff_not_isUnitIn_localizationAt {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime) (a : A) :
    a ∈ p ↔ ¬ IsUnitIn (localizationAt A p) (a : K) := by
  constructor
  · intro ha hu
    obtain ⟨x, y, hy, hxy⟩ := (Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.mem_localizationAt hp).1 hu.2.2
    have hy0 := Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.coe_ne_zero_of_notMem hy
    have e : (y : K) = a * x := by
      rw [eq_div_iff hy0] at hxy
      field_simp [hu.2.1] at hxy
      linear_combination hxy
    have : y = a * x := Subtype.ext (by rw [e]; rfl)
    exact hy (this ▸ p.mul_mem_right x ha)
  · intro hn
    by_contra ha
    exact hn (Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.isUnitIn_localizationAt ha)

theorem ext_of_mem_spec {w w' : SeminormPoint k K} {A : Subalgebra k K} (h : w.R ∈ spec A) (h' : w'.R ∈ spec A)
    (hv : ∀ f ∈ A, w.v f = w'.v f) : w = w' := by
  obtain ⟨p, hp, e⟩ := h
  obtain ⟨p', hp', e'⟩ := h'
  have key : ∀ (u : SeminormPoint k K) (q : Ideal A), q.IsPrime → u.R = localizationAt A q → ∀ a : A, a ∈ q ↔ u.v a = 0 := by
    intro u q hq hu a
    have ha : (a : K) ∈ u.R := by rw [hu]; exact Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.le_localizationAt A q a.2
    rw [mem_iff_not_isUnitIn_localizationAt hq, ← hu]
    exact (u.supp a ha).symm
  have hpp : p = p' := Ideal.ext fun a => by rw [key w p hp e, key w' p' hp' e', hv a a.2]
  subst hpp
  have hR : w.R = w'.R := e.trans e'.symm
  have hvv : w.v = w'.v := by
    funext x
    by_cases hx : x ∈ w.R
    · have hx' := hx
      rw [e] at hx'
      obtain ⟨a, b, hb, rfl⟩ := (Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.mem_localizationAt hp).1 hx'
      have hbw : IsUnitIn w.R (b : K) := by rw [e]; exact Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.isUnitIn_localizationAt hb
      have hbw' : IsUnitIn w'.R (b : K) := by rw [e']; exact Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.isUnitIn_localizationAt hb
      have hx2 : (a : K) / b ∈ w'.R := hR ▸ hx
      have m1 := w.mul _ hx _ hbw.1
      have m2 := w'.mul _ hx2 _ hbw'.1
      rw [div_mul_cancel₀ _ hbw.2.1] at m1 m2
      have n2 : w'.v b ≠ 0 := fun h0 => ((w'.supp _ hbw'.1).1 h0) hbw'
      rw [hv b b.2, hv a a.2] at m1
      exact mul_right_cancel₀ n2 (m1.symm.trans m2)
    · rw [w.junk x hx, w'.junk x (hR ▸ hx)]
  obtain ⟨R, v, _, _, _, _, _, _, _⟩ := w
  obtain ⟨R', v', _, _, _, _, _, _, _⟩ := w'
  dsimp only at hR hvv
  subst hR hvv
  rfl

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ValuativePointProperties

end ValuativePointPower

section ValuativePointProperties

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations
universe u
variable (k : Type u) [Field k]

theorem valuativePointProperties_of_integralClosureProperties (hIcl : IntegralClosureProperties k) : ValuativePointProperties k where
  loc w := ValuativePointProperties.isLocalSubalgebra_support w
  cen_loc c := ValuativePointProperties.isLocalSubalgebra_of_hasCenter c
  cen_ex hA h1 := ValuativePointProperties.exists_mem_spec_hasCenter hA h1
  cen_val w := ValuativePointProperties.exists_isValuationSubalgebra_dominates w
  cen_uniq hW hR hR' c c' := ValuativePointProperties.eq_of_hasCenter_of_mem hW hR hR' c c'
  norm hW hR c hT hne hTR hJ := ValuativePointProperties.exists_mem_gens_idealNorm_eq_toFun_and_le hW hR c hT hne hTR hJ
  norm_ops hW hI hJ h := ValuativePointProperties.idealNorm_mul_add_pow_integralClosure hIcl hW hI hJ h
  norm_pull hW hW' hO hJ h := ValuativePointProperties.idealNorm_pullback_eq_of_liesOver hW hW' hO hJ h
  norm_res hW hVW h := ValuativePointProperties.idealNorm_of_subset hW hVW h
  pow w t ht := ValuativePointProperties.exists_isRpow_idealNorm_eq_rpow w t ht
  ext h h' hv := ValuativePointProperties.ext_of_mem_spec h h' hv

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras

end ValuativePointProperties
