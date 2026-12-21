module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ChartChains.GoodIdealOnSquareConditions

@[expose] public section

section NormalizationLocalization

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.NormalizationLocalization
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem le_localizationAt (A : Subalgebra k K) (p : Ideal A) : A ≤ localizationAt A p := fun _ hx =>
  Algebra.subset_adjoin (Or.inl hx)

theorem coe_ne_zero_of_not_mem {A : Subalgebra k K} {p : Ideal A} {b : A} (hb : b ∉ p) : (b : K) ≠ 0 :=
  fun h => hb (by rw [show b = 0 from Subtype.ext h]; exact zero_mem _)

theorem mem_localizationAt_iff {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime) {x : K} :
    x ∈ localizationAt A p ↔ ∃ a b : A, b ∉ p ∧ x = a / b := by
  have h1 : (1 : A) ∉ p := (Ideal.ne_top_iff_one p).1 hp.ne_top
  constructor
  · intro hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | ⟨b, hb, rfl⟩
      · exact ⟨⟨x, hx⟩, 1, h1, by simp⟩
      · exact ⟨1, b, hb, by simp⟩
    | algebraMap r => exact ⟨algebraMap k A r, 1, h1, by simp⟩
    | add x y _ _ a b =>
      obtain ⟨a, s, hs, rfl⟩ := a
      obtain ⟨b, t, ht, rfl⟩ := b
      exact ⟨a * t + s * b, s * t, fun h => (hp.mem_or_mem h).elim hs ht, by
        push_cast; rw [div_add_div _ _ (coe_ne_zero_of_not_mem hs) (coe_ne_zero_of_not_mem ht)]⟩
    | mul x y _ _ a b =>
      obtain ⟨a, s, hs, rfl⟩ := a
      obtain ⟨b, t, ht, rfl⟩ := b
      exact ⟨a * b, s * t, fun h => (hp.mem_or_mem h).elim hs ht, by
        push_cast; rw [div_mul_div_comm]⟩
  · rintro ⟨a, b, hb, rfl⟩
    rw [div_eq_mul_inv]
    exact mul_mem (le_localizationAt A p a.2) (Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩))

theorem isUnitIn_localizationAt {A : Subalgebra k K} {p : Ideal A} {b : A} (hb : b ∉ p) :
    IsUnitIn (localizationAt A p) (b : K) :=
  ⟨le_localizationAt _ p b.2, coe_ne_zero_of_not_mem hb, Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)⟩

theorem mem_localizationAt_of_isIntegral {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime)
    (hA : ∀ x : K, IsIntegral A x → x ∈ A)
    (x : K) (hx : IsIntegral (localizationAt A p) x) : x ∈ localizationAt A p := by
  letI : Algebra A (localizationAt A p) := (Subalgebra.inclusion (le_localizationAt A p)).toRingHom.toAlgebra
  haveI : IsScalarTower A (localizationAt A p) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsLocalization p.primeCompl (localizationAt A p) := by
    refine ⟨⟨fun y => ?_, fun z => ?_, fun {a b} h => ⟨1, ?_⟩⟩⟩
    · have u := isUnitIn_localizationAt y.2
      exact IsUnit.of_mul_eq_one ⟨_, u.2.2⟩ (Subtype.ext (mul_inv_cancel₀ u.2.1))
    · obtain ⟨a, b, hb, e⟩ := (mem_localizationAt_iff hp).1 z.2
      refine ⟨(a, ⟨b, hb⟩), Subtype.ext ?_⟩
      show (z : K) * b = a
      rw [e, div_mul_cancel₀ _ (coe_ne_zero_of_not_mem hb)]
    · rw [show a = b from Subtype.ext (congrArg Subtype.val h :)]
  obtain ⟨m, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization p.primeCompl x hx
  refine (mem_localizationAt_iff hp).2 ⟨⟨_, hA _ hm⟩, m, m.2, ?_⟩
  show x = ((m : A) : K) * x / _
  rw [mul_div_cancel_left₀ _ (coe_ne_zero_of_not_mem m.2)]

theorem mem_normalization_iff {A : Subalgebra k K} {x : K} : x ∈ GlobalPresentations.normalization A ↔ IsIntegral A x := by
  refine ⟨fun hx => ?_, fun hx => Algebra.subset_adjoin hx⟩
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hx
  | algebraMap r => exact isIntegral_algebraMap (R := A) (x := algebraMap k A r)
  | add x y _ _ a b => exact a.add b
  | mul x y _ _ a b => exact a.mul b

theorem le_normalization (A : Subalgebra k K) : A ≤ GlobalPresentations.normalization A := fun x hx =>
  mem_normalization_iff.2 (isIntegral_algebraMap (R := A) (x := ⟨x, hx⟩))

theorem isNormal_normalization (hb : SubalgebraSpecProperties k) (A : Subalgebra k K) : IsNormal (GlobalPresentations.normalization A) := by
  intro x hx
  refine mem_normalization_iff.2 (hb.normal_val.2 fun O hO hAO => ?_)
  refine hb.normal_val.1 hx O hO fun y hy => ?_
  exact hb.normal_val.1 (mem_normalization_iff.1 hy) O hO hAO

theorem normalization_le_of_isNormal (hb : SubalgebraSpecProperties k) {A B : Subalgebra k K} (h : A ≤ B) (hB : IsNormal B) :
    GlobalPresentations.normalization A ≤ B := fun y hy =>
  hB y (hb.normal_val.2 fun O hO hBO => hb.normal_val.1 (mem_normalization_iff.1 hy) O hO (h.trans hBO))

theorem normalization_mono (hb : SubalgebraSpecProperties k) {A B : Subalgebra k K} (h : A ≤ B) :
    GlobalPresentations.normalization A ≤ GlobalPresentations.normalization B :=
  normalization_le_of_isNormal hb (h.trans (le_normalization B)) (isNormal_normalization hb B)

theorem le_of_mem_spec {B R : Subalgebra k K} (h : R ∈ spec B) : B ≤ R := by
  obtain ⟨p, -, rfl⟩ := h
  exact le_localizationAt B p

theorem isNormal_of_mem_spec {B R : Subalgebra k K} (hB : IsNormal B) (h : R ∈ spec B) : IsNormal R := by
  obtain ⟨p, hp, rfl⟩ := h
  exact mem_localizationAt_of_isIntegral hp hB

theorem isNormal_of_mem_spec_normalization (hb : SubalgebraSpecProperties k) {B R : Subalgebra k K}
    (h : R ∈ spec (GlobalPresentations.normalization B)) :
    IsNormal R := isNormal_of_mem_spec (isNormal_normalization hb B) h

theorem isUnitIn_of_dominates {R'' R' : Subalgebra k K} (hd : Dominates R' R'') {x : K} (hx : x ∈ R'')
    (hu : IsUnitIn R' x) : IsUnitIn R'' x := by
  by_contra h
  exact (hd.2 ⟨hx, h⟩).2 hu

theorem isUnitIn_iff_apply_eq_one {w : SeminormPoint k K} {X : Subalgebra k K} (c : w.HasCenterOn X) {x : K} (hx : x ∈ X) :
    IsUnitIn X x ↔ w.v x = 1 := by
  have h1 := (c.2 x hx).1
  have h2 := (c.2 x hx).2
  constructor
  · intro hu
    by_contra hne
    exact (h2.1 (lt_of_le_of_ne h1 hne)) hu
  · intro he
    by_contra hn
    have := h2.2 hn
    rw [he] at this
    exact lt_irrefl _ this

theorem isLocalSubalgebra_of_hasCenter {w : SeminormPoint k K} {X : Subalgebra k K} (c : w.HasCenterOn X) : IsLocalSubalgebra X := by
  intro x hx
  by_cases hu : IsUnitIn X x
  · exact Or.inl hu
  · right
    have hlt : w.v x < 1 := (c.2 x hx).2.2 hu
    have h1x : (1 : K) - x ∈ X := sub_mem (one_mem _) hx
    have hadd := w.add x (c.1 hx) (1 - x) (c.1 h1x)
    rw [add_sub_cancel, w.one] at hadd
    have : ¬ w.v (1 - x) < 1 := fun h => by
      have := max_lt hlt h
      linarith
    exact by_contra fun hn => this ((c.2 _ h1x).2.2 hn)

theorem dominates_of_hasCenter {w : SeminormPoint k K} {U X Y : Subalgebra k K} (hX : X ∈ spec U) (hU : U ≤ Y)
    (cX : w.HasCenterOn X) (cY : w.HasCenterOn Y) : Dominates Y X := by
  obtain ⟨p, hp, rfl⟩ := hX
  have hle : localizationAt U p ≤ Y := by
    intro x hx
    obtain ⟨a, b, hb, rfl⟩ := (mem_localizationAt_iff hp).1 hx
    have hbX := isUnitIn_localizationAt hb
    have hv : w.v (b : K) = 1 := (isUnitIn_iff_apply_eq_one cX hbX.1).1 hbX
    have hbY : IsUnitIn Y (b : K) := (isUnitIn_iff_apply_eq_one cY (hU b.2)).2 hv
    rw [div_eq_mul_inv]
    exact mul_mem (hU a.2) hbY.2.2
  refine ⟨hle, fun f hf => ⟨hle hf.1, fun hu => hf.2 ?_⟩⟩
  exact (isUnitIn_iff_apply_eq_one cX hf.1).2 ((isUnitIn_iff_apply_eq_one cY (hle hf.1)).1 hu)

end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.NormalizationLocalization

end NormalizationLocalization

section BoundaryIdealGenerator

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.NormalizationLocalization
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem isIntegral_map (hb : SubalgebraSpecProperties k) (i : K →ₐ[k] K') {C : Subalgebra k K} {C' : Subalgebra k K'}
    (hC : ∀ x ∈ C, i x ∈ C') {x : K} (hx : IsIntegral C x) : IsIntegral C' (i x) := by
  refine hb.normal_val.2 fun O hO hCO => ?_
  have hO0 : IsValuationSubalgebra (O.comap i) := fun y => by
    rcases hO (i y) with h | h
    · exact Or.inl h
    · right
      show i y⁻¹ ∈ O
      rw [map_inv₀]
      exact h
  exact hb.normal_val.1 hx (O.comap i) hO0 fun y hy => hCO (hC y hy)

theorem map_mem_normalization (hb : SubalgebraSpecProperties k) (i : K →ₐ[k] K') {C : Subalgebra k K} {C' : Subalgebra k K'}
    (hC : ∀ x ∈ C, i x ∈ C') {x : K} (hx : x ∈ GlobalPresentations.normalization C) : i x ∈ GlobalPresentations.normalization C' :=
  mem_normalization_iff.2 (isIntegral_map hb i hC (mem_normalization_iff.1 hx))
end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem spanIn_spanIn {R₀ R : Subalgebra k K} (h : R₀ ≤ R) (S : Set K) :
    spanIn R (spanIn R₀ S) = spanIn R S := by
  unfold spanIn
  congr 1
  apply le_antisymm
  · refine Submodule.span_le.2 fun x hx => ?_
    rw [SetLike.mem_coe] at hx
    induction hx using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span hx
    | zero => exact zero_mem _
    | add x y _ _ a b => exact add_mem a b
    | smul r x _ a =>
      have : ((⟨(r : K), h r.2⟩ : R) • x) ∈ Submodule.span R S := Submodule.smul_mem _ _ a
      exact this
  · exact Submodule.span_mono (fun x hx => Submodule.subset_span hx)
end

variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem exists_boundaryIdeal_generator (L : BallAppending.CommutativeAlgebraHypotheses k) (A : LocalizedFrame k) {s : IdealSheaf k A.K} {R : Subalgebra k A.K} (hR : R ∈ normalizedBlowup A.space s) :
    ∃ p : A.K, ∀ S : Subalgebra k A.K, IsLocalSubalgebra S → Dominates S R → A.boundaryIdeal S = spanIn S {p} := by
  obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd⟩ := hR
  obtain ⟨p, hp⟩ := A.pp R₀ hR₀
  refine ⟨p, fun S hS hSR => ?_⟩
  have hd' : Dominates S R₀ := ⟨hd.1.trans hSR.1, hd.2.trans hSR.2⟩
  show pullback A.F.X A.F.π S = _
  rw [L.idls.pull_at A.F.var hR₀ hS hd', hp, spanIn_spanIn hd'.1]

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.NormalizationLocalization

end BoundaryIdealGenerator

section LogBlowupLiftToCube

namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.NormalizationLocalization
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem GoodIdealOnSquareExists.logBlowupLiftsToCube_of_monomialsMapToCube (L : BallAppending.CommutativeAlgebraHypotheses k) (hCC : CentersOnCubesAndBlowups k) (hMC : GoodIdealOnSquareExists.MonomialsMapToCube k) : GoodIdealOnSquareExists.LogBlowupLiftsToCube k := by
  intro A B i ι _ v N hcube s s' w ζ R S R' S' hs hs' _hw hζ hres hR hS _hgood hLogBlowupPoint hR' hS'
  have hB := L.base
  have lR := isLocalSubalgebra_of_hasCenter hR.2
  have lS := isLocalSubalgebra_of_hasCenter hS.2
  have lR' := isLocalSubalgebra_of_hasCenter hR'.2
  have lS' := isLocalSubalgebra_of_hasCenter hS'.2
  obtain ⟨hdSR, E, hEf, hEr, hSE⟩ := hLogBlowupPoint
  obtain ⟨p, hp⟩ := exists_boundaryIdeal_generator L A hR.1
  have hpR := hp R lR ⟨le_rfl, le_rfl⟩
  have hpS := hp S lS hdSR
  obtain ⟨-, hR'sp⟩ := hCC.1 A B i ι v N hcube s hs.1 ζ hζ w R R' p hres hR hR' hpR
  obtain ⟨-, hS'sp⟩ := hCC.1 A B i ι v N hcube s' hs'.1 ζ hζ w S S' p hres hS hS' hpS
  have hW1R' := le_of_mem_spec hR'sp
  have hW2S' := le_of_mem_spec hS'sp
  have hW12 : GlobalPresentations.normalization (Algebra.adjoin k (i '' (R : Set A.K) ∪
      (Set.range v ∪ Set.range fun a => i p ^ N a / v a))) ≤ GlobalPresentations.normalization (Algebra.adjoin k
      (i '' (S : Set A.K) ∪ (Set.range v ∪ Set.range fun a => i p ^ N a / v a))) :=
    normalization_mono hB (Algebra.adjoin_mono (Set.union_subset_union_left _
      (Set.image_mono (f := i) (fun x hx => hdSR.1 hx))))
  have hdom' : Dominates S' R' := dominates_of_hasCenter hR'sp (hW12.trans hW2S') hR'.2 hS'.2
  have hiR : ∀ x ∈ R, i x ∈ R' := fun x hx =>
    hW1R' (le_normalization _ (Algebra.subset_adjoin (Or.inl ⟨x, hx, rfl⟩)))
  have hiS : ∀ x ∈ S, i x ∈ S' := fun x hx =>
    hW2S' (le_normalization _ (Algebra.subset_adjoin (Or.inl ⟨x, hx, rfl⟩)))
  have hV : ∀ x ∈ Set.range v ∪ Set.range (fun a => i p ^ N a / v a), x ∈ R' := fun x hx =>
    hW1R' (le_normalization _ (Algebra.subset_adjoin (Or.inr hx)))
  have hdomRi : Dominates R' (R.map i) := by
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨y, hy, rfl⟩ := Subalgebra.mem_map.1 hx; exact hiR y hy
    · obtain ⟨y, hy, rfl⟩ := Subalgebra.mem_map.1 hx.1
      have hyn : ¬ IsUnitIn R y := fun hu => hx.2 ⟨hx.1, (map_ne_zero i).2 hu.2.1,
        by rw [← map_inv₀]; exact Subalgebra.mem_map.2 ⟨y⁻¹, hu.2.2, rfl⟩⟩
      have hlt : ζ.v (i y) < 1 := by rw [← hres.2]; exact (hR.2.2 y hy).2.2 hyn
      exact ⟨hiR y hy, (hR'.2.2 _ (hiR y hy)).2.1 hlt⟩
  obtain ⟨R'₀, hR'₀, -, -, -, -, -, -, hd'₀⟩ := hR'.1
  obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd₀⟩ := hR.1
  have hm := ((hMC A B i ι v N hcube R' lR' ⟨R'₀, hR'₀, hd'₀⟩).2 R lR ⟨R₀, hR₀, hd₀⟩ hdomRi).1
  refine ⟨hdom', i '' E, hEf.image _, ?_, ?_⟩
  · rintro _ ⟨e, he, rfl⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := hEr e he
    exact ⟨i a, hm a ha, i b, hm b hb, map_div₀ i a b⟩
  · have hES : ∀ e ∈ E, e ∈ S := fun e he =>
      le_of_mem_spec hSE (le_normalization _ (Algebra.subset_adjoin (Or.inr he)))
    have hTS' : GlobalPresentations.normalization (Algebra.adjoin k ((R' : Set B.K) ∪ i '' E)) ≤ S' :=
      normalization_le_of_isNormal hB (Algebra.adjoin_le (Set.union_subset (fun x hx => hdom'.1 hx)
        (by rintro _ ⟨e, he, rfl⟩; exact hiS e (hES e he)))) (isNormal_of_mem_spec_normalization hB hS'sp)
    obtain ⟨Q, ⟨hQ, hdQ⟩, -⟩ := hB.centre lS' hTS'
    have hQn : IsNormal Q := isNormal_of_mem_spec_normalization hB hQ
    have hTQ := le_of_mem_spec hQ
    have hR'Q : ∀ x ∈ R', x ∈ Q := fun x hx =>
      hTQ (le_normalization _ (Algebra.subset_adjoin (Or.inl hx)))
    have hN : ∀ x ∈ GlobalPresentations.normalization (Algebra.adjoin k ((R : Set A.K) ∪ E)),
        i x ∈ GlobalPresentations.normalization (Algebra.adjoin k ((R' : Set B.K) ∪ i '' E)) := by
      intro x hx
      refine map_mem_normalization hB i (fun y hy => ?_) hx
      have : i y ∈ (Algebra.adjoin k ((R : Set A.K) ∪ E)).map i := Subalgebra.mem_map.2 ⟨y, hy, rfl⟩
      rw [AlgHom.map_adjoin, Set.image_union] at this
      refine Algebra.adjoin_mono (Set.union_subset_union_left _ ?_) this
      rintro _ ⟨z, hz, rfl⟩; exact hiR z hz
    have hiSQ : ∀ x ∈ S, i x ∈ Q := by
      intro x hx
      obtain ⟨-, hlo⟩ := hB.spec_iff.1 hSE
      obtain ⟨a, ha, b, hb2, hu, rfl⟩ := hlo.2 x hx
      have hv : w.v b = 1 := (isUnitIn_iff_apply_eq_one hS.2 hu.1).1 hu
      have hibQ : i b ∈ Q := hTQ (hN b hb2)
      have hibU : IsUnitIn Q (i b) := by
        by_contra hn
        have h1 : i b ∈ nonUnitsIn S' := hdQ.2 ⟨hibQ, hn⟩
        exact h1.2 ((isUnitIn_iff_apply_eq_one hS'.2 h1.1).2 (by rw [← hres.2]; exact hv))
      rw [map_div₀, div_eq_mul_inv]; exact mul_mem (hTQ (hN a ha)) hibU.2.2
    have hW2Q : GlobalPresentations.normalization (Algebra.adjoin k (i '' (S : Set A.K) ∪
        (Set.range v ∪ Set.range fun a => i p ^ N a / v a))) ≤ Q :=
      normalization_le_of_isNormal hB (Algebra.adjoin_le (Set.union_subset
        (by rintro _ ⟨x, hx, rfl⟩; exact hiSQ x hx) (fun x hx => hR'Q x (hV x hx)))) hQn
    have hS'Q : S' ≤ Q := by
      intro x hx
      obtain ⟨-, hlo⟩ := hB.spec_iff.1 hS'sp
      obtain ⟨a, ha, b, hb2, hu, rfl⟩ := hlo.2 x hx
      have : IsUnitIn Q b := isUnitIn_of_dominates hdQ (hW2Q hb2) hu
      rw [div_eq_mul_inv]; exact mul_mem (hW2Q ha) this.2.2
    rw [le_antisymm hS'Q hdQ.1]; exact hQ
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts

end LogBlowupLiftToCube
