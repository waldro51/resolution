module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.OrderCalculus
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.MonomialSubmodules
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.BoundaryComponentDvr

@[expose] public section

section NormalizationOfSubalgebra

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.LogBlowupPoints
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isIntegral_of_mem {A : Subalgebra k K} {x : K} (h : x ∈ A) : IsIntegral A x :=
  isIntegral_algebraMap (R := A) (x := ⟨x, h⟩)

theorem mem_normalization_iff {A : Subalgebra k K} {x : K} : x ∈ normalization A ↔ IsIntegral A x := by
  constructor
  · intro hx
    induction hx using Algebra.adjoin_induction with
    | mem x h => exact h
    | algebraMap r => exact isIntegral_of_mem (A.algebraMap_mem r)
    | add x y _ _ a b => exact a.add b
    | mul x y _ _ a b => exact a.mul b
  · intro h
    exact Algebra.subset_adjoin h

theorem le_normalization (A : Subalgebra k K) : A ≤ normalization A := fun _ hx =>
  mem_normalization_iff.2 (isIntegral_of_mem hx)

section
variable (hB : SubalgebraSpecProperties k)
include hB

theorem isIntegral_of_le {A B : Subalgebra k K} (h : A ≤ B) {x : K} (hx : IsIntegral A x) : IsIntegral B x :=
  hB.normal_val.2 fun O hO hBO => hB.normal_val.1 hx O hO (h.trans hBO)

theorem normalization_mono {A B : Subalgebra k K} (h : A ≤ B) : normalization A ≤ normalization B := fun _ hx =>
  mem_normalization_iff.2 (isIntegral_of_le hB h (mem_normalization_iff.1 hx))

theorem isNormal_normalization (A : Subalgebra k K) : IsNormal (normalization A) := by
  intro x hx
  refine mem_normalization_iff.2 (hB.normal_val.2 fun O hO hAO => hB.normal_val.1 hx O hO ?_)
  intro y hy
  exact hB.normal_val.1 (mem_normalization_iff.1 hy) O hO hAO

theorem normalization_le {A B : Subalgebra k K} (h : A ≤ B) (hN : IsNormal B) : normalization A ≤ B := fun x hx =>
  hN x (isIntegral_of_le hB h (mem_normalization_iff.1 hx))

theorem normalization_eq_self {A : Subalgebra k K} (hN : IsNormal A) : normalization A = A :=
  le_antisymm (normalization_le hB le_rfl hN) (le_normalization A)

end

theorem mem_spanIn_one_iff {O : Subalgebra k K} {x : K} : x ∈ spanIn O {1} ↔ x ∈ O := by
  unfold spanIn
  rw [SetLike.mem_coe, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a, rfl⟩
    show (a : K) * 1 ∈ O
    rw [mul_one]
    exact a.2
  · intro h
    exact ⟨⟨x, h⟩, by show x * 1 = x; rw [mul_one]⟩

theorem mem_integralClosureIdeal_one_iff (hB : SubalgebraSpecProperties k) (hI : IntegralClosureProperties k) {R : Subalgebra k K} {x : K} :
    x ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R {1} ↔ IsIntegral R x := by
  rw [hI.val, hB.normal_val]
  simp only [mem_spanIn_one_iff]

theorem mem_of_mem_spanIn {A S : Subalgebra k K} (h : A ≤ S) {X : Set K} (hX : X ⊆ S) :
    ∀ f ∈ spanIn A X, f ∈ S := by
  intro f hf
  change f ∈ Submodule.span A X at hf
  induction hf using Submodule.span_induction with
  | mem x hx => exact hX hx
  | zero => exact zero_mem _
  | add x y _ _ a b => exact add_mem a b
  | smul r x _ a => exact mul_mem (h r.2) a

theorem isUnitIn_mul {R : Subalgebra k K} {a b : K} (ha : IsUnitIn R a) (hb : IsUnitIn R b) : IsUnitIn R (a * b) :=
  ⟨mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact mul_mem ha.2.2 hb.2.2⟩

theorem isUnitIn_of_le {R S : Subalgebra k K} (h : R ≤ S) {a : K} (ha : IsUnitIn R a) : IsUnitIn S a :=
  ⟨h ha.1, ha.2.1, h ha.2.2⟩

theorem isUnitIn_one (R : Subalgebra k K) : IsUnitIn R 1 :=
  ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩

theorem isUnitIn_inv {R : Subalgebra k K} {a : K} (ha : IsUnitIn R a) : IsUnitIn R a⁻¹ :=
  ⟨ha.2.2, inv_ne_zero ha.2.1, by rw [inv_inv]; exact ha.1⟩

theorem isLocalizationOf_trans {A B C : Subalgebra k K} (h1 : IsLocalizationOf A B) (h2 : IsLocalizationOf B C) : IsLocalizationOf A C := by
  refine ⟨h1.1.trans h2.1, fun x hx => ?_⟩
  obtain ⟨b1, hb1, b2, hb2, u2, rfl⟩ := h2.2 x hx
  obtain ⟨a1, ha1, a1', ha1', u1', rfl⟩ := h1.2 b1 hb1
  obtain ⟨a2, ha2, a2', ha2', u2', rfl⟩ := h1.2 b2 hb2
  have n1 := u1'.2.1
  have n2 := u2'.2.1
  have nb : a2 ≠ 0 := by
    intro h
    apply u2.2.1
    rw [h, zero_div]
  refine ⟨a1 * a2', mul_mem ha1 ha2', a1' * a2, mul_mem ha1' ha2, ?_, ?_⟩
  · have : a1' * a2 = (a2 / a2') * (a1' * a2') := by field_simp
    rw [this]
    exact isUnitIn_mul u2 (isUnitIn_mul (isUnitIn_of_le h2.1 u1') (isUnitIn_of_le h2.1 u2'))
  · field_simp

theorem isLocalizationOf_adjoin {A R : Subalgebra k K} (h : IsLocalizationOf A R) (X : Set K) :
    IsLocalizationOf (Algebra.adjoin k ((A : Set K) ∪ X)) (Algebra.adjoin k ((R : Set K) ∪ X)) := by
  have hle : Algebra.adjoin k ((A : Set K) ∪ X) ≤ Algebra.adjoin k ((R : Set K) ∪ X) :=
    Algebra.adjoin_mono (Set.union_subset_union_left _ h.1)
  refine ⟨hle, fun x hx => ?_⟩
  suffices H : ∃ a ∈ Algebra.adjoin k ((A : Set K) ∪ X), ∃ b ∈ A, IsUnitIn R b ∧ x = a / b by
    obtain ⟨a, ha, b, hb, u, e⟩ := H
    exact ⟨a, ha, b, Algebra.subset_adjoin (Or.inl hb),
      isUnitIn_of_le (fun y hy => Algebra.subset_adjoin (Or.inl hy)) u, e⟩
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | hx
    · obtain ⟨a, ha, b, hb, u, e⟩ := h.2 x hx
      exact ⟨a, Algebra.subset_adjoin (Or.inl ha), b, hb, u, e⟩
    · exact ⟨x, Algebra.subset_adjoin (Or.inr hx), 1, one_mem _, isUnitIn_one R, (div_one x).symm⟩
  | algebraMap r =>
    exact ⟨_, Subalgebra.algebraMap_mem _ r, 1, one_mem _, isUnitIn_one R, (div_one _).symm⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨a1, ha1, b1, hb1, u1, rfl⟩ := ihx
    obtain ⟨a2, ha2, b2, hb2, u2, rfl⟩ := ihy
    refine ⟨a1 * b2 + a2 * b1, add_mem (mul_mem ha1 (Algebra.subset_adjoin (Or.inl hb2)))
      (mul_mem ha2 (Algebra.subset_adjoin (Or.inl hb1))), b1 * b2, mul_mem hb1 hb2, isUnitIn_mul u1 u2, ?_⟩
    have := u1.2.1
    have := u2.2.1
    field_simp
  | mul x y _ _ ihx ihy =>
    obtain ⟨a1, ha1, b1, hb1, u1, rfl⟩ := ihx
    obtain ⟨a2, ha2, b2, hb2, u2, rfl⟩ := ihy
    refine ⟨a1 * a2, mul_mem ha1 ha2, b1 * b2, mul_mem hb1 hb2, isUnitIn_mul u1 u2, ?_⟩
    have := u1.2.1
    have := u2.2.1
    field_simp

section
variable (hB : SubalgebraSpecProperties k) (hI : IntegralClosureProperties k)
include hB hI

theorem isNormal_of_isLocalizationOf {A R : Subalgebra k K} (h : IsLocalizationOf A R) (hA : IsNormal A) : IsNormal R := by
  intro x hx
  have h1 : x ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R {1} := (mem_integralClosureIdeal_one_iff hB hI).2 hx
  rw [hI.loc h] at h1
  exact mem_of_mem_span_of_subset (A := Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal A {1}) (fun y hy => h.1 (hA y ((mem_integralClosureIdeal_one_iff hB hI).1 hy))) x h1

theorem isLocalizationOf_normalization {A R : Subalgebra k K} (h : IsLocalizationOf A R) : IsLocalizationOf (normalization A) (normalization R) := by
  refine ⟨normalization_mono hB h.1, fun x hx => ?_⟩
  have h1 : x ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R {1} := (mem_integralClosureIdeal_one_iff hB hI).2 (mem_normalization_iff.1 hx)
  rw [hI.loc h] at h1
  obtain ⟨b, hb, u, hbx⟩ := (hB.span_loc h).1 h1
  have hs : b * x ∈ normalization A :=
    mem_of_mem_spanIn (le_normalization A) (fun y hy => mem_normalization_iff.2 ((mem_integralClosureIdeal_one_iff hB hI).1 hy)) _ hbx
  refine ⟨b * x, hs, b, le_normalization A hb, isUnitIn_of_le (le_normalization R) u, ?_⟩
  rw [mul_div_cancel_left₀ _ u.2.1]

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.LogBlowupPoints

end NormalizationOfSubalgebra

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.LogBlowupPoints
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.BoundaryComponents
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] {K : Type u} [Field K] [Algebra k K]

theorem dominates_trans {a b c : Subalgebra k K} (h1 : Dominates a b) (h2 : Dominates b c) : Dominates a c :=
  ⟨h2.1.trans h1.1, fun _ hf => h1.2 (h2.2 hf)⟩

theorem isUnitIn_of_dominates {R S : Subalgebra k K} (hd : Dominates S R) {b : K} (hb : b ∈ R) (hu : IsUnitIn S b) : IsUnitIn R b := by
  by_contra h; exact (hd.2 ⟨hb, h⟩).2 hu

theorem monomials_subset_of_dominates {π : IdealSheaf k K} {x y : Subalgebra k K} (hd : Dominates x y) (hπ : π x ⊆ spanIn x (π y)) :
    monomials π y ⊆ monomials π x := by
  rintro m ⟨hm, hm0, hr⟩
  refine ⟨hd.1 hm, hm0, fun f hf => spanIn_subset_radicalIn ?_ (hπ hf)⟩
  exact fun g hg => radicalIn_subset_of_le hd.1 _ (hr hg)

variable (L : CommutativeAlgebraHypotheses k)
include L

theorem eq_of_mem_spec_of_dominates {R S : Subalgebra k K} (hs : S ∈ spec R) (hd : Dominates S R) : S = R := by
  have h := (L.base.spec_iff.1 hs).2
  refine le_antisymm (fun z hz => ?_) hd.1
  obtain ⟨a, ha, b, hb, u, rfl⟩ := h.2 z hz
  have u' := isUnitIn_of_dominates hd hb u
  rw [div_eq_mul_inv]; exact mul_mem ha u'.2.2

theorem isLogBlowupPoint_refl {π : IdealSheaf k K} {R : Subalgebra k K} (hR : IsPoint R) : IsLogBlowupPoint π R R := by
  obtain ⟨h1, h2, -⟩ := L.base.pt hR
  refine ⟨⟨le_rfl, subset_rfl⟩, ∅, Set.finite_empty, by simp, ?_⟩
  rw [Set.union_empty, Algebra.adjoin_eq, normalization_eq_self L.base h2]
  exact L.base.self h1

theorem isPoint_of_mem_normalizedBlowup {X : BirationalSpace k K} {J : IdealSheaf k K} (hX : IsNormalSeparatedVariety X) (hJ : IsCoherentIdeal X J) {R} (hR : R ∈ normalizedBlowup X J) :
    IsPoint R := by
  obtain ⟨A, hA, hRA, -⟩ := L.var.pt (L.normalizedBlowup.var hX hJ).1 hR
  exact ⟨A, hA, hRA⟩

theorem dominates_of_mem_normalizedBlowup {X : BirationalSpace k K} {J : IdealSheaf k K} (hX : IsNormalSeparatedVariety X) {w : SeminormPoint k K} {R R'} (hR : R ∈ X)
    (hc : w.HasCenterOn R) (hc' : w.HasCenterOn R') (hR' : R' ∈ normalizedBlowup X J) : Dominates R' R := by
  obtain ⟨R1, h1, -, -, -, -, -, -, hd⟩ := hR'
  obtain rfl := L.valuation_point.cen_uniq hX h1 hR (hasCenter_of_dominates hc' hd) hc
  exact hd

theorem isLogBlowupPoint_of_isLogBlowupPoint_of_dominates {j} {F : TorusVarietyWithBoundary k K j} {s s' W : IdealSheaf k K} {w : SeminormPoint k K}
    {y y' x x' : Subalgebra k K} (hs : F.IsAdmissibleIdeal F.X s) (hs' : F.IsAdmissibleIdeal F.X s') (hW : F.IsAdmissibleIdeal F.X W)
    (hw : w ∈ F.tube F.X) (cy : IsCenterOnBlowup F s w y) (cy' : IsCenterOnBlowup F s' w y') (cx : IsCenterOnBlowup F W w x) (cx' : IsCenterOnBlowup F (mulIdeal W s') w x')
    (hLogBlowupPoint : IsLogBlowupPoint (pullback F.X F.π) y y') (hxy : Dominates x y) : IsLogBlowupPoint (pullback F.X F.π) x x' := by
  have hX := F.var
  have hB := L.base
  have m1 := (L.nbl2.mul hX hW.1 hs'.1).1
  have m2 := (L.nbl2.mul hX hs'.1 hW.1)
  have hx'1 : x' ∈ normalizedBlowup (normalizedBlowup F.X W) (pullback F.X s') := m1 ▸ cx'.1
  have hx'2 : x' ∈ normalizedBlowup (normalizedBlowup F.X s') (pullback F.X W) := by rw [← m2.1, m2.2]; exact cx'.1
  have vW := (L.normalizedBlowup.var hX hW.1)
  have vs' := (L.normalizedBlowup.var hX hs'.1)
  have dx'x : Dominates x' x := dominates_of_mem_normalizedBlowup L vW.1 cx.1 cx.2 cx'.2 hx'1
  have dx'y' : Dominates x' y' := dominates_of_mem_normalizedBlowup L vs'.1 cy'.1 cy'.2 cx'.2 hx'2
  have ptx' : IsPoint x' := isPoint_of_mem_normalizedBlowup L hX (L.idls.ops hW.1 hs'.1).1 cx'.1
  have ptx : IsPoint x := isPoint_of_mem_normalizedBlowup L hX hW.1 cx.1
  have pty' : IsPoint y' := isPoint_of_mem_normalizedBlowup L hX hs'.1 cy'.1
  obtain ⟨lx', nx', -⟩ := hB.pt ptx'
  obtain ⟨lx, -⟩ := hB.pt ptx
  obtain ⟨ly', -⟩ := hB.pt pty'
  obtain ⟨dy'y, E, hEf, hEm, hy'E⟩ := hLogBlowupPoint
  obtain ⟨y0, hy0, -, -, -, -, -, -, dyy0⟩ := cy.1
  have dxy0 := dominates_trans hxy dyy0
  have dy'y0 := dominates_trans dy'y dyy0
  have hmono : monomials (pullback F.X F.π) y ⊆ monomials (pullback F.X F.π) x := by
    refine monomials_subset_of_dominates hxy ?_
    rw [L.idls.pull_at hX hy0 lx dxy0]
    refine Submodule.span_mono (fun f hf => ?_)
    exact Submodule.subset_span ⟨y0, hy0, dyy0, hf⟩
  set By := normalization (Algebra.adjoin k ((y : Set K) ∪ E)) with hBy
  set B := normalization (Algebra.adjoin k ((x : Set K) ∪ E)) with hBdef
  have hyl := (hB.spec_iff.1 hy'E).2
  have hEy' : E ⊆ y' := fun e he => hyl.1 (le_normalization _ (Algebra.subset_adjoin (Or.inr he)))
  have hBx' : B ≤ x' := by
    refine normalization_le hB (Algebra.adjoin_le ?_) nx'
    rintro z (hz | hz)
    · exact dx'x.1 hz
    · exact dx'y'.1 (hEy' hz)
  obtain ⟨Lp, ⟨hLs, hLd⟩, -⟩ := hB.centre lx' hBx'
  obtain ⟨lL, hLoc⟩ := hB.spec_iff.1 hLs
  have nL : IsNormal Lp := isNormal_of_isLocalizationOf hB L.icl hLoc (isNormal_normalization hB _)
  have hxB : x ≤ B := fun z hz => le_normalization _ (Algebra.subset_adjoin (Or.inl hz))
  have hxL : x ≤ Lp := hxB.trans hLoc.1
  have hByB : By ≤ B := normalization_mono hB (Algebra.adjoin_mono (Set.union_subset_union_left _ hxy.1))
  have hy'L : y' ≤ Lp := by
    intro z hz
    obtain ⟨a, ha, b, hb, u, rfl⟩ := hyl.2 z hz
    have u' := isUnitIn_of_dominates hLd (hLoc.1 (hByB hb)) (isUnitIn_of_le dx'y'.1 u)
    rw [div_eq_mul_inv]; exact mul_mem (hLoc.1 (hByB ha)) u'.2.2
  obtain ⟨R1, hR1, j0, hj0, hj00, A, hA, hx'A, hd1⟩ := hx'2
  obtain rfl : R1 = y' := L.valuation_point.cen_uniq vs'.1 hR1 cy'.1 (hasCenter_of_dominates cx'.2 hd1) cy'.2
  obtain ⟨g, hg⟩ := vW.2.2.1 x cx.1
  have hpx : pullback F.X W x = spanIn x (W y0) := L.idls.pull_at hX hy0 lx dxy0
  have hpy : pullback F.X W R1 = spanIn R1 (W y0) := L.idls.pull_at hX hy0 ly' dy'y0
  have hWg : ∀ f ∈ W y0, ∃ r ∈ x, f = r * g := fun f hf =>
    mem_spanIn_singleton_iff.1 (hg ▸ hpx ▸ subset_spanIn x _ hf)
  have hC : ∀ f ∈ spanIn R1 (W y0), f / g ∈ Lp := by
    intro f hf
    change f ∈ Submodule.span R1 (W y0) at hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨r, hr, rfl⟩ := hWg f hf
      by_cases h0 : g = 0
      · rw [h0, mul_zero, zero_div]; exact zero_mem _
      · rw [mul_div_cancel_right₀ _ h0]; exact hxL hr
    | zero => rw [zero_div]; exact zero_mem _
    | add a b _ _ ha hb => rw [add_div]; exact add_mem ha hb
    | smul r a _ ha =>
      show (r : K) * a / g ∈ Lp
      rw [mul_div_assoc]; exact mul_mem (hy'L r.2) ha
  have hg0 : g ≠ 0 := by
    intro h0
    apply hj00
    have : Submodule.span R1 (W y0) = ⊥ := by
      rw [Submodule.span_eq_bot]
      intro f hf
      obtain ⟨r, -, rfl⟩ := hWg f hf
      rw [h0, mul_zero]
    have hj : j0 ∈ Submodule.span R1 (W y0) := by
      have := hj0; rw [hpy] at this; exact this
    rw [this] at hj
    exact hj
  have hAx' : A ≤ x' := (hB.spec_iff.1 (hA ▸ hx'A)).2.1
  have hjx' : ∀ f ∈ pullback F.X W R1, f / j0 ∈ x' := fun f hf =>
    hAx' (hA ▸ le_normalization _ (Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩)))
  have hgj : g ∈ spanIn x' {j0} := by
    have h1 : g ∈ spanIn x (W y0) := hpx ▸ hg ▸ subset_spanIn x {g} rfl
    have h2 := spanIn_subset_of_le dx'x.1 _ h1
    refine Submodule.span_le.2 (fun f hf => ?_) h2
    refine mem_spanIn_singleton_iff.2 ⟨f / j0, hjx' f (hpy ▸ subset_spanIn R1 _ hf), ?_⟩
    rw [div_mul_cancel₀ _ hj00]
  obtain ⟨u, hu, hgu⟩ := mem_spanIn_singleton_iff.1 hgj
  have hcL : j0 / g ∈ Lp := hC j0 (hpy ▸ hj0)
  have hcU : IsUnitIn x' (j0 / g) := by
    refine ⟨hLd.1 hcL, div_ne_zero hj00 hg0, ?_⟩
    rw [inv_div, hgu, mul_div_cancel_right₀ _ hj00]; exact hu
  have hcU' := isUnitIn_of_dominates hLd hcL hcU
  have hAL : A ≤ Lp := by
    rw [hA]
    refine normalization_le hB (Algebra.adjoin_le ?_) nL
    rintro z (hz | ⟨f, hf, rfl⟩)
    · exact hy'L hz
    · have : f / j0 = (f / g) * (j0 / g)⁻¹ := by field_simp
      show f / j0 ∈ Lp
      rw [this]
      exact mul_mem (hC f (hpy ▸ hf)) hcU'.2.2
  have hx'L : x' ∈ spec Lp := hB.mid (hA ▸ hx'A) hAL hLd.1
  have e := eq_of_mem_spec_of_dominates L hx'L hLd
  refine ⟨dx'x, E, hEf, fun e he => ?_, e ▸ hLs⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := hEm e he
  exact ⟨a, hmono ha, b, hmono hb, rfl⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.LogBlowupPoints
