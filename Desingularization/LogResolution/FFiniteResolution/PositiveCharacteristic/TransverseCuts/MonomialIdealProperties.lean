module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.ModelControlsIdeal

@[expose] public section

section MonomialIdealOperations

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.MonomializationCalculus
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Submodule
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem isMonomialIdeal_of_isMonomialSubmodule {π J : IdealSheaf k K} {R : Subalgebra k K} {N : Submodule R K} (m : IsMonomialSubmodule π R N) (e : J R = N) :
    IsMonomialIdeal π J R := by
  obtain ⟨T, hT, rfl⟩ := m
  have sT : T ⊆ J R ∩ monomials π R := fun x hx => ⟨e ▸ subset_span hx, hT hx⟩
  unfold IsMonomialIdeal spanIn
  refine le_antisymm ?_ ?_
  · intro x hx; rw [e] at hx; exact span_mono sT hx
  · intro x hx
    have : span R (J R ∩ monomials π R) ≤ span R T := span_le.2 fun y hy => by
      have := hy.1; rw [e] at this; exact this
    rw [e]; exact this hx

theorem isMonomialSubmodule_span_of_isMonomialIdeal {π J : IdealSheaf k K} {R : Subalgebra k K} (h : IsMonomialIdeal π J R) :
    IsMonomialSubmodule π R (span R (J R)) ∧ J R = (span R (J R) : Set K) := by
  have e : J R = (span R (J R ∩ monomials π R) : Set K) := h
  have e2 : span R (J R) = span R (J R ∩ monomials π R) := by rw [e, span_span]; rw [← e]
  exact ⟨⟨_, Set.inter_subset_right, e2⟩, by rw [e2]; exact e⟩

theorem mulIdeal_apply_eq_span_mul (I J : IdealSheaf k K) (R : Subalgebra k K) :
    mulIdeal I J R = (span R (I R) * span R (J R) : Submodule R K) := by
  unfold mulIdeal spanIn
  rw [span_mul_span]
  congr 2
  ext f
  exact ⟨fun ⟨a, ha, b, hb, e⟩ => ⟨a, ha, b, hb, e.symm⟩, fun ⟨a, ha, b, hb, e⟩ => ⟨a, ha, b, hb, e.symm⟩⟩

theorem addIdeal_apply_eq_span_sup (I J : IdealSheaf k K) (R : Subalgebra k K) :
    addIdeal I J R = (span R (I R) ⊔ span R (J R) : Submodule R K) := by
  unfold addIdeal spanIn; rw [span_union]

theorem isMonomialIdeal_mul_add_pow {π I J : IdealSheaf k K} {R : Subalgebra k K} (hπ : π R ⊆ R) (hI : IsMonomialIdeal π I R)
    (hJ : IsMonomialIdeal π J R) : IsMonomialIdeal π (mulIdeal I J) R ∧ IsMonomialIdeal π (addIdeal I J) R ∧ ∀ n, IsMonomialIdeal π (powIdeal I n) R := by
  have a := (isMonomialSubmodule_span_of_isMonomialIdeal hI).1
  have b := (isMonomialSubmodule_span_of_isMonomialIdeal hJ).1
  have one : IsMonomialSubmodule π R 1 := ⟨{1}, Set.singleton_subset_iff.2 ⟨one_mem R, one_ne_zero,
    fun x hx => ⟨hπ hx, 1, by rw [pow_one, spanIn_one]; exact hπ hx⟩⟩, Submodule.one_eq_span⟩
  refine ⟨isMonomialIdeal_of_isMonomialSubmodule (a.mul b) (mulIdeal_apply_eq_span_mul I J R), isMonomialIdeal_of_isMonomialSubmodule (a.sup b) (addIdeal_apply_eq_span_sup I J R), fun n => ?_⟩
  have := a.pow_mul one n
  rw [mul_one] at this
  exact isMonomialIdeal_of_isMonomialSubmodule this rfl

theorem isMonomialIdeal_of_isPrincipalAt {j} {F : TorusVarietyWithBoundary k K j} {J : IdealSheaf k K} (hJ : F.IsAdmissibleIdeal F.X J) {R} (hR : R ∈ F.X)
    (p : IsPrincipalAt J R) : IsMonomialIdeal F.π J R := by
  obtain ⟨g, hg⟩ := p
  have sub := ideal_subset F.inv hJ.1 hR
  have gJ : g ∈ J R := hg ▸ subset_span (Set.mem_singleton g)
  refine isMonomialIdeal_of_isMonomialSubmodule ⟨{g}, Set.singleton_subset_iff.2 ⟨sub gJ, ?_, ?_⟩, rfl⟩ hg
  · rintro rfl
    obtain ⟨T, -, -, ⟨f, hf, f0⟩, e⟩ := exists_finite_spanIn_eq F.inv hJ.1 hR
    have : f ∈ J R := e ▸ subset_span hf
    rw [hg] at this; simp [spanIn] at this; exact f0 this
  · intro x hx
    have hx' : x ∈ pullback F.X F.π R := subset_span ⟨R, hR, ⟨le_rfl, subset_rfl⟩, hx⟩
    obtain ⟨xR, n, hn⟩ := hJ.2.2 R hR hx'
    refine ⟨xR, n, ?_⟩
    rw [hg] at hn; unfold spanIn at hn ⊢; rwa [span_span] at hn

theorem isSimpleNormalCrossingsAt_of_one_mem {π : IdealSheaf k K} {R : Subalgebra k K} (C : LogCoordinates R (π R)) (h1 : (1 : K) ∈ π R) : IsSimpleNormalCrossingsAt π R := by
  obtain ⟨a₀, ha₀, hgen, hrad⟩ := C.bdry
  have nu : ∀ a ∈ C.Q, a ≠ 0 → ((∏ i, C.e i ^ a i : Kˣ) : K) ∈ nonUnitsIn R := fun a ha a0 => by
    rw [C.maxl]; exact subset_span (Or.inl ⟨a, ha, a0, rfl⟩)
  have isu : ∀ a ∈ C.Q, ∀ r ∈ R, r * ((∏ i, C.e i ^ a i : Kˣ) : K) = 1 → a = 0 := fun a ha r hr e => by
    by_contra ne
    have := nu a ha ne
    refine this.2 ⟨this.1, Units.ne_zero _, ?_⟩
    rw [← eq_inv_of_mul_eq_one_left e]; exact hr
  have h1r : (1 : K) ∈ radicalIn R (π R) := ⟨one_mem R, 1, by rw [pow_one]; exact subset_span h1⟩
  rw [hrad] at h1r
  obtain ⟨-, n, hn⟩ := h1r
  rw [one_pow] at hn
  obtain ⟨r, hr⟩ := mem_span_singleton.1 hn
  have a00 : a₀ = 0 := isu a₀ ha₀ r r.2 hr
  have neg : ∀ a ∈ C.Q, -a ∈ C.Q := fun a ha => by
    obtain ⟨m, hm⟩ := hgen a ha
    rw [a00, smul_zero, zero_sub] at hm; exact hm
  have zero : ∀ a ∈ C.Q, a = 0 := fun a ha => by
    by_contra ne
    have m := nu (-a) (neg a ha) (neg_ne_zero.2 ne)
    refine ne (isu a ha _ m.1 ?_)
    rw [← Units.val_mul, ← Finset.prod_mul_distrib]
    simp [zpow_neg]
  have all : ∀ a : Fin C.r → ℤ, a = 0 := fun a => by
    have hle : AddSubgroup.closure (C.Q : Set (Fin C.r → ℤ)) ≤ ⊥ :=
      (AddSubgroup.closure_le _).2 fun x hx => (AddSubgroup.mem_bot).2 (zero x hx)
    rw [C.gen] at hle
    exact (AddSubgroup.mem_bot).1 (hle (AddSubgroup.mem_top a))
  exact ⟨C, fun a => ⟨fun _ i => by rw [all a]; simp, fun _ => by rw [all a]; exact zero_mem _⟩⟩
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.MonomializationCalculus

end MonomialIdealOperations

section LogTaylorTranslation

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.MonomializationCalculus
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Submodule
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {j : ℕ}

theorem isLogRegular_congr_boundary {π π' : IdealSheaf k K} {R : Subalgebra k K} (e : π R = π' R) (g : IsLogRegular π R) : IsLogRegular π' R := by
  unfold IsLogRegular at *
  rw [← e]
  exact g

theorem monomials_congr_boundary {π π' : IdealSheaf k K} {R : Subalgebra k K} (e : π R = π' R) : monomials π R = monomials π' R := by
  unfold monomials
  rw [e]

theorem isMonomialIdeal_congr_boundary {π π' J : IdealSheaf k K} {R : Subalgebra k K} (e : π R = π' R) (h : IsMonomialIdeal π J R) :
    IsMonomialIdeal π' J R := by
  unfold IsMonomialIdeal at *
  rw [← monomials_congr_boundary e]
  exact h

theorem isMonomialIdeal_congr_ideal {π I J : IdealSheaf k K} {R : Subalgebra k K} (e : I R = J R) (h : IsMonomialIdeal π I R) :
    IsMonomialIdeal π J R := by
  unfold IsMonomialIdeal at *
  rw [← e]
  exact h

theorem isAdmissibleIdeal_of_subset {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K} (hV : V ⊆ F.X) {J : IdealSheaf k K} (hJ : F.IsAdmissibleIdeal F.X J) :
    F.IsAdmissibleIdeal V J :=
  ⟨fun A a s => hJ.1 A a (s.trans hV), fun A a i s => hJ.2.1 A a i (s.trans hV),
    fun R hR => hJ.2.2 R (hV hR)⟩

theorem hasCoeffsIn_spanIn_of_isLogTaylorTranslation (H : LocalResolutionHypotheses k) {F : TorusVarietyWithBoundary k K j} {R : Subalgebra k K} (hR : R ∈ F.X)
    (g : IsLogRegular (pullback F.X F.π) R) {T : Set K} (hT : T ⊆ monomials (pullback F.X F.π) R) (c : LogCoordinates R (pullback F.X F.π R))
    (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K) (t0 : ∀ f, constantCoeff (τ f) = f)
    (tay : IsLogTaylorTranslation c 1 τ) : ∀ f ∈ spanIn R T, HasCoeffsIn (spanIn R T) (τ f) := by
  intro f hf d
  have key := (H.ms K j F F.X R T (H.sm K j F) hR g hT).1
    (spanIn R {g | ∃ f ∈ spanIn R T, ∃ d, g = coeff d (τ f)}) ⟨c, τ, t0, tay, rfl⟩
  rw [← key]
  exact subset_span ⟨f, hf, d, rfl⟩

theorem one_mem_monomials_pullback {F : TorusVarietyWithBoundary k K j} {R : Subalgebra k K} : (1 : K) ∈ monomials (pullback F.X F.π) R := by
  refine ⟨one_mem R, one_ne_zero, fun x hx => ?_⟩
  have xR : x ∈ R := mem_of_mem_span_of_subset (fun y hy => by
    obtain ⟨R', hR', d, e⟩ := hy
    exact d.1 (ideal_subset F.inv F.idl hR' e)) x hx
  exact ⟨xR, 1, by rw [pow_one, spanIn_one]; exact xR⟩

theorem preserves_of_isLogTaylorTranslation (H : LocalResolutionHypotheses k) {F : TorusVarietyWithBoundary k K j} {R : Subalgebra k K} (hR : R ∈ F.X)
    (g : IsLogRegular (pullback F.X F.π) R) (c : LogCoordinates R (pullback F.X F.π R))
    (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K) (t0 : ∀ f, constantCoeff (τ f) = f)
    (tay : IsLogTaylorTranslation c 1 τ) : Preserves τ R := by
  intro f hf d
  have key := hasCoeffsIn_spanIn_of_isLogTaylorTranslation H hR g (Set.singleton_subset_iff.2 (one_mem_monomials_pullback (F := F))) c τ t0 tay f
    (by rw [spanIn_one]; exact hf) d
  rwa [spanIn_one] at key

theorem isTaylorCoeffIdeal_eq_of_isMonomialIdeal (H : LocalResolutionHypotheses k) {F : TorusVarietyWithBoundary k K j} {R : Subalgebra k K} (hR : R ∈ F.X) (g : IsLogRegular (pullback F.X F.π) R)
    {I MI : IdealSheaf k K} (hm : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsTaylorCoeffIdeal (pullback F.X F.π) I MI R) (hI : IsMonomialIdeal (pullback F.X F.π) I R) : MI R = I R := by
  obtain ⟨c, τ, t0, tay, e⟩ := hm
  have key := (H.ms K j F F.X R (I R ∩ monomials (pullback F.X F.π) R) (H.sm K j F) hR g
    Set.inter_subset_right).1 (MI R) ⟨c, τ, t0, tay, by beta_reduce; rw [e, ← hI]⟩
  rw [key, ← hI]

theorem isTaylorCoeffIdeal_integralClosureIdeal_eq (H : LocalResolutionHypotheses k) (hB : SubalgebraSpecProperties k) (hIc : IntegralClosureProperties k) (hK : PreservationProperties k) {F : TorusVarietyWithBoundary k K j} {R : Subalgebra k K}
    (hR : R ∈ F.X) (g : IsLogRegular (pullback F.X F.π) R) {J MI : IdealSheaf k K} (hm : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsTaylorCoeffIdeal (pullback F.X F.π) (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal J) MI R)
    (hJ : IsMonomialIdeal (pullback F.X F.π) J R) (sub : J R ⊆ R) : MI R = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (J R) := by
  obtain ⟨c, τ, t0, tay, e⟩ := hm
  have kR := preserves_of_isLogTaylorTranslation H hR g c τ t0 tay
  have kJ : ∀ f ∈ J R, HasCoeffsIn (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (J R)) (τ f) := fun f hf d => by
    have hJ' : J R = spanIn R (J R ∩ monomials (pullback F.X F.π) R) := hJ
    have key := hasCoeffsIn_spanIn_of_isLogTaylorTranslation H hR g Set.inter_subset_right c τ t0 tay f (hJ' ▸ hf) d
    exact subset_integralClosure R (J R) (hJ' ▸ key)
  have pt : IsPoint R := by
    obtain ⟨A, a, -, b, -⟩ := F.inv R hR
    exact ⟨A, a, b⟩
  obtain ⟨-, nR, -, noe, -⟩ := hB.pt pt
  have kI := hK.kicl τ noe nR kR sub kJ
  rw [e]
  refine Set.Subset.antisymm ?_ ?_
  · rw [← (hIc.span (R := R) (I := J R)).1]
    exact span_mono (by rintro _ ⟨f, hf, d, rfl⟩; exact kI f hf d)
  · intro f hf
    refine subset_span ⟨f, hf, 0, ?_⟩
    rw [coeff_zero_eq_constantCoeff_apply, t0]

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.MonomializationCalculus

end LogTaylorTranslation

section MonomialIdealProperties

namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.MonomializationCalculus
universe u

theorem monomialIdealProperties_of_preservationProperties {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (H : Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.LocalResolutionHypotheses k) (hB : SubalgebraSpecProperties k)
    (hI : IdealSheafProperties k) (hIc : IntegralClosureProperties k) (hM : ModelProperties k) (hK : PreservationProperties k) : MonomialIdealProperties k := by
  intro A
  have sm := H.sm _ _ A.F
  have pe : ∀ R ∈ A.space, pullback A.space A.F.π R = A.F.π R := fun R hR => hI.pull_self A.F.var A.F.idl hR
  have iclAt : ∀ V J, IsOpenIn V A.space → A.F.G.IsCoveredByGradedCharts V → (∀ R ∈ V, IsLogRegular (pullback A.space A.F.π) R) → A.F.IsAdmissibleIdeal V J →
      ∀ R ∈ V, IsMonomialIdeal A.F.π J R → IsMonomialIdeal A.F.π (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal J) R := by
    intro V J hV iV gV qJ R hR mJ
    obtain ⟨MI, -, hMI, -⟩ := H.mm _ _ A.F A.space V (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.integralClosureIdeal J) sm hV iV gV (hM.qops sm hV qJ qJ).2.2.2.1
    have e := isTaylorCoeffIdeal_integralClosureIdeal_eq H hB hIc hK (hV.1 hR) (gV R hR) (hMI R hR).1 (isMonomialIdeal_congr_boundary (pe R (hV.1 hR)).symm mJ)
      (ideal_subset iV qJ.1 hR)
    exact isMonomialIdeal_congr_boundary (pe R (hV.1 hR)) (isMonomialIdeal_congr_ideal e (hMI R hR).2)
  refine ⟨fun V J hV iV gV qJ mJ R hR => iclAt V J hV iV
      (fun R hR => isLogRegular_congr_boundary (pe R (hV.1 hR)).symm (gV R hR)) qJ R hR (mJ R hR), ?_, ?_,
    fun R hR I J mI mJ => isMonomialIdeal_mul_add_pow (ideal_subset A.F.inv A.F.idl hR) mI mJ,
    fun J qJ R hR p => isMonomialIdeal_of_isPrincipalAt qJ hR p, fun R hR h1 => isSimpleNormalCrossingsAt_of_one_mem (A.F.reg R hR h1).some h1⟩
  · intro V V₀ J hV iV gV h0 i0 ne qJ mJ
    have gV' : ∀ R ∈ V, IsLogRegular (pullback A.space A.F.π) R := fun R hR => isLogRegular_congr_boundary (pe R (hV.1 hR)).symm (gV R hR)
    have h0X : IsOpenIn V₀ A.space := ⟨h0.1.trans hV.1, h0.2⟩
    obtain ⟨qb, eb⟩ := H.cu _ _ A.F A.space V₀ J sm h0X ne i0 qJ
    obtain ⟨MI, qM, hMI, -⟩ := H.mm _ _ A.F A.space V (extendFromOpen V₀ J) sm hV iV gV' (isAdmissibleIdeal_of_subset hV.1 qb)
    have vV : IsNormalSeparatedVariety V := H.ov _ _ _ A.F.var hV (ne.mono h0.1)
    have on0 : ∀ R' ∈ V₀, MI R' = J R' := fun R' hR' => by
      have := isTaylorCoeffIdeal_eq_of_isMonomialIdeal H (hV.1 (h0.1 hR')) (gV' R' (h0.1 hR')) (hMI R' (h0.1 hR')).1
        (isMonomialIdeal_congr_ideal (eb R' hR').symm (isMonomialIdeal_congr_boundary (pe R' (hV.1 (h0.1 hR'))).symm (mJ R' hR')))
      rw [this, eb R' hR']
    intro R hR
    have e : MI R = extendFromOpen V₀ J R := by
      refine Set.Subset.antisymm (fun f hf => ⟨ideal_subset iV qM.1 hR hf, fun R' hR' le => ?_⟩) (fun f hf => ?_)
      · rw [← on0 R' hR', hI.gen vV qM.1 hR (h0.1 hR') le]; exact Submodule.subset_span hf
      · obtain ⟨c, τ, t0, tay, e⟩ := (hMI R hR).1
        rw [e]; refine Submodule.subset_span ⟨f, hf, 0, ?_⟩
        rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, t0]
    exact isMonomialIdeal_congr_boundary (pe R (hV.1 hR)) (isMonomialIdeal_congr_ideal e (hMI R hR).2)
  · intro J qJ R hR gR mJ
    obtain ⟨oG, iG, -⟩ := H.go _ _ A.F A.space sm
    have g' : IsLogRegular (pullback A.space A.F.π) R := isLogRegular_congr_boundary (pe R hR).symm gR
    refine ⟨iclAt _ J oG iG (fun R h => h.2) (isAdmissibleIdeal_of_subset oG.1 qJ) R ⟨hR, g'⟩ mJ, fun R' hR' d => ?_⟩
    have mJ' := isMonomialIdeal_congr_boundary (pe R hR).symm mJ
    refine (H.ll _ _ A.F _ J R R' (isAdmissibleIdeal_top (F := A.F)) qJ (by rw [normalizedBlowup_one_eq A.F H.nv]; exact hR) hR' d g'
      ⟨J R ∩ monomials (pullback A.space A.F.π) R, Set.inter_subset_right, ?_⟩).1
    rw [hI.pull_self A.F.var qJ.1 hR]; exact mJ'
end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts

end MonomialIdealProperties
