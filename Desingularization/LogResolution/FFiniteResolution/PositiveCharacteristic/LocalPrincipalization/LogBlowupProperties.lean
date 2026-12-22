module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LogBlowupPointCoordinates
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.LogBlowupPoints
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.MonomialSubalgebraModel
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.TruncatedSubstitution
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.FamilyHypotheses

@[expose] public section

section LogBlowupPointOfMonomialClosure

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.LogBlowupPoints
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.BoundaryComponents
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] {K : Type u} [Field K] [Algebra k K]
variable (L : CommutativeAlgebraHypotheses k)
include L

theorem div_mem_normalization_adjoin_of_mem_integralClosureIdeal {R : Subalgebra k K} {T0 : Set K} {t f : K} (ht : t ∈ T0) (ht0 : t ≠ 0)
    (hf : f ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R T0) :
    f / t ∈ normalization (Algebra.adjoin k ((R : Set K) ∪ (fun x => x / t) '' T0)) := by
  refine mem_normalization_iff.2 (L.base.normal_val.2 fun O hO hBO => ?_)
  have hRO : R ≤ O := fun z hz => hBO (Algebra.subset_adjoin (Or.inl hz))
  have h1 := L.icl.val.1 hf O hO hRO
  have h2 : spanIn O T0 ⊆ spanIn O {t} := by
    refine Submodule.span_le.2 (fun x hx => ?_)
    refine mem_spanIn_singleton_iff.2 ⟨x / t, hBO (Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩)), ?_⟩
    rw [div_mul_cancel₀ _ ht0]
  obtain ⟨o, ho, e⟩ := mem_spanIn_singleton_iff.1 (h2 h1)
  rw [e, mul_div_cancel_right₀ _ ht0]; exact ho

theorem isLogBlowupPoint_of_integralClosureIdeal_eq_monomial {j} {F : TorusVarietyWithBoundary k K j} {s s' : IdealSheaf k K} {w : SeminormPoint k K} {R S : Subalgebra k K} {T : Set K}
    (hs : F.IsAdmissibleIdeal F.X s) (hs' : F.IsAdmissibleIdeal F.X s') (hw : w ∈ F.tube F.X) (cR : IsCenterOnBlowup F s w R) (cS : IsCenterOnBlowup F s' w S)
    (hSR : Dominates S R) (hT : T ⊆ monomials (pullback F.X F.π) R)
    (hicl : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (pullback F.X s' R) = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R T) : IsLogBlowupPoint (pullback F.X F.π) R S := by
  have hX := F.var
  have hB := L.base
  have hI := L.icl
  have ptR : IsPoint R := isPoint_of_mem_normalizedBlowup L hX hs.1 cR.1
  have ptS : IsPoint S := isPoint_of_mem_normalizedBlowup L hX hs'.1 cS.1
  obtain ⟨lR, nR, -, noR, -⟩ := hB.pt ptR
  obtain ⟨lS, nS, -⟩ := hB.pt ptS
  obtain ⟨R0, hR0, -, -, -, -, -, -, dRR0⟩ := cR.1
  obtain ⟨R0', hR0', j0, hj0, hj00, A, hA, hSA, dSR0'⟩ := cS.1
  obtain rfl : R0' = R0 := L.var.dom_eq hX hR0' hR0 lS dSR0' (dominates_trans hSR dRR0)
  have hpR : pullback F.X s' R = spanIn R (s' R0') := L.idls.pull_at hX hR0 lR dRR0
  have hTR : T ⊆ R := fun x hx => (hT hx).1
  obtain ⟨T0, hT0T, hT0f, hT0s⟩ := hB.fin_span noR hTR
  have hicl0 : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R T0 = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (pullback F.X s' R) := by
    rw [hicl, ← (hI.span (R := R) (I := T0)).2.1, hT0s, (hI.span (R := R) (I := T)).2.1]
  have hsub : ∀ f ∈ s' R0', f ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R T0 := by
    intro f hf
    rw [hicl0]
    exact (hI.span (R := R) (I := pullback F.X s' R)).2.2.1 (subset_spanIn R _ (hpR ▸ subset_spanIn R _ hf))
  have hT0S : T0 ⊆ S := fun x hx => hSR.1 (hTR (hT0T hx))
  have hAS : A ≤ S := (hB.spec_iff.1 (hA ▸ hSA)).2.1
  have hjS' : ∀ f ∈ s' R0', f / j0 ∈ S := fun f hf =>
    hAS (hA ▸ le_normalization _ (Algebra.subset_adjoin (Or.inr ⟨f, hf, rfl⟩)))
  have hO : ∀ O, IsValuationSubalgebra O → S ≤ O → spanIn O T0 = spanIn O {j0} := by
    intro O hOv hSO
    have hRO : R ≤ O := hSR.1.trans hSO
    apply Set.Subset.antisymm
    · refine Submodule.span_le.2 (fun x hx => ?_)
      have h1 : x ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (pullback F.X s' R) :=
        hicl0 ▸ (hI.span (R := R) (I := T0)).2.2.1 (subset_spanIn R _ hx)
      have h2 := hI.val.1 h1 O hOv hRO
      rw [hpR] at h2
      change x ∈ Submodule.span O ((Submodule.span R (s' R0') : Submodule R K) : Set K) at h2
      rw [span_span_of_le hRO] at h2
      refine Submodule.span_le.2 (fun f hf => ?_) h2
      refine mem_spanIn_singleton_iff.2 ⟨f / j0, hSO (hjS' f hf), ?_⟩
      rw [div_mul_cancel₀ _ hj00]
    · refine Submodule.span_le.2 (fun x hx => ?_)
      rw [Set.mem_singleton_iff.1 hx]
      exact hI.val.1 (hsub j0 hj0) O hOv hRO
  have hT0j : ∀ t ∈ T0, t ∈ spanIn S {j0} := fun t ht => by
    have : t ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal S {j0} := hI.val.2 (fun O hOv hSO => (hO O hOv hSO) ▸ subset_spanIn O T0 ht)
    rwa [hI.princ nS] at this
  have hjicl : j0 ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal S T0 :=
    hI.val.2 (fun O hOv hSO => (hO O hOv hSO).symm ▸ subset_spanIn O {j0} rfl)
  have hjS : j0 ∈ S := (hI.sub nS hT0S hjicl).1
  have hpos : ∀ t ∈ T, 0 < w.v t := by
    intro t ht
    obtain ⟨htR, -, hπ⟩ := hT ht
    obtain ⟨hwX, h1, -⟩ := hw
    have hRw : R ≤ w.R := cR.2.1
    have e1 : F.π w.R = spanIn w.R (F.π R0') := L.idls.gen hX F.idl hR0 hwX (dRR0.1.trans hRw)
    have e2 : pullback F.X F.π R = spanIn R (F.π R0') := L.idls.pull_at hX hR0 lR dRR0
    have h3 : F.π R0' ⊆ radicalIn w.R {t} := fun f hf =>
      radicalIn_subset_of_le hRw _ (hπ (e2 ▸ subset_spanIn R _ hf))
    have h4 : (1 : K) ∈ radicalIn w.R {t} := spanIn_subset_radicalIn h3 (e1 ▸ h1)
    have hu := isUnitIn_of_mem_radicalIn (hRw htR) h4 (LogBlowupPoints.isUnitIn_one _)
    rcases (w.nonneg t).lt_or_eq with h | h
    · exact h
    · exact absurd ((w.supp t (hRw htR)).1 h.symm) (not_not.2 hu)
  have hne : T0.Nonempty := by
    rcases Set.eq_empty_or_nonempty T0 with h | h
    · exfalso
      obtain ⟨O, hOv, hOd⟩ := hB.val_ex lS
      have e := hO O hOv hOd.1
      rw [h] at e
      have hj : j0 ∈ spanIn O (∅ : Set K) := e ▸ subset_spanIn O {j0} rfl
      change j0 ∈ Submodule.span O (∅ : Set K) at hj
      rw [Submodule.span_empty, Submodule.mem_bot] at hj
      exact hj00 hj
    · exact h
  obtain ⟨t, htT0, hmax⟩ := Set.exists_max_image T0 (fun x => w.v x) hT0f hne
  have ht0 : t ≠ 0 := (hT (hT0T htT0)).2.1
  obtain ⟨u, hu, htu⟩ := mem_spanIn_singleton_iff.1 (hT0j t htT0)
  have cSw := cS.2
  have hvj : w.v j0 ≤ w.v t :=
    hI.norm cSw (fun x hx => cSw.1 (hT0S hx)) (cSw.1 hjS) hjicl (w.nonneg t) hmax
  have hvt := hpos t (hT0T htT0)
  have hUu : IsUnitIn S u := by
    by_contra hn
    have h1 := (cSw.2 u hu).2.2 hn
    have h2 : w.v t = w.v u * w.v j0 := by rw [htu]; exact w.mul _ (cSw.1 hu) _ (cSw.1 hjS)
    nlinarith [w.nonneg u, w.nonneg j0]
  have hB0S : normalization (Algebra.adjoin k ((R : Set K) ∪ (fun x => x / t) '' T0)) ≤ S := by
    refine normalization_le hB (Algebra.adjoin_le ?_) nS
    rintro z (hz | ⟨x, hx, rfl⟩)
    · exact hSR.1 hz
    · obtain ⟨u', hu', hxu⟩ := mem_spanIn_singleton_iff.1 (hT0j x hx)
      show x / t ∈ S
      have : x / t = u' * u⁻¹ := by rw [hxu, htu]; field_simp
      rw [this]; exact mul_mem hu' hUu.2.2
  obtain ⟨Lp, ⟨hLs, hLd⟩, -⟩ := hB.centre lS hB0S
  obtain ⟨lL, hLoc⟩ := hB.spec_iff.1 hLs
  have nL : IsNormal Lp := isNormal_of_isLocalizationOf hB hI hLoc (isNormal_normalization hB _)
  have hjt := div_mem_normalization_adjoin_of_mem_integralClosureIdeal L htT0 ht0 (hsub j0 hj0)
  have hjtU : IsUnitIn S (j0 / t) := by
    have : j0 / t = u⁻¹ := by rw [htu]; field_simp
    rw [this]; exact isUnitIn_inv hUu
  have hjtL := isUnitIn_of_dominates hLd (hLoc.1 hjt) hjtU
  have hAL : A ≤ Lp := by
    rw [hA]; refine normalization_le hB (Algebra.adjoin_le ?_) nL
    rintro z (hz | ⟨f, hf, rfl⟩)
    · exact hLoc.1 (le_normalization _ (Algebra.subset_adjoin (Or.inl (dRR0.1 hz))))
    · show f / j0 ∈ Lp
      have : f / j0 = (f / t) * (j0 / t)⁻¹ := by field_simp
      rw [this]; exact mul_mem (hLoc.1 (div_mem_normalization_adjoin_of_mem_integralClosureIdeal L htT0 ht0 (hsub f hf))) hjtL.2.2
  have hSL : S ∈ spec Lp := hB.mid (hA ▸ hSA) hAL hLd.1
  have e := eq_of_mem_spec_of_dominates L hSL hLd
  refine ⟨hSR, (fun x => x / t) '' T0, hT0f.image _, ?_, e ▸ hLs⟩
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨x, hT (hT0T hx), t, hT (hT0T htT0), rfl⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.LogBlowupPoints

end LogBlowupPointOfMonomialClosure

section LogCoordinatesOnNormalizedCharts

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.LogBlowupPoints
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.GradedCharts Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.LogBlowupPoints
universe u

theorem exists_logCoordinates_of_mem_spec_normalization_adjoin {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hB : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.SubalgebraSpecProperties k)
    (hGC : LogChartOnBasicOpen k) (hCG : LogChartPointHasLogCoord k) (hCS : LogChartSaturatedBaseChange k)
    {K : Type u} [Field K] [Algebra k K] {π : IdealSheaf k K} {R S : Subalgebra k K} (hRpt : IsPoint R)
    (hπR : π R ⊆ R) (hπRS : ∀ f ∈ π R, f ∈ π S) (hπSR : π S ⊆ spanIn S (π R)) (C : LogCoordinates R (π R))
    (D : Set (Fin C.r → ℤ)) (hDf : D.Finite)
    (hS : S ∈ spec (GlobalPresentations.normalization (Algebra.adjoin k ((R : Set K) ∪ laurentMonomial C.e '' D)))) :
    IsPoint S ∧ ∃ (C' : LogCoordinates S (π S)) (φ : (Fin C.r → ℤ) →+ (Fin C'.r → ℤ)), Function.Surjective φ ∧
      (∀ a, IsUnitIn S (laurentMonomial C.e a / laurentMonomial C'.e (φ a))) ∧
      ∀ τ τ', IsTaylorMap (k := k) C.e C.y C.W 1 τ → IsTaylorMap (k := k) C'.e C'.y C'.W 1 τ' →
        ∃ cc : (Fin C'.r ⊕ Fin C'.c ⊕ Fin C'.d) → MvPowerSeries (Fin C.r ⊕ Fin C.c ⊕ Fin C.d) K,
          Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.IsReparametrization S cc ∧ ∀ f, τ f = MvPowerSeries.subst cc (τ' f) := by
  obtain ⟨a₀, ha₀Q, hord, hrad⟩ := C.bdry
  have hmR : laurentMonomial C.e a₀ ∈ R := laurentMonomial_mem C ha₀Q
  have hrad1 : radicalIn R (π R) = radicalIn R {laurentMonomial C.e a₀} := hrad
  let π₀ : IdealSheaf k K := fun R'' => spanIn R'' {laurentMonomial C.e a₀}
  have hrad0 : radicalIn R (π R) = radicalIn R (π₀ R) := hrad1.trans (radicalIn_spanIn R {laurentMonomial C.e a₀}).symm
  let C₀ : LogCoordinates R (π₀ R) := ofRadicalEq C hrad0
  obtain ⟨A₀, hA₀, hRA₀⟩ := hRpt
  obtain ⟨f, hfA₀, hfU, hmf⟩ :=
    hB.spread hRA₀ (Set.finite_singleton (laurentMonomial C.e a₀)) (Set.singleton_subset_iff.2 hmR)
  have hA₁ := hB.away_chart hA₀ hfA₀ hfU.2.1
  have hRA₁ : R ∈ spec (localizationAway A₀ f) := by rw [hA₁.2]; exact ⟨hRA₀, hfU⟩
  have hGen : IsGeneratedOn (localizationAway A₀ f) π₀ {laurentMonomial C.e a₀} := ⟨hmf, fun _ _ => rfl⟩
  obtain ⟨s, hsA₁, hsU, a₀', hLC⟩ :=
    hGC K π₀ (localizationAway A₀ f) R hA₁.1 hRA₁ ⟨{laurentMonomial C.e a₀}, Set.finite_singleton _, hGen⟩ C₀
  have hA := hB.away_chart hA₁.1 hsA₁ hsU.2.1
  have hRA : R ∈ spec (localizationAway (localizationAway A₀ f) s) := by rw [hA.2]; exact ⟨hRA₁, hsU⟩
  have hAR : localizationAway (localizationAway A₀ f) s ≤ R := le_of_mem_spec hB hRA
  have hLCc := hLC
  obtain ⟨-, -, -, -, -, -, ha₀'Q, -, hradA⟩ := hLCc
  have hm'R : laurentMonomial C.e a₀' ∈ R := laurentMonomial_mem C ha₀'Q
  have hradR : radicalIn R (π R) = radicalIn R {laurentMonomial C.e a₀'} := hrad0.trans (hradA R hRA)
  let M : AddSubmonoid (Fin C.r → ℤ) := C.Q ⊔ AddSubmonoid.closure D
  have hMfg : M.FG := C.fg.sup ⟨hDf.toFinset, by rw [Set.Finite.coe_toFinset]⟩
  have hQQ' : C.Q ≤ saturation M := le_sup_left.trans (le_saturation M)
  have hgen : ∀ d ∈ D, d ∈ saturation M := fun d hd =>
    le_saturation M (AddSubmonoid.mem_sup_right (AddSubmonoid.subset_closure hd))
  let π' : IdealSheaf k K := fun _ => {laurentMonomial C.e a₀'}
  obtain ⟨-, hLC'⟩ := hCS K π₀ π' (localizationAway (localizationAway A₀ f) s) C.r C.c C.d C.e C.Q (saturation M) C.y C.W a₀' hLC hQQ'
    (saturation_fg M hMfg) (mem_saturation_of_nsmul_mem_saturation M) (fun _ _ => rfl)
  have hLCc' := hLC'
  obtain ⟨hA'ch, -⟩ := hLCc'
  have hRD : R ≤ Algebra.adjoin k ((R : Set K) ∪ laurentMonomial C.e '' D) :=
    fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hMD : M ≤ monomialExponents C.e (Algebra.adjoin k ((R : Set K) ∪ laurentMonomial C.e '' D)) := by
    refine sup_le ?_ ?_
    · intro a ha
      exact mem_monomialExponents_iff.2 (hRD (laurentMonomial_mem C ha))
    · rw [AddSubmonoid.closure_le]
      intro d hd
      exact SetLike.mem_coe.2 (mem_monomialExponents_iff.2 (Algebra.subset_adjoin (Or.inr ⟨d, hd, rfl⟩)))
  have hA'B : Algebra.adjoin k ((localizationAway (localizationAway A₀ f) s : Set K) ∪ {f | ∃ a ∈ saturation M, f = laurentMonomial C.e a}) ≤
      GlobalPresentations.normalization (Algebra.adjoin k ((R : Set K) ∪ laurentMonomial C.e '' D)) := by
    apply Algebra.adjoin_le
    rintro x (hx | ⟨a, ha, rfl⟩)
    · exact le_normalization _ (hRD (hAR hx))
    · exact Algebra.subset_adjoin (isIntegral_laurentMonomial_of_mem_saturation hMD ha)
  have hRS : R ≤ S := hRD.trans ((le_normalization _).trans (le_of_mem_spec hB hS))
  have hSA' : S ∈ spec (Algebra.adjoin k ((localizationAway (localizationAway A₀ f) s : Set K) ∪
      {f | ∃ a ∈ saturation M, f = laurentMonomial C.e a})) := by
    apply mem_spec_of_mem_spec_normalization hB hA'ch hS hA'B
    intro R' hR'A' hdom
    have hA'R' := le_of_mem_spec hB hR'A'
    have hAA' : localizationAway (localizationAway A₀ f) s ≤
        Algebra.adjoin k ((localizationAway (localizationAway A₀ f) s : Set K) ∪ {f | ∃ a ∈ saturation M, f = laurentMonomial C.e a}) :=
      fun x hx => Algebra.subset_adjoin (Or.inl hx)
    have hRR' : R ≤ R' := le_of_mem_spec_of_dominates hB hRA (hAA'.trans hA'R') hRS hdom
    apply Algebra.adjoin_le
    rintro x (hx | ⟨d, hd, rfl⟩)
    · exact hRR' hx
    · exact hA'R' (Algebra.subset_adjoin (Or.inr ⟨_, hgen d hd, rfl⟩))
  obtain ⟨C'', φ, hφs, -, -, hφu, hT⟩ := hCG K π' _ C.r C.c C.d C.e (saturation M) C.y C.W a₀' hLC' S hSA'
  have hradS : radicalIn S (π' S) = radicalIn S (π S) := (radicalIn_eq_radicalIn_singleton_of_le hRS hπR hπRS hπSR hm'R hradR).symm
  exact ⟨⟨_, hA'ch, hSA'⟩, ofRadicalEq C'' hradS, φ, hφs, hφu, fun τ τ' h1 h2 => hT τ τ' h1 h2⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.LogBlowupPoints

end LogCoordinatesOnNormalizedCharts

section LaurentMonomials

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.LogBlowupPoints
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.BoundaryComponents
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] {K : Type u} [Field K] [Algebra k K]

theorem laurentMonomial_sub {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : laurentMonomial e (a - b) = laurentMonomial e a / laurentMonomial e b := by
  unfold laurentMonomial
  rw [← Units.val_div_eq_div_val, ← Finset.prod_div_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.sub_apply, zpow_sub, div_eq_mul_inv]

theorem laurentMonomial_ne_zero {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : laurentMonomial e a ≠ 0 := Units.ne_zero _

theorem exists_finite_exponents_adjoin_eq {R : Subalgebra k K} {r : ℕ} (e : Fin r → Kˣ) (Mo : Set K)
    (hM : ∀ m ∈ Mo, ∃ a, IsUnitIn R (m / laurentMonomial e a)) {E : Set K} (hEf : E.Finite)
    (hE : ∀ x ∈ E, ∃ a ∈ Mo, ∃ b ∈ Mo, x = a / b) :
    ∃ D : Set (Fin r → ℤ), D.Finite ∧
      Algebra.adjoin k ((R : Set K) ∪ E) = Algebra.adjoin k ((R : Set K) ∪ laurentMonomial e '' D) := by
  have h : ∀ x ∈ E, ∃ d : Fin r → ℤ, ∃ v : K, IsUnitIn R v ∧ x = v * laurentMonomial e d := by
    intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := hE x hx
    obtain ⟨α, hα⟩ := hM a ha
    obtain ⟨β, hβ⟩ := hM b hb
    refine ⟨α - β, (a / laurentMonomial e α) / (b / laurentMonomial e β), ?_, ?_⟩
    · have hu := isUnitIn_mul hα (isUnitIn_inv hβ)
      rwa [← div_eq_mul_inv] at hu
    · have h1 := laurentMonomial_ne_zero e α
      have h2 := laurentMonomial_ne_zero e β
      have h3 : b ≠ 0 := by
        intro h0
        apply hβ.2.1
        rw [h0, zero_div]
      rw [laurentMonomial_sub]
      field_simp
  choose! dsel v hv using h
  refine ⟨dsel '' E, hEf.image _, le_antisymm ?_ ?_⟩
  · refine Algebra.adjoin_le ?_
    rintro x (hx | hx)
    · exact Algebra.subset_adjoin (Or.inl hx)
    · rw [(hv x hx).2]
      exact mul_mem (Algebra.subset_adjoin (Or.inl (hv x hx).1.1))
        (Algebra.subset_adjoin (Or.inr ⟨dsel x, ⟨x, hx, rfl⟩, rfl⟩))
  · refine Algebra.adjoin_le ?_
    rintro x (hx | ⟨_, ⟨y, hy, rfl⟩, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl hx)
    · have hu := (hv y hy).1
      have hm : laurentMonomial e (dsel y) = y * (v y)⁻¹ := by
        rw [eq_mul_inv_iff_mul_eq₀ hu.2.1, mul_comm]
        exact (hv y hy).2.symm
      rw [hm]
      exact mul_mem (Algebra.subset_adjoin (Or.inr hy)) (Algebra.subset_adjoin (Or.inl hu.2.2))

section
variable (L : CommutativeAlgebraHypotheses k)
include L

theorem isOpenIn_space {j} (F : TorusVarietyWithBoundary k K j) : IsOpenIn F.X F.X :=
  ⟨subset_rfl, fun _ hR => L.var.pt F.var hR⟩

theorem pullback_boundaryIdeal_subset_spanIn_of_dominates {j} {F : TorusVarietyWithBoundary k K j} {s : IdealSheaf k K} (hs : F.IsAdmissibleIdeal F.X s) {R S : Subalgebra k K}
    (hR : R ∈ normalizedBlowup F.X s) (lS : BirationalSubalgebras.IsLocalSubalgebra S) (hSR : Dominates S R) :
    pullback F.X F.π R ⊆ R ∧ (∀ f ∈ pullback F.X F.π R, f ∈ pullback F.X F.π S) ∧
      pullback F.X F.π S ⊆ spanIn S (pullback F.X F.π R) := by
  have hX := F.var
  have ptR := isPoint_of_mem_normalizedBlowup L hX hs.1 hR
  have lR := (L.base.pt ptR).1
  obtain ⟨R0, hR0, -, -, -, -, -, -, dRR0⟩ := hR
  have e1 : pullback F.X F.π R = spanIn R (F.π R0) := L.idls.pull_at hX hR0 lR dRR0
  have e2 : pullback F.X F.π S = spanIn S (F.π R0) := L.idls.pull_at hX hR0 lS (dominates_trans hSR dRR0)
  have h0 : F.π R0 ⊆ R0 := (L.idls.at_pt (isOpenIn_space L F) F.idl hR0).1
  refine ⟨?_, ?_, ?_⟩
  · rw [e1]
    exact fun f hf => mem_of_mem_span_of_subset (fun x hx => dRR0.1 (h0 hx)) f hf
  · intro f hf
    rw [e1] at hf
    rw [e2]
    exact spanIn_subset_of_le hSR.1 _ hf
  · rw [e2]
    exact fun x hx => Submodule.span_mono (fun y hy => e1 ▸ subset_spanIn R _ hy) hx

theorem isLogBlowupPoint_trans {j} {F : TorusVarietyWithBoundary k K j} {s : IdealSheaf k K} {R S T : Subalgebra k K} (hs : F.IsAdmissibleIdeal F.X s)
    (hR : R ∈ normalizedBlowup F.X s) (hg : IsLogRegular (pullback F.X F.π) R) (h1 : IsLogBlowupPoint (pullback F.X F.π) R S)
    (h2 : IsLogBlowupPoint (pullback F.X F.π) S T) : IsLogBlowupPoint (pullback F.X F.π) R T := by
  have hB := L.base
  obtain ⟨C⟩ := hg
  have ptR := isPoint_of_mem_normalizedBlowup L F.var hs.1 hR
  obtain ⟨dSR, E, hEf, hEm, hSE⟩ := h1
  obtain ⟨dTS, E', hE'f, hE'm, hTE'⟩ := h2
  have lS := (hB.spec_iff.1 hSE).1
  obtain ⟨hπR, hπRS, hπSR⟩ := pullback_boundaryIdeal_subset_spanIn_of_dominates L hs hR lS dSR
  obtain ⟨D, hDf, hD⟩ := exists_finite_exponents_adjoin_eq C.e (monomials (pullback F.X F.π) R)
    (fun m hm => let ⟨a, _, h⟩ := L.monoForm K _ R ptR C m hm; ⟨a, h⟩) hEf hEm
  rw [hD] at hSE
  obtain ⟨ptS, C', φ, hφs, hφu, -⟩ :=
    exists_logCoordinates_of_mem_spec_normalization_adjoin hB L.goodChart L.chartGood L.chartSat ptR hπR hπRS hπSR C D hDf hSE
  have hMS : ∀ m ∈ monomials (pullback F.X F.π) S, ∃ a, IsUnitIn S (m / laurentMonomial C.e a) := by
    intro m hm
    obtain ⟨b, -, hb⟩ := L.monoForm K _ S ptS C' m hm
    obtain ⟨a, rfl⟩ := hφs b
    refine ⟨a, ?_⟩
    have h := isUnitIn_mul hb (isUnitIn_inv (hφu a))
    have e : m / laurentMonomial C'.e (φ a) * (laurentMonomial C.e a / laurentMonomial C'.e (φ a))⁻¹ = m / laurentMonomial C.e a := by
      have := laurentMonomial_ne_zero C'.e (φ a)
      have := laurentMonomial_ne_zero C.e a
      field_simp
    rwa [e] at h
  obtain ⟨D', hD'f, hD'⟩ := exists_finite_exponents_adjoin_eq C.e _ hMS hE'f hE'm
  rw [hD'] at hTE'
  have hl1 := (hB.spec_iff.1 hSE).2
  have hl2 := isLocalizationOf_normalization hB L.icl (isLocalizationOf_adjoin hl1 (laurentMonomial C.e '' D'))
  have heq : normalization (Algebra.adjoin k
      ((normalization (Algebra.adjoin k ((R : Set K) ∪ laurentMonomial C.e '' D)) : Set K) ∪ laurentMonomial C.e '' D')) =
      normalization (Algebra.adjoin k ((R : Set K) ∪ (laurentMonomial C.e '' D ∪ laurentMonomial C.e '' D'))) := by
    apply le_antisymm
    · refine normalization_le hB (Algebra.adjoin_le ?_) (isNormal_normalization hB _)
      rintro z (hz | hz)
      · exact normalization_mono hB (Algebra.adjoin_mono
          (Set.union_subset_union_right _ Set.subset_union_left)) hz
      · exact le_normalization _ (Algebra.subset_adjoin (Or.inr (Or.inr hz)))
    · refine normalization_mono hB (Algebra.adjoin_le ?_)
      rintro z (hz | hz | hz)
      · exact Algebra.subset_adjoin (Or.inl (le_normalization _ (Algebra.subset_adjoin (Or.inl hz))))
      · exact Algebra.subset_adjoin (Or.inl (le_normalization _ (Algebra.subset_adjoin (Or.inr hz))))
      · exact Algebra.subset_adjoin (Or.inr hz)
  rw [heq] at hl2
  obtain ⟨lT, hl3⟩ := hB.spec_iff.1 hTE'
  have hT := hB.spec_iff.2 ⟨lT, isLocalizationOf_trans hl2 hl3⟩
  refine ⟨dominates_trans dTS dSR, laurentMonomial C.e '' D ∪ laurentMonomial C.e '' D',
    (hDf.image _).union (hD'f.image _), ?_, hT⟩
  rintro x (⟨d, -, rfl⟩ | ⟨d, -, rfl⟩) <;>
  · obtain ⟨q, hq, hdq⟩ := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.MonomialSubalgebras.exists_add_mem_of_closure_eq_top C.gen d
    have m1 := (L.monomialsMemMono K _ R ptR hπR C _ hdq).1
    have m2 := (L.monomialsMemMono K _ R ptR hπR C _ hq).1
    refine ⟨_, m1, _, m2, ?_⟩
    rw [← laurentMonomial_sub, add_sub_cancel_right]

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.LogBlowupPoints

end LaurentMonomials

section SubstitutionCoefficients

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.LogBlowupPoints
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.BoundaryComponents
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem coeff_subst_mem_spanIn_coeff_of_degree_le (hSA : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerSeriesMapProperties k) {S : Subalgebra k K} {σ σ' : Type} [Finite σ]
    (c : σ → MvPowerSeries σ' K) (hc : ∀ i, HasCoeffsIn (S : Set K) (c i) ∧ constantCoeff (c i) = 0)
    (F : MvPowerSeries σ K) (n : ℕ) (d : σ' →₀ ℕ) (hd : d.degree ≤ n) :
    coeff d (subst c F) ∈ spanIn S {x | ∃ e : σ →₀ ℕ, e.degree ≤ n ∧ x = coeff e F} := by
  rw [LogOrder.coeff_subst_eq_coeff_subst_trunc c (fun i => (hc i).2) n F d hd]
  have hlow : HasCoeffsIn (spanIn S {x | ∃ e : σ →₀ ℕ, e.degree ≤ n ∧ x = coeff e F}) (LogOrder.truncTotalDegree n F) := by
    intro e
    rw [LogOrder.coeff_trunc]
    split_ifs with h
    · exact subset_spanIn S _ ⟨e, h, rfl⟩
    · exact (Submodule.span S _).zero_mem
  exact hSA.coefIn_subst (R := S) hc hlow d

theorem coeff_apply_mem_spanIn_of_mem_spanIn {σ : Type} (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K) {S : Subalgebra k K}
    (hτ : ∀ r ∈ S, HasCoeffsIn (S : Set K) (τ r)) (n : ℕ) (G : Set K) :
    ∀ f ∈ spanIn S G, ∀ d : σ →₀ ℕ, d.degree ≤ n →
      coeff d (τ f) ∈ spanIn S {x | ∃ g ∈ G, ∃ e : σ →₀ ℕ, e.degree ≤ n ∧ x = coeff e (τ g)} := by
  intro f hf
  change f ∈ Submodule.span S G at hf
  induction hf using Submodule.span_induction with
  | mem x hx => intro d hd; exact subset_spanIn S _ ⟨x, hx, d, hd, rfl⟩
  | zero => intro d _; rw [map_zero, map_zero]; exact (Submodule.span S _).zero_mem
  | add x y _ _ hx hy =>
    intro d hd
    rw [map_add, map_add]
    exact (Submodule.span S _).add_mem (hx d hd) (hy d hd)
  | smul a x _ hx =>
    intro d hd
    classical
    have hax : a • x = (a : K) * x := by simp [Algebra.smul_def]
    rw [hax, map_mul, coeff_mul]
    refine (Submodule.span S _).sum_mem fun p hp => ?_
    have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have hdeg : p.2.degree ≤ n := by
      have hsum : p.1.degree + p.2.degree = d.degree := by rw [← map_add, hp']
      omega
    have hm := (Submodule.span S _).smul_mem (⟨_, hτ a a.2 p.1⟩ : S) (hx p.2 hdeg)
    simpa [Algebra.smul_def] using hm

theorem toFun_mul_le_of_mem_spanIn {w : SeminormPoint k K} {S : Subalgebra k K} (h : w.HasCenterOn S) {Y : Set K} (hY : Y ⊆ S) {ρ t : ℝ}
    (hρ : 0 ≤ ρ) (ht : 0 ≤ t) (hb : ∀ y ∈ Y, w.v y * ρ ≤ t) : ∀ x ∈ spanIn S Y, w.v x * ρ ≤ t := by
  intro x hx
  rcases hρ.lt_or_eq with hρ | hρ
  · have hv := (mem_and_toFun_le_of_mem_span h hY (div_nonneg ht hρ.le) (fun y hy => (le_div_iff₀ hρ).2 (hb y hy)) x hx).2
    exact (le_div_iff₀ hρ).1 hv
  · rw [← hρ, mul_zero]; exact ht

theorem spanIn_subset_of_subset_spanIn {S : Subalgebra k K} {Y Z : Set K} (h : Y ⊆ spanIn S Z) : spanIn S Y ⊆ spanIn S Z :=
  fun _ hx => Submodule.span_le.2 h hx

theorem toFun_coeff_mul_le_of_eq_subst (hSA : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerSeriesMapProperties k) {w : SeminormPoint k K} {S : Subalgebra k K} (cS : w.HasCenterOn S) {σ σ' : Type} [Finite σ]
    (τ1 : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ' K) (τ2 : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K) (c : σ → MvPowerSeries σ' K)
    (hc : ∀ i, HasCoeffsIn (S : Set K) (c i) ∧ constantCoeff (c i) = 0) (h12 : ∀ f ∈ S, τ1 f = subst c (τ2 f))
    (hτ2 : ∀ r ∈ S, HasCoeffsIn (S : Set K) (τ2 r)) {G : Set K} (hGS : G ⊆ S) (n : ℕ) {ρ t : ℝ} (hρ : 0 ≤ ρ)
    (ht : 0 ≤ t) (hb : ∀ g ∈ G, ∀ e : σ →₀ ℕ, e.degree ≤ n → w.v (coeff e (τ2 g)) * ρ ≤ t) :
    ∀ f ∈ spanIn S G, ∀ d : σ' →₀ ℕ, d.degree ≤ n → w.v (coeff d (τ1 f)) * ρ ≤ t := by
  intro f hf d hd
  have hfS : f ∈ S := mem_of_mem_span_of_subset hGS f hf
  have h1 := coeff_subst_mem_spanIn_coeff_of_degree_le hSA c hc (τ2 f) n d hd
  rw [← h12 f hfS] at h1
  have h2 : {x | ∃ e : σ →₀ ℕ, e.degree ≤ n ∧ x = coeff e (τ2 f)} ⊆
      spanIn S {x | ∃ g ∈ G, ∃ e : σ →₀ ℕ, e.degree ≤ n ∧ x = coeff e (τ2 g)} := by
    rintro _ ⟨e, he, rfl⟩
    exact coeff_apply_mem_spanIn_of_mem_spanIn τ2 hτ2 n G f hf e he
  refine toFun_mul_le_of_mem_spanIn cS ?_ hρ ht ?_ _ (spanIn_subset_of_subset_spanIn h2 h1)
  · rintro _ ⟨g, hg, e, -, rfl⟩; exact hτ2 g (hGS hg) e
  · rintro _ ⟨g, hg, e, he, rfl⟩; exact hb g hg e he

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.LogBlowupPoints

end SubstitutionCoefficients

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.LogBlowupPoints
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.BoundaryComponents
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] {K : Type u} [Field K] [Algebra k K]

section
variable (L : CommutativeAlgebraHypotheses k)
include L

theorem pullback_subset_spanIn_of_dominates {j} {F : TorusVarietyWithBoundary k K j} {s : IdealSheaf k K} (hs : F.IsAdmissibleIdeal F.X s) {J : IdealSheaf k K} (hJ : IsCoherentIdeal F.X J)
    {R S : Subalgebra k K} (hR : R ∈ normalizedBlowup F.X s) (lS : BirationalSubalgebras.IsLocalSubalgebra S) (hSR : Dominates S R) :
    pullback F.X J R ⊆ R ∧ (∀ f ∈ pullback F.X J R, f ∈ pullback F.X J S) ∧ pullback F.X J S ⊆ spanIn S (pullback F.X J R) := by
  have hX := F.var
  have ptR := isPoint_of_mem_normalizedBlowup L hX hs.1 hR
  have lR := (L.base.pt ptR).1
  obtain ⟨R0, hR0, -, -, -, -, -, -, dRR0⟩ := hR
  have e1 : pullback F.X J R = spanIn R (J R0) := L.idls.pull_at hX hR0 lR dRR0
  have e2 : pullback F.X J S = spanIn S (J R0) := L.idls.pull_at hX hR0 lS (dominates_trans hSR dRR0)
  have h0 : J R0 ⊆ R0 := (L.idls.at_pt (isOpenIn_space L F) hJ hR0).1
  refine ⟨?_, ?_, ?_⟩
  · rw [e1]; exact fun f hf => mem_of_mem_span_of_subset (fun x hx => dRR0.1 (h0 hx)) f hf
  · intro f hf; rw [e1] at hf; rw [e2]; exact spanIn_subset_of_le hSR.1 _ hf
  · rw [e2]; exact fun x hx => Submodule.span_mono (fun y hy => e1 ▸ subset_spanIn R _ hy) hx

theorem isLogRegular_and_seeEachOther_of_isLogBlowupPoint (FC : FamilyHypotheses k) (T : DerivNormAndBallSupViaTaylor k) (D : LogOrderNumericalProperties k) (hCn : CenterAndPrincipalityProperties k) {j} {F : TorusVarietyWithBoundary k K j} {s s' : IdealSheaf k K}
    {w : SeminormPoint k K} {R S : Subalgebra k K} (hPi : BoundaryIdealPrincipal F) (hs : F.IsAdmissibleIdeal F.X s) (hs' : F.IsAdmissibleIdeal F.X s')
    (hw : w ∈ F.tube F.X) (cR : IsCenterOnBlowup F s w R) (cS : IsCenterOnBlowup F s' w S) (hg : IsLogRegular (pullback F.X F.π) R)
    (hLogBlowupPoint : IsLogBlowupPoint (pullback F.X F.π) R S) :
    IsLogRegular (pullback F.X F.π) S ∧ SeeEachOther F s s' w ∧ ∀ J, F.IsAdmissibleIdeal F.X J → (∀ n, maxDerivNorm F s' J n w = maxDerivNorm F s J n w) ∧
      ∀ r, 0 ≤ r → r ≤ 1 → ballSup F s' J r w = ballSup F s J r w := by
  have hB := L.base
  obtain ⟨C⟩ := hg
  have ptR := isPoint_of_mem_normalizedBlowup L F.var hs.1 cR.1
  have ptS := isPoint_of_mem_normalizedBlowup L F.var hs'.1 cS.1
  have lS := (hB.pt ptS).1
  obtain ⟨dSR, E, hEf, hEm, hSE⟩ := hLogBlowupPoint
  obtain ⟨hπR, hπRS, hπSR⟩ := pullback_boundaryIdeal_subset_spanIn_of_dominates L hs cR.1 lS dSR
  obtain ⟨D0, hDf, hD⟩ := exists_finite_exponents_adjoin_eq C.e (monomials (pullback F.X F.π) R)
    (fun m hm => let ⟨a, _, h⟩ := L.monoForm K _ R ptR C m hm; ⟨a, h⟩) hEf hEm
  rw [hD] at hSE
  obtain ⟨-, C', φ, -, -, hT⟩ :=
    exists_logCoordinates_of_mem_spec_normalization_adjoin hB L.goodChart L.chartGood L.chartSat ptR hπR hπRS hπSR C D0 hDf hSE
  obtain ⟨τR, hcR, hTR, hRR⟩ := (L.taylorPt K _ R ptR C).1 1
  obtain ⟨τS, hcS, hTS, hSS⟩ := (L.taylorPt K _ S ptS C').1 1
  have hτS : ∀ f ∈ S, HasCoeffsIn (S : Set K) (τS f) := hSS (one_mem _)
  obtain ⟨cc, hcc, hRS⟩ := hT τR τS ⟨hcR, hTR.1, hTR.2.1, hTR.2.2⟩ ⟨hcS, hTS.1, hTS.2.1, hTS.2.2⟩
  obtain ⟨-, -, hinv⟩ := L.reparam K S w cS.2 cc 0 hcc.1 (fun d => by rw [map_zero]; exact zero_mem _)
  obtain ⟨cc', hcc', hcc'e⟩ := hinv hcc
  have hSR' : ∀ f ∈ S, τS f = subst cc' (τR f) := fun f hf => by rw [hRS f, hcc'e _ (hτS f hf)]
  have hτRS : ∀ r ∈ S, HasCoeffsIn (S : Set K) (τR r) := by
    intro r hr d
    rw [hRS r]
    have h := FC.seriesExpansion_exists.coefIn_subst (R := S) (S := {1}) hcc.1 (fun e => mem_spanIn_one_iff.2 (hτS r hr e)) d
    exact mem_spanIn_one_iff.1 h
  have key : ∀ J, F.IsAdmissibleIdeal F.X J → (∀ n, maxDerivNorm F s' J n w = maxDerivNorm F s J n w) ∧
      ∀ r, 0 ≤ r → r ≤ 1 → ballSup F s' J r w = ballSup F s J r w := by
    intro J hJ
    obtain ⟨hJR, hJRS, hJSR⟩ := pullback_subset_spanIn_of_dominates L hs hJ.1 cR.1 lS dSR
    have hJS : pullback F.X J S ⊆ S := fun x hx => mem_of_mem_span_of_subset (fun y hy => dSR.1 (hJR hy)) x (hJSR hx)
    have hJRS' : pullback F.X J R ⊆ S := fun x hx => dSR.1 (hJR hx)
    have TR := T K j F s J hs hJ w hw R cR C τR hcR hTR
    have TS := T K j F s' J hs' hJ w hw S cS C' τS hcS hTS
    refine ⟨fun n => ?_, fun r hr0 hr1 => ?_⟩
    · obtain ⟨upR, f0, hf0, d0, hd0, eR⟩ := TR.1 n
      obtain ⟨upS, f1, hf1, d1, hd1, eS⟩ := TS.1 n
      apply le_antisymm
      · rw [← eS]
        have := toFun_coeff_mul_le_of_eq_subst FC.seriesExpansion_exists cS.2 τS τR cc' hcc'.1 hSR' hτRS hJRS' n zero_le_one
          (show (0 : ℝ) ≤ maxDerivNorm F s J n w by rw [← eR]; exact w.nonneg _)
          (fun g hg e he => by rw [mul_one]; exact upR g hg e he)
          f1 (hJSR hf1) d1 hd1
        simpa using this
      · rw [← eR]
        have := toFun_coeff_mul_le_of_eq_subst FC.seriesExpansion_exists cS.2 τR τS cc hcc.1 (fun f _ => hRS f) hτS hJS n zero_le_one
          (show (0 : ℝ) ≤ maxDerivNorm F s' J n w by rw [← eS]; exact w.nonneg _)
          (fun g hg e he => by rw [mul_one]; exact upS g hg e he)
          f0 (subset_spanIn S _ (hJRS f0 hf0)) d0 hd0
        simpa using this
    · obtain ⟨upR, f0, hf0, d0, eR⟩ := TR.2 r hr0 hr1
      obtain ⟨upS, f1, hf1, d1, eS⟩ := TS.2 r hr0 hr1
      apply le_antisymm
      · rw [← eS]
        exact toFun_coeff_mul_le_of_eq_subst FC.seriesExpansion_exists cS.2 τS τR cc' hcc'.1 hSR' hτRS hJRS' (Finsupp.degree d1) (pow_nonneg hr0 _)
          (show (0 : ℝ) ≤ ballSup F s J r w by rw [← eR]; exact mul_nonneg (w.nonneg _) (pow_nonneg hr0 _))
          (fun g hg e he => (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0 hr1 he) (w.nonneg _)).trans
            (upR g hg e)) f1 (hJSR hf1) d1 le_rfl
      · rw [← eR]
        exact toFun_coeff_mul_le_of_eq_subst FC.seriesExpansion_exists cS.2 τR τS cc hcc.1 (fun f _ => hRS f) hτS hJS (Finsupp.degree d0) (pow_nonneg hr0 _)
          (show (0 : ℝ) ≤ ballSup F s' J r w by rw [← eS]; exact mul_nonneg (w.nonneg _) (pow_nonneg hr0 _))
          (fun g hg e he => (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0 hr1 he) (w.nonneg _)).trans
            (upS g hg e)) f0 (subset_spanIn S _ (hJRS f0 hf0)) d0 le_rfl
  refine ⟨⟨C'⟩, ?_, key⟩
  have prR : IsPrincipalAt (pullback F.X s) R := (L.normalizedBlowup.var F.var hs.1).2.2.1 R cR.1
  have prS' : IsPrincipalAt (pullback F.X s') S := (L.normalizedBlowup.var F.var hs'.1).2.2.1 S cS.1
  have prS : IsPrincipalAt (pullback F.X s) S := hCn.pr_up hs hs' cR.1 cS.1 dSR prR
  have gdS : IsLogRegularAtCenter F s' w := ⟨S, cS, ⟨C'⟩⟩
  have gdR : IsLogRegularAtCenter F s w := ⟨R, cR, ⟨C⟩⟩
  have p1 : ModelControlsIdealAt F s' s w := hCn.pr_see hPi hs' hs hw gdS ⟨S, cS, prS⟩
  have p2 : ModelControlsIdealAt F s' s' w := hCn.pr_see hPi hs' hs' hw gdS ⟨S, cS, prS'⟩
  have b2 := ((D K j F s' s' hs' hs' w hw).1.1 p2).2
  have e := (key s' hs').2 1 zero_le_one le_rfl
  have p3 : ModelControlsIdealAt F s s' w := (D K j F s s' hs hs' w hw).1.2 ⟨gdR, e ▸ b2⟩
  exact ⟨p3, p1⟩

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.LogBlowupPoints

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.LogBlowupPoints
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem logBlowupProperties_of_familyHypotheses (L : CommutativeAlgebraHypotheses k) (FC : FamilyHypotheses k) (T : DerivNormAndBallSupViaTaylor k) (D : LogOrderNumericalProperties k) (Cn : CenterAndPrincipalityProperties k) : LogBlowupProperties k where
  refl := fun hR => isLogBlowupPoint_refl L hR
  trans := fun _ hs hR hg h1 h2 => isLogBlowupPoint_trans L hs hR hg h1 h2
  good := fun hPi hs hs' hw cR cS hg hLogBlowupPoint => isLogRegular_and_seeEachOther_of_isLogBlowupPoint L FC T D Cn hPi hs hs' hw cR cS hg hLogBlowupPoint
  mono := fun hs hs' hw cR cS hSR hT hicl => isLogBlowupPoint_of_integralClosureIdeal_eq_monomial L hs hs' hw cR cS hSR hT hicl
  base := fun hs hs' hW hw cy cy' cx cx' hLogBlowupPoint hxy => isLogBlowupPoint_of_isLogBlowupPoint_of_dominates L hs hs' hW hw cy cy' cx cx' hLogBlowupPoint hxy

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
