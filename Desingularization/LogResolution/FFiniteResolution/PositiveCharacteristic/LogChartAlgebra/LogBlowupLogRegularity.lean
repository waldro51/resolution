module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LogBlowupTaylorProperties
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.AdmissibleIdeal
public import Mathlib.Data.List.GetD
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.GaussNormAndCarriers

@[expose] public section

section NormalizedBlowupChartAdjoin

section NormalizedBlowupDomination

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

namespace NormalizedBlowupCharts
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem dominates_trans {A B C : Subalgebra k K} (h1 : Dominates A B) (h2 : Dominates B C) : Dominates A C :=
  ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem eq_of_dominates_of_dominates (hB : SubalgebraSpecProperties k) {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) {R1 R2 S : Subalgebra k K}
    (h1 : R1 ∈ W) (h2 : R2 ∈ W) (hS : IsLocalSubalgebra S) (d1 : Dominates S R1) (d2 : Dominates S R2) : R1 = R2 := by
  obtain ⟨O, hO, dO⟩ := hB.val_ex hS
  exact hW.2 R1 h1 R2 h2 O hO (dominates_trans dO d1) (dominates_trans dO d2)

theorem pullback_eq_spanIn_of_dominates (hB : SubalgebraSpecProperties k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) {R0 R : Subalgebra k K} (h0 : R0 ∈ X)
    (hR : IsLocalSubalgebra R) (hd : Dominates R R0) (J : IdealSheaf k K) : pullback X J R = spanIn R (J R0) := by
  unfold pullback
  congr 1
  ext f
  constructor
  · rintro ⟨R1, h1, d1, hf⟩
    rwa [eq_of_dominates_of_dominates hB hX h1 h0 hR d1 hd] at hf
  · intro hf
    exact ⟨R0, h0, hd, hf⟩

theorem exists_dominates_of_mem_normalizedBlowup {X : BirationalSpace k K} {J : IdealSheaf k K} {R : Subalgebra k K} (h : R ∈ normalizedBlowup X J) :
    ∃ R0 ∈ X, Dominates R R0 := by
  obtain ⟨R0, h0, -, -, -, -, -, -, hd⟩ := h
  exact ⟨R0, h0, hd⟩

theorem spanIn_spanIn_of_le {R S : Subalgebra k K} (h : R ≤ S) (A : Set K) : spanIn S (spanIn R A) = spanIn S A :=
  congrArg (fun N : Submodule S K => (N : Set K)) (Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.span_span_of_le h A)

theorem spanIn_subset_spanIn_of_le {R S : Subalgebra k K} (h : R ≤ S) (A : Set K) : spanIn R A ⊆ spanIn S A := by
  intro x hx
  rw [← spanIn_spanIn_of_le h]
  exact Submodule.subset_span hx

theorem mem_normalizedBlowup_normalizedBlowup_of_dominates (hB : SubalgebraSpecProperties k) (hN : NormalizedBlowupProperties k) (hN2 : NormalizedBlowupUniversalProperties k) (hMo : ModelProperties k) {j : ℕ} (F : TorusVarietyWithBoundary k K j)
    {I I' : IdealSheaf k K} {R S : Subalgebra k K} (hI : F.IsAdmissibleIdeal F.X I) (hI' : F.IsAdmissibleIdeal F.X I')
    (hR : R ∈ normalizedBlowup F.X I) (hS : S ∈ normalizedBlowup F.X I') (hd : Dominates S R) :
    S ∈ normalizedBlowup (normalizedBlowup F.X I) (pullback F.X I') := by
  have hX := F.var
  have hW : IsNormalSeparatedVariety (normalizedBlowup F.X I) := (hN.var hX hI.1).1
  have hW' : IsNormalSeparatedVariety (normalizedBlowup F.X I') := (hN.var hX hI'.1).1
  have hJ : IsCoherentIdeal (normalizedBlowup F.X I) (pullback F.X I') :=
    (hMo.pullbackIdealQuasiCoherent K j F (normalizedBlowup F.X I) (normalizedBlowup F.X I) I' ⟨I, hI, rfl⟩ (ModelProperties.isOpenIn_self hW) hI').1
  obtain ⟨R0, h0, d0⟩ := exists_dominates_of_mem_normalizedBlowup hR
  have hSl : IsLocalSubalgebra S := ModelProperties.isLocalSubalgebra_of_mem hB hW' hS
  have hRl : IsLocalSubalgebra R := ModelProperties.isLocalSubalgebra_of_mem hB hW hR
  have hSn : IsNormal S := (hB.pt (ModelProperties.isPoint_of_mem hW' hS)).2.1
  have dS0 := dominates_trans hd d0
  obtain ⟨g, hg⟩ := (hN.var hX hI'.1).2.2.1 S hS
  have hprin : ∃ g, spanIn S (pullback F.X I' R) = spanIn S {g} := by
    refine ⟨g, ?_⟩
    rw [pullback_eq_spanIn_of_dominates hB hX h0 hRl d0, ← hg, pullback_eq_spanIn_of_dominates hB hX h0 hSl dS0]
    exact spanIn_spanIn_of_le hd.1 _
  obtain ⟨S', hS', dS'⟩ := hN.up hW hJ hR hSl hSn hd hprin
  have e1 := hN2.mul hX hI.1 hI'.1
  have e2 := (hN2.mul hX hI'.1 hI.1).1
  have hS'' : S' ∈ normalizedBlowup (normalizedBlowup F.X I') (pullback F.X I) := by
    rw [← e2, ← e1.2, e1.1]
    exact hS'
  obtain ⟨S'', h'', d''⟩ := exists_dominates_of_mem_normalizedBlowup hS''
  have eS : S'' = S := eq_of_dominates_of_dominates hB hW' h'' hS hSl (dominates_trans dS' d'') (ModelProperties.dominates_refl S)
  have e3 : S' = S := le_antisymm dS'.1 (eS ▸ d''.1)
  rw [← e3]
  exact hS'

theorem exists_finite_mem_spec_normalizedBlowupChart (hB : SubalgebraSpecProperties k) (hN : NormalizedBlowupProperties k) (hN2 : NormalizedBlowupUniversalProperties k) (hMo : ModelProperties k) {j : ℕ} (F : TorusVarietyWithBoundary k K j)
    {I I' : IdealSheaf k K} {R S : Subalgebra k K} (hI : F.IsAdmissibleIdeal F.X I) (hI' : F.IsAdmissibleIdeal F.X I')
    (hR : R ∈ normalizedBlowup F.X I) (hS : S ∈ normalizedBlowup F.X I') (hd : Dominates S R) {T : Set K} (hT : T ⊆ R)
    (hPullbackEqSpan : pullback F.X I' R = spanIn R T) :
    ∃ T0 ⊆ T, T0.Finite ∧ ∃ s ∈ T0, s ≠ 0 ∧ S ∈ spec (normalizedBlowupChart R T0 s) := by
  have hW : IsNormalSeparatedVariety (normalizedBlowup F.X I) := (hN.var F.var hI.1).1
  have hJ : IsCoherentIdeal (normalizedBlowup F.X I) (pullback F.X I') :=
    (hMo.pullbackIdealQuasiCoherent K j F (normalizedBlowup F.X I) (normalizedBlowup F.X I) I' ⟨I, hI, rfl⟩ (ModelProperties.isOpenIn_self hW) hI').1
  obtain ⟨T0, h0, hf, he⟩ := hB.fin_span (hB.pt (ModelProperties.isPoint_of_mem hW hR)).2.2.2.1 hT
  obtain ⟨s, hs, hs0, hsp⟩ := (hN.at_pt (R' := S) hW hJ hR (hPullbackEqSpan.trans he.symm)).1
    ⟨mem_normalizedBlowup_normalizedBlowup_of_dominates hB hN hN2 hMo F hI hI' hR hS hd, hd.1⟩
  exact ⟨T0, h0, hf, s, hs, hs0, hsp⟩

end NormalizedBlowupCharts
end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts

end NormalizedBlowupDomination

section NormalizedBlowupChartAdjoin

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

namespace NormalizedBlowupCharts
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem laurentMonomial_ne_zero {r : ℕ} (e : Fin r → Kˣ) (a : Fin r → ℤ) : laurentMonomial e a ≠ 0 := by
  unfold laurentMonomial; exact Units.ne_zero _

theorem laurentMonomial_add {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : laurentMonomial e (a + b) = laurentMonomial e a * laurentMonomial e b := by
  simp only [laurentMonomial, Pi.add_apply, zpow_add, Finset.prod_mul_distrib, Units.val_mul]

theorem laurentMonomial_sub {r : ℕ} (e : Fin r → Kˣ) (a b : Fin r → ℤ) : laurentMonomial e (a - b) = laurentMonomial e a / laurentMonomial e b := by
  rw [eq_div_iff (laurentMonomial_ne_zero e b), ← laurentMonomial_add, sub_add_cancel]

theorem normalizedBlowupChart_eq_normalization_adjoin {π : IdealSheaf k K} {R : Subalgebra k K} (C : LogCoordinates R (π R)) {T0 : Set K} (hf : T0.Finite)
    {s : K} (hs : s ∈ T0) (af : K → Fin C.r → ℤ)
    (haf : ∀ t ∈ T0, af t ∈ C.Q ∧ IsUnitIn R (t / laurentMonomial C.e (af t))) :
    ∃ (q : ℕ → Fin C.r → ℤ) (n : ℕ), (∀ i, q i ∈ C.Q) ∧ normalizedBlowupChart R T0 s =
      GlobalPresentations.normalization (Algebra.adjoin k ((R : Set K) ∪ (fun i => laurentMonomial C.e (q i - q 0)) '' Set.Iic n)) := by
  classical
  set tl : List K := hf.toFinset.toList with htl
  let l : List K := s :: tl
  let q : ℕ → Fin C.r → ℤ := fun i => af (l.getD i s)
  have hl : ∀ i, l.getD i s ∈ T0 := by
    intro i
    rcases i with _ | i
    · simpa [l] using hs
    · show tl.getD i s ∈ T0
      by_cases hi : i < tl.length
      · rw [List.getD_eq_getElem _ _ hi]
        have hm : tl[i] ∈ tl := List.getElem_mem hi
        exact (Set.Finite.mem_toFinset hf).1 (Finset.mem_toList.1 hm)
      · rw [List.getD_eq_default _ _ (by omega)]; exact hs
  have hq0 : q 0 = af s := by simp [q, l]
  have hne : ∀ t ∈ T0, t ≠ 0 := fun t ht h0 => (haf t ht).2.2.1 (by rw [h0, zero_div])
  refine ⟨q, l.length, fun i => (haf _ (hl i)).1, ?_⟩
  unfold normalizedBlowupChart
  congr 1
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    rintro x (hx | ⟨t, ht, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl hx)
    · have htm : t ∈ tl := by rw [htl]; simpa using ht
      obtain ⟨i, hi, hti⟩ := List.getElem_of_mem htm
      have hgi : l.getD (i + 1) s = t := by
        show tl.getD i s = t
        rw [List.getD_eq_getElem _ _ hi, hti]
      have ut := (haf t ht).2
      have us := (haf s hs).2
      have e : t / s = (t / laurentMonomial C.e (af t)) * (s / laurentMonomial C.e (af s))⁻¹ * laurentMonomial C.e (q (i + 1) - q 0) := by
        rw [laurentMonomial_sub, hq0]
        simp only [q, hgi]
        have h1 := laurentMonomial_ne_zero C.e (af t)
        have h2 := laurentMonomial_ne_zero C.e (af s)
        have h3 := hne t ht
        have h4 := hne s hs
        field_simp
      beta_reduce
      rw [e]
      refine mul_mem (mul_mem (Algebra.subset_adjoin (Or.inl ut.1)) (Algebra.subset_adjoin (Or.inl us.2.2)))
        (Algebra.subset_adjoin (Or.inr ⟨i + 1, ?_, rfl⟩))
      show i + 1 ≤ tl.length + 1
      omega
  · rw [Algebra.adjoin_le_iff]
    rintro x (hx | ⟨i, -, rfl⟩)
    · exact Algebra.subset_adjoin (Or.inl hx)
    · have ht := hl i
      set t := l.getD i s with ht'
      have ut := (haf t ht).2
      have us := (haf s hs).2
      have e : laurentMonomial C.e (q i - q 0) = (t / s) * (s / laurentMonomial C.e (af s)) * (t / laurentMonomial C.e (af t))⁻¹ := by
        rw [laurentMonomial_sub, hq0]
        have h1 := laurentMonomial_ne_zero C.e (af t)
        have h2 := laurentMonomial_ne_zero C.e (af s)
        have h3 := hne t ht
        have h4 := hne s hs
        show laurentMonomial C.e (af t) / laurentMonomial C.e (af s) = _
        field_simp
      beta_reduce
      rw [e]
      refine mul_mem (mul_mem (Algebra.subset_adjoin (Or.inr ⟨t, ht, rfl⟩))
        (Algebra.subset_adjoin (Or.inl us.1))) (Algebra.subset_adjoin (Or.inl ut.2.2))

end NormalizedBlowupCharts
end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts

end NormalizedBlowupChartAdjoin

end NormalizedBlowupChartAdjoin

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u

namespace NormalizedBlowupCharts
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem preserves_of_isLogTaylorTranslation (hTP : TaylorMapExistsUniqueAtPoint k) {π : IdealSheaf k K} {R : Subalgebra k K} (hR : IsPoint R) (c : LogCoordinates R (π R))
    (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K) (h0 : ∀ f, constantCoeff (τ f) = f)
    (hT : IsLogTaylorTranslation c 1 τ) : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.Preserves (⇑τ) (R : Set K) := by
  obtain ⟨τ', h0', hT', hk⟩ := (hTP K π R hR c).1 1
  have he : τ = τ' := (hTP K π R hR c).2 τ τ' h0 h0' (fun i => by rw [hT.1 i, hT'.1 i])
    (fun i => by rw [hT.2.1 i, hT'.2.1 i]) (fun i => by rw [hT.2.2 i, hT'.2.2 i])
  subst he
  exact hk R.one_mem

theorem isPoint_and_pullback_boundaryIdeal_of_dominates (hB : SubalgebraSpecProperties k) (hN : NormalizedBlowupProperties k) {j : ℕ} (F : TorusVarietyWithBoundary k K j) {I I' : IdealSheaf k K} {R S : Subalgebra k K}
    (hI : F.IsAdmissibleIdeal F.X I) (hI' : F.IsAdmissibleIdeal F.X I') (hR : R ∈ normalizedBlowup F.X I) (hS : S ∈ normalizedBlowup F.X I')
    (hd : Dominates S R) :
    IsPoint R ∧ IsPoint S ∧ pullback F.X F.π R ⊆ R ∧ pullback F.X F.π S ⊆ S ∧
      (∀ f ∈ pullback F.X F.π R, f ∈ pullback F.X F.π S) ∧ pullback F.X F.π S ⊆ spanIn S (pullback F.X F.π R) := by
  have hX := F.var
  have hW : IsNormalSeparatedVariety (normalizedBlowup F.X I) := (hN.var hX hI.1).1
  have hW' : IsNormalSeparatedVariety (normalizedBlowup F.X I') := (hN.var hX hI'.1).1
  have hRp := ModelProperties.isPoint_of_mem hW hR
  have hSp := ModelProperties.isPoint_of_mem hW' hS
  obtain ⟨R0, h0, d0⟩ := exists_dominates_of_mem_normalizedBlowup hR
  have dS0 := dominates_trans hd d0
  have eR := pullback_eq_spanIn_of_dominates hB hX h0 (hB.pt hRp).1 d0 F.π
  have eS := pullback_eq_spanIn_of_dominates hB hX h0 (hB.pt hSp).1 dS0 F.π
  have hsub : F.π R0 ⊆ R0 := ModelProperties.apply_subset_of_mem (ModelProperties.isOpenIn_self hX) F.idl h0
  refine ⟨hRp, hSp, ?_, ?_, ?_, ?_⟩
  · rw [eR]; exact fun f hf => Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.mem_of_mem_span_of_subset (hsub.trans d0.1) f hf
  · rw [eS]; exact fun f hf => Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.mem_of_mem_span_of_subset (hsub.trans dS0.1) f hf
  · rw [eR, eS]; exact spanIn_subset_spanIn_of_le hd.1 _
  · intro f hf
    rw [eS] at hf
    rw [eR, spanIn_spanIn_of_le hd.1]
    exact hf

theorem exists_logCoordinates_isReparametrization_of_dominates (hB : SubalgebraSpecProperties k) (hN : NormalizedBlowupProperties k) (hN2 : NormalizedBlowupUniversalProperties k) (hMo : ModelProperties k) (hMonomialDivisorEqUnitMulMonomial : MonomialDivisorEqUnitMulMonomial k) (hLogBlowupPointHasLogCoord : LogBlowupPointHasLogCoord k)
    {j : ℕ} (F : TorusVarietyWithBoundary k K j) {I I' : IdealSheaf k K} {R S : Subalgebra k K} (hI : F.IsAdmissibleIdeal F.X I)
    (hI' : F.IsAdmissibleIdeal F.X I') (hR : R ∈ normalizedBlowup F.X I) (hS : S ∈ normalizedBlowup F.X I') (hd : Dominates S R) {T : Set K}
    (hT : T ⊆ monomials (pullback F.X F.π) R) (hPullbackEqSpan : pullback F.X I' R = spanIn R T) (C : LogCoordinates R (pullback F.X F.π R)) :
    ∃ C' : LogCoordinates S (pullback F.X F.π S), ∀ τ τ', IsTaylorMap (k := k) C.e C.y C.W 1 τ →
      IsTaylorMap (k := k) C'.e C'.y C'.W 1 τ' →
      ∃ cc : (Fin C'.r ⊕ Fin C'.c ⊕ Fin C'.d) → MvPowerSeries (Fin C.r ⊕ Fin C.c ⊕ Fin C.d) K,
        IsReparametrization S cc ∧ ∀ f, τ f = subst cc (τ' f) := by
  obtain ⟨hRp, hSp, hπR, -, hπRS, hπS⟩ := isPoint_and_pullback_boundaryIdeal_of_dominates hB hN F hI hI' hR hS hd
  obtain ⟨T0, hT0, hf, s, hs, -, hsp⟩ :=
    exists_finite_mem_spec_normalizedBlowupChart hB hN hN2 hMo F hI hI' hR hS hd (fun t ht => (hT ht).1) hPullbackEqSpan
  have hmf : ∀ t ∈ T0, ∃ a, a ∈ C.Q ∧ IsUnitIn R (t / laurentMonomial C.e a) := fun t ht => by
    obtain ⟨a, ha, hu⟩ := hMonomialDivisorEqUnitMulMonomial K (pullback F.X F.π) R hRp C t (hT (hT0 ht)); exact ⟨a, ha, hu⟩
  choose! af haf using hmf
  obtain ⟨q, n, hq, he⟩ := normalizedBlowupChart_eq_normalization_adjoin C hf hs af haf
  rw [he] at hsp
  exact hLogBlowupPointHasLogCoord K (pullback F.X F.π) R S hRp hSp hπR hπRS hπS C q n hq hsp

theorem coeffSpan_eq_of_isReparametrization (hSA : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerSeriesMapProperties k) (hPowerSeriesHomExtensionLaws : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerSeriesHomExtensionLaws k) {S : Subalgebra k K} {σ σ' : Type}
    [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] (τ : K → MvPowerSeries σ' K)
    (τ' : K → MvPowerSeries σ K) (cc : σ → MvPowerSeries σ' K) (hcc : IsReparametrization S cc)
    (hf : ∀ f, τ f = subst cc (τ' f)) (X : Set K) : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.coeffSpan S τ X = Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.coeffSpan S τ' X := by
  obtain ⟨h, hu⟩ := hcc.2
  obtain ⟨c', hc', hinv⟩ := hPowerSeriesHomExtensionLaws.inv cc h.symm hcc.1 hu
  refine Set.Subset.antisymm (hSA.coeffSpan_subst_subset hcc.1 hf) (hSA.coeffSpan_subst_subset hc' fun f => ?_)
  rw [hf, hinv]

theorem coeffSpan_subset {R : Subalgebra k K} {σ : Type} (τ : K → MvPowerSeries σ K) (hk : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.Preserves τ (R : Set K))
    {A : Set K} (hA : A ⊆ R) : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.coeffSpan R τ A ⊆ R := by
  intro g hg
  refine Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.mem_of_mem_span_of_subset ?_ g hg
  rintro x ⟨f, hf, d, rfl⟩
  exact hk f (hA hf) d

end NormalizedBlowupCharts

open Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.NormalizedBlowupCharts in
theorem logBlowupPreservesLogRegular (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] (hB : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.SubalgebraSpecProperties k) (hG2 : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.GradedSubalgebraProperties k)
    (hN : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizedBlowupProperties k) (hN2 : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizedBlowupUniversalProperties k) (hMo : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ModelProperties k) (hPt : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ValuativePointProperties k)
    (hGC : LogChartOnBasicOpen k) (hCG : LogChartPointHasLogCoord k) (hCS : LogChartSaturatedBaseChange k) (hLogChartTaylorExistsUnique : LogChartTaylorMapExistsUnique k) (hTP : TaylorMapExistsUniqueAtPoint k)
    (hMonomialDivisorEqUnitMulMonomial : MonomialDivisorEqUnitMulMonomial k) (hMonomialsMemMono : MonomialsMemMono k) (hTaylorMapPreservesMonomialDivisors : TaylorMapPreservesMonomialDivisors k) (hSA : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerSeriesMapProperties k) (hPowerSeriesHomExtensionLaws : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerSeriesHomExtensionLaws k)
    (hGs : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.GaussNormProperties k) (hLogBlowupPointHasLogCoord : LogBlowupPointHasLogCoord k) (hTC : TaylorMapsDifferByReparam k) : Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.LogBlowupPreservesLogRegular k := by
  intro K _ _ j F I I' R S hI hI' hR hS hd hgood hmono
  obtain ⟨T, hT, hPullbackEqSpan⟩ := hmono
  obtain ⟨hRp, hSp, -, hπS', -, -⟩ := isPoint_and_pullback_boundaryIdeal_of_dominates hB hN F hI hI' hR hS hd
  have hkey := exists_logCoordinates_isReparametrization_of_dominates hB hN hN2 hMo hMonomialDivisorEqUnitMulMonomial hLogBlowupPointHasLogCoord F hI hI' hR hS hd hT hPullbackEqSpan
  have tr : ∀ (C : LogCoordinates R (pullback F.X F.π R)) (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin C.r ⊕ Fin C.c ⊕ Fin C.d) K),
      (∀ f, constantCoeff (τ f) = f) → IsLogTaylorTranslation C 1 τ →
      ∃ (C' : LogCoordinates S (pullback F.X F.π S)) (τ' : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin C'.r ⊕ Fin C'.c ⊕ Fin C'.d) K),
        (∀ f, constantCoeff (τ' f) = f) ∧ IsLogTaylorTranslation C' 1 τ' ∧ Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.Preserves (⇑τ') (S : Set K) ∧
        ∀ X, Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.coeffSpan S (⇑τ) X = Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.coeffSpan S (⇑τ') X := by
    intro C τ h0 hT0
    obtain ⟨C', hC'⟩ := hkey C
    obtain ⟨τ', h0', hT', -⟩ := (hTP K (pullback F.X F.π) S hSp C').1 1
    obtain ⟨cc, hcc, hf⟩ := hC' τ τ' ⟨h0, hT0⟩ ⟨h0', hT'⟩
    exact ⟨C', τ', h0', hT', preserves_of_isLogTaylorTranslation hTP hSp C' τ' h0' hT', coeffSpan_eq_of_isReparametrization hSA hPowerSeriesHomExtensionLaws (⇑τ) (⇑τ') cc hcc hf⟩
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨C⟩ := hgood
    obtain ⟨τ, h0, hT0, -⟩ := (hTP K (pullback F.X F.π) R hRp C).1 1
    obtain ⟨C', -⟩ := tr C τ h0 hT0
    exact ⟨C'⟩
  · intro A B hA hM
    obtain ⟨C, τ, h0, hT0, hBe⟩ := hM
    have hBe' : B = Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.coeffSpan R (⇑τ) A := hBe
    obtain ⟨C', τ', h0', hT', hk', hDD⟩ := tr C τ h0 hT0
    refine ⟨C', τ', h0', hT', ?_⟩
    show spanIn S B = Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.coeffSpan S (⇑τ') (spanIn S A)
    rw [(hSA.coeffSpan_spanIn τ' hk' le_rfl).1, ← hDD, hBe']
    exact spanIn_spanIn_of_le hd.1 _
  · intro w _ hwS A hA t ht
    have hwR : w.HasCenterOn R := Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.hasCenter_of_dominates hwS hd
    have nS := hGs.isNonarchimedeanMulSeminorm_of_hasCenter hwS
    have nR := hGs.isNonarchimedeanMulSeminorm_of_hasCenter hwR
    have hAS : spanIn S A ⊆ S := fun f hf => Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates.mem_of_mem_span_of_subset (hA.trans hd.1) f hf
    constructor
    · rintro ⟨C, τ, h0, hT0, hbd⟩
      obtain ⟨C', τ', h0', hT', hk', hDD⟩ := tr C τ h0 hT0
      have hk := preserves_of_isLogTaylorTranslation hTP hRp C τ h0 hT0
      have hR' := (hGs.gaussNorm_le_iff_coeffSpan_le (⇑τ) nR hk hA ht).1 hbd
      refine ⟨C', τ', h0', hT', (hGs.gaussNorm_le_iff_coeffSpan_le (⇑τ') nS hk' hAS ht).2 ?_⟩
      intro g hg
      rw [(hSA.coeffSpan_spanIn τ' hk' le_rfl).1, ← hDD] at hg
      have hg' : g ∈ spanIn S (Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.coeffSpan R (⇑τ) A) := by
        rw [show spanIn S (Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.coeffSpan R (⇑τ) A) = Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.coeffSpan S (⇑τ) A from spanIn_spanIn_of_le hd.1 _]; exact hg
      exact (hGs.span_le nS ((coeffSpan_subset (⇑τ) hk hA).trans hd.1) ht hR').1 g hg'
    · rintro ⟨C2, τ2, h02, hT2, hbd⟩
      obtain ⟨C⟩ := hgood
      obtain ⟨τ, h0, hT0, -⟩ := (hTP K (pullback F.X F.π) R hRp C).1 1
      obtain ⟨C', τ', h0', hT', -, hDD⟩ := tr C τ h0 hT0
      have hk := preserves_of_isLogTaylorTranslation hTP hRp C τ h0 hT0
      have hk2 := preserves_of_isLogTaylorTranslation hTP hSp C2 τ2 h02 hT2
      obtain ⟨cc, hcc, hf⟩ := hTC K (pullback F.X F.π) S hSp hπS' C' C2 τ' τ2 ⟨h0', hT'⟩ ⟨h02, hT2⟩
      have h2 := (hGs.gaussNorm_le_iff_coeffSpan_le (⇑τ2) nS hk2 hAS ht).1 hbd
      refine ⟨C, τ, h0, hT0, (hGs.gaussNorm_le_iff_coeffSpan_le (⇑τ) nR hk hA ht).2 ?_⟩
      intro g hg
      apply h2
      have g1 : g ∈ Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.coeffSpan S (⇑τ) A := spanIn_subset_spanIn_of_le hd.1 _ hg
      rw [hDD] at g1
      exact hSA.coeffSpan_mono Submodule.subset_span (hSA.coeffSpan_subst_subset hcc.1 hf g1)

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
