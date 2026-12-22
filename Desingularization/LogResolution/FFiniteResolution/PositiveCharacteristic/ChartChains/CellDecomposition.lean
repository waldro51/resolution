module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.LocalHypothesesAndConclusions
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.BallTranslation
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ChartChains.CellDecompositionConditions

@[expose] public section

section LogRefinement

section UniqueGaussExtension

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ExistsCellDecomposition
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k]

theorem isFractionSubalgebra_of_mem {K : Type u} [Field K] [Algebra k K] (hV : BirationalSubalgebras.VarietyProperties k) (hB : BirationalSubalgebras.SubalgebraSpecProperties k)
    {W : BirationalSpace k K} {R : Subalgebra k K} (hW : IsNormalSeparatedVariety W) (hR : R ∈ W) : IsFractionSubalgebra R := by
  obtain ⟨A, hA, hRA, -⟩ := hV.pt hW hR
  have hloc := (hB.spec_iff.1 hRA).2
  intro x
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hA.2.1 x
  exact ⟨a, hloc.1 ha, b, hloc.1 hb, hb0, rfl⟩

section
variable {A₀ Ac : LocalizedFrame k} {ι : Type} [Fintype ι] {ic : A₀.K →ₐ[k] Ac.K} {μ : ι → Ac.K} {η : A₀.Point}

theorem isPureTranscendentalBy_of_isCube {N : ι → ℕ} (h : IsCube A₀ Ac ic μ N) : IsPureTranscendentalBy ic μ := ⟨h.indep, h.gen⟩

theorem exists_unique_isGaussExtension (hG : GaussExtensionProperties k) (hV : BirationalSubalgebras.VarietyProperties k) (hB : BirationalSubalgebras.SubalgebraSpecProperties k) {N : ι → ℕ} (hc : IsCube A₀ Ac ic μ N)
    (hη : η ∈ A₀.F.tube A₀.space) :
    ∃ ζ : (ι → ℝ) → Ac.Point, ∀ c : ι → ℝ, (∀ a, 0 < c a) → IsGaussExtension ic μ c η (ζ c) ∧
      ∀ ζ', IsGaussExtension ic μ c η ζ' → ζ' = ζ c := by
  have hfr : IsFractionSubalgebra η.R := isFractionSubalgebra_of_mem hV hB A₀.F.var hη.1
  have ex := fun (c : ι → ℝ) (h : ∀ a, 0 < c a) => hG.ex ic μ c η (isPureTranscendentalBy_of_isCube hc) hfr h
  classical
  refine ⟨fun c => if h : ∀ a, 0 < c a then (ex c h).exists.choose
    else (ex (fun _ => 1) (fun _ => one_pos)).exists.choose, fun c hc => ?_⟩
  simp only [dif_pos hc]
  exact ⟨(ex c hc).exists.choose_spec, fun ζ' h' => (ex c hc).unique h' (ex c hc).exists.choose_spec⟩

end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ExistsCellDecomposition

end UniqueGaussExtension

section IdealNormBound

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ExistsCellDecomposition
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k]

section
variable {K : Type u} [Field K] [Algebra k K]

theorem seminormPoint_toFun_zero (w : SeminormPoint k K) : w.v 0 = 0 := (w.supp 0 w.R.zero_mem).2 (fun h => h.2.1 rfl)

theorem toFun_le_of_mem_spanIn_of_hasCenter (w : SeminormPoint k K) {R : Subalgebra k K} (hc : w.HasCenterOn R) {S : Set K} (hS : S ⊆ R) {t : ℝ}
    (ht : 0 ≤ t) (hv : ∀ s ∈ S, w.v s ≤ t) : ∀ f ∈ spanIn R S, f ∈ R ∧ w.v f ≤ t := by
  intro f hf
  have hf' : f ∈ Submodule.span R S := hf
  clear hf
  induction hf' using Submodule.span_induction with
  | mem x hx => exact ⟨hS hx, hv x hx⟩
  | zero => exact ⟨R.zero_mem, by rw [seminormPoint_toFun_zero]; exact ht⟩
  | add x y _ _ hx hy =>
    exact ⟨R.add_mem hx.1 hy.1, (w.add _ (hc.1 hx.1) _ (hc.1 hy.1)).trans (max_le hx.2 hy.2)⟩
  | smul a x _ hx =>
    have e : a • x = (a : K) * x := rfl
    rw [e]
    refine ⟨R.mul_mem a.2 hx.1, ?_⟩
    rw [w.mul _ (hc.1 a.2) _ (hc.1 hx.1)]
    exact (mul_le_of_le_one_left (w.nonneg _) (hc.2 _ a.2).1).trans hx.2

theorem pullback_mono {W : BirationalSpace k K} {J J' : IdealSheaf k K} (h : ∀ R ∈ W, J R ⊆ J' R) (R' : Subalgebra k K) :
    pullback W J R' ⊆ pullback W J' R' := by
  unfold pullback spanIn
  exact Submodule.span_mono fun f ⟨R, hR, hd, hf⟩ => ⟨R, hR, hd, h R hR hf⟩

theorem exists_isBoundedOnPolydisc_of_isGaussPoint (hGaussBoundRules : GaussBoundRules k) (hCh : ChainProperties k) (hSA : PowerSeriesMapProperties k) {j : ℕ} {F : TorusVarietyWithBoundary k K j} {V : BirationalSpace k K}
    (c : PresentationChain F V) (hvar : IsNormalSeparatedVariety V) (hinv : F.G.IsCoveredByGradedCharts V) {w η : SeminormPoint k K} (h : c.IsGaussPoint w η) :
    ∃ R ∈ V, w.HasCenterOn R ∧ R ≤ η.R ∧ η.R ∈ V ∧ ∃ l, c.IsPresentationWordAt R l ∧ Preserves (wordExpansion l).τ R ∧
      ∀ f ∈ R, IsBoundedOnPolydisc w (fun _ => 1) ((wordExpansion l).τ f) (η.v f) := by
  obtain ⟨R, hR, hcen, hle, hηR, l, hl, heq⟩ := h
  have hkeep : Preserves (wordExpansion l).τ R := hSA.word_keeps l R.zero_mem
    (fun p hp => (hCh.mapsCoeffsInto_of_isMember c hvar hinv hR ((hCh.word_ok c hR hl).1 p hp)).1)
  refine ⟨R, hR, hcen, hle, hηR, l, hl, hkeep, fun f hf => ?_⟩
  have b1 := hGaussBoundRules.keeps hcen (fun _ => ⟨zero_le_one, le_rfl⟩) (hkeep f hf)
  exact (hGaussBoundRules.gauss_iff b1).1 (le_of_eq (heq f hf).symm)

theorem idealNorm_le_of_eq_coeffSpan (hGaussBoundRules : GaussBoundRules k) (hPt : ValuativePointProperties k) (hV : BirationalSubalgebras.VarietyProperties k) (hB : BirationalSubalgebras.SubalgebraSpecProperties k) {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X)
    {w : SeminormPoint k K} {J Jst : IdealSheaf k K} (hJ : IsCoherentIdeal X J) (hJst : IsCoherentIdeal X Jst) {R : Subalgebra k K} (hR : R ∈ X)
    (hc : w.HasCenterOn R) {σ : Type} (τ : K → MvPowerSeries σ K) (hkeep : Preserves τ R)
    (hbd : ∀ f ∈ R, IsBoundedOnPolydisc w (fun _ => 1) (τ f) (w.v f)) (hst : Jst R = coeffSpan R τ (J R)) :
    idealNorm X Jst w ≤ idealNorm X J w := by
  obtain ⟨A, hA, hRA, hAX⟩ := hV.pt hX hR
  have hAR : A ≤ R := (hB.spec_iff.1 hRA).2.1
  obtain ⟨S, hSf, hSA, ⟨s0, hs0, -⟩, hSeq⟩ := hJ A hA hAX
  obtain ⟨T, hTf, hTA, ⟨t0, ht0, -⟩, hTeq⟩ := hJst A hA hAX
  have hJR := hSeq R hRA
  have hJstR := hTeq R hRA
  have n1 := hPt.norm hX hR hc hSf ⟨s0, hs0⟩ (hSA.trans hAR) hJR
  have n2 := hPt.norm (J := Jst) hX hR hc hTf ⟨t0, ht0⟩ (hTA.trans hAR) hJstR
  obtain ⟨g, hgT, hg⟩ := n2.1
  have hJsubR : J R ⊆ R := by
    rw [hJR]; intro f hf; exact (toFun_le_of_mem_spanIn_of_hasCenter w hc (hSA.trans hAR) (le_refl (1:ℝ) |>.trans' zero_le_one)
      (fun s hs => (hc.2 s (hAR (hSA hs))).1) f hf).1
  have h0 : 0 ≤ idealNorm X J w := by
    have := n1.2 0 (by rw [hJR]; exact (Submodule.span R S).zero_mem)
    rwa [seminormPoint_toFun_zero] at this
  have hgJ : g ∈ Jst R := by rw [hJstR]; exact Submodule.subset_span hgT
  rw [hst] at hgJ
  rw [hg]
  refine (toFun_le_of_mem_spanIn_of_hasCenter w hc ?_ h0 ?_ g hgJ).2
  · rintro _ ⟨f, hf, d, rfl⟩; exact hkeep f (hJsubR hf) d
  · rintro _ ⟨f, hf, d, rfl⟩
    have := (hbd f (hJsubR hf)).2 d
    rw [hGaussBoundRules.rp_const, one_pow, mul_one] at this
    exact this.trans (n1.2 f hf)

end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ExistsCellDecomposition

end IdealNormBound

section UniformRadius

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ExistsCellDecomposition
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k]

section
variable {K : Type u} [Field K] [Algebra k K]

theorem exists_logCoordinates_isTaylor_of_isLogRegularAtCenter (hV : BirationalSubalgebras.VarietyProperties k) (hN : BirationalSubalgebras.NormalizedBlowupProperties k) (hTP : LogCharts.TaylorMapExistsUniqueAtPoint k) {j : ℕ} {F : TorusVarietyWithBoundary k K j}
    {s : IdealSheaf k K} (hs : F.IsAdmissibleIdeal F.X s) {w : SeminormPoint k K} (hg : IsLogRegularAtCenter F s w) :
    ∃ R, IsCenterOnBlowup F s w R ∧ IsPoint R ∧ ∃ (c : LogCoordinates R (pullback F.X F.π R))
      (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K),
      (∀ f, constantCoeff (τ f) = f) ∧ IsLogTaylorTranslation c 1 τ := by
  obtain ⟨R, hCn, ⟨c⟩⟩ := hg
  obtain ⟨A, hA, hRA, -⟩ := hV.pt (hN.var F.var hs.1).1 hCn.1
  obtain ⟨τ, h0, hT, -⟩ := (hTP K (pullback F.X F.π) R ⟨A, hA, hRA⟩ c).1 1
  exact ⟨R, hCn, ⟨A, hA, hRA⟩, c, τ, h0, hT⟩

theorem maxDerivNorm_le_and_ballSup_le_of_subset (hT : DerivNormAndBallSupViaTaylor k) (hV : BirationalSubalgebras.VarietyProperties k) (hN : BirationalSubalgebras.NormalizedBlowupProperties k) (hTP : LogCharts.TaylorMapExistsUniqueAtPoint k) {j : ℕ} {F : TorusVarietyWithBoundary k K j}
    {s J J' : IdealSheaf k K} (hs : F.IsAdmissibleIdeal F.X s) (hJ : F.IsAdmissibleIdeal F.X J) (hJ' : F.IsAdmissibleIdeal F.X J')
    (hsub : ∀ R ∈ F.X, J R ⊆ J' R) {w : SeminormPoint k K} (hw : w ∈ F.tube F.X) (hg : IsLogRegularAtCenter F s w) :
    (∀ n, maxDerivNorm F s J n w ≤ maxDerivNorm F s J' n w) ∧ ∀ r, 0 ≤ r → r ≤ 1 → ballSup F s J r w ≤ ballSup F s J' r w := by
  obtain ⟨R, hCn, -, c, τ, h0, hTy⟩ := exists_logCoordinates_isTaylor_of_isLogRegularAtCenter hV hN hTP hs hg
  have t1 := hT K j F s J hs hJ w hw R hCn c τ h0 hTy
  have t2 := hT K j F s J' hs hJ' w hw R hCn c τ h0 hTy
  refine ⟨fun n => ?_, fun r h0 h1 => ?_⟩
  · obtain ⟨f, hf, d, hd, he⟩ := (t1.1 n).2
    rw [← he]
    exact (t2.1 n).1 f (pullback_mono hsub R hf) d hd
  · obtain ⟨f, hf, d, he⟩ := ((t1.2 r h0 h1).2)
    rw [← he]
    exact (t2.2 r h0 h1).1 f (pullback_mono hsub R hf) d

end

theorem exists_uniform_radius_of_isCompact {X : Type*} [TopologicalSpace X] {Q : Set X} (hQ : IsCompact Q) (P : X → ℝ → Prop)
    (hmono : ∀ x ∈ Q, ∀ ρ ρ', P x ρ → ρ ≤ ρ' → ρ' < 1 → P x ρ')
    (hloc : ∀ x0 ∈ Q, ∃ ρ, ρ < 1 ∧ ∃ U ∈ nhds x0, ∀ x ∈ U ∩ Q, P x ρ) :
    ∃ m, 0 < m ∧ m < 1 ∧ ∀ x ∈ Q, P x m := by
  choose ρ hρ U hU hP using hloc
  obtain ⟨t, ht⟩ := hQ.elim_nhds_subcover' U hU
  classical
  let m : ℝ := t.fold max (1/2) fun x => ρ x.1 x.2
  have hm1 : m < 1 := by
    show t.fold max (1/2) (fun x => ρ x.1 x.2) < 1
    rw [Finset.fold_max_lt]
    exact ⟨by norm_num, fun x _ => hρ x.1 x.2⟩
  have hm0 : 0 < m := by
    have : (1/2 : ℝ) ≤ m := by
      show (1/2 : ℝ) ≤ t.fold max (1/2) (fun x => ρ x.1 x.2)
      rw [Finset.le_fold_max]
      exact Or.inl le_rfl
    linarith
  refine ⟨m, hm0, hm1, fun x hx => ?_⟩
  have := ht hx
  simp only [Set.mem_iUnion] at this
  obtain ⟨y, hy, hxy⟩ := this
  have hle : ρ y.1 y.2 ≤ m := by
    show ρ y.1 y.2 ≤ t.fold max (1/2) (fun x => ρ x.1 x.2)
    rw [Finset.le_fold_max]
    exact Or.inr ⟨y, hy, le_rfl⟩
  exact hmono x hx _ _ (hP y.1 y.2 x ⟨hxy, hx⟩) hle hm1

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ExistsCellDecomposition

end UniformRadius

section IdealNormBallSup

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ExistsCellDecomposition
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem exists_invariant_ideal_eq_coeffSpan (hStab : StabilityProperties k) (A : LocalizedFrame k) {J : IdealSheaf k A.K} (hJ : A.F.IsAdmissibleIdeal A.space J) :
    ∃ Jst, A.IsStable Jst ∧ IsStrictlyStable A.c A.space Jst ∧
      ∀ R ∈ A.space, J R ⊆ Jst R ∧ ∀ l, A.c.IsPresentationWordAt R l → Jst R = coeffSpan R (wordExpansion l).τ (J R) := by
  obtain ⟨Jst, hS, hsub, -⟩ := hStab.stab A.c A.F.var A.F.inv hJ.1
  have hinv := ((hStab.sinv A.c A.F.var A.F.inv).1 hS).1
  refine ⟨Jst, ⟨⟨hinv.1, hinv.2.1, ?_⟩, hinv.2.2⟩, hS, hsub⟩
  intro R hR f hf
  obtain ⟨hfR, n, hn⟩ := hJ.2.2 R hR hf
  refine ⟨hfR, n, ?_⟩
  have hn' : f ^ n ∈ Submodule.span R (J R) := hn
  exact Submodule.span_mono (hsub R hR).1 hn'

theorem exists_local_radius_idealNorm_lt_ballSup (hC : OrderCalculus k) (hV : BirationalSubalgebras.VarietyProperties k) (hN : BirationalSubalgebras.NormalizedBlowupProperties k) (hTP : LogCharts.TaylorMapExistsUniqueAtPoint k) (hPt : ValuativePointProperties k)
    (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (hGaussBoundRules : GaussBoundRules k) (hCh : ChainProperties k) (hSA : PowerSeriesMapProperties k) (hStab : StabilityProperties k) (hDE : BallFamilies.ExistsIdealOfDerivativeNorm k)
    {ι : Type} {A : LocalizedFrame k} {Ξ : IdealSheaf k A.K} (hΞ : A.IsStable Ξ) {S Q : Set (ι → ℝ)} (hQS : Q ⊆ S)
    (ζ : (ι → ℝ) → A.Point) (hcont : ∀ J, IsCoherentIdeal A.space J → ContinuousOn (fun c => A.idealNorm J (ζ c)) S)
    (hgd : ∀ r ∈ Q, IsLogRegularAtCenter A.F Ξ (ζ r)) (hG : ∀ r ∈ Q, IsGaussPoint A (ζ r))
    (hns : ∀ r ∈ Q, ¬ IsInvariantUnderUnitBall A Ξ (ζ r)) :
    ∀ r0 ∈ Q, ∃ ρ, ρ < 1 ∧ ∃ U ∈ nhds r0, ∀ r ∈ U ∩ Q,
      0 ≤ ρ ∧ ∃ J, A.F.IsAdmissibleIdeal A.space J ∧ A.idealNorm J (ζ r) < ballSup A.F Ξ J ρ (ζ r) := by
  intro r0 hr0
  have tb0 := (hG r0 hr0).1
  have hΞq : A.F.IsAdmissibleIdeal A.space Ξ := hΞ.1
  have hnot := hns r0 hr0
  unfold IsInvariantUnderUnitBall at hnot
  have hex : ∃ J, A.F.IsAdmissibleIdeal A.space J ∧ ¬ A.IsDominatedAt Ξ J (ζ r0) := by
    by_contra hc; push Not at hc; exact hnot ⟨hgd r0 hr0, hc⟩
  obtain ⟨J, hJ, hnJ⟩ := hex
  have num0 := hC.num A.K A.j A.F Ξ J hΞq hJ (ζ r0) tb0
  have hlt1 : A.idealNorm J (ζ r0) < ballSup A.F Ξ J 1 (ζ r0) := by
    by_contra hc; push Not at hc; exact hnJ (num0.1.2 ⟨hgd r0 hr0, hc⟩)
  obtain ⟨-, -, -, -, -, -, hrad, -, hsup, -⟩ := num0.2 (hgd r0 hr0)
  have hρ : ∃ ρ, 0 ≤ ρ ∧ ρ < 1 ∧ A.idealNorm J (ζ r0) < ballSup A.F Ξ J ρ (ζ r0) := by
    by_contra hc; push Not at hc
    exact absurd (hsup _ fun r h0 h1 => hc r h0 h1) (not_le.2 hlt1)
  obtain ⟨ρ, hρ0, hρ1, hρlt⟩ := hρ
  obtain ⟨n, hn⟩ := (hrad ρ hρ0 hρ1.le).2
  obtain ⟨Jst, hSt, hSI, hsub⟩ := exists_invariant_ideal_eq_coeffSpan hStab A hJ
  have hJstq : A.F.IsAdmissibleIdeal A.space Jst := hSt.1
  obtain ⟨D, d, hD, hDeq⟩ := hDE A Ξ Jst n hΞ hSt hSI
  obtain ⟨R, hR, hcen, -, -, l, hl, hkeep, hbd⟩ := exists_isBoundedOnPolydisc_of_isGaussPoint hGaussBoundRules hCh hSA A.c A.F.var A.F.inv (hG r0 hr0).2
  have hnm : A.idealNorm Jst (ζ r0) ≤ A.idealNorm J (ζ r0) :=
    idealNorm_le_of_eq_coeffSpan hGaussBoundRules hPt hV hB A.F.var hJ.1 hJstq.1 hR hcen _ hkeep hbd ((hsub R hR).2 l hl)
  have hdn : maxDerivNorm A.F Ξ J n (ζ r0) ≤ maxDerivNorm A.F Ξ Jst n (ζ r0) :=
    (maxDerivNorm_le_and_ballSup_le_of_subset hC.taylor hV hN hTP hΞq hJ hJstq (fun R hR => (hsub R hR).1) tb0 (hgd r0 hr0)).1 n
  have hposΞ : ∀ r ∈ Q, 0 < A.idealNorm Ξ (ζ r) := fun r hr =>
    ((hC.num A.K A.j A.F Ξ Ξ hΞq hΞq (ζ r) (hG r hr).1).2 (hgd r hr)).2.1
  let g : (ι → ℝ) → ℝ := fun r => A.idealNorm D (ζ r) / A.idealNorm Ξ (ζ r) ^ d * ρ ^ n - A.idealNorm Jst (ζ r)
  have hgc : ContinuousOn g Q := by
    have c1 := (hcont D hD.1.1).mono hQS
    have c2 := (hcont Ξ hΞq.1).mono hQS
    have c3 := (hcont Jst hJstq.1).mono hQS
    exact ((c1.div (c2.pow d) (fun r hr => pow_ne_zero _ (hposΞ r hr).ne')).mul continuousOn_const).sub c3
  have hdn_eq : ∀ r ∈ Q, maxDerivNorm A.F Ξ Jst n (ζ r) = A.idealNorm D (ζ r) / A.idealNorm Ξ (ζ r) ^ d := by
    intro r hr
    have e := hDeq (ζ r) (hG r hr).1 (hgd r hr)
    rw [e, mul_div_cancel_left₀ _ (pow_ne_zero _ (hposΞ r hr).ne')]
  have hg0 : 0 < g r0 := by
    show 0 < A.idealNorm D (ζ r0) / A.idealNorm Ξ (ζ r0) ^ d * ρ ^ n - A.idealNorm Jst (ζ r0)
    rw [← hdn_eq r0 hr0]
    have : maxDerivNorm A.F Ξ J n (ζ r0) * ρ ^ n ≤ maxDerivNorm A.F Ξ Jst n (ζ r0) * ρ ^ n :=
      mul_le_mul_of_nonneg_right hdn (pow_nonneg hρ0 n)
    linarith
  have hev : ∀ᶠ r in nhdsWithin r0 Q, 0 < g r := (hgc r0 hr0).eventually (lt_mem_nhds hg0)
  obtain ⟨U, hU, hUQ⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hev
  refine ⟨ρ, hρ1, U, hU, fun r hr => ⟨hρ0, Jst, hJstq, ?_⟩⟩
  have hgr : 0 < g r := hUQ hr
  have hrQ := hr.2
  have num := hC.num A.K A.j A.F Ξ Jst hΞq hJstq (ζ r) (hG r hrQ).1
  have h1 := ((num.2 (hgd r hrQ)).2.2.2.2.2.2.1 ρ hρ0 hρ1.le).1 n
  rw [hdn_eq r hrQ] at h1
  have : 0 < A.idealNorm D (ζ r) / A.idealNorm Ξ (ζ r) ^ d * ρ ^ n - A.idealNorm Jst (ζ r) := hgr
  linarith

theorem exists_uniform_radius_idealNorm_lt_ballSup (hC : OrderCalculus k) (hV : BirationalSubalgebras.VarietyProperties k) (hN : BirationalSubalgebras.NormalizedBlowupProperties k) (hTP : LogCharts.TaylorMapExistsUniqueAtPoint k) (hPt : ValuativePointProperties k)
    (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (hGaussBoundRules : GaussBoundRules k) (hCh : ChainProperties k) (hSA : PowerSeriesMapProperties k) (hStab : StabilityProperties k) (hDE : BallFamilies.ExistsIdealOfDerivativeNorm k)
    {ι : Type} {A : LocalizedFrame k} {Ξ : IdealSheaf k A.K} (hΞ : A.IsStable Ξ) {S Q : Set (ι → ℝ)} (hQ : IsCompact Q) (hQS : Q ⊆ S)
    (ζ : (ι → ℝ) → A.Point) (hcont : ∀ J, IsCoherentIdeal A.space J → ContinuousOn (fun c => A.idealNorm J (ζ c)) S)
    (hgd : ∀ r ∈ Q, IsLogRegularAtCenter A.F Ξ (ζ r)) (hG : ∀ r ∈ Q, IsGaussPoint A (ζ r))
    (hns : ∀ r ∈ Q, ¬ IsInvariantUnderUnitBall A Ξ (ζ r)) :
    ∃ m, 0 < m ∧ m < 1 ∧ ∀ r ∈ Q, ∃ J, A.F.IsAdmissibleIdeal A.space J ∧ A.idealNorm J (ζ r) < ballSup A.F Ξ J m (ζ r) := by
  have hloc := exists_local_radius_idealNorm_lt_ballSup hC hV hN hTP hPt hB hGaussBoundRules hCh hSA hStab hDE hΞ hQS ζ hcont hgd hG hns
  have hmono : ∀ r ∈ Q, ∀ ρ ρ', (0 ≤ ρ ∧ ∃ J, A.F.IsAdmissibleIdeal A.space J ∧ A.idealNorm J (ζ r) < ballSup A.F Ξ J ρ (ζ r)) → ρ ≤ ρ' →
      ρ' < 1 → (0 ≤ ρ' ∧ ∃ J, A.F.IsAdmissibleIdeal A.space J ∧ A.idealNorm J (ζ r) < ballSup A.F Ξ J ρ' (ζ r)) := by
    rintro r hr ρ ρ' ⟨h0, J, hJ, hlt⟩ hle hlt1
    refine ⟨h0.trans hle, J, hJ, lt_of_lt_of_le hlt ?_⟩
    have num := hC.num A.K A.j A.F Ξ J hΞ.1 hJ (ζ r) (hG r hr).1
    exact (num.2 (hgd r hr)).2.2.2.2.2.2.2.1 ρ ρ' h0 hle hlt1.le
  obtain ⟨m, hm0, hm1, hP⟩ := exists_uniform_radius_of_isCompact hQ
    (fun r ρ => 0 ≤ ρ ∧ ∃ J, A.F.IsAdmissibleIdeal A.space J ∧ A.idealNorm J (ζ r) < ballSup A.F Ξ J ρ (ζ r)) hmono hloc
  exact ⟨m, hm0, hm1, fun r hr => (hP r hr).2⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ExistsCellDecomposition

end IdealNormBallSup

section LogRefinement

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ExistsCellDecomposition
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k]

section
variable {K : Type u} [Field K] [Algebra k K]

theorem hasCenter_of_dominates {w : SeminormPoint k K} {R S : Subalgebra k K} (hS : w.HasCenterOn S) (hd : Dominates S R) : w.HasCenterOn R := by
  refine ⟨hd.1.trans hS.1, fun f hf => ⟨(hS.2 f (hd.1 hf)).1, ?_⟩⟩
  rw [(hS.2 f (hd.1 hf)).2]
  constructor
  · intro h hu
    exact h ⟨hd.1 hu.1, hu.2.1, hd.1 hu.2.2⟩
  · intro h
    exact (hd.2 ⟨hf, h⟩).2

def CenteredCells.ofHasCenterOn {η η' : SeminormPoint k K} (C : LogRegularLocalRing η) (h : η'.HasCenterOn C.R) : LogRegularLocalRing η' :=
  { C with cen := h }

end

variable [Desingularization.LogResolution.FFiniteCharPos k]

theorem exists_isLogRefinement_ballSup_eq (hSR : BallFamilies.StableSncRefinement k) (hC : OrderCalculus k) (hN : BirationalSubalgebras.NormalizedBlowupProperties k) (hPt : ValuativePointProperties k)
    (A : LocalizedFrame k) {Ξ : IdealSheaf k A.K} (hΞ : A.IsStable Ξ) :
    ∃ Ξ₁, A.IsStable Ξ₁ ∧ IsLogRefinement A.F Ξ Ξ₁ ∧ ∀ w ∈ A.F.tube A.space, IsLogRegularAtCenter A.F Ξ w → IsLogRegularAtCenter A.F Ξ₁ w ∧
      (∀ x, IsCenterOnBlowup A.F Ξ₁ w x → IsSimpleNormalCrossingsAt A.boundaryIdeal x) ∧
      ∀ J, A.F.IsAdmissibleIdeal A.space J → ∀ r, 0 ≤ r → r ≤ 1 → ballSup A.F Ξ₁ J r w = ballSup A.F Ξ J r w := by
  obtain ⟨Ξ₁, hS1, hOver, -, hlast⟩ := hSR A Ξ hΞ
  have hvar : IsNormalSeparatedVariety (normalizedBlowup A.space Ξ) := (hN.var A.F.var hΞ.1.1).1
  have hLR : IsLogRefinement A.F Ξ Ξ₁ := by
    intro w hw R S hR hS
    obtain ⟨R', hR', hdom⟩ := hOver S hS.1
    have hc' := hasCenter_of_dominates hS.2 hdom
    have e : R' = R := hPt.cen_uniq hvar hR' hR.1 hc' hR.2
    subst e
    exact ⟨hdom, fun hg => (hlast S hS.1 R' hR.1 hdom hg).2⟩
  refine ⟨Ξ₁, hS1, hLR, fun w hw hg => ?_⟩
  obtain ⟨R, hCn, hgood⟩ := hg
  obtain ⟨S, hS, -⟩ := hC.cn.ex hS1.1 hw
  have hLogBlowupPoint := (hLR w hw R S hCn hS).2 hgood
  have hG := hC.lb.good A.pp hΞ.1 hS1.1 hw hCn hS hgood hLogBlowupPoint
  refine ⟨⟨S, hS, hG.1⟩, fun x hx => ?_, fun J hJ r h0 h1 => (hG.2.2 J hJ).2 r h0 h1⟩
  have e : x = S := (hC.cn.ex hS1.1 hw).unique hx hS
  subst e
  exact (hlast x hx.1 R hCn.1 (hLR w hw R x hCn hx).1 hgood).1

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ExistsCellDecomposition

end LogRefinement

end LogRefinement

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ExistsCellDecomposition
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem ExistsCellDecomposition.existsCellDecomposition_of_existsHomogeneousSncChart (hL : BallAppending.CommutativeAlgebraHypotheses k) (hC : BallAppending.OrderCalculus k) (hFC : BallAppending.FamilyHypotheses k) (hGaussBoundRules : GaussBoundRules k) (hGE : GaussExtensionProperties k)
    (hNormContinuousAlongGaussPoints : NormContinuousAlongGaussPoints k) (hGC : GaussPointsOfCubes k) (hSR : BallFamilies.StableSncRefinement k) (hDE : BallFamilies.ExistsIdealOfDerivativeNorm k)
    (hHom : ExistsHomogeneousSncChart k) (hCov : FiniteNetBoundedRatios.{u}) (hWit : ExistsCoordinateNotFixingAtRadius k) : ExistsCellDecomposition k := by
  intro A₀ Ac ι _ ic μ η Ξ J₀ Q hin hns
  have cube := hin.cube
  have hηL := hin.mem
  have hηt : η ∈ A₀.F.tube A₀.space := hηL.1
  have hnmη : A₀.idealNorm A₀.F.π η = Real.exp (-1) := hηL.2
  obtain ⟨ζ, hζ⟩ := exists_unique_isGaussExtension hGE hL.var hL.base cube hηt
  have hQpos : ∀ r ∈ Q, ∀ b, 0 < r b := fun r hr b => (Real.exp_pos _).trans (hin.rng r hr b).1
  have hGQ : ∀ r ∈ Q, IsGaussExtension ic μ r η (ζ r) := fun r hr => (hζ r (hQpos r hr)).1
  have huniq : ∀ r ∈ Q, ∀ ζ', IsGaussExtension ic μ r η ζ' → ζ' = ζ r := fun r hr => (hζ r (hQpos r hr)).2
  have NC := hNormContinuousAlongGaussPoints A₀ Ac ic ι μ (fun _ => 1) cube η hηt ζ
  have hGS : ∀ c ∈ {c : ι → ℝ | ∀ a, A₀.idealNorm A₀.F.π η ^ (fun _ : ι => (1 : ℕ)) a ≤ c a ∧ c a ≤ 1},
      IsGaussExtension ic μ c η (ζ c) := by
    intro c hc
    refine (hζ c fun a => ?_).1
    have h1 := (hc a).1
    simp only [hnmη, pow_one] at h1
    exact (Real.exp_pos _).trans_le h1
  obtain ⟨hcont, hfin⟩ := NC hGS
  have hQS : Q ⊆ {c : ι → ℝ | ∀ a, A₀.idealNorm A₀.F.π η ^ (fun _ : ι => (1 : ℕ)) a ≤ c a ∧ c a ≤ 1} := by
    intro r hr a
    simp only [hnmη, pow_one]
    exact ⟨(hin.rng r hr a).1.le, (hin.rng r hr a).2.le⟩
  have hGC2 := (hGC A₀ Ac ic ι μ (fun _ => 1) cube).2
  have hIsG : ∀ r ∈ Q, IsGaussPoint Ac (ζ r) := fun r hr => (hGC2 η (ζ r) r hηt (hQS hr) (hGQ r hr)).2.1 hin.isG
  have hgd : ∀ r ∈ Q, IsLogRegularAtCenter Ac.F Ξ (ζ r) := fun r hr => hin.good r hr (ζ r) (hGQ r hr)
  have hns' : ∀ r ∈ Q, ¬ IsInvariantUnderUnitBall Ac Ξ (ζ r) := fun r hr => hns r hr (ζ r) (hGQ r hr)
  obtain ⟨m, hm0, hm1, hmJ⟩ := exists_uniform_radius_idealNorm_lt_ballSup hC hL.var hL.normalizedBlowup hL.taylorPt hL.valuation_point hL.base hGaussBoundRules hFC.chainProperties hFC.seriesExpansion_exists
    hFC.stability hDE hin.stΞ hin.cpt hQS ζ hcont hgd hIsG hns'
  obtain ⟨Ξ₁, hS1, hLR, hΞ₁⟩ := exists_isLogRefinement_ballSup_eq hSR hC hL.normalizedBlowup hL.valuation_point Ac hin.stΞ
  have hR1 : ∀ r ∈ Q, IsLogRegularAtCenter Ac.F Ξ₁ (ζ r) ∧ (∀ x, IsCenterOnBlowup Ac.F Ξ₁ (ζ r) x → IsSimpleNormalCrossingsAt Ac.boundaryIdeal x) ∧
      ∀ J, Ac.F.IsAdmissibleIdeal Ac.space J → ∀ t, 0 ≤ t → t ≤ 1 → ballSup Ac.F Ξ₁ J t (ζ r) = ballSup Ac.F Ξ J t (ζ r) :=
    fun r hr => hΞ₁ (ζ r) (hIsG r hr).1 (hgd r hr)
  classical
  let cen : (ι → ℝ) → Subalgebra k Ac.K := fun r =>
    if h : ∃ x, IsCenterOnBlowup Ac.F Ξ₁ (ζ r) x then h.choose else ⊥
  have hcen : ∀ r ∈ Q, IsCenterOnBlowup Ac.F Ξ₁ (ζ r) (cen r) := by
    intro r hr
    have h : ∃ x, IsCenterOnBlowup Ac.F Ξ₁ (ζ r) x := (hC.cn.ex hS1.1 (hIsG r hr).1).exists
    simp only [cen, dif_pos h]
    exact h.choose_spec
  have hfinC : (cen '' Q).Finite := (hfin Ξ₁ hS1.1).subset (by
    rintro _ ⟨r, hr, rfl⟩; exact ⟨r, hQS hr, hcen r hr⟩)
  have htm : ∀ x ∈ cen '' Q, ∃ (r : ι → ℝ) (_ : r ∈ Q) (C : LogRegularLocalRing (ζ r)) (e : C.CoordinateIndex → ι → ℤ), cen r = x ∧
      C.R = x ∧ radicalIn C.R (Ac.boundaryIdeal C.R) = radicalIn C.R {∏ i, C.x i} ∧
      (∀ a, ∃ g, ∃ n : ι → ℤ, C.coord a = ic g * ∏ b, μ b ^ n b) ∧
      ∀ l, if C.isLogCoord l then e l = 0 else ∃ g, C.coord l = ic g * ∏ b, μ b ^ e l b := by
    rintro x ⟨r, hr, rfl⟩
    obtain ⟨C, hCR, hrad, hhom⟩ := hHom A₀ Ac ι ic μ Ξ₁ (ζ r) (cen r) cube hS1 (hIsG r hr) (hcen r hr)
      ((hR1 r hr).2.1 _ (hcen r hr))
    choose g n hgn using hhom
    refine ⟨r, hr, C, fun l => if C.isLogCoord l then 0 else n l, rfl, hCR, hrad, fun a => ⟨g a, n a, hgn a⟩,
      fun l => ?_⟩
    by_cases h : C.isLogCoord l = true
    · simp only [h, ↓reduceIte]
    · simp only [h, ↓reduceIte]; exact ⟨g l, hgn l⟩
  choose rep hrep C0 e0 hspec using htm
  let E : Subalgebra k Ac.K → Finset (ι → ℤ) := fun x =>
    if hx : x ∈ cen '' Q then Finset.univ.image (e0 x hx) else ∅
  obtain ⟨D, hD1, hmD⟩ : ∃ D : ℝ, 1 < D ∧ m * D ^ 3 < 1 := by
    set s := (1 - m) / 8 with hs
    refine ⟨1 + s, by linarith, ?_⟩
    have hs0 : 0 < s := by linarith
    have hs1 : s ≤ 1 / 8 := by linarith
    have h2 : s * s ≤ s * (1 / 8) := mul_le_mul_of_nonneg_left hs1 hs0.le
    have h3 : s * s * s ≤ s * s * (1 / 8) := mul_le_mul_of_nonneg_left hs1 (mul_nonneg hs0.le hs0.le)
    have h1 : (1 + s) ^ 3 ≤ 1 + 4 * s := by
      have e : (1 + s) ^ 3 = 1 + 3 * s + 3 * (s * s) + s * s * s := by ring
      rw [e]; linarith
    calc m * (1 + s) ^ 3 ≤ m * (1 + 4 * s) := mul_le_mul_of_nonneg_left h1 hm0.le
      _ < 1 := by
        have h4 : 0 < (1 - m) * (1 - m / 2) := mul_pos (by linarith) (by linarith)
        rw [hs]; nlinarith
  obtain ⟨T, hTQ, hTcov⟩ := hCov ι Q (Subalgebra k Ac.K) cen E D hin.cpt hQpos hD1 hfinC
  have hmem : ∀ γ : ↥T, cen γ.1 ∈ cen '' Q := fun γ => ⟨γ.1, hTQ γ.2, rfl⟩
  have hcenC : ∀ γ : ↥T, (ζ γ.1).HasCenterOn (C0 (cen γ.1) (hmem γ)).R := fun γ => by
    rw [(hspec _ (hmem γ)).2.1]; exact (hcen γ.1 (hTQ γ.2)).2
  refine ⟨Ξ₁, ↥T, inferInstance, fun γ => γ.1, fun γ => ζ γ.1,
    fun γ => CenteredCells.ofHasCenterOn (C0 (cen γ.1) (hmem γ)) (hcenC γ), fun γ => e0 (cen γ.1) (hmem γ), D, m, hS1, hLR,
    hD1.le, hm0, hmD, fun γ => ?_, ?_⟩
  · have hγQ : γ.1 ∈ Q := hTQ γ.2
    obtain ⟨-, hCR, hrad, hhom, hexp⟩ := hspec _ (hmem γ)
    obtain ⟨J, hJ, hlt⟩ := hmJ γ.1 hγQ
    have hCn : IsCenterOnBlowup Ac.F Ξ₁ (ζ γ.1) (C0 (cen γ.1) (hmem γ)).R := by rw [hCR]; exact hcen γ.1 hγQ
    refine ⟨hγQ, hGQ γ.1 hγQ, hCn, hrad, hhom, hexp, ?_⟩
    refine hWit Ac Ξ₁ J (ζ γ.1) (CenteredCells.ofHasCenterOn (C0 (cen γ.1) (hmem γ)) (hcenC γ)) m hS1 hJ (hIsG γ.1 hγQ).1
      (hR1 γ.1 hγQ).1 hCn hrad hm0 hm1 ?_
    rw [(hR1 γ.1 hγQ).2.2 J hJ m hm0.le hm1.le]
    exact hlt
  · intro r' hr' ζ' hζ'
    have e := huniq r' hr' ζ' hζ'
    subst e
    obtain ⟨r, hrT, hcr, hrat⟩ := hTcov r' hr'
    refine ⟨⟨r, hrT⟩, ?_, fun l => hrat _ ?_⟩
    · show (ζ r').HasCenterOn (C0 (cen r) (hmem ⟨r, hrT⟩)).R
      rw [(hspec _ (hmem ⟨r, hrT⟩)).2.1, hcr]; exact (hcen r' hr').2
    · show e0 (cen r) (hmem ⟨r, hrT⟩) l ∈ E (cen r)
      simp only [E, dif_pos (hmem ⟨r, hrT⟩)]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ l)

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
