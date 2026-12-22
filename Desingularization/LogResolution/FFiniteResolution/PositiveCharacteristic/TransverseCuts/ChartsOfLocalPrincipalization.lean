module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.IrrationalLinearIndependence
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.OrderCalculus
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.LogRegularGaussCenters
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LocallyGeneratedIdeal
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.ChartsOfCubeWithIrrationalRatio

@[expose] public section

section PrincipalPullbackOnNormalizedBlowup

section DominationAndPrincipality

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.SimpleNormalCrossingsCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k : Type u} [Field k]

theorem hasCenter_of_dominates {K : Type u} [Field K] [Algebra k K] {w : SeminormPoint k K} {R R₁ : Subalgebra k K}
    (hc : w.HasCenterOn R) (hd : Dominates R R₁) : w.HasCenterOn R₁ := by
  refine ⟨hd.1.trans hc.1, fun f hf => ?_⟩
  have hfR := hd.1 hf
  refine ⟨(hc.2 f hfR).1, ?_⟩
  rw [(hc.2 f hfR).2]
  constructor
  · intro hn hu
    exact hn ⟨hd.1 hu.1, hu.2.1, hd.1 hu.2.2⟩
  · intro hn
    exact (hd.2 ⟨hf, hn⟩).2

theorem isSimpleNormalCrossingsAt_of_eq {K : Type u} [Field K] [Algebra k K] {π π' : IdealSheaf k K} {R : Subalgebra k K}
    (h : π R = π' R) (hs : IsSimpleNormalCrossingsAt π R) : IsSimpleNormalCrossingsAt π' R := by
  unfold IsSimpleNormalCrossingsAt at *
  rw [← h]
  exact hs

theorem isLogRegular_of_isSimpleNormalCrossingsAt {K : Type u} [Field K] [Algebra k K] {π : IdealSheaf k K} {R : Subalgebra k K}
    (hs : IsSimpleNormalCrossingsAt π R) : IsLogRegular π R := ⟨hs.choose⟩

theorem isOpenIn_self (hV : BirationalSubalgebras.VarietyProperties k) {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K}
    (h : IsNormalSeparatedVariety W) : IsOpenIn W W :=
  ⟨le_rfl, fun _ hR => hV.pt h hR⟩

theorem isNormalSeparatedVariety_normalizedBlowup (hN : NormalizedBlowupProperties k) (A : LocalizedFrame k) {I : IdealSheaf k A.K} (hI : A.IsStable I) : IsNormalSeparatedVariety (normalizedBlowup A.space I) :=
  (hN.var A.F.var hI.1.1).1

theorem isPrincipalAt_of_dominates (hI : IdealSheafProperties k) (hP : ValuativePointProperties k) (A : LocalizedFrame k) {I₁ Ψ : IdealSheaf k A.K} (hI₁ : IsNormalSeparatedVariety (normalizedBlowup A.space I₁))
    (hN : NormalizedBlowupProperties k) (hIΨ : A.IsStable I₁) {w : A.Point} {R R₁ : Subalgebra k A.K} (hR₁ : R₁ ∈ normalizedBlowup A.space I₁)
    (hc : w.HasCenterOn R) (hd : Dominates R R₁) (hpr : IsPrincipalAt (pullback A.space Ψ) R₁) :
    IsPrincipalAt (pullback A.space Ψ) R := by
  have hloc : BirationalSubalgebras.IsLocalSubalgebra R := hP.cen_loc hc
  have hov : BirationalSubalgebras.LiesOver (normalizedBlowup A.space I₁) A.space := (hN.var A.F.var hIΨ.1.1).2.1.1
  have e1 := hI.pull_pull (J := Ψ) A.F.var hI₁ hov hloc ⟨R₁, hR₁, hd⟩
  have e2 := hI.pull_at (J := pullback A.space Ψ) hI₁ hR₁ hloc hd
  obtain ⟨g, hg⟩ := hpr
  refine ⟨g, ?_⟩
  rw [← e1, e2, hg, Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.CoherentIdeals.spanIn_spanIn hd.1]

variable [Desingularization.LogResolution.FFiniteCharPos k]

theorem isEquivalentAt_and_exists_isCenterOnModel_isPrincipalAt (hMonomializationCalculus : MonomializationCalculus k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) (hP : ValuativePointProperties k) (A : LocalizedFrame k)
    {Z Ψ I₁ I₂ : IdealSheaf k A.K} (hZ : A.IsStable Z) (hΨ : A.IsStable Ψ) (h1 : A.IsStable I₁) (h2 : A.IsStable I₂)
    (h1e : ∀ w ∈ A.F.normalizedTube, (A.IsDominatedAt Z A.oneIdeal w → A.IsEquivalentAt I₁ Z w) ∧ (A.IsDominatedAt Z Ψ w → IsPrincipalAtCenter A.F I₁ Ψ w))
    (h2o : BirationalSubalgebras.LiesOver (normalizedBlowup A.space I₂) (normalizedBlowup A.space I₁))
    (h2s : ∀ R' ∈ normalizedBlowup A.space I₂, ∀ R ∈ normalizedBlowup A.space I₁, Dominates R' R → IsLogRegular A.boundaryIdeal R → IsSimpleNormalCrossingsAt A.boundaryIdeal R')
    (h2e : ∀ w ∈ A.F.normalizedTube, A.IsDominatedAt I₁ A.oneIdeal w → A.IsEquivalentAt I₂ I₁ w)
    {w : A.Point} (hw : w ∈ A.F.normalizedTube) (hs : A.IsDominatedAt Z Ψ w) :
    A.IsEquivalentAt I₂ Z w ∧ ∃ R, IsCenterOnBlowup A.F I₂ w R ∧ IsSimpleNormalCrossingsAt A.boundaryIdeal R ∧ IsPrincipalAt (pullback A.space Ψ) R := by
  have c := hMonomializationCalculus A w hw
  have hv1 := isNormalSeparatedVariety_normalizedBlowup hN A h1
  have hZ1 : A.IsDominatedAt Z A.oneIdeal w := (c Z Z Ψ hZ hZ hΨ).2.1 hs
  have e1 : A.IsEquivalentAt I₁ Z w := (h1e w hw).1 hZ1
  obtain ⟨R₁, ⟨hR₁, hc₁⟩, hpr⟩ := (h1e w hw).2 hs
  have hI1one : A.IsDominatedAt I₁ A.oneIdeal w := (c I₁ I₁ Z h1 h1 hZ).2.1 e1.1
  obtain ⟨R₁', ⟨hR₁', hc₁'⟩, hg₁⟩ := (c I₁ I₁ Z h1 h1 hZ).2.2.1 e1.1
  have hE₁ : R₁' = R₁ := hP.cen_uniq hv1 hR₁' hR₁ hc₁' hc₁
  subst hE₁
  have e2 : A.IsEquivalentAt I₂ I₁ w := h2e w hw hI1one
  obtain ⟨R, ⟨hR, hcR⟩, _⟩ := (c I₂ I₂ I₁ h2 h2 h1).2.2.1 e2.1
  obtain ⟨R₁'', hR₁'', hd⟩ := h2o R hR
  have hE₂ : R₁'' = R₁' := hP.cen_uniq hv1 hR₁'' hR₁' (hasCenter_of_dominates hcR hd) hc₁'
  subst hE₂
  refine ⟨⟨(c I₂ I₁ Z h2 h1 hZ).1 e2.1 e1.1, (c Z I₁ I₂ hZ h1 h2).1 e1.2 e2.2⟩, R, ⟨hR, hcR⟩,
    h2s R hR R₁'' hR₁'' hd hg₁, isPrincipalAt_of_dominates hI hP A hv1 hN h1 hR₁'' hcR hd hpr⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.SimpleNormalCrossingsCharts

end DominationAndPrincipality

section MonomialCountBound

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.SimpleNormalCrossingsCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u
variable {k : Type u} [Field k]

theorem card_le_of_linearIndependent_mem_span {n r : ℕ} (b : Fin n → ℝ) (e : Fin r → ℝ) (hli : LinearIndependent ℚ b)
    (hsub : ∀ l, b l ∈ Submodule.span ℚ (Set.range e)) : n ≤ r := by
  classical
  have h := linearIndependent_le_span_aux' b hli (Set.range e) (by
    rintro _ ⟨l, rfl⟩
    exact hsub l)
  have h3 := Fintype.card_range_le e
  simp only [Fintype.card_fin] at h h3
  exact h.trans h3

theorem toFun_eq_one_of_isUnitIn {K : Type u} [Field K] [Algebra k K] {z : SeminormPoint k K} {R : Subalgebra k K} (hz : z.HasCenterOn R)
    {u : K} (hu : IsUnitIn R u) : z.v u = 1 := by
  have h := hz.2 u hu.1
  rcases h.1.lt_or_eq with h' | h'
  · exact absurd hu (h.2.1 h')
  · exact h'

theorem toFun_prod_pow {K : Type u} [Field K] [Algebra k K] (z : SeminormPoint k K) {r : ℕ} (e : Fin r → K) (a : Fin r → ℕ)
    (he : ∀ i, e i ∈ z.R) : z.v (∏ i, e i ^ a i) = ∏ i, z.v (e i) ^ a i ∧ (∏ i, e i ^ a i) ∈ z.R := by
  classical
  have key : ∀ s : Finset (Fin r), z.v (∏ i ∈ s, e i ^ a i) = ∏ i ∈ s, z.v (e i) ^ a i ∧
      (∏ i ∈ s, e i ^ a i) ∈ z.R := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [z.one]
    | insert j s hj ih =>
      rw [Finset.prod_insert hj, Finset.prod_insert hj]
      have hp : ∀ m : ℕ, z.v (e j ^ m) = z.v (e j) ^ m ∧ e j ^ m ∈ z.R := by
        intro m
        induction m with
        | zero => simp [z.one]
        | succ m ihm =>
          rw [pow_succ, pow_succ, z.mul _ ihm.2 _ (he j), ihm.1]
          exact ⟨rfl, z.R.mul_mem ihm.2 (he j)⟩
      rw [z.mul _ (hp (a j)).2 _ ih.2, (hp (a j)).1, ih.1]
      exact ⟨rfl, z.R.mul_mem (hp (a j)).2 ih.2⟩
  simpa using key Finset.univ

theorem le_numMonomials_of_linearIndependent_log (hS : RegularParameterProperties k) {K : Type u} [Field K] [Algebra k K] {R : Subalgebra k K} {πR : Set K}
    (C : LogCoordinates R πR) (he : IsEssentiallyFiniteType R) (hc : IsSimpleNormalCrossings C) (z : SeminormPoint k K) (hz : z.HasCenterOn R) {n : ℕ} (m : Fin n → K)
    (hm : ∀ l, m l ∈ R ∧ m l ≠ 0 ∧ πR ⊆ radicalIn R {m l})
    (hli : LinearIndependent ℚ fun l => Real.log (z.v (m l))) : n ≤ C.r := by
  refine card_le_of_linearIndependent_mem_span _ (fun i => Real.log (z.v (C.e i))) hli fun l => ?_
  obtain ⟨a, ha⟩ := hS.mono C he hc (m l) (hm l).1 (hm l).2.1 (hm l).2.2
  have heR : ∀ i, (C.e i : K) ∈ z.R := fun i => hz.1 ((hS.mem C he hc).1 i).1
  obtain ⟨hv, hPz⟩ := toFun_prod_pow z (fun i => (C.e i : K)) a heR
  have hP0 : (∏ i, (C.e i : K) ^ a i) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (C.e i).ne_zero
  have hmeq : m l = (m l / ∏ i, (C.e i : K) ^ a i) * ∏ i, (C.e i : K) ^ a i := by
    rw [div_mul_cancel₀ _ hP0]
  have hu1 := toFun_eq_one_of_isUnitIn hz ha
  have hval : z.v (m l) = ∏ i, z.v (C.e i) ^ a i := by
    rw [hmeq, z.mul _ (hz.1 ha.1) _ hPz, hu1, one_mul, hv]
  rw [hval]
  by_cases h0 : ∀ i, z.v (C.e i) ^ a i ≠ 0
  · rw [Real.log_prod (fun i _ => h0 i)]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [Real.log_pow, ← nsmul_eq_mul]
    exact nsmul_mem (Submodule.subset_span (Set.mem_range_self (f := fun i => Real.log (z.v (C.e i : K))) i)) _
  · obtain ⟨i, hi⟩ := not_forall_not.mp (fun h => h0 fun i hi => h i hi)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hi, Real.log_zero]
    exact Submodule.zero_mem _

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.SimpleNormalCrossingsCharts

end MonomialCountBound

section StrictDecreaseOfCodimension

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.SimpleNormalCrossingsCharts
universe u

theorem SimpleNormalCrossingsCharts.isPrincipalAt_pullback_of_mem_normalizedBlowup_mulIdeal {k : Type u} [Field k] (hV : BirationalSubalgebras.VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) (hN2 : NormalizedBlowupUniversalProperties k)
    (A : LocalizedFrame k) {I₂ Ψ : IdealSheaf k A.K} (h2 : A.IsStable I₂) (hΨ : A.IsStable Ψ) {R₃ : Subalgebra k A.K}
    (hR₃ : R₃ ∈ normalizedBlowup A.space (mulIdeal I₂ Ψ)) (hloc : BirationalSubalgebras.IsLocalSubalgebra R₃) : IsPrincipalAt (pullback A.space Ψ) R₃ := by
  have hv2 := isNormalSeparatedVariety_normalizedBlowup hN A h2
  have hov2 : BirationalSubalgebras.LiesOver (normalizedBlowup A.space I₂) A.space := (hN.var A.F.var h2.1.1).2.1.1
  have hidl : IsCoherentIdeal (normalizedBlowup A.space I₂) (pullback A.space Ψ) := (hI.pull_idl A.F.var (isOpenIn_self hV hv2) hov2 hΨ.1.1).1
  rw [(hN2.mul A.F.var h2.1.1 hΨ.1.1).1] at hR₃
  have hvar := hN.var hv2 hidl
  obtain ⟨R₂, hR₂, hd⟩ := hvar.2.1.1 R₃ hR₃
  have e := hI.pull_pull (J := Ψ) A.F.var hv2 hov2 hloc ⟨R₂, hR₂, hd⟩
  obtain ⟨g, hg⟩ := hvar.2.2.1 R₃ hR₃
  exact ⟨g, by rw [← e]; exact hg⟩

theorem SimpleNormalCrossingsCharts.mem_normalizedBlowup_mulIdeal_of_isPrincipalAt {k : Type u} [Field k] (hV : BirationalSubalgebras.VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) (hN2 : NormalizedBlowupUniversalProperties k)
    (A : LocalizedFrame k) {I₂ Ψ : IdealSheaf k A.K} (h2 : A.IsStable I₂) (hΨ : A.IsStable Ψ) {R : Subalgebra k A.K}
    (hR : R ∈ normalizedBlowup A.space I₂) (hpr : IsPrincipalAt (pullback A.space Ψ) R) : R ∈ normalizedBlowup A.space (mulIdeal I₂ Ψ) := by
  have hv2 := isNormalSeparatedVariety_normalizedBlowup hN A h2
  have hov2 : BirationalSubalgebras.LiesOver (normalizedBlowup A.space I₂) A.space := (hN.var A.F.var h2.1.1).2.1.1
  have hidl : IsCoherentIdeal (normalizedBlowup A.space I₂) (pullback A.space Ψ) := (hI.pull_idl A.F.var (isOpenIn_self hV hv2) hov2 hΨ.1.1).1
  rw [(hN2.mul A.F.var h2.1.1 hΨ.1.1).1]
  exact (hN.of_princ hv2 hidl hR).2 hpr

theorem SimpleNormalCrossingsCharts.isEssentiallyFiniteType_of_mem {k : Type u} [Field k] (hV : BirationalSubalgebras.VarietyProperties k) {K : Type u} [Field K] [Algebra k K]
    {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W) {R : Subalgebra k K} (hR : R ∈ W) : IsEssentiallyFiniteType R := by
  obtain ⟨A₀, hA₀, hRA, _⟩ := hV.pt hW hR
  exact ⟨A₀, hA₀.1, hA₀.2.1, hRA⟩

theorem strictDecreaseOfSmallerCodim_of_resolveDeepStrata {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]
    (hSI : ResolveDeepStrata k) (hLR : LogResolutionOfLogRegularLocus k) (hLS : BlowupMonomializesOnLogRegularLocus k) (hMonomializationCalculus : MonomializationCalculus k) (hLI : LogRegularAndSncLociAreOpen k)
    (hStrataFiniteness : StrataFiniteness k) (hSCut : StratumClosureProperties k) (hLK : LocalizationPreservesProperties k) (hModelIsBlowupOfFrame : ModelIsBlowupOfFrame k) (hSn : RegularParameterProperties k)
    (hLE : BallAppending.ExistsLocalization k) (hSO : StableUnderIdealOps k) (hV : BirationalSubalgebras.VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) (hN2 : NormalizedBlowupUniversalProperties k)
    (hP : ValuativePointProperties k) (hM : ModelProperties k) (hValuativeTopology : ValuativeSpaceTopology k) : BallAppending.StrictDecreaseOfSmallerCodim k := by
  intro A m s hcod hsm Z Ψ C hZ hΨ hCL hsee hind
  obtain ⟨I₁, h1, _, h1e⟩ := hLS A Z Ψ hZ hΨ
  obtain ⟨I₂, h2, h2o, h2s, _, h2e⟩ := hLR A I₁ h1
  have h3 : A.IsStable (mulIdeal I₂ Ψ) := ((hSO A.K A.j A.F A.c).2 I₂ Ψ h2 hΨ).2.1
  have hv3 := isNormalSeparatedVariety_normalizedBlowup hN A h3
  obtain ⟨F', c', hX', hloc, pp⟩ := hLE A (mulIdeal I₂ Ψ) (normalizedBlowup A.space (mulIdeal I₂ Ψ)) h3 (isOpenIn_self hV hv3)
    ⟨⊤, hV.top hv3⟩ ((hN.var A.F.var h3.1.1).2.2.2 A.F.G A.F.inv h3.1.2.1)
  have hk := hLK A (mulIdeal I₂ Ψ) F' c' pp hloc
  obtain ⟨φ, hφ, hφi⟩ := (hLI (withFrame A F' c' pp)).2
  have hsm3 := hk.1 m s hcod hsm
  obtain ⟨I₄, h4, hiso, hstr⟩ := hSI (withFrame A F' c' pp) φ m s hφ (fun R hR h => (hφi R hR).1 h) hsm3.1 hsm3.2
  obtain ⟨⟨Z', hZ', hZ'eq⟩, _⟩ := hModelIsBlowupOfFrame A (mulIdeal I₂ Ψ) F' c' hloc hX' I₄ h4
  have hmem : ∀ R, R ∈ normalizedBlowup A.space I₂ → IsSimpleNormalCrossingsAt A.boundaryIdeal R → IsPrincipalAt (pullback A.space Ψ) R →
      R ∈ F'.X ∧ R ∈ normalizedBlowup A.space Z' := by
    intro R hR hs hpr
    have hMemBlowupVar : R ∈ F'.X := hX' ▸ SimpleNormalCrossingsCharts.mem_normalizedBlowup_mulIdeal_of_isPrincipalAt hV hI hN hN2 A h2 hΨ hR hpr
    refine ⟨hMemBlowupVar, ?_⟩
    rw [hZ'eq]
    exact hiso R hMemBlowupVar ((hφi R hMemBlowupVar).2 (isSimpleNormalCrossingsAt_of_eq (hk.2.2.2.1 R hMemBlowupVar).symm hs))
  refine ⟨Z', hZ', ?_, ?_⟩
  · intro z hzC
    have hz := hCL hzC
    obtain ⟨e2, R, hCn, hsnc, hpr⟩ :=
      isEquivalentAt_and_exists_isCenterOnModel_isPrincipalAt hMonomializationCalculus hI hN hP A hZ hΨ h1 h2 h1e h2o h2s h2e hz (hsee z hzC)
    obtain ⟨hMemBlowupVar, hRW⟩ := hmem R hCn.1 hsnc hpr
    have c := hMonomializationCalculus A z hz
    obtain ⟨C', hC'⟩ := isSimpleNormalCrossingsAt_of_eq (hk.2.2.2.1 R hMemBlowupVar).symm hsnc
    obtain ⟨⟨N, E, hpre⟩, _, _, hst⟩ := hStrataFiniteness (withFrame A F' c' pp) φ hφ (fun R hR h => (hφi R hR).1 h)
    obtain ⟨ξ, hξ, hRξ⟩ := hst R hMemBlowupVar ((hφi R hMemBlowupVar).2 ⟨C', hC'⟩) C' hC'
    obtain ⟨a, ha, hli⟩ := hind z hzC
    have hm : ∀ l, ∃ mm ∈ monomials A.boundaryIdeal R, A.idealNorm (a l) z = z.v mm := fun l =>
      (c I₂ I₂ (a l) h2 h2 (ha l).1).2.2.2.2.2.1 R hCn ((c I₂ Z (a l) h2 hZ (ha l).1).1 e2.1 (ha l).2)
    choose mm hmm using hm
    have hli' : LinearIndependent ℚ fun l => Real.log (z.v (mm l)) := by
      have : (fun l => A.logIdealNorm (a l) z) = fun l => Real.log (z.v (mm l)) := funext fun l => by
        show Real.log (A.idealNorm (a l) z) = _
        rw [(hmm l).2]
      rwa [this] at hli
    have hrk : s + 2 ≤ C'.r := le_numMonomials_of_linearIndependent_log hSn C' (SimpleNormalCrossingsCharts.isEssentiallyFiniteType_of_mem hV (isNormalSeparatedVariety_normalizedBlowup hN A h2) hCn.1) hC' z hCn.2 mm
      (fun l => ⟨(hmm l).1.1, (hmm l).1.2.1, by rw [hk.2.2.2.1 R hMemBlowupVar]; exact (hmm l).1.2.2⟩) hli'
    have hξtop : ξ ≠ ⊤ := (hSCut (withFrame A F' c' pp) φ N E ξ C'.r hpre hξ (by omega)).1
    have hξW : ξ ∈ normalizedBlowup A.space Z' := by rw [hZ'eq]; exact hiso ξ hξ.1 hξ.2.1
    have hvW := isNormalSeparatedVariety_normalizedBlowup hN A hZ'
    have hidl : IsCoherentIdeal (normalizedBlowup A.space Z') (closureIdeal ξ) := (hI.closure hvW hξW hξtop).1
    have hmod : A.F.IsNormalizedBlowup (normalizedBlowup A.space Z') := ⟨Z', hZ'.1, rfl⟩
    have hcont := hValuativeTopology.cont hmod hidl
    letI : TopologicalSpace (SeminormPoint k A.K) := A.F.normTopology
    obtain ⟨U, hUo, hUeq⟩ := (continuousOn_iff'.1 hcont) (Set.Iio 1) isOpen_Iio
    have hnorm : ∀ u ∈ A.F.normalizedTube, ∀ Ru, Ru ∈ normalizedBlowup A.space Z' → u.HasCenterOn Ru →
        (idealNorm (normalizedBlowup A.space Z') (closureIdeal ξ) u < 1 ↔ Ru ≤ ξ) := by
      intro u hu Ru hRu hcu
      have hno := hP.norm_ops hvW hidl hidl ⟨Ru, hRu, hcu⟩
      have hle1 := hno.2.2.2.2.2.1
      have hiff := hno.2.2.2.2.2.2 Ru hRu hcu
      constructor
      · intro hlt
        by_contra hn
        have : idealNorm (normalizedBlowup A.space Z') (closureIdeal ξ) u = 1 := hiff.2 ⟨Ru.one_mem, fun h => absurd h hn⟩
        linarith
      · intro hle
        refine lt_of_le_of_ne hle1 fun heq => ?_
        exact ((hiff.1 heq).2 hle).2 ⟨ξ.one_mem, one_ne_zero, by rw [inv_one]; exact ξ.one_mem⟩
    refine ⟨U, hUo, ?_, ?_⟩
    · have : z ∈ idealNorm (normalizedBlowup A.space Z') (closureIdeal ξ) ⁻¹' Set.Iio 1 ∩ A.F.normalizedTube := ⟨(hnorm z hz R hRW hCn.2).2 hRξ, hz⟩
      rw [hUeq] at this
      exact this.1
    · rintro u ⟨huU, huL⟩
      have hin : u ∈ idealNorm (normalizedBlowup A.space Z') (closureIdeal ξ) ⁻¹' Set.Iio 1 ∩ A.F.normalizedTube := by
        rw [hUeq]; exact ⟨huU, huL⟩
      obtain ⟨Ru, ⟨hRu, hcu⟩, _⟩ := hM.centre hmod huL.1
      have hle := (hnorm u huL Ru hRu hcu).1 hin.1
      have hRu4 : Ru ∈ normalizedBlowup F'.X I₄ := hZ'eq ▸ hRu
      have hsu : IsSimpleNormalCrossingsAt A.boundaryIdeal Ru :=
        isSimpleNormalCrossingsAt_of_eq (hk.2.2.2.2.1 I₄ Ru hRu4 h4.1.1) (hstr ξ C'.r (by omega) hξ Ru hRu4 hle)
      obtain ⟨R₃, hR₃, hd⟩ := (hN.var F'.var h4.1.1).2.1.1 Ru hRu4
      have hR₃' : R₃ ∈ normalizedBlowup A.space (mulIdeal I₂ Ψ) := hX' ▸ hR₃
      have hpr3 := SimpleNormalCrossingsCharts.isPrincipalAt_pullback_of_mem_normalizedBlowup_mulIdeal hV hI hN hN2 A h2 hΨ hR₃' (hP.cen_loc (Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.SimpleNormalCrossingsCharts.hasCenter_of_dominates hcu hd))
      have hpru := isPrincipalAt_of_dominates hI hP A hv3 hN h3 hR₃' hcu hd hpr3
      exact (hMonomializationCalculus A u huL Z' Z' Ψ hZ' hZ' hΨ).2.2.2.1 Ru ⟨hRu, hcu⟩ (isLogRegular_of_isSimpleNormalCrossingsAt hsu) hpru
  · intro w hw hs
    obtain ⟨e2, R, hCn, hsnc, hpr⟩ := isEquivalentAt_and_exists_isCenterOnModel_isPrincipalAt hMonomializationCalculus hI hN hP A hZ hΨ h1 h2 h1e h2o h2s h2e hw hs
    have c := hMonomializationCalculus A w hw
    have e : A.IsEquivalentAt Z' I₂ w := (c Z' I₂ Z hZ' h2 hZ).2.2.2.2.1 R ⟨(hmem R hCn.1 hsnc hpr).2, hCn.2⟩ hCn
      (isLogRegular_of_isSimpleNormalCrossingsAt hsnc)
    exact ⟨(c Z' I₂ Z hZ' h2 hZ).1 e.1 e2.1, (c Z I₂ Z' hZ h2 hZ').1 e2.2 e.2⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts

end StrictDecreaseOfCodimension

section PrincipalPullbackOnNormalizedBlowup

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.SimpleNormalCrossingsCharts
universe u

theorem SimpleNormalCrossingsCharts.isPrincipalAt_pullback_of_mem_normalizedBlowup {k : Type u} [Field k] (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) (A : LocalizedFrame k) {I J : IdealSheaf k A.K}
    (hIs : A.IsStable I) (hJ : ∀ R ∈ A.space, IsPrincipalAt J R) {R' : Subalgebra k A.K} (hR' : R' ∈ normalizedBlowup A.space I)
    (hloc : BirationalSubalgebras.IsLocalSubalgebra R') : IsPrincipalAt (pullback A.space J) R' := by
  obtain ⟨R₀, hR₀, hd⟩ := (hN.var A.F.var hIs.1.1).2.1.1 R' hR'
  obtain ⟨g, hg⟩ := hJ R₀ hR₀
  refine ⟨g, ?_⟩
  rw [hI.pull_at A.F.var hR₀ hloc hd, hg, Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.CoherentIdeals.spanIn_spanIn hd.1]

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts

end PrincipalPullbackOnNormalizedBlowup

end PrincipalPullbackOnNormalizedBlowup

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts.SimpleNormalCrossingsCharts
universe u

theorem chartsOfLocalPrincipalizationOrCube_of_chartsOfCube {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]
    (hSA : BallAppending.StrictDecreaseOfSmallerCodim k) (hCalc : BallAppending.OrderCalculus k) (hGC : GaussPointMemClass k) (hLI : LogRegularAndSncLociAreOpen k) (hModelIsBlowupOfFrame : ModelIsBlowupOfFrame k)
    (hMonomializationCalculus : MonomializationCalculus k) (hLK : LocalizationPreservesProperties k) (hSO : StableUnderIdealOps k) (hLE : BallAppending.ExistsLocalization k)
    (hV : BirationalSubalgebras.VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) (hN2 : NormalizedBlowupUniversalProperties k) (hP : ValuativePointProperties k) (hM : ModelProperties k) (hCC : ChartsOfCubeWithIrrationalRatio k) :
    ChartsOfLocalPrincipalizationOrCube k := by
  rintro n hL A m hn hA hcod hsm w hw ⟨a, b, ha, hb, hirr⟩ J₁ hJ₁
  obtain ⟨η, hg, hηc, _, _, -⟩ := hGC A w hw
  obtain ⟨hne, hfb⟩ := hA w hw.1 η hg
  have hab : A.IsStable (mulIdeal a b) := ((hSO A.K A.j A.F A.c).2 a b ha hb).2.1
  have hJ : A.IsStable (mulIdeal J₁ (mulIdeal a b)) := ((hSO A.K A.j A.F A.c).2 J₁ _ hJ₁ hab).2.1
  rcases hL A hn w hw η hg hne hfb _ hJ with ⟨I, hIs, ξ, hξ, hηξ, hgood, hprξ⟩ | hcube
  swap
  · exact hCC A m hcod hsm w hw J₁ a b hJ₁ ha hb hirr hcube
  obtain ⟨J, hJe⟩ : ∃ J, J = mulIdeal J₁ (mulIdeal a b) := ⟨_, rfl⟩
  rw [← hJe] at hJ hprξ
  have h3 : A.IsStable (mulIdeal I J) := ((hSO A.K A.j A.F A.c).2 I J hIs hJ).2.1
  have hv3 := isNormalSeparatedVariety_normalizedBlowup hN A h3
  obtain ⟨F', c', hX', hloc, pp⟩ := hLE A (mulIdeal I J) (normalizedBlowup A.space (mulIdeal I J)) h3 (isOpenIn_self hV hv3)
    ⟨⊤, hV.top hv3⟩ ((hN.var A.F.var h3.1.1).2.2.2 A.F.G A.F.inv h3.1.2.1)
  have hk := hLK A (mulIdeal I J) F' c' pp hloc
  obtain ⟨φ, hφ, hφi⟩ := (hLI (withFrame A F' c' pp)).1
  obtain ⟨_, hcl⟩ := hModelIsBlowupOfFrame A (mulIdeal I J) F' c' hloc hX' φ hφ
  have hξ3 : ξ ∈ F'.X := hX' ▸ SimpleNormalCrossingsCharts.mem_normalizedBlowup_mulIdeal_of_isPrincipalAt hV hI hN hN2 A hIs hJ hξ hprξ
  have hηL : η ∈ A.F.normalizedTube := hηc.1
  have hvF := F'.var
  have hφI : IsCoherentIdeal F'.X φ := hφ.1.1
  have hη1 : idealNorm F'.X φ η = 1 := by
    have hno := hP.norm_ops hvF hφI hφI ⟨ξ, hξ3, hηξ⟩
    refine (hno.2.2.2.2.2.2 ξ hξ3 hηξ).2 ((hφi ξ hξ3).2 ?_)
    unfold IsLogRegular
    rw [hk.2.2.2.1 ξ hξ3]
    exact hgood
  have hmod : A.F.IsNormalizedBlowup (normalizedBlowup A.space (mulIdeal I J)) := ⟨mulIdeal I J, h3.1, rfl⟩
  have hcen : ∀ z ∈ A.levelSet w, ∃ R', IsCenterOnBlowup A.F (mulIdeal I J) z R' ∧ IsLogRegular A.boundaryIdeal R' := by
    intro z hz
    have hzL : z ∈ A.F.normalizedTube := hz.1
    have hzη : z ∈ A.levelSet η := ⟨hzL, fun J' hJ' => (hz.2 J' hJ').trans (hηc.2 J' hJ').symm⟩
    obtain ⟨R', ⟨hR', hcR'⟩, _⟩ := hM.centre hmod hzL.1
    have hR'3 : R' ∈ F'.X := hX' ▸ hR'
    have hz1 : idealNorm F'.X φ z = 1 := (hcl η hηL z hzη).trans hη1
    have hno := hP.norm_ops hvF hφI hφI ⟨R', hR'3, hcR'⟩
    have hgd : IsLogRegular F'.π R' := (hφi R' hR'3).1 ((hno.2.2.2.2.2.2 R' hR'3 hcR').1 hz1)
    refine ⟨R', ⟨hR', hcR'⟩, ?_⟩
    unfold IsLogRegular at hgd ⊢
    rw [← hk.2.2.2.1 R' hR'3]
    exact hgd
  have hsee : ∀ z ∈ A.levelSet w, A.IsDominatedAt (mulIdeal I J) J z := by
    intro z hz
    obtain ⟨R', hCn, hgd⟩ := hcen z hz
    exact (hMonomializationCalculus A z hz.1 (mulIdeal I J) (mulIdeal I J) J h3 h3 hJ).2.2.2.1 R' hCn hgd
      (SimpleNormalCrossingsCharts.isPrincipalAt_pullback_of_mem_normalizedBlowup_mulIdeal hV hI hN hN2 A hIs hJ hCn.1 (hP.cen_loc hCn.2))
  have hπs : A.IsStable A.F.π := (hSO A.K A.j A.F A.c).1
  have hseeπ : ∀ z ∈ A.levelSet w, A.IsDominatedAt (mulIdeal I J) A.F.π z := by
    intro z hz
    obtain ⟨R', hCn, hgd⟩ := hcen z hz
    exact (hMonomializationCalculus A z hz.1 (mulIdeal I J) (mulIdeal I J) A.F.π h3 h3 hπs).2.2.2.1 R' hCn hgd
      (SimpleNormalCrossingsCharts.isPrincipalAt_pullback_of_mem_normalizedBlowup hI hN A h3 A.pp hCn.1 (hP.cen_loc hCn.2))
  have hlg : ∀ z ∈ A.F.normalizedTube, A.logIdealNorm A.F.π z = -1 := by
    intro z hz
    show Real.log (idealNorm A.F.X A.F.π z) = -1
    rw [hz.2, Real.log_exp]
  have hsee3 : ∀ z ∈ A.levelSet w, A.IsDominatedAt (mulIdeal I J) J₁ z ∧ A.IsDominatedAt (mulIdeal I J) a z ∧ A.IsDominatedAt (mulIdeal I J) b z := by
    intro z hz
    have h := hsee z hz
    generalize mulIdeal I J = Z at h h3 ⊢
    rw [hJe] at h
    have h1 := (hCalc.see.ops A Z _ _ h3.1 hJ₁.1 hab.1 z hz.1.1).1.1 h
    exact ⟨h1.1, (hCalc.see.ops A Z _ _ h3.1 ha.1 hb.1 z hz.1.1).1.1 h1.2⟩
  obtain ⟨a', ha', hi', hs'⟩ : ∃ a', A.IsStable a' ∧ Irrational (A.logIdealNorm a' w) ∧ ∀ z ∈ A.levelSet w, A.IsDominatedAt (mulIdeal I J) a' z := by
    rcases irrational_or_of_irrational_sub hirr with h | h
    exacts [⟨a, ha, h, fun z hz => (hsee3 z hz).2.1⟩, ⟨b, hb, h, fun z hz => (hsee3 z hz).2.2⟩]
  obtain ⟨Z', hZ', hnear, _⟩ := hSA A m 0 hcod hsm (mulIdeal I J) J₁ (A.levelSet w) h3 hJ₁ (fun z hz => hz.1)
    (fun z hz => (hsee3 z hz).1) (fun z hz => ⟨![A.F.π, a'], fun l => by
      fin_cases l
      exacts [⟨hπs, hseeπ z hz⟩, ⟨ha', hs' z hz⟩], by
      have e : (fun l => A.logIdealNorm (![A.F.π, a'] l) z) = ![(-1 : ℝ), A.logIdealNorm a' w] := by
        funext l; fin_cases l
        · exact hlg z hz.1
        · exact congrArg Real.log (hz.2 a' ha')
      exact e ▸ linearIndependent_neg_one_of_irrational hi'⟩)
  exact ⟨Z', hZ', hnear⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
