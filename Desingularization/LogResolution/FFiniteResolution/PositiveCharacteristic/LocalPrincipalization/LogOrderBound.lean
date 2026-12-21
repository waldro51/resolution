module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LogBlowupLogRegularity
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LogCoordinateReparametrization
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.TaylorMapSubstitution
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.FamilyHypotheses

@[expose] public section

section SpanNormBounds

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.TaylorCoeffSpans
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem toFun_zero (w : GlobalPresentations.SeminormPoint k K) : w.v 0 = 0 :=
  (w.supp 0 w.R.zero_mem).2 fun h => h.2.1 rfl

theorem spanIn_mono {R : Subalgebra k K} {S T : Set K} (h : S ⊆ T) : spanIn R S ⊆ spanIn R T :=
  fun _ hx => Submodule.span_mono h hx

theorem toFun_mul_le_of_mem_spanIn (w : GlobalPresentations.SeminormPoint k K) {R : Subalgebra k K} (hc : w.HasCenterOn R) {T : Set K} (hT : T ⊆ R) {a c : ℝ}
    (ha : 0 ≤ a) (hc0 : 0 ≤ c) (h : ∀ t ∈ T, w.v t * a ≤ c) : ∀ y ∈ spanIn R T, w.v y * a ≤ c := by
  intro y hy
  change y ∈ Submodule.span R T at hy
  induction hy using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => rw [toFun_zero, zero_mul]; exact hc0
  | add x y hx hy ihx ihy =>
    have hxR : x ∈ R := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.LogOrder.spanIn_subset hT hx
    have hyR : y ∈ R := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.LogOrder.spanIn_subset hT hy
    have h1 := w.add x (hc.1 hxR) y (hc.1 hyR)
    calc w.v (x + y) * a ≤ max (w.v x) (w.v y) * a := mul_le_mul_of_nonneg_right h1 ha
      _ = max (w.v x * a) (w.v y * a) := max_mul_of_nonneg _ _ ha
      _ ≤ c := max_le ihx ihy
  | smul b x hx ih =>
    have hxR : x ∈ R := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.LogOrder.spanIn_subset hT hx
    have e : b • x = (b : K) * x := by simp [Algebra.smul_def]
    rw [e, w.mul _ (hc.1 b.2) _ (hc.1 hxR)]
    have hb := (hc.2 b b.2).1
    have hx0 : 0 ≤ w.v x * a := mul_nonneg (w.nonneg x) ha
    calc w.v b * w.v x * a = w.v b * (w.v x * a) := by ring
      _ ≤ 1 * (w.v x * a) := mul_le_mul_of_nonneg_right hb hx0
      _ ≤ c := by rw [one_mul]; exact ih

theorem exists_finite_subset_spanIn_eq (hB : SubalgebraSpecProperties k) {R : Subalgebra k K} (hN : IsNoetherianRing R) {E : Set K} (hE : E ⊆ R)
    (h0 : (0 : K) ∈ E) : ∃ T ⊆ E, T.Finite ∧ T.Nonempty ∧ spanIn R T = spanIn R E := by
  obtain ⟨T, hTE, hTf, hTs⟩ := hB.fin_span hN hE
  refine ⟨insert 0 T, Set.insert_subset h0 hTE, hTf.insert 0, Set.insert_nonempty _ _, ?_⟩
  apply Set.Subset.antisymm (spanIn_mono (Set.insert_subset h0 hTE))
  rw [← hTs]
  exact spanIn_mono (Set.subset_insert _ _)

theorem exists_mem_forall_mem_spanIn_toFun_le (hB : SubalgebraSpecProperties k) {R : Subalgebra k K} (hN : IsNoetherianRing R) (w : GlobalPresentations.SeminormPoint k K) (hc : w.HasCenterOn R)
    {E : Set K} (hE : E ⊆ R) (h0 : (0 : K) ∈ E) : ∃ x ∈ E, ∀ y ∈ spanIn R E, w.v y ≤ w.v x := by
  obtain ⟨T, hTE, hTf, hTn, hTs⟩ := exists_finite_subset_spanIn_eq hB hN hE h0
  obtain ⟨x, hx, hmax⟩ := Set.exists_max_image T w.v hTf hTn
  refine ⟨x, hTE hx, fun y hy => ?_⟩
  rw [← hTs] at hy
  have := toFun_mul_le_of_mem_spanIn w hc (hTE.trans hE) zero_le_one (w.nonneg x)
    (fun t ht => by rw [mul_one]; exact hmax t ht) y hy
  rwa [mul_one] at this

theorem exists_forall_spanIn_subset_of_monotone (hB : SubalgebraSpecProperties k) {R : Subalgebra k K} (hN : IsNoetherianRing R) {E : ℕ → Set K}
    (hmono : ∀ n m, n ≤ m → E n ⊆ E m) (hE : ∀ n, E n ⊆ R) :
    ∃ D, ∀ m, spanIn R (E m) ⊆ spanIn R (E D) := by
  obtain ⟨T, hTE, hTf, hTs⟩ := hB.fin_span hN (S := ⋃ n, E n) (Set.iUnion_subset hE)
  have hex : ∀ t ∈ T, ∃ n, t ∈ E n := fun t ht => Set.mem_iUnion.mp (hTE ht)
  choose! nf hnf using hex
  obtain ⟨D, hD⟩ := (hTf.image nf).bddAbove
  refine ⟨D, fun m => ?_⟩
  have h1 : spanIn R (E m) ⊆ spanIn R (⋃ n, E n) := spanIn_mono (Set.subset_iUnion E m)
  rw [← hTs] at h1
  exact h1.trans (spanIn_mono fun t ht => hmono _ _ (hD ⟨t, ht, rfl⟩) (hnf t ht))

theorem exists_mem_forall_mem_spanIn_toFun_mul_pow_le (hB : SubalgebraSpecProperties k) {R : Subalgebra k K} (hN : IsNoetherianRing R) (w : GlobalPresentations.SeminormPoint k K) (hc : w.HasCenterOn R)
    {E : ℕ → Set K} (hmono : ∀ n m, n ≤ m → E n ⊆ E m) (hE : ∀ n, E n ⊆ R) (h0 : ∀ n, (0 : K) ∈ E n)
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∃ m, ∃ x ∈ E m, ∀ m', ∀ y ∈ spanIn R (E m'), w.v y * r ^ m' ≤ w.v x * r ^ m := by
  obtain ⟨D, hD⟩ := exists_forall_spanIn_subset_of_monotone hB hN hmono hE
  have hex : ∀ m, ∃ T ⊆ E m, T.Finite ∧ T.Nonempty ∧ spanIn R T = spanIn R (E m) :=
    fun m => exists_finite_subset_spanIn_eq hB hN (hE m) (h0 m)
  choose T hTE hTf hTn hTs using hex
  let P : Set (ℕ × K) := ⋃ m ∈ Finset.range (D + 1), (fun x => (m, x)) '' T m
  have hPf : P.Finite := Set.Finite.biUnion (Finset.finite_toSet _) fun m _ => (hTf m).image _
  have hPn : P.Nonempty := by
    obtain ⟨x, hx⟩ := hTn 0
    exact ⟨(0, x), Set.mem_biUnion (x := 0) (by simp) ⟨x, hx, rfl⟩⟩
  obtain ⟨p, hp, hmax⟩ := Set.exists_max_image P (fun p => w.v p.2 * r ^ p.1) hPf hPn
  have hmemP : ∀ q ∈ P, q.1 ≤ D ∧ q.2 ∈ T q.1 := by
    intro q hq
    obtain ⟨m, hm, x, hx, rfl⟩ := Set.mem_iUnion₂.mp hq
    exact ⟨Nat.lt_succ_iff.mp (Finset.mem_range.mp hm), hx⟩
  obtain ⟨hpD, hpT⟩ := hmemP p hp
  refine ⟨p.1, p.2, hTE _ hpT, fun m' y hy => ?_⟩
  have hB0 : 0 ≤ w.v p.2 * r ^ p.1 := mul_nonneg (w.nonneg _) (pow_nonneg hr0 _)
  have hm'' : spanIn R (E m') ⊆ spanIn R (E (min m' D)) := by
    rcases le_total m' D with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h]; exact hD m'
  have hy' := hm'' hy
  rw [← hTs] at hy'
  refine toFun_mul_le_of_mem_spanIn w hc ((hTE _).trans (hE _)) (pow_nonneg hr0 _) hB0 (fun t ht => ?_) y hy'
  have hq : ((min m' D, t) : ℕ × K) ∈ P :=
    Set.mem_biUnion (x := min m' D) (by simp) ⟨t, ht, rfl⟩
  have h1 := hmax _ hq
  have h2 : r ^ m' ≤ r ^ (min m' D) := pow_le_pow_of_le_one hr0 hr1 (min_le_left _ _)
  calc w.v t * r ^ m' ≤ w.v t * r ^ (min m' D) := mul_le_mul_of_nonneg_left h2 (w.nonneg _)
    _ ≤ _ := h1

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.TaylorCoeffSpans

end SpanNormBounds

section TaylorCoefficients

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u

namespace TaylorCoeffSpans
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}

theorem coeff_subst_mem_spanIn_coeff_degree_le (hSA : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.PowerSeriesMapProperties k) {R : Subalgebra k K} {σ σ' : Type} [Finite σ]
    (cc : σ → MvPowerSeries σ' K) (hcc : Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.HasZeroConstantCoeffIn (R : Set K) cc) (F : MvPowerSeries σ K) (n : ℕ)
    (d : σ' →₀ ℕ) (hd : d.degree ≤ n) :
    coeff d (subst cc F) ∈ spanIn R {x | ∃ e : σ →₀ ℕ, e.degree ≤ n ∧ x = coeff e F} := by
  rw [Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.LogOrder.coeff_subst_eq_coeff_subst_trunc cc (fun i => (hcc i).2) n F d hd]
  have hlow : HasCoeffsIn (spanIn R {x | ∃ e : σ →₀ ℕ, e.degree ≤ n ∧ x = coeff e F})
      (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.LogOrder.truncTotalDegree n F) := by
    intro e
    rw [Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.LogOrder.coeff_trunc]
    split_ifs with h
    · exact Submodule.subset_span ⟨e, h, rfl⟩
    · exact Submodule.zero_mem _
  exact hSA.coefIn_subst hcc hlow d

theorem isCenterOnModel_unique_isPoint_pullback_subset (L : CommutativeAlgebraHypotheses k) {j : ℕ} (F : TorusVarietyWithBoundary k K j) {s J : IdealSheaf k K} (hs : F.IsAdmissibleIdeal F.X s) (hJ : F.IsAdmissibleIdeal F.X J)
    {w : GlobalPresentations.SeminormPoint k K} (hw : w ∈ F.tube F.X) {R : Subalgebra k K} (hR : IsCenterOnBlowup F s w R) :
    (∀ R', IsCenterOnBlowup F s w R' → R' = R) ∧ IsPoint R ∧ pullback F.X F.π R ⊆ R ∧ pullback F.X J R ⊆ R := by
  have hW : F.IsNormalizedBlowup (normalizedBlowup F.X s) := ⟨s, hs, rfl⟩
  obtain ⟨R1, -, hu⟩ := L.model.centre hW hw
  have huniq : ∀ R', IsCenterOnBlowup F s w R' → R' = R := fun R' h => (hu R' h).trans (hu R hR).symm
  have hdom : Dominates R R := ⟨le_rfl, subset_rfl⟩
  obtain ⟨hpt, -, hπ, -⟩ := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.NormalizedBlowupCharts.isPoint_and_pullback_boundaryIdeal_of_dominates L.base L.normalizedBlowup F hs hs hR.1 hR.1 hdom
  refine ⟨huniq, hpt, hπ, ?_⟩
  obtain ⟨R0, h0, d0⟩ := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.NormalizedBlowupCharts.exists_dominates_of_mem_normalizedBlowup hR.1
  rw [Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.NormalizedBlowupCharts.pullback_eq_spanIn_of_dominates L.base F.var h0 (L.base.pt hpt).1 d0 J]
  have hsub : J R0 ⊆ R0 := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ModelProperties.apply_subset_of_mem (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ModelProperties.isOpenIn_self F.var) hJ.1 h0
  exact Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.LogOrder.spanIn_subset fun x hx => d0.1 (hsub hx)

def taylorCoeffsUpToDegree (τ : K → MvPowerSeries σ K) (I : Set K) (n : ℕ) : Set K :=
  {x | ∃ f ∈ I, ∃ d : σ →₀ ℕ, d.degree ≤ n ∧ x = coeff d (τ f)}

theorem taylorCoeffsUpToDegree_mono (τ : K → MvPowerSeries σ K) (I : Set K) : ∀ n m, n ≤ m → taylorCoeffsUpToDegree τ I n ⊆ taylorCoeffsUpToDegree τ I m := by
  rintro n m h x ⟨f, hf, d, hd, rfl⟩
  exact ⟨f, hf, d, hd.trans h, rfl⟩

theorem zero_mem_taylorCoeffsUpToDegree {R : Subalgebra k K} (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K) (S : Set K) (n : ℕ) :
    (0 : K) ∈ taylorCoeffsUpToDegree (⇑τ) (spanIn R S) n :=
  ⟨0, Submodule.zero_mem _, 0, by simp, by simp⟩

theorem taylorCoeffsUpToDegree_subset {R : Subalgebra k K} (τ : K → MvPowerSeries σ K) (hk : ∀ f ∈ R, HasCoeffsIn (R : Set K) (τ f))
    {I : Set K} (hI : I ⊆ R) (n : ℕ) : taylorCoeffsUpToDegree τ I n ⊆ R := by
  rintro x ⟨f, hf, d, -, rfl⟩
  exact hk f (hI hf) d

end TaylorCoeffSpans
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending

end TaylorCoefficients

section TaylorDerivativeNorm

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u

namespace TaylorCoeffSpans
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] {K : Type u} [Field K] [Algebra k K]

theorem coeff_mem_spanIn_of_isLogTaylorTranslation (L : CommutativeAlgebraHypotheses k) (FC : FamilyHypotheses k) {j : ℕ} (F : TorusVarietyWithBoundary k K j) {J : IdealSheaf k K} {R : Subalgebra k K}
    (hpt : IsPoint R) (hπ : pullback F.X F.π R ⊆ R) (c : LogCoordinates R (pullback F.X F.π R))
    (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K) (h0 : ∀ f, constantCoeff (τ f) = f)
    (hT : IsLogTaylorTranslation c 1 τ) (c' : LogCoordinates R (pullback F.X F.π R))
    (τ' : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin c'.r ⊕ Fin c'.c ⊕ Fin c'.d) K) (h0' : ∀ f, constantCoeff (τ' f) = f)
    (hT' : IsLogTaylorTranslation c' 1 τ') (f : K) (hf : f ∈ pullback F.X J R) (d : (Fin c'.r ⊕ Fin c'.c ⊕ Fin c'.d) →₀ ℕ) :
    coeff d (τ' f) ∈ spanIn R (taylorCoeffsUpToDegree (⇑τ) (pullback F.X J R) d.degree) := by
  obtain ⟨cc, hcc, hfac⟩ := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.TaylorCoordinateChange.exists_taylor_eq_subst L.taylorPt L.monomialsMemMono L.monoUnit (pullback F.X F.π) R hpt hπ c' c
    τ' τ h0' hT' h0 hT
  rw [hfac]
  refine spanIn_mono ?_ (coeff_subst_mem_spanIn_coeff_degree_le FC.seriesExpansion_exists cc hcc (τ f) d.degree d le_rfl)
  rintro x ⟨e, he, rfl⟩
  exact ⟨f, hf, e, he, rfl⟩

theorem derivNormAndBallSupViaTaylor_of_familyHypotheses (L : CommutativeAlgebraHypotheses k) (FC : FamilyHypotheses k) : DerivNormAndBallSupViaTaylor k := by
  intro K _ _ j F s J hs hJ w hw R hR c τ h0 hT
  obtain ⟨huniq, hpt, hπ, hJR⟩ := isCenterOnModel_unique_isPoint_pullback_subset L F hs hJ hw hR
  have hN : IsNoetherianRing R := (L.base.pt hpt).2.2.2.1
  have hc : w.HasCenterOn R := hR.2
  have hk := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.LogOrder.coefIn_of_isLogTaylorTranslation L.taylorPt hpt c τ h0 hT
  have hER : ∀ n, taylorCoeffsUpToDegree (⇑τ) (pullback F.X J R) n ⊆ R := taylorCoeffsUpToDegree_subset (⇑τ) hk hJR
  have h0E : ∀ n, (0 : K) ∈ taylorCoeffsUpToDegree (⇑τ) (pullback F.X J R) n := fun n => zero_mem_taylorCoeffsUpToDegree τ _ n
  have hoth : ∀ R', IsCenterOnBlowup F s w R' → ∀ (c' : LogCoordinates R' (pullback F.X F.π R'))
      (τ' : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin c'.r ⊕ Fin c'.c ⊕ Fin c'.d) K), (∀ f, constantCoeff (τ' f) = f) →
      IsLogTaylorTranslation c' 1 τ' → ∀ f ∈ pullback F.X J R', ∀ d : (Fin c'.r ⊕ Fin c'.c ⊕ Fin c'.d) →₀ ℕ,
      coeff d (τ' f) ∈ spanIn R (taylorCoeffsUpToDegree (⇑τ) (pullback F.X J R) d.degree) := by
    intro R' hR' c' τ' h0' hT' f hf d
    obtain rfl := huniq R' hR'
    exact coeff_mem_spanIn_of_isLogTaylorTranslation L FC F hpt hπ c τ h0 hT c' τ' h0' hT' f hf d
  refine ⟨fun n => ?_, fun r hr0 hr1 => ?_⟩
  · obtain ⟨x, hxE, hmax⟩ := Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.TaylorCoeffSpans.exists_mem_forall_mem_spanIn_toFun_le L.base hN w hc (hER n) (h0E n)
    have hG : IsGreatest {t | ∃ R, IsCenterOnBlowup F s w R ∧ HasTaylorFamily (pullback F.X F.π) R fun _ τ =>
        ∃ f ∈ pullback F.X J R, ∃ d, Finsupp.degree d ≤ n ∧ t = w.v (coeff d (τ f))} (w.v x) := by
      refine ⟨?_, ?_⟩
      · obtain ⟨f, hf, d, hd, rfl⟩ := hxE
        exact ⟨R, hR, c, τ, h0, hT, f, hf, d, hd, rfl⟩
      · rintro t ⟨R', hR', c', τ', h0', hT', f, hf, d, hd, rfl⟩
        exact hmax _ (spanIn_mono (taylorCoeffsUpToDegree_mono _ _ _ _ hd) (hoth R' hR' c' τ' h0' hT' f hf d))
    have hD : maxDerivNorm F s J n w = w.v x := hG.csSup_eq
    rw [hD]
    refine ⟨fun f hf d hd => hmax _ (Submodule.subset_span ⟨f, hf, d, hd, rfl⟩), ?_⟩
    obtain ⟨f, hf, d, hd, rfl⟩ := hxE
    exact ⟨f, hf, d, hd, rfl⟩
  · obtain ⟨m, x, hxE, hmax⟩ := Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.TaylorCoeffSpans.exists_mem_forall_mem_spanIn_toFun_mul_pow_le L.base hN w hc (taylorCoeffsUpToDegree_mono _ _) hER h0E hr0 hr1
    obtain ⟨f0, hf0, d0, hd0, rfl⟩ := hxE
    have hval : w.v (coeff d0 (τ f0)) * r ^ d0.degree = w.v (coeff d0 (τ f0)) * r ^ m := by
      apply le_antisymm
      · exact hmax _ _ (Submodule.subset_span ⟨f0, hf0, d0, le_rfl, rfl⟩)
      · exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr0 hr1 hd0) (w.nonneg _)
    have hG : IsGreatest {t | ∃ R, IsCenterOnBlowup F s w R ∧ HasTaylorFamily (pullback F.X F.π) R fun _ τ =>
        ∃ f ∈ pullback F.X J R, ∃ d, t = w.v (coeff d (τ f)) * r ^ Finsupp.degree d}
        (w.v (coeff d0 (τ f0)) * r ^ d0.degree) := by
      refine ⟨⟨R, hR, c, τ, h0, hT, f0, hf0, d0, rfl⟩, ?_⟩
      rintro t ⟨R', hR', c', τ', h0', hT', f, hf, d, rfl⟩
      rw [hval]
      exact hmax _ _ (hoth R' hR' c' τ' h0' hT' f hf d)
    have hD : ballSup F s J r w = w.v (coeff d0 (τ f0)) * r ^ d0.degree := hG.csSup_eq
    rw [hD]
    refine ⟨fun f hf d => ?_, f0, hf0, d0, rfl⟩
    rw [hval]
    exact hmax _ _ (Submodule.subset_span ⟨f, hf, d, le_rfl, rfl⟩)

end TaylorCoeffSpans

variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem derivNormAndBallSupViaTaylor_of_familyHypotheses (L : CommutativeAlgebraHypotheses k) (FC : FamilyHypotheses k) : DerivNormAndBallSupViaTaylor k := Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.TaylorCoeffSpans.derivNormAndBallSupViaTaylor_of_familyHypotheses L FC

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending

end TaylorDerivativeNorm

section CoefficientSpanStabilization

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u

namespace TaylorCoeffSpans
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {σ : Type}

theorem spanIn_subset_spanIn_of_subset {R : Subalgebra k K} {A B : Set K} (h : A ⊆ spanIn R B) : spanIn R A ⊆ spanIn R B :=
  fun _ hx => (Submodule.span_le.mpr h) hx

theorem coeff_mem_spanIn_taylorCoeffsUpToDegree {R : Subalgebra k K} (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K) (hτ : ∀ a ∈ R, HasCoeffsIn (R : Set K) (τ a))
    (S : Set K) (m : ℕ) : ∀ f ∈ spanIn R S, ∀ e : σ →₀ ℕ, e.degree ≤ m →
      coeff e (τ f) ∈ spanIn R (taylorCoeffsUpToDegree (⇑τ) S m) := by
  intro f hf
  change f ∈ Submodule.span R S at hf
  induction hf using Submodule.span_induction with
  | mem x hx => intro e he; exact Submodule.subset_span ⟨x, hx, e, he, rfl⟩
  | zero => intro e _; rw [map_zero, map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    intro e he
    rw [map_add, map_add]
    exact Submodule.add_mem _ (hx e he) (hy e he)
  | smul a x _ hx =>
    intro e he
    classical
    have : a • x = (a : K) * x := by simp [Algebra.smul_def]
    rw [this, map_mul, coeff_mul]
    refine Submodule.sum_mem _ fun p hp => ?_
    have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    have hdeg : p.2.degree ≤ m := by
      have : p.1.degree + p.2.degree = e.degree := by rw [← map_add, hp']
      omega
    have h1 := Submodule.smul_mem _ (⟨coeff p.1 (τ a), hτ a a.2 p.1⟩ : R) (hx p.2 hdeg)
    simpa [Algebra.smul_def] using h1

def CoeffSpansStabilizeFrom {j : ℕ} (F : TorusVarietyWithBoundary k K j) (J : IdealSheaf k K) (R : Subalgebra k K) (n : ℕ) : Prop :=
  ∃ (c : LogCoordinates R (pullback F.X F.π R)) (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin c.r ⊕ Fin c.c ⊕ Fin c.d) K),
    (∀ f, constantCoeff (τ f) = f) ∧ IsLogTaylorTranslation c 1 τ ∧
    ∀ m, spanIn R (taylorCoeffsUpToDegree (⇑τ) (pullback F.X J R) m) ⊆ spanIn R (taylorCoeffsUpToDegree (⇑τ) (pullback F.X J R) n)

theorem coeffSpansStabilizeFrom_mono {j : ℕ} {F : TorusVarietyWithBoundary k K j} {J : IdealSheaf k K} {R : Subalgebra k K} {n N : ℕ} (h : CoeffSpansStabilizeFrom F J R n)
    (hn : n ≤ N) : CoeffSpansStabilizeFrom F J R N := by
  obtain ⟨c, τ, h0, hT, hs⟩ := h
  exact ⟨c, τ, h0, hT, fun m => (hs m).trans (spanIn_mono (taylorCoeffsUpToDegree_mono _ _ _ _ hn))⟩

variable [Desingularization.LogResolution.FFiniteCharPos k]

theorem exists_coeffSpansStabilizeFrom_of_isLogChart (L : CommutativeAlgebraHypotheses k) (FC : FamilyHypotheses k) {j : ℕ} (F : TorusVarietyWithBoundary k K j) {J : IdealSheaf k K} {A : Subalgebra k K}
    {r c d : ℕ} {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)} {y : Fin c → K} {W : Fin d → K} {a₀ : Fin r → ℤ}
    (hLC : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.IsLogChart (pullback F.X F.π) A e Q y W a₀) {S : Set K} (hSA : S ⊆ A)
    (hS : ∀ R ∈ spec A, pullback F.X J R = spanIn R S) : ∃ n, ∀ R ∈ spec A, CoeffSpansStabilizeFrom F J R n := by
  obtain ⟨τA, hτA, hkA'⟩ := (L.chartTaylor K (pullback F.X F.π) A r c d e Q y W a₀ hLC).1 1
  have hkA : ∀ f ∈ A, HasCoeffsIn (A : Set K) (τA f) := hkA' A.one_mem
  have hN : IsNoetherianRing A := (L.base.chart hLC.1).1
  obtain ⟨D, hD⟩ := exists_forall_spanIn_subset_of_monotone L.base hN (taylorCoeffsUpToDegree_mono (⇑τA) S) (taylorCoeffsUpToDegree_subset (⇑τA) hkA hSA)
  refine ⟨D, fun R hR => ?_⟩
  have hAR : A ≤ R := ((L.base.spec_iff).mp hR).2.1
  obtain ⟨CR, τR, h0R, hTR, hkR, cc, hcc, hrel⟩ :=
    Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.LogOrder.exists_logCoordinates_isReparametrization_of_mem_spec L.chartGood L.taylorPt hLC τA hτA R hR
  obtain ⟨h, hu⟩ := hcc.2
  obtain ⟨c', hc', hinv⟩ := FC.hSeriesHomExtension.inv cc h.symm hcc.1 hu
  have hback : ∀ f, τR f = subst c' (τA f) := fun f => by rw [hrel, hinv]
  have hkAR : ∀ a ∈ R, HasCoeffsIn (R : Set K) (τA a) := fun a ha => by
    rw [hrel]; exact Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.LogOrder.coefIn_subst FC.seriesExpansion_exists cc hcc.1 (τR a) (hkR a ha)
  have h1 : ∀ m, spanIn R (taylorCoeffsUpToDegree (⇑τR) (pullback F.X J R) m) ⊆ spanIn R (taylorCoeffsUpToDegree (⇑τA) S m) := by
    intro m
    refine spanIn_subset_spanIn_of_subset ?_
    rintro x ⟨f, hf, d', hd', rfl⟩
    rw [hback]
    refine spanIn_subset_spanIn_of_subset ?_ (coeff_subst_mem_spanIn_coeff_degree_le FC.seriesExpansion_exists c' hc' (τA f) m d' hd')
    rintro z ⟨e', he', rfl⟩
    rw [hS R hR] at hf
    exact coeff_mem_spanIn_taylorCoeffsUpToDegree τA hkAR S m f hf e' he'
  have h2 : ∀ m, spanIn R (taylorCoeffsUpToDegree (⇑τA) S m) ⊆ spanIn R (taylorCoeffsUpToDegree (⇑τR) (pullback F.X J R) m) := by
    intro m
    refine spanIn_subset_spanIn_of_subset ?_
    rintro x ⟨g, hg, d', hd', rfl⟩
    rw [hrel]
    refine spanIn_mono ?_ (coeff_subst_mem_spanIn_coeff_degree_le FC.seriesExpansion_exists cc hcc.1 (τR g) m d' hd')
    rintro z ⟨e', he', rfl⟩
    refine ⟨g, ?_, e', he', rfl⟩
    rw [hS R hR]; exact Submodule.subset_span hg
  refine ⟨CR, τR, h0R, hTR, fun m => ?_⟩
  refine (h1 m).trans (spanIn_subset_spanIn_of_subset ?_ |>.trans (h2 D))
  intro x hx
  have := hD m (Submodule.subset_span hx)
  exact Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.NormalizedBlowupCharts.spanIn_subset_spanIn_of_le hAR _ this

end TaylorCoeffSpans
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending

end CoefficientSpanStabilization

section LogOrderBound

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u

namespace TaylorCoeffSpans
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] {K : Type u} [Field K] [Algebra k K]

theorem exists_isUnitIn_coeffSpansStabilizeFrom_localizationAway (L : CommutativeAlgebraHypotheses k) (FC : FamilyHypotheses k) {j : ℕ} (F : TorusVarietyWithBoundary k K j) {s J : IdealSheaf k K} (hs : F.IsAdmissibleIdeal F.X s)
    (hJ : F.IsAdmissibleIdeal F.X J) {A R : Subalgebra k K} (hAc : GlobalPresentations.IsAffineChart A) (hAW : spec A ⊆ normalizedBlowup F.X s) (hRA : R ∈ spec A)
    (hg : IsLogRegular (pullback F.X F.π) R) : ∃ t ∈ A, IsUnitIn R t ∧ ∃ n, ∀ R' ∈ spec (localizationAway A t), CoeffSpansStabilizeFrom F J R' n := by
  have hW : F.IsNormalizedBlowup (normalizedBlowup F.X s) := ⟨s, hs, rfl⟩
  obtain ⟨Sπ, hSπf, hSπA, -, hπS⟩ := (L.model.var hW).2.2.2.1.1 A hAc hAW
  obtain ⟨C⟩ := hg
  obtain ⟨t, htA, htu, a₀, hLC⟩ := L.goodChart K (pullback F.X F.π) A R hAc hRA ⟨Sπ, hSπf, hSπA, hπS⟩ C
  have ht0 : t ≠ 0 := htu.2.1
  have hA1 := L.base.away_chart hAc htA ht0
  have hA1W : spec (localizationAway A t) ⊆ normalizedBlowup F.X s := by
    rw [hA1.2]; exact fun R' h => hAW h.1
  have hWv : IsNormalSeparatedVariety (normalizedBlowup F.X s) := (L.model.var hW).1
  obtain ⟨SJ, -, hSJA, -, hSJ⟩ :=
    (L.model.pullbackIdealQuasiCoherent K j F (normalizedBlowup F.X s) (normalizedBlowup F.X s) J hW (Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ModelProperties.isOpenIn_self hWv) hJ).1 (localizationAway A t) hA1.1 hA1W
  obtain ⟨n, hn⟩ := exists_coeffSpansStabilizeFrom_of_isLogChart L FC F hLC hSJA hSJ
  exact ⟨t, htA, htu, n, hn⟩

theorem exists_coeffSpansStabilizeFrom_of_isLogRegular (L : CommutativeAlgebraHypotheses k) (FC : FamilyHypotheses k) {j : ℕ} (F : TorusVarietyWithBoundary k K j) {s J : IdealSheaf k K} (hs : F.IsAdmissibleIdeal F.X s)
    (hJ : F.IsAdmissibleIdeal F.X J) : ∃ ν, ∀ R ∈ normalizedBlowup F.X s, IsLogRegular (pullback F.X F.π) R → CoeffSpansStabilizeFrom F J R ν := by
  have hW : F.IsNormalizedBlowup (normalizedBlowup F.X s) := ⟨s, hs, rfl⟩
  obtain ⟨⟨sC, hsfin, -, hsc, hWeq⟩, -⟩ := (L.model.var hW).1
  have hAW : ∀ A ∈ sC, spec A ⊆ normalizedBlowup F.X s := fun A hA R hR => by
    rw [hWeq]; exact Set.mem_biUnion hA hR
  have key : ∀ A ∈ sC, ∃ N : ℕ, ∀ R ∈ spec A, IsLogRegular (pullback F.X F.π) R → CoeffSpansStabilizeFrom F J R N := by
    intro A hA
    set T : Set K := {t | t ∈ A ∧ t ≠ 0 ∧ ∃ n : ℕ, ∀ R' ∈ spec (localizationAway A t), CoeffSpansStabilizeFrom F J R' n} with hTdef
    obtain ⟨T', hT'T, hT'fin, hcov⟩ := L.base.qc (T := T) (hsc A hA) (fun t ht => ht.1)
    have hex : ∀ t ∈ T', ∃ n : ℕ, ∀ R' ∈ spec (localizationAway A t), CoeffSpansStabilizeFrom F J R' n := fun t ht => (hT'T ht).2.2
    choose! nf hnf using hex
    obtain ⟨N, hN⟩ := (hT'fin.image nf).bddAbove
    refine ⟨N, fun R hRA hg => ?_⟩
    obtain ⟨t, htA, htu, n, hn⟩ := exists_isUnitIn_coeffSpansStabilizeFrom_localizationAway L FC F hs hJ (hsc A hA) (hAW A hA) hRA hg
    obtain ⟨t', ht'T', ht'u⟩ := hcov R hRA ⟨t, ⟨htA, htu.2.1, n, hn⟩, htu⟩
    have ht'T := hT'T ht'T'
    have hRt : R ∈ spec (localizationAway A t') := by
      rw [(L.base.away_chart (hsc A hA) ht'T.1 ht'T.2.1).2]; exact ⟨hRA, ht'u⟩
    exact coeffSpansStabilizeFrom_mono (hnf t' ht'T' R hRt) (hN ⟨t', ht'T', rfl⟩)
  choose! NA hNA using key
  obtain ⟨M, hM⟩ := (hsfin.image NA).bddAbove
  refine ⟨M, fun R hRW hg => ?_⟩
  have hRW' := hRW
  rw [hWeq] at hRW'
  simp only [Set.mem_iUnion] at hRW'
  obtain ⟨A, hA, hRA⟩ := hRW'
  exact coeffSpansStabilizeFrom_mono (hNA A hA R hRA hg) (hM ⟨A, hA, rfl⟩)

theorem logOrderEventuallyEqBound (L : CommutativeAlgebraHypotheses k) (FC : FamilyHypotheses k) : LogOrderEventuallyEqBound k := by
  intro K _ _ j F s J hs hJ
  obtain ⟨ν, hν⟩ := exists_coeffSpansStabilizeFrom_of_isLogRegular L FC F hs hJ
  refine ⟨ν, fun w hw ⟨R, hR, hg⟩ => ?_⟩
  obtain ⟨c, τ, h0, hT, hst⟩ := hν R hR.1 hg
  obtain ⟨-, hpt, -, hJR⟩ := isCenterOnModel_unique_isPoint_pullback_subset L F hs hJ hw hR
  have hk := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts.LogOrder.coefIn_of_isLogTaylorTranslation L.taylorPt hpt c τ h0 hT
  have htay := Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.derivNormAndBallSupViaTaylor_of_familyHypotheses L FC K j F s J hs hJ w hw R hR c τ h0 hT
  obtain ⟨hDle, f1, hf1, d1, hd1, hDeq⟩ := htay.1 ν
  obtain ⟨hBle, f2, hf2, d2, hBeq⟩ := htay.2 1 zero_le_one le_rfl
  apply le_antisymm
  · rw [← hDeq]
    have := hBle f1 hf1 d1
    rwa [one_pow, mul_one] at this
  · rw [← hBeq, one_pow, mul_one]
    have hx : coeff d2 (τ f2) ∈ spanIn R (taylorCoeffsUpToDegree (⇑τ) (pullback F.X J R) ν) :=
      hst d2.degree (Submodule.subset_span ⟨f2, hf2, d2, le_rfl, rfl⟩)
    have hD0 : 0 ≤ maxDerivNorm F s J ν w := by rw [← hDeq]; exact w.nonneg _
    have := toFun_mul_le_of_mem_spanIn w hR.2 (taylorCoeffsUpToDegree_subset (⇑τ) hk hJR ν) zero_le_one hD0
      (fun t ⟨f, hf, d, hd, ht⟩ => by rw [mul_one, ht]; exact hDle f hf d hd) _ hx
    rwa [mul_one] at this

end TaylorCoeffSpans

variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem logOrderEventuallyEqBound_of_familyHypotheses (L : CommutativeAlgebraHypotheses k) (FC : FamilyHypotheses k) : LogOrderEventuallyEqBound k := TaylorCoeffSpans.logOrderEventuallyEqBound L FC

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending

end LogOrderBound
