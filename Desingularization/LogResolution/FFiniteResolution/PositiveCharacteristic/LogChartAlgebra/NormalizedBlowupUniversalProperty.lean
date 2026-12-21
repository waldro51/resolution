module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.PrincipalIdealAt

@[expose] public section

section NormalizedBlowupPrincipalization

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizedBlowupUniversalProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Submodule
open scoped Pointwise
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isPrincipalAt_congr {X Y : IdealSheaf k K} {R : Subalgebra k K} (h : X R = Y R) : IsPrincipalAt X R ↔ IsPrincipalAt Y R := by
  unfold IsPrincipalAt
  rw [h]

theorem isPrincipalAt_pullback_of_dominates (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) {W W'' : BirationalSpace k K} {J : IdealSheaf k K} (hW : IsNormalSeparatedVariety W)
    (hW'' : IsNormalSeparatedVariety W'') (hO : LiesOver W'' W) {R'' R' : Subalgebra k K} (hR'' : R'' ∈ W'') (hL : IsLocalSubalgebra R')
    (d : Dominates R' R'') (hp : IsPrincipalAt (pullback W J) R'') : IsPrincipalAt (pullback W J) R' := by
  obtain ⟨g, hg⟩ := hp
  obtain ⟨R0, hR0, d0⟩ := hO R'' hR''
  rw [hI.pull_at hW hR0 (isLocalSubalgebra_of_mem hB hV hW'' hR'') d0] at hg
  refine ⟨g, ?_⟩
  rw [hI.pull_at hW hR0 hL (dominates_trans d d0)]
  unfold spanIn at hg ⊢
  rw [← span_span_of_le d.1 (J R0), hg, span_span_of_le d.1]

theorem isPrincipalAt_pullback_iff_liesOver_normalizedBlowup (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) {W W' : BirationalSpace k K} {I : IdealSheaf k K}
    (hW : IsNormalSeparatedVariety W) (hIi : IsCoherentIdeal W I) (hP : ∀ R ∈ W', IsPoint R) (hO : LiesOver W' W) :
    (∀ R ∈ W', IsPrincipalAt (pullback W I) R) ↔ LiesOver W' (normalizedBlowup W I) := by
  have hv := hN.var hW hIi
  constructor
  · intro h R' hR'
    obtain ⟨R0, hR0, d0⟩ := hO R' hR'
    have pt := hB.pt (hP R' hR')
    obtain ⟨g, hg⟩ := h R' hR'
    rw [hI.pull_at hW hR0 pt.1 d0] at hg
    exact hN.up hW hIi hR0 pt.1 pt.2.1 d0 ⟨g, hg⟩
  · intro h R' hR'
    obtain ⟨R'', hR'', d⟩ := h R' hR'
    exact isPrincipalAt_pullback_of_dominates hB hV hI hW hv.1 hv.2.1.1 hR'' (hB.pt (hP R' hR')).1 d (hv.2.2.1 R'' hR'')

theorem normalizedBlowup_eq_of_isPrincipalAt_pullback (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) {W : BirationalSpace k K} {I J : IdealSheaf k K}
    (hW : IsNormalSeparatedVariety W) (hIi : IsCoherentIdeal W I) (hJi : IsCoherentIdeal W J) (h1 : ∀ R ∈ normalizedBlowup W J, IsPrincipalAt (pullback W I) R)
    (h2 : ∀ R ∈ normalizedBlowup W I, IsPrincipalAt (pullback W J) R) : normalizedBlowup W I = normalizedBlowup W J := by
  have vI := hN.var hW hIi
  have vJ := hN.var hW hJi
  apply hV.eq_of_over vI.1 vJ.1
  · exact (isPrincipalAt_pullback_iff_liesOver_normalizedBlowup hB hV hI hN hW hJi (fun R hR => isPoint_of_mem hV vI.1 hR) vI.2.1.1).1 h2
  · exact (isPrincipalAt_pullback_iff_liesOver_normalizedBlowup hB hV hI hN hW hIi (fun R hR => isPoint_of_mem hV vJ.1 hR) vJ.2.1.1).1 h1

theorem normalizedBlowup_mulIdeal (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) {W : BirationalSpace k K} {I J : IdealSheaf k K}
    (hW : IsNormalSeparatedVariety W) (hIi : IsCoherentIdeal W I) (hJi : IsCoherentIdeal W J) :
    normalizedBlowup W (mulIdeal I J) = normalizedBlowup (normalizedBlowup W I) (pullback W J) := by
  have vM := hN.var hW hIi
  have hJM : IsCoherentIdeal (normalizedBlowup W I) (pullback W J) := (hI.pull_idl hW (isOpenIn_self hV vM.1) vM.2.1.1 hJi).1
  have vV := hN.var vM.1 hJM
  have hMulCoherent : IsCoherentIdeal W (mulIdeal I J) := (hI.ops hIi hJi).1
  have vN := hN.var hW hMulCoherent
  have oVW : LiesOver (normalizedBlowup (normalizedBlowup W I) (pullback W J)) W := over_trans vV.2.1.1 vM.2.1.1
  apply hV.eq_of_over vN.1 vV.1
  · have pIJ : ∀ R ∈ normalizedBlowup W (mulIdeal I J), IsPrincipalAt (pullback W I) R ∧ IsPrincipalAt (pullback W J) R := by
      intro R hR
      obtain ⟨R0, hR0, d0⟩ := vN.2.1.1 R hR
      have hL := isLocalSubalgebra_of_mem hB hV vN.1 hR
      obtain ⟨g, hg⟩ := vN.2.2.1 R hR
      have g0 := ne_zero_of_isCoherentIdeal_eq_spanIn_singleton hV hI vN.1 (hI.pull_idl hW (isOpenIn_self hV vN.1) vN.2.1.1 hMulCoherent).1 hR hg
      rw [(hI.pull_ops hW hL ⟨R0, hR0, d0⟩).1] at hg
      obtain ⟨a, ha⟩ := isPrincipal_span_of_mulIdeal_eq_singleton hB hL g0 hg
      rw [mulIdeal_comm] at hg
      obtain ⟨b, hb⟩ := isPrincipal_span_of_mulIdeal_eq_singleton hB hL g0 hg
      exact ⟨isPrincipalAt_of_span_eq_singleton rfl ha, isPrincipalAt_of_span_eq_singleton rfl hb⟩
    have oNM := (isPrincipalAt_pullback_iff_liesOver_normalizedBlowup hB hV hI hN hW hIi (fun R hR => isPoint_of_mem hV vN.1 hR) vN.2.1.1).1
      (fun R hR => (pIJ R hR).1)
    refine (isPrincipalAt_pullback_iff_liesOver_normalizedBlowup hB hV hI hN vM.1 hJM (fun R hR => isPoint_of_mem hV vN.1 hR) oNM).1 fun R hR => ?_
    rw [isPrincipalAt_congr (hI.pull_pull hW vM.1 vM.2.1.1 (isLocalSubalgebra_of_mem hB hV vN.1 hR) (oNM R hR))]
    exact (pIJ R hR).2
  · refine (isPrincipalAt_pullback_iff_liesOver_normalizedBlowup hB hV hI hN hW hMulCoherent (fun R hR => isPoint_of_mem hV vV.1 hR) oVW).1 fun R hR => ?_
    obtain ⟨R0, hR0, d0⟩ := oVW R hR
    have hL := isLocalSubalgebra_of_mem hB hV vV.1 hR
    rw [isPrincipalAt_congr (hI.pull_ops hW hL ⟨R0, hR0, d0⟩).1]
    refine isPrincipalAt_mulIdeal ((isPrincipalAt_pullback_iff_liesOver_normalizedBlowup hB hV hI hN hW hIi (fun R hR => isPoint_of_mem hV vV.1 hR) oVW).2 vV.2.1.1 R hR) ?_
    have := vV.2.2.1 R hR
    rwa [isPrincipalAt_congr (hI.pull_pull hW vM.1 vM.2.1.1 hL (vV.2.1.1 R hR))] at this

theorem normalizedBlowup_powIdeal (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) {W : BirationalSpace k K} {I : IdealSheaf k K} {n : ℕ}
    (hW : IsNormalSeparatedVariety W) (hIi : IsCoherentIdeal W I) (hn : 0 < n) : normalizedBlowup W (powIdeal I n) = normalizedBlowup W I := by
  have hP : IsCoherentIdeal W (powIdeal I n) := (hI.ops hIi hIi).2.2.1 n
  have vP := hN.var hW hP
  have vI := hN.var hW hIi
  apply normalizedBlowup_eq_of_isPrincipalAt_pullback hB hV hI hN hW hP hIi
  · intro R hR
    obtain ⟨R0, hR0, d0⟩ := vI.2.1.1 R hR
    rw [isPrincipalAt_congr ((hI.pull_ops (J := I) hW (isLocalSubalgebra_of_mem hB hV vI.1 hR) ⟨R0, hR0, d0⟩).2.2 n)]
    exact isPrincipalAt_powIdeal (vI.2.2.1 R hR) n
  · intro R hR
    obtain ⟨R0, hR0, d0⟩ := vP.2.1.1 R hR
    have hL := isLocalSubalgebra_of_mem hB hV vP.1 hR
    obtain ⟨g, hg⟩ := vP.2.2.1 R hR
    have g0 := ne_zero_of_isCoherentIdeal_eq_spanIn_singleton hV hI vP.1 (hI.pull_idl hW (isOpenIn_self hV vP.1) vP.2.1.1 hP).1 hR hg
    rw [(hI.pull_ops (J := I) hW hL ⟨R0, hR0, d0⟩).2.2 n] at hg
    obtain ⟨a, ha⟩ := isPrincipal_span_of_powIdeal_eq_singleton hB hL g0 hn hg
    exact isPrincipalAt_of_span_eq_singleton rfl ha

theorem isPrincipalAt_pullback_of_integralClosureIdeal_eq (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hC : IntegralClosureProperties k) (hN : NormalizedBlowupProperties k) {W : BirationalSpace k K}
    {I J : IdealSheaf k K} (hW : IsNormalSeparatedVariety W) (hJi : IsCoherentIdeal W J)
    (h : ∀ R ∈ W, GlobalPresentations.integralClosureIdeal R (I R) = GlobalPresentations.integralClosureIdeal R (J R)) : ∀ R ∈ normalizedBlowup W J, IsPrincipalAt (pullback W I) R := by
  intro R hR
  have vJ := hN.var hW hJi
  obtain ⟨R0, hR0, d⟩ := vJ.2.1.1 R hR
  have hL := isLocalSubalgebra_of_mem hB hV vJ.1 hR
  have hn := normal_of_mem hB hV vJ.1 hR
  obtain ⟨g, hg⟩ := vJ.2.2.1 R hR
  rw [hI.pull_at hW hR0 hL d] at hg
  refine ⟨g, ?_⟩
  rw [hI.pull_at hW hR0 hL d]
  have e1 : GlobalPresentations.integralClosureIdeal R (J R0) = spanIn R {g} := by
    rw [← (hC.span (R := R) (I := J R0)).2.1, hg, (hC.span (R := R) (I := {g})).2.1, hC.princ hn]
  have hJI : J R0 ⊆ GlobalPresentations.integralClosureIdeal R (I R0) := by
    intro y hy
    have := subset_integralClosure hC (R := R0) hy
    rw [← h R0 hR0] at this
    exact hC.mono d.1 (subset_integralClosure hC) this
  apply spanIn_eq_singleton_of_mem_integralClosureIdeal hB hC hL
  · intro x hx
    have := subset_integralClosure hC (R := R0) hx
    rw [h R0 hR0] at this
    rw [← e1]
    exact hC.mono d.1 (subset_integralClosure hC) this
  · have hgs : g ∈ spanIn R (J R0) := by
      rw [hg]
      exact subset_span rfl
    exact hC.mono le_rfl hJI ((hC.span (R := R) (I := J R0)).2.2.1 hgs)

theorem normalizedBlowup_eq_of_integralClosureIdeal_eq (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hC : IntegralClosureProperties k) (hN : NormalizedBlowupProperties k) {W : BirationalSpace k K}
    {I J : IdealSheaf k K} (hW : IsNormalSeparatedVariety W) (hIi : IsCoherentIdeal W I) (hJi : IsCoherentIdeal W J)
    (h : ∀ R ∈ W, GlobalPresentations.integralClosureIdeal R (I R) = GlobalPresentations.integralClosureIdeal R (J R)) : normalizedBlowup W I = normalizedBlowup W J :=
  normalizedBlowup_eq_of_isPrincipalAt_pullback hB hV hI hN hW hIi hJi (isPrincipalAt_pullback_of_integralClosureIdeal_eq hB hV hI hC hN hW hJi h)
    (isPrincipalAt_pullback_of_integralClosureIdeal_eq hB hV hI hC hN hW hIi fun R hR => (h R hR).symm)

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizedBlowupUniversalProperties

end NormalizedBlowupPrincipalization

section ClosedUnitBall

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizedBlowupUniversalProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Submodule
open scoped Pointwise
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem toFun_zero (w : SeminormPoint k K) : w.v 0 = 0 := (w.supp 0 (zero_mem _)).2 fun hu => hu.2.1 rfl

def closedUnitBall (w : SeminormPoint k K) : Subalgebra k K where
  carrier := {x | x ∈ w.R ∧ w.v x ≤ 1}
  mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, by
    rw [w.mul a ha.1 b hb.1]; nlinarith [w.nonneg a, w.nonneg b, ha.2, hb.2]⟩
  one_mem' := ⟨one_mem _, w.one.le⟩
  add_mem' := fun {a b} ha hb => ⟨add_mem ha.1 hb.1, (w.add a ha.1 b hb.1).trans (max_le ha.2 hb.2)⟩
  zero_mem' := ⟨zero_mem _, by rw [toFun_zero]; exact zero_le_one⟩
  algebraMap_mem' := fun c => ⟨w.R.algebraMap_mem c, w.triv c⟩

theorem toFun_pow (w : SeminormPoint k K) {x : K} (hx : x ∈ w.R) (n : ℕ) : w.v (x ^ n) = w.v x ^ n := by
  induction n with
  | zero => simp [w.one]
  | succ n ih => rw [pow_succ, w.mul _ (pow_mem hx n) _ hx, ih, pow_succ]

theorem toFun_neg (w : SeminormPoint k K) {x : K} (hx : x ∈ w.R) : w.v (-x) = w.v x := by
  have h1 : w.v (-1) = 1 := by
    have e := w.mul (-1) (neg_mem (one_mem _)) (-1) (neg_mem (one_mem _))
    rw [neg_one_mul, neg_neg, w.one] at e
    have := w.nonneg (-1)
    nlinarith
  rw [neg_eq_neg_one_mul, w.mul _ (neg_mem (one_mem _)) _ hx, h1, one_mul]

theorem sum_mem_support_and_toFun_sum_le (w : SeminormPoint k K) {ι : Type*} (s : Finset ι) (f : ι → K) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ i ∈ s, f i ∈ w.R ∧ w.v (f i) ≤ M) : (∑ i ∈ s, f i) ∈ w.R ∧ w.v (∑ i ∈ s, f i) ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact ⟨zero_mem _, by rw [toFun_zero]; exact hM⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hs := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have hai := h a (Finset.mem_insert_self a s)
    exact ⟨add_mem hai.1 hs.1, (w.add _ hai.1 _ hs.1).trans (max_le hai.2 hs.2)⟩

theorem toFun_le_one_of_isIntegral (w : SeminormPoint k K) {C : Subalgebra k K} (hC : C ≤ closedUnitBall w) {x : K} (hx : x ∈ w.R)
    (hi : IsIntegral C x) : w.v x ≤ 1 := by
  by_contra hlt'
  have hlt := not_le.1 hlt'
  obtain ⟨p, hm, hp⟩ := hi
  rw [hm.as_sum] at hp
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul,
    Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at hp
  set n := p.natDegree
  have hS := sum_mem_support_and_toFun_sum_le w (Finset.range n) (fun i => algebraMap C K (p.coeff i) * x ^ i)
    (M := w.v x ^ (n - 1)) (pow_nonneg (w.nonneg x) _) ?_
  · rcases Nat.eq_zero_or_pos n with h0 | hpos
    · rw [h0] at hp; simp at hp
    · have e : x ^ n = -(∑ i ∈ Finset.range n, algebraMap C K (p.coeff i) * x ^ i) :=
        eq_neg_of_add_eq_zero_left hp
      have := congrArg w.v e
      rw [toFun_neg w hS.1, toFun_pow w hx] at this
      have : w.v x ^ (n - 1) < w.v x ^ n := pow_lt_pow_right₀ hlt (by omega)
      linarith [hS.2]
  · intro i hi
    have hc : (algebraMap C K (p.coeff i)) ∈ closedUnitBall w := hC (p.coeff i).2
    refine ⟨mul_mem hc.1 (pow_mem hx i), ?_⟩
    rw [w.mul _ hc.1 _ (pow_mem hx i), toFun_pow w hx]
    have h1 : w.v x ^ i ≤ w.v x ^ (n - 1) :=
      pow_le_pow_right₀ hlt.le (by simp only [Finset.mem_range] at hi; omega)
    nlinarith [w.nonneg (algebraMap C K (p.coeff i)), hc.2, pow_nonneg (w.nonneg x) i]

theorem closedUnitBall_le_support (w : SeminormPoint k K) : closedUnitBall w ≤ w.R := fun _ hy => hy.1

theorem normalizedBlowupChart_le_closedUnitBall (hB : SubalgebraSpecProperties k) (w : SeminormPoint k K) (hn : IsNormal w.R) {A : Subalgebra k K} {S : Set K} {s : K}
    (hA : A ≤ closedUnitBall w) (hS : S ⊆ A) (hs : ∀ t ∈ S, w.v t ≤ w.v s) (hsU : IsUnitIn w.R s) (hpos : 0 < w.v s) :
    normalizedBlowupChart A S s ≤ closedUnitBall w := by
  have hC0 : Algebra.adjoin k ((A : Set K) ∪ (fun f => f / s) '' S) ≤ closedUnitBall w := by
    rw [Algebra.adjoin_le_iff]
    rintro x (hx | ⟨t, ht, rfl⟩)
    · exact hA hx
    · have htR : t ∈ w.R := (hA (hS ht)).1
      have hq : t / s ∈ w.R := by rw [div_eq_mul_inv]; exact mul_mem htR hsU.2.2
      refine ⟨hq, ?_⟩
      have e : w.v t = w.v (t / s) * w.v s := by
        rw [← w.mul _ hq _ hsU.1, div_mul_cancel₀ _ hsU.2.1]
      have := hs t ht
      nlinarith [w.nonneg (t / s)]
  unfold normalizedBlowupChart GlobalPresentations.normalization
  rw [Algebra.adjoin_le_iff]
  intro x hx
  have hxR : x ∈ w.R := by
    apply hn
    rw [hB.normal_val]
    intro O hO hle
    exact (hB.normal_val.1 hx) O hO ((hC0.trans (closedUnitBall_le_support w)).trans hle)
  exact ⟨hxR, toFun_le_one_of_isIntegral w hC0 hxR hx⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizedBlowupUniversalProperties

end ClosedUnitBall

section NormalizedBlowupCenter

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizedBlowupUniversalProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Submodule
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem exists_mem_normalizedBlowup_hasCenter (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hN : NormalizedBlowupProperties k) (hP : ValuativePointProperties k) {W : BirationalSpace k K} {J : IdealSheaf k K}
    (hW : IsNormalSeparatedVariety W) (hJ : IsCoherentIdeal W J) (w : SeminormPoint k K) {R0 : Subalgebra k K} (hR0 : R0 ∈ W)
    (hc : w.HasCenterOn R0) (hwR : w.R ∈ W) (h1 : (1 : K) ∈ J w.R) : ∃ R', R' ∈ normalizedBlowup W J ∧ w.HasCenterOn R' := by
  obtain ⟨A, hA, hR0A, hAW⟩ := hV.pt hW hR0
  obtain ⟨S, hSf, hSA, ⟨f, hfS, -⟩, hJS⟩ := hJ A hA hAW
  have hAR0 : A ≤ R0 := le_of_mem_spec hB hR0A
  have hAw : A ≤ w.R := hAR0.trans hc.1
  have hAball : A ≤ closedUnitBall w := fun x hx => ⟨hAw hx, (hc.2 x (hAR0 hx)).1⟩
  have hwA : w.R ∈ spec A := hV.chart_mem hW hAW hwR hAw
  rw [hJS w.R hwA] at h1
  obtain ⟨s, hs, hmax⟩ := Set.exists_max_image S w.v hSf ⟨f, hfS⟩
  have hsR : s ∈ w.R := hAw (hSA hs)
  have hpos : 0 < w.v s := by
    by_contra hle
    have hz : ∀ t ∈ S, t ∈ nonUnitsIn w.R := fun t ht =>
      ⟨hAw (hSA ht), (w.supp t (hAw (hSA ht))).1
        (le_antisymm ((hmax t ht).trans (not_lt.1 hle)) (w.nonneg t))⟩
    have hL := hP.loc w
    have : (1 : K) ∈ nonUnitsIn w.R := by
      rw [← hB.nonU_add hL]
      exact span_mono hz h1
    exact one_not_mem_nonUnitsIn this
  have hsU : IsUnitIn w.R s := by
    by_contra hu
    exact hpos.ne' ((w.supp s hsR).2 hu)
  have s0 : s ≠ 0 := hsU.2.1
  have hn : IsNormal w.R := normal_of_mem hB hV hW hwR
  have hle := normalizedBlowupChart_le_closedUnitBall hB w hn hAball hSA hmax hsU hpos
  obtain ⟨R', hR'B, hcR'⟩ := hP.cen_ex (A := normalizedBlowupChart A S s) (hle.trans (closedUnitBall_le_support w)) fun x hx => (hle hx).2
  exact ⟨R', ((hN.charts hW hAW ⟨hSA, hJS⟩).2 ⟨s, hs, s0, hR'B⟩).1, hcR'⟩

theorem normalizedBlowupIsVariety (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) (hP : ValuativePointProperties k) : NormalizedBlowupIsVariety k := by
  intro K _ _ j F W J hW hG hJ hGJ
  have vN := hN.var hW hJ
  refine ⟨vN.1, vN.2.2.2 F.G hG hGJ, vN.2.2.1, fun R hR h1 => ?_, fun w hc hw => ?_⟩
  · rw [hN.of_princ hW hJ hR]
    have hat := hI.at_pt (isOpenIn_self hV hW) hJ hR
    refine ⟨1, Set.Subset.antisymm ?_ ?_⟩
    · rw [spanIn_one]; exact hat.1
    · rw [← hat.2.1]
      exact fun x hx => span_mono (Set.singleton_subset_iff.2 h1) hx
  · obtain ⟨R0, hR0, hcR0⟩ := hc
    obtain ⟨R1, hR1, e, h1⟩ := hw
    subst e
    obtain ⟨R', hR', hc'⟩ := exists_mem_normalizedBlowup_hasCenter hB hV hN hP hW hJ w hR0 hcR0 hR1 h1
    exact ⟨R', ⟨hR', hc'⟩, fun R'' hR'' => hP.cen_uniq vN.1 hR''.1 hR' hR''.2 hc'⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizedBlowupUniversalProperties

end NormalizedBlowupCenter

section NormalizedBlowupUniversalProperty

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.NormalizedBlowupUniversalProperties
universe u
variable (k : Type u) [Field k]

theorem normalizedBlowupUniversalProperties_of_valuativePoint (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hC : IntegralClosureProperties k) (hN : NormalizedBlowupProperties k) (hP : ValuativePointProperties k) :
    NormalizedBlowupUniversalProperties k where
  eq_of := fun hW hIi hJi h1 h2 => normalizedBlowup_eq_of_isPrincipalAt_pullback hB hV hI hN hW hIi hJi h1 h2
  over_iff := fun hW hIi hP' hO => isPrincipalAt_pullback_iff_liesOver_normalizedBlowup hB hV hI hN hW hIi hP' hO
  mul := fun hW hIi hJi => ⟨normalizedBlowup_mulIdeal hB hV hI hN hW hIi hJi, by rw [mulIdeal_comm]⟩
  icl := fun hW hIi hJi h => normalizedBlowup_eq_of_integralClosureIdeal_eq hB hV hI hC hN hW hIi hJi h
  pow := fun hW hIi hn => normalizedBlowup_powIdeal hB hV hI hN hW hIi hn
  modif_trans := fun _ _ h1 h2 => isModification_trans h1 h2
  icl_test := fun hW hM hL hR => mem_integralClosure_iff_forall_dominates hB hV hC hW hM hL hR
  surj := fun hW hM _ hR => exists_dominates_of_isModification hB hV hW hM hR
  normalizedBlowupVariety := normalizedBlowupIsVariety hB hV hI hN hP

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras

end NormalizedBlowupUniversalProperty
