module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.GluedPointsCharts
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.RelativeExtensionInduction

@[expose] public section

section PointwiseCalculusOfCubeCharts

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Submodule
open Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables (Variable)
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.TubeGluing
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]
theorem inr_sup_add_one_notMem (S : Finset Variable) (N : ℕ) :
    (Sum.inr (S.sup (fun x : Variable => Sum.elim (fun _ => 0) (fun p : ℕ × ℕ => p.1) x) + 1, N - 1) : Variable) ∉ S := by
  intro hv
  have : S.sup (fun x : Variable => Sum.elim (fun _ => 0) (fun p : ℕ × ℕ => p.1) x) + 1 ≤
      S.sup (fun x : Variable => Sum.elim (fun _ => 0) (fun p : ℕ × ℕ => p.1) x) :=
    Finset.le_sup (f := fun x : Variable => Sum.elim (fun _ => 0) (fun p : ℕ × ℕ => p.1) x) hv
  omega

variable (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (C : OrderCalculus k) (Y : CubeSystem k)
include L Fm C

theorem toPointwiseCalculus_interpolationAlongAdjoinedVariable (h4 : SliceConditionOfLowerCodim k) (m : ℕ) (hc : (Y.A ∅).HasCodimLE m) (hl : ∀ S, (Y.A S).ResolvedInLowerCodim m) :
    (toPointwiseCalculus L Fm C Y).InterpolationAlongAdjoinedVariable := by
  intro S t W K₀ hK hR
  obtain ⟨N, α, α₁, hN, h1, h2, h3, H⟩ := h4 (Y.A S) m (codim_frame_of_codim_frame_empty Fm Y S hc) (hl S) t.1 W.1
    ((fun u : NormalizedTube (Y.A S) => u.1) '' K₀) t.2 W.2 (by rintro _ ⟨u, -, rfl⟩; exact u.2)
    (by rintro _ ⟨u, hu, rfl⟩; exact ⟨hK hu, hR u hu⟩)
  set v : Variable := Sum.inr (S.sup (fun x : Variable => Sum.elim (fun _ => 0) (fun p : ℕ × ℕ => p.1) x) + 1, N - 1) with hv
  have hvS : v ∉ S := inr_sup_add_one_notMem S N
  letI := uniqueSdiffOfSingleVar (Finset.mem_insert_self v S) hvS (fun x hx => (Finset.mem_insert.1 hx).elim Or.inr Or.inl)
  have hbd : variableExponent v = N := by rw [hv]; show N - 1 + 1 = N; omega
  have hcube : IsCube (Y.A S) (Y.A (insert v S)) (Y.i (Finset.subset_insert v S))
      (fun a : ↥(insert v S \ S) => Y.μ a.1 (Finset.mem_sdiff.1 a.2).1) (fun _ => N) := by
    have e : (fun a : ↥(insert v S \ S) => variableExponent a.1) = fun _ => N := funext fun a => by
      rw [Subsingleton.elim a default]; exact hbd
    rw [← e]; exact Y.cube _
  obtain ⟨X, hX, HX⟩ := H (Y.A (insert v S)) (Y.i (Finset.subset_insert v S)) ↥(insert v S \ S) _ hcube
  refine ⟨v, α, α₁, ⟨X, hX⟩, hvS, ?_, h2, h3, fun u => ?_⟩
  · rw [← natCast_bound_eq v, hbd]; exact h1
  have R := HX u.1 u.2 _ (isRestriction_restrictPoint Fm Y (Finset.subset_insert v S) u)
  have el : (toPointwiseCalculus L Fm C Y).lg ((toPointwiseCalculus L Fm C Y).mu v (Finset.mem_insert_self v S)) u =
      Real.log (u.1.v (Y.μ v (Finset.mem_insert_self v S))) := logNorm_variableRationalIdeal L Fm C Y v _ u
  refine ⟨fun hz hα => R.1 ⟨_, hz, rfl⟩ (el ▸ hα), fun hz hα => R.2.1 hz (el ▸ hα),
    fun hz hα hα₁ => R.2.2 ⟨_, hz, rfl⟩ (el ▸ hα) (el ▸ hα₁)⟩

theorem isOverClosure_of_base_mem_closure {S : Finset Variable} (w : NormalizedTube (Y.A ∅)) (z : NormalizedTube (Y.A S))
    (hz : CubeVariables.PointwiseTower.base (G := toPointwiseCalculus L Fm C Y) z ∈ CubeVariables.PointwiseTower.sameValueSet (G := toPointwiseCalculus L Fm C Y) w) : Y.LiesOverClass w.1 z.1 := by
  refine ⟨z.2, (restrictPoint Fm Y (Finset.empty_subset S) z).1, ⟨(restrictPoint Fm Y (Finset.empty_subset S) z).2, fun J hJ => ?_⟩,
    isRestriction_restrictPoint Fm Y _ z⟩
  have e : logNorm (⟨(J, 1), hJ, one_pos⟩ : StableRationalIdeal (Y.A ∅)) (restrictPoint Fm Y (Finset.empty_subset S) z) =
      logNorm (⟨(J, 1), hJ, one_pos⟩ : StableRationalIdeal (Y.A ∅)) w := hz ⟨(J, 1), hJ, one_pos⟩
  unfold logNorm at e
  simp only [Nat.cast_one, div_one] at e
  exact idealNorm_eq_of_log_eq L hJ.1 hJ.1 (restrictPoint Fm Y (Finset.empty_subset S) z).2.1 w.2.1 e

theorem base_mem_closure_of_isOverClosure {S : Finset Variable} (w : NormalizedTube (Y.A ∅)) (z : (Y.A S).Point) (hz : Y.LiesOverClass w.1 z) :
    CubeVariables.PointwiseTower.base (G := toPointwiseCalculus L Fm C Y) (NormalizedTube.mk z hz.1) ∈ CubeVariables.PointwiseTower.sameValueSet (G := toPointwiseCalculus L Fm C Y) w := by
  obtain ⟨hzL, w', ⟨hw'L, hw'⟩, hr⟩ := hz
  have e : restrictPoint Fm Y (Finset.empty_subset S) (NormalizedTube.mk z hzL) = NormalizedTube.mk w' hw'L := restrictPoint_eq_of_isRestriction Fm Y _ _ hr
  intro J
  show logNorm J (restrictPoint Fm Y (Finset.empty_subset S) (NormalizedTube.mk z hzL)) = logNorm J w
  rw [e]
  show Real.log ((Y.A ∅).idealNorm J.1.1 w') / _ = Real.log ((Y.A ∅).idealNorm J.1.1 w.1) / _
  rw [hw' J.1.1 J.2.1]

theorem toPointwiseCalculus_localCubeCharts (n : ℕ) (h7 : HasLocalCubeCoveringOfDimLE k n) (hn : (Y.A ∅).effectiveDim ≤ n) (hA : (Y.A ∅).IsAdmissible) : (toPointwiseCalculus L Fm C Y).LocalCubeCharts := by
  intro i w Ξ J₀ Q B hQ hQn hQr hΞ
  have el : ∀ {S : Finset Variable} (v : Variable) (hv : v ∈ S) (z : NormalizedTube (Y.A S)),
      Y.logCoord v hv z.1 = (toPointwiseCalculus L Fm C Y).lg ((toPointwiseCalculus L Fm C Y).mu v hv) z := fun v hv z =>
    (logNorm_variableRationalIdeal L Fm C Y v hv z).symm
  obtain ⟨U, c, W, hW, hc, HW⟩ := h7 Y hn hA i w.1 Ξ.1 J₀.1.1 Q B w.2 Ξ.2 J₀.2.1 hQ hQn hQr (fun z hz hzQ => by
    have := hΞ (NormalizedTube.mk z hz.1) (base_mem_closure_of_isOverClosure L Fm C Y w z hz) (by
      convert hzQ using 1; funext v; exact (el v.1 v.2 (NormalizedTube.mk z hz.1)).symm)
    exact near_of_mem_interior _ _ (fun y hy => hy) _ this)
  refine ⟨U, c, ⟨W, hW⟩, hc, fun z hz hcu hbox => ?_⟩
  have R := HW z.1 (isOverClosure_of_base_mem_closure L Fm C Y w z hz) (fun u hu => (el _ _ z).trans (hcu u hu))
    (fun l hl => ⟨(hbox l hl).1.trans_eq (el _ _ z).symm, (el _ _ z).trans_le (hbox l hl).2⟩)
  refine ⟨R.1, fun hq => R.2 ?_⟩
  convert hq using 1
  funext v
  exact el v.1 _ z

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.TubeGluing

end PointwiseCalculusOfCubeCharts

section RelativeExtensionOnWall

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Submodule
open Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables (Variable)
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.TubeGluing
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]
variable (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (C : OrderCalculus k) (h0 : HasCodimLEEffectiveDimAddRank k) (n : ℕ)

theorem hasRelativeResolutionOnWall_of_hasRelativeExtensionOnWall (Y : (boundedDimSystems L Fm C h0 n).Fr) (H : (boundedDimSystems L Fm C h0 n).HasRelativeExtensionOnIrrationalWall Y) : (Y.1.A ∅).HasRelativeResolutionOnWall := by
  intro a₀ b₀ x₀ ha₀ hb₀ hx₀ J a b I₀ x' x hJ ha hb hI hx' hxx hnear
  let qa₀ : StableRationalIdeal (Y.1.A ∅) := ⟨(a₀, 1), ha₀, one_pos⟩
  let qb₀ : StableRationalIdeal (Y.1.A ∅) := ⟨(b₀, 1), hb₀, one_pos⟩
  have H' : ∀ (J a b : StableRationalIdeal (Y.1.A ∅)) (x' x : ℝ) (s₀ : StableIdeal (Y.1.A ∅)), x' < x →
      (∀ w : NormalizedTube (Y.1.A ∅), logNorm qa₀ w - logNorm qb₀ w = x₀ → logNorm a w - logNorm b w ≤ x →
        w ∈ interior (dominatedLocus s₀ J ∩ dominatedLocus s₀ a ∩ dominatedLocus s₀ b)) →
      ∃ s : StableIdeal (Y.1.A ∅), ∀ w, logNorm qa₀ w - logNorm qb₀ w = x₀ → w ∈ interior (dominatedLocus s J) ∧
        (logNorm a w - logNorm b w ≤ x' → w ∈ interior (dominatedLocus s (toRationalIdeal s₀) ∩ dominatedLocus s₀ (toRationalIdeal s))) := H qa₀ qb₀ x₀ hx₀
  have wall : ∀ w : NormalizedTube (Y.1.A ∅), logNorm qa₀ w - logNorm qb₀ w = (Y.1.A ∅).logIdealNorm a₀ w.1 - (Y.1.A ∅).logIdealNorm b₀ w.1 := fun w => by
    simp [logNorm, qa₀, qb₀]
  let qJ : StableRationalIdeal (Y.1.A ∅) := ⟨(J, 1), hJ, one_pos⟩
  let qa : StableRationalIdeal (Y.1.A ∅) := ⟨(a, 1), ha, one_pos⟩
  let qb : StableRationalIdeal (Y.1.A ∅) := ⟨(b, 1), hb, one_pos⟩
  let s₀ : StableIdeal (Y.1.A ∅) := ⟨I₀, hI⟩
  have key : ∀ (w : NormalizedTube (Y.1.A ∅)) (y : ℝ), 0 < y →
      (logNorm qa w - logNorm qb w ≤ Real.log y ↔ (Y.1.A ∅).idealNorm a w.1 ≤ y * (Y.1.A ∅).idealNorm b w.1) := fun w y hy =>
    log_div_one_sub_le_log_iff (idealNorm_pos L ha.1 w.2.1) (idealNorm_pos L hb.1 w.2.1) hy
  obtain ⟨s, hs⟩ := H' qJ qa qb (Real.log x') (Real.log x) s₀ (Real.log_lt_log hx' hxx) (by
    intro w hw₀ hw
    have := (near_iff_mem_interior _ w).1 (hnear w.1 ⟨w.2, (wall w).symm.trans hw₀⟩ ((key w x (hx'.trans hxx)).1 hw))
    refine interior_mono ?_ this
    intro u hu
    exact ⟨⟨hu.1, hu.2.1⟩, hu.2.2⟩)
  refine ⟨s.1, s.2, fun w hw => ?_, fun w hw hle => ?_⟩
  · exact (near_iff_mem_interior _ ⟨w, hw.1⟩).2 (hs ⟨w, hw.1⟩ ((wall _).trans hw.2)).1
  · exact (near_iff_mem_interior _ ⟨w, hw.1⟩).2 ((hs ⟨w, hw.1⟩ ((wall _).trans hw.2)).2 ((key ⟨w, hw.1⟩ x' hx').2 hle))

theorem hasRelativeExtension_of_hasRelativeResolution (Y : (boundedDimSystems L Fm C h0 n).Fr) (H : (Y.1.A ∅).HasRelativeResolution) : (boundedDimSystems L Fm C h0 n).HasRelativeExtension Y := by
  show ∀ (J a b : StableRationalIdeal (Y.1.A ∅)) (x' x : ℝ) (s₀ : StableIdeal (Y.1.A ∅)), x' < x →
      (∀ w : NormalizedTube (Y.1.A ∅), logNorm a w - logNorm b w ≤ x → w ∈ interior (dominatedLocus s₀ J ∩ dominatedLocus s₀ a ∩ dominatedLocus s₀ b)) →
      ∃ s : StableIdeal (Y.1.A ∅), dominatedLocus s J = Set.univ ∧
        ∀ w, logNorm a w - logNorm b w ≤ x' → w ∈ interior (dominatedLocus s (toRationalIdeal s₀) ∩ dominatedLocus s₀ (toRationalIdeal s))
  intro J a b x' x s₀ hx hs
  have hM : (0 : ℝ) < ((a.1.2 * b.1.2 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.mul_pos a.2.2 b.2.2)
  obtain ⟨I, hI, h1, h2⟩ := H J.1.1 (powIdeal a.1.1 b.1.2) (powIdeal b.1.1 a.1.2) s₀.1
    (Real.exp (x' * ((a.1.2 * b.1.2 : ℕ) : ℝ))) (Real.exp (x * ((a.1.2 * b.1.2 : ℕ) : ℝ))) J.2.1
    (isStable_powIdeal C a.2.1 _) (isStable_powIdeal C b.2.1 _) s₀.2 (Real.exp_pos _)
    (Real.exp_lt_exp.2 (mul_lt_mul_of_pos_right hx hM)) (fun w hw hle =>
      near_of_mem_interior _ _ (fun z hz => ⟨hz.1.1, (isDominatedAt_powIdeal_iff L C a.2.1 b.2.2).2 hz.1.2, (isDominatedAt_powIdeal_iff L C b.2.1 a.2.2).2 hz.2⟩)
        ⟨w, hw⟩ (hs ⟨w, hw⟩ ((logNorm_sub_le_iff L a b ⟨w, hw⟩ x).2 hle)))
  refine ⟨⟨I, hI⟩, Set.eq_univ_of_forall fun w => h1 w.1 w.2, fun w hw => ?_⟩
  exact mem_interior_of_near _ _ (fun z hz => hz) w (h2 w.1 w.2 ((logNorm_sub_le_iff L a b w x').1 hw))

theorem relativeExtensionOfIrrationalWall_boundedDimSystems (hS : ExistsCubeSystem k) (h8 : ResolutionOfRankSuccResolution k) : (boundedDimSystems L Fm C h0 n).RelativeExtensionOfIrrationalWall := by
  intro X m hc hW
  refine hasRelativeExtension_of_hasRelativeResolution L Fm C h0 n X (h8 _ m hc fun B hA hn hj hBc => ?_)
  obtain ⟨Y', e⟩ := hS B
  have hn' : (Y'.A ∅).effectiveDim ≤ n := by rw [e, hn]; exact X.2
  have := hasRelativeResolutionOnWall_of_hasRelativeExtensionOnWall L Fm C h0 n ⟨Y', hn'⟩ (hW ⟨Y', hn'⟩ (by show (Y'.A ∅).IsAdmissible; rw [e]; exact hA)
    (by show (Y'.A ∅).effectiveDim = (X.1.A ∅).effectiveDim; rw [e]; exact hn) (by show (Y'.A ∅).rank = (X.1.A ∅).rank + 1; rw [e]; exact hj)
    (by show (Y'.A ∅).HasCodimLE m; rw [e]; exact hBc))
  exact e ▸ this
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.TubeGluing

end RelativeExtensionOnWall

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.TubeGluing
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem hasRelativeResolutionOfEffectiveDimLE (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (C : OrderCalculus k) (hS : ExistsCubeSystem k) (h0 : HasCodimLEEffectiveDimAddRank k) (h1 : RankLEForAll k)
    (h2 : PrincipalSliceForAll k) (h3 : PrincipalFamilyOfLowerCodim k) (h4 : SliceConditionOfLowerCodim k) (h5 : StrictDecreaseOfSmallerCodim k) (n : ℕ) (h6 : HasChartsOfEffectiveDimLE k n)
    (h7 : HasLocalCubeCoveringOfDimLE k n) (h8 : ResolutionOfRankSuccResolution k) : HasRelativeResolutionOfEffectiveDimLE k n := by
  intro A hA
  obtain ⟨Y, e⟩ := hS A
  have hY : (Y.A ∅).effectiveDim ≤ n := e ▸ hA
  have H := CubeVariables.FrameFamily.relativeExtensionInductionPrinciple (boundedDimSystems L Fm C h0 n)
    (fun X => ⟨principalGlue_gluedPoints L Fm C X.1, principalSlice_gluedPoints L Fm C X.1 h2, rankLE_gluedPoints L Fm C X.1 h1⟩)
    (fun X hA => toPointwiseCalculus_localCubeCharts L Fm C X.1 n h7 X.2 hA)
    (fun X m hc hl i => principalFamily_gluedPoints L Fm C X.1 h3 m hc (lower_frame_of_lower_glued L Fm C h0 n hS X hl) i)
    (fun X m hc hl => toPointwiseCalculus_interpolationAlongAdjoinedVariable L Fm C X.1 h4 m hc (lower_frame_of_lower_glued L Fm C h0 n hS X hl))
    (fun X m hA hc hs => hasCharts_gluedPoints L Fm C X.1 n h6 X.2 hA m hc
      (by simpa [CubeVariables.cubeVariables] using smaller_frame_of_smaller_glued L Fm C h0 n hS X hs (CubeVariables.cubeVariables 0)))
    (fun X m hc hs => strictDecrease_gluedPoints L Fm C X.1 h5 m hc (smaller_frame_of_smaller_glued L Fm C h0 n hS X hs))
    (relativeExtensionOfIrrationalWall_boundedDimSystems L Fm C h0 n hS h8) ⟨Y, hY⟩
  exact e ▸ relativeResolution_frame_empty_of_glued L Fm C h0 n ⟨Y, hY⟩ H

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
