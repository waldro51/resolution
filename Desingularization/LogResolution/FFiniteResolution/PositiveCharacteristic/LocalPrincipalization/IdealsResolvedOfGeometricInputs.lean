module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.ClosedIdealClass
public import Mathlib.Tactic.Positivity
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.BumpFunctions
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.UniversallySeenFunctions
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.Normed.Ring.Basic

@[expose] public section

section JoinAcrossWall

namespace Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ValuationSpaceTower
open Set
variable {G : ValuationSpaceTower}
namespace CubeFilling
theorem mem_cube_of_subset {K K' : Set (G.L 0)} {B i} {w : G.L i} (hw : w ∈ cube K B i) (h : ∀ v ∈ K, v ∈ K') :
    w ∈ cube K' B i := cube_mono h hw
theorem mem_cubeBoundary_of_subset {K K' : Set (G.L 0)} {B i} {w : G.L i} (hw : w ∈ cubeBoundary K B i) (h : ∀ v ∈ K, v ∈ K') :
    w ∈ cubeBoundary K' B i := cubeBoundary_mono h hw

theorem exists_model_filling_cube (hG : G.GluingProperty) {i k} (hC : G.CubeBoundaryExtension i k) {K' : Set (G.L 0)} (hK : IsSaturated K') (hW : HasWalls K' k) (B : LogBox)
    (I : G.LogFunctionIndex 0) (s t : G.Str i) (hs : cube K' B i ⊆ G.See s (pullbackFromBase i I))
    (ht : cube K' B i ⊆ G.See t (pullbackFromBase i I)) (hst : cubeBoundary K' B i ⊆ equivalenceLocus s t) :
    ∃ Ξ : G.Str (i+1), cube K' B (i+1) ⊆ G.See Ξ (pullbackFromBase (i+1) I) ∧
      (∀ u ∈ cube K' B (i+1), G.lg (G.mu i) u = B.lo i → u ∈ equivalenceLocus Ξ (G.up s)) ∧
      (∀ u ∈ cube K' B (i+1), G.lg (G.mu i) u = B.hi i → u ∈ equivalenceLocus Ξ (G.up t)) ∧
      (∀ u ∈ cube K' B (i+1), G.pr i u ∈ cubeBoundary K' B i → u ∈ equivalenceLocus Ξ (G.up s)) := by
  have hlh := (B.h i).2.1
  have us : ∀ u ∈ cubeBoundary K' B (i+1), u ∈ G.See (G.up s) (pullbackFromBase (i+1) I) := fun u hu => G.see_up s _ (hs hu.1.1)
  have ut : ∀ u ∈ cubeBoundary K' B (i+1), u ∈ G.See (G.up t) (pullbackFromBase (i+1) I) := fun u hu => G.see_up t _ (ht hu.1.1)
  obtain ⟨r, hr1, hr2⟩ := hG (i+1) (cubeBoundary K' B (i+1)) (QFunction.ofIdeal (G.mu i)) ((2 * B.lo i + B.hi i) / 3)
    ((B.lo i + 2 * B.hi i) / 3) (G.up s) (G.up t) (hK.cubeBoundary B _).1 (by linarith)
    (fun u hu => mem_qFunctionSeenLocus_ofIdeal (G.see_mu _ (G.see_sub _ _ (us u hu.1))))
    (fun u hu => mem_qFunctionSeenLocus_ofIdeal (G.see_mu _ (G.see_sub _ _ (ut u hu.1))))
    (fun u hu => by
      have h1 := hu.1.2
      have h2 := hu.2
      rw [QFunction.log_ofIdeal] at h1 h2
      rcases hu.1.1.2 with h | h | h
      · exact equivalenceLocus.lift (hst h)
      · linarith
      · linarith)
  have hcase : ∀ u ∈ cubeBoundary K' B (i+1), u ∈ equivalenceLocus r (G.up s) ∨ u ∈ equivalenceLocus r (G.up t) := fun u hu => by
    rcases le_total ((QFunction.ofIdeal (G.mu i)).log u) ((B.lo i + 2 * B.hi i) / 3) with h | h
    · exact Or.inl (hr1 ⟨hu, h⟩)
    · exact Or.inr (hr2 ⟨hu, by linarith⟩)
  obtain ⟨Ξ, h1, h2⟩ := hC K' hK hW B r I fun u hu =>
    (hcase u hu).elim (fun h => equivalenceLocus.mem_seenLocus h (us u hu)) fun h => equivalenceLocus.mem_seenLocus h (ut u hu)
  refine ⟨Ξ, h1, fun u hu h => ?_, fun u hu h => ?_, fun u hu h => ?_⟩
  · have hb : u ∈ cubeBoundary K' B (i+1) := ⟨hu, Or.inr (Or.inl h)⟩
    exact equivalenceLocus.trans (h2 hb) (hr1 ⟨hb, by rw [QFunction.log_ofIdeal]; linarith⟩)
  · have hb : u ∈ cubeBoundary K' B (i+1) := ⟨hu, Or.inr (Or.inr h)⟩
    exact equivalenceLocus.trans (h2 hb) (hr2 ⟨hb, by rw [QFunction.log_ofIdeal]; linarith⟩)
  · have hb : u ∈ cubeBoundary K' B (i+1) := ⟨hu, Or.inl h⟩
    exact equivalenceLocus.trans (h2 hb) ((hcase u hb).elim id fun h' => equivalenceLocus.trans h' (equivalenceLocus.symm (equivalenceLocus.lift (hst h))))

theorem exists_collar_of_levelSet {i} {K : Set (G.L 0)} (hK : IsSaturated K) (B : LogBox) (ψ : G.QFunction 0) (c : ℝ) (I : G.LogFunctionIndex (i+1))
    (Ξ s t : G.Str (i+1)) (h0 : cube {w ∈ K | ψ.log w = c} B (i+1) ⊆ G.See Ξ I)
    (h1 : ∀ u ∈ cube {w ∈ K | ψ.log w = c} B (i+1), G.lg (G.mu i) u = B.lo i → u ∈ equivalenceLocus Ξ s)
    (h2 : ∀ u ∈ cube {w ∈ K | ψ.log w = c} B (i+1), G.lg (G.mu i) u = B.hi i → u ∈ equivalenceLocus Ξ t)
    (h3 : ∀ u ∈ cube {w ∈ K | ψ.log w = c} B (i+1), G.pr i u ∈ cubeBoundary {w ∈ K | ψ.log w = c} B i → u ∈ equivalenceLocus Ξ s) :
    ∃ d > 0, ∀ u ∈ cube K B (i+1), |ψ.log (baseProjection (i+1) u) - c| ≤ d → u ∈ G.See Ξ I ∧
      (G.lg (G.mu i) u ≤ B.lo i + d → u ∈ equivalenceLocus Ξ s) ∧ (B.hi i - d ≤ G.lg (G.mu i) u → u ∈ equivalenceLocus Ξ t) ∧
      (G.pr i u ∈ cubeBoundary K B i → u ∈ equivalenceLocus Ξ s) := by
  have hf : Continuous fun u => |ψ.log (baseProjection (i+1) u) - c| :=
    ((ψ.continuous_log.comp (continuous_baseProjection _)).sub continuous_const).abs
  have hA := (hK.cube B (i+1)).1
  have key : ∀ u ∈ cube K B (i+1), |ψ.log (baseProjection (i+1) u) - c| ≤ 0 → baseProjection (i+1) u ∈ {w ∈ K | ψ.log w = c} :=
    fun u hu h => ⟨cube.baseProjection_mem hu, sub_eq_zero.1 (abs_nonpos_iff.1 h)⟩
  obtain ⟨d0, p0, e0⟩ := exists_pos_le_imp_mem_of_isCompact hA (G.see_open Ξ I) hf fun u hu h => h0 (cube.of_baseProjection_mem hu (key u hu h))
  obtain ⟨d1, p1, e1⟩ := exists_pos_le_imp_mem_of_isCompact hA (isOpen_equivalenceLocus Ξ s)
    (hf.max ((G.lg_cont (G.mu i)).sub (continuous_const (y := B.lo i)))) fun u hu h =>
      h1 u (cube.of_baseProjection_mem hu (key u hu (max_le_iff.1 h).1)) (le_antisymm (sub_nonpos.1 (max_le_iff.1 h).2) hu.2.1)
  obtain ⟨d2, p2, e2⟩ := exists_pos_le_imp_mem_of_isCompact hA (isOpen_equivalenceLocus Ξ t)
    (hf.max ((continuous_const (y := B.hi i)).sub (G.lg_cont (G.mu i)))) fun u hu h =>
      h2 u (cube.of_baseProjection_mem hu (key u hu (max_le_iff.1 h).1)) (le_antisymm hu.2.2 (sub_nonpos.1 (max_le_iff.1 h).2))
  obtain ⟨d3, p3, e3⟩ := exists_pos_le_imp_mem_of_isCompact (hA.inter (hK.cubeBoundary B i).preimage_proj.1) (isOpen_equivalenceLocus Ξ s) hf fun u hu h =>
    h3 u (cube.of_baseProjection_mem hu.1 (key u hu.1 h)) (cubeBoundary.of_baseProjection_mem hu.2 (key u hu.1 h))
  refine ⟨min (min d0 d1) (min d2 d3), by positivity, fun u hu h => ?_⟩
  have m0 : min (min d0 d1) (min d2 d3) ≤ d0 := (min_le_left _ _).trans (min_le_left _ _)
  have m1 : min (min d0 d1) (min d2 d3) ≤ d1 := (min_le_left _ _).trans (min_le_right _ _)
  have m2 : min (min d0 d1) (min d2 d3) ≤ d2 := (min_le_right _ _).trans (min_le_left _ _)
  have m3 : min (min d0 d1) (min d2 d3) ≤ d3 := (min_le_right _ _).trans (min_le_right _ _)
  exact ⟨e0 u hu (h.trans m0), fun h' => e1 u hu (max_le (h.trans m1) (by simp only [Pi.sub_apply]; linarith)),
    fun h' => e2 u hu (max_le (h.trans m2) (by simp only [Pi.sub_apply]; linarith)), fun h' => e3 u ⟨hu, h'⟩ (h.trans m3)⟩

theorem exists_slicing_qFunction (ψ : G.QFunction 0) {lo hi c d : ℝ} (hlh : lo < hi) (hd : 0 < d) :
    ∃ m : G.QFunction 0, (∀ S, ClosedIdealClass S → QFunction.IsInClass S ψ → QFunction.IsInClass S m) ∧ (∀ w, lo ≤ m.log w ∧ m.log w ≤ hi) ∧
      (∀ w, ψ.log w ≤ c - d / 2 → m.log w ≤ lo + d) ∧ ∀ w, c + d / 2 ≤ ψ.log w → hi - d ≤ m.log w := by
  obtain ⟨al, a1, a2⟩ := exists_rat_btwn (lt_min (show lo < lo + d by linarith) hlh)
  obtain ⟨a2, a3⟩ := lt_min_iff.1 a2
  obtain ⟨be, b1, b2⟩ := exists_rat_btwn (max_lt (show hi - d < hi by linarith) a3)
  obtain ⟨b0, b1⟩ := max_lt_iff.1 b1
  obtain ⟨A, hA⟩ := exists_rat_gt ((be - al) / d)
  have hA0 : (0:ℝ) < A := (div_pos (by linarith) hd).trans hA
  rw [div_lt_iff₀ hd] at hA
  obtain ⟨v, v1, v2⟩ := exists_rat_btwn (show be - A * (c + d / 2) < al - A * (c - d / 2) by linarith)
  refine ⟨((ψ.ratPow A).mul (QFunction.const G 0 v)).median al be,
    fun S hS h => ((h.ratPow hS A).mul hS (QFunction.IsInClass.const hS v)).median hS al be, fun w => ?_, fun w h => ?_,
    fun w h => ?_⟩ <;> rw [QFunction.log_median, QFunction.log_mul, QFunction.log_ratPow, QFunction.log_const]
  · exact ⟨le_max_of_le_left a1.le, max_le a3.le (min_le_of_right_le b2.le)⟩
  · have := mul_le_mul_of_nonneg_left h hA0.le
    exact max_le a2.le (min_le_of_left_le (by linarith))
  · have := mul_le_mul_of_nonneg_left h hA0.le
    exact le_max_of_le_right (le_min (by linarith) b0.le)

theorem mem_qFunctionSeenLocus_of_mem_seenLocus_mul {i} {s : G.Str i} {J : G.LogFunctionIndex 0} {ψ : G.QFunction 0} {w}
    (h : w ∈ G.See s (pullbackFromBase i (G.mul J (G.mul ψ.num ψ.den)))) : w ∈ qFunctionSeenLocus s (ψ.pullbackFromBase i) :=
  mem_seenLocus_pullbackFromBase_mul_iff.1 (mem_seenLocus_pullbackFromBase_mul_iff.1 h).2
end CubeFilling
open Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ValuationSpaceTower.CubeFilling

theorem joinOfCubeBoundaryExtension (G : ValuationSpaceTower) : G.JoinOfCubeBoundaryExtension := by
  intro hG hS i k hC K hK hW B ψ x y J s t hxy hs ht hst
  obtain ⟨c, hxc, hcy, hW'⟩ := hW.exists_mem_Ioo_levelSet_succ ψ hxy
  set I := G.mul J (G.mul ψ.num ψ.den) with hI
  obtain ⟨Ξ, f0, f1, f2, f3⟩ := exists_model_filling_cube hG hC (hK.sep_log_eq ψ c) hW' B I s t
    (fun u hu => hs (mem_cube_of_subset hu fun w hw => ⟨hw.1, hw.2.le.trans hcy.le⟩))
    (fun u hu => ht (mem_cube_of_subset hu fun w hw => ⟨hw.1, hxc.le.trans hw.2.ge⟩))
    (fun u hu => hst (mem_cubeBoundary_of_subset hu fun w hw => ⟨⟨hw.1, hw.2.le.trans hcy.le⟩, hxc.le.trans hw.2.ge⟩))
  obtain ⟨d', hd', e'⟩ := exists_collar_of_levelSet hK B ψ c _ Ξ _ _ f0 f1 f2 f3
  obtain ⟨d, hd, hdd, hx, hy⟩ : ∃ d > 0, d ≤ d' ∧ x < c - d ∧ c + d < y := by
    refine ⟨min d' (min ((c - x) / 2) ((y - c) / 2)), lt_min hd' (lt_min (by linarith) (by linarith)),
      min_le_left _ _, ?_, ?_⟩
    · have := (min_le_right d' _).trans (min_le_left ((c - x) / 2) ((y - c) / 2)); linarith
    · have := (min_le_right d' _).trans (min_le_right ((c - x) / 2) ((y - c) / 2)); linarith
  obtain ⟨m, mS, mb, ml, mh⟩ := exists_slicing_qFunction ψ (c := c) (B.h i).2.1 hd
  set Kd := sublevelSet (superlevelSet K ψ (c - d)) ψ (c + d) with hKd
  have sKd : IsSaturated Kd := (hK.superlevelSet ψ _).sublevelSet ψ _
  have Ks : ∀ w ∈ cube Kd B i, w ∈ G.See s (pullbackFromBase i I) := fun w hw =>
    hs (mem_cube_of_subset hw (fun v hv => ⟨hv.1.1, hv.2.trans hy.le⟩))
  have Kt : ∀ w ∈ cube Kd B i, w ∈ G.See t (pullbackFromBase i I) := fun w hw =>
    ht (mem_cube_of_subset hw (fun v hv => ⟨hv.1.1, hx.le.trans hv.1.2⟩))
  have e : ∀ u, G.pr i u ∈ cube Kd B i → G.lg (G.mu i) u = (m.pullbackFromBase i).log (G.pr i u) → _ := fun u hu h =>
    e' u ⟨cube_mono (K := Kd) (fun v hv => hv.1.1) hu, by rw [h, QFunction.log_pullbackFromBase]; exact mb _⟩
      (abs_le.2 ⟨by have := (cube.baseProjection_mem hu).1.2; simp only [baseProjection]; linarith,
        by have := (cube.baseProjection_mem hu).2; simp only [baseProjection]; linarith⟩)
  have c1 : cube (sublevelSet Kd ψ (c - d / 2)) B i ∪ cubeBoundary Kd B i ⊆ cube Kd B i :=
    union_subset (cube_mono (K := sublevelSet Kd ψ (c - d / 2)) fun v hv => hv.1) cubeBoundary_subset_cube
  have c2 : cube (superlevelSet Kd ψ (c + d / 2)) B i ⊆ cube Kd B i :=
    cube_mono (K := superlevelSet Kd ψ (c + d / 2)) fun v hv => hv.1
  obtain ⟨r0, g0, g1, g2⟩ := hS i (cube Kd B i) _ _ (m.pullbackFromBase i) (pullbackFromBase i I) Ξ s t (sKd.cube B i).1
    (((sKd.sublevelSet ψ _).cube B i).1.union (sKd.cubeBoundary B i).1) ((sKd.superlevelSet ψ _).cube B i).1 c1 c2
    (fun w _ => by
      rw [QFunction.log_pullbackFromBase]; exact ⟨(B.h i).1.trans_le (mb _).1, (mb _).2.trans_lt (B.h i).2.2⟩)
    (fun u hu h => by
      have h0 := (e u hu h).1
      have := mS _ (closedIdealClass_mem_seenLocus_pullbackFromBase (G.see_sub _ _ h0)) (mem_qFunctionSeenLocus_of_mem_seenLocus_mul h0)
      exact ⟨this.1, this.2, h0⟩)
    (fun w hw => mS _ (closedIdealClass_mem_seenLocus_pullbackFromBase (G.see_sub _ _ (Ks w (c1 hw)))) (mem_qFunctionSeenLocus_of_mem_seenLocus_mul (Ks w (c1 hw))))
    (fun w hw => mS _ (closedIdealClass_mem_seenLocus_pullbackFromBase (G.see_sub _ _ (Kt w (c2 hw)))) (mem_qFunctionSeenLocus_of_mem_seenLocus_mul (Kt w (c2 hw))))
    (fun u hu h => hu.elim
      (fun hu' => (e u (c1 hu) h).2.1 (by
        have := ml _ (cube.baseProjection_mem hu').2
        rw [h, QFunction.log_pullbackFromBase]; linarith))
      fun hu' => (e u (c1 hu) h).2.2.2 (cubeBoundary_mono (K := Kd) (fun v hv => hv.1.1) hu'))
    (fun u hu h => (e u (c2 hu) h).2.2.1 (by
        have := mh _ (cube.baseProjection_mem hu).2
        rw [h, QFunction.log_pullbackFromBase]; linarith))
  have tt : ∀ {a}, x ≤ a → ∀ w ∈ cube (superlevelSet K ψ a) B i, w ∈ G.See t (pullbackFromBase i I) := fun ha w hw =>
    ht (mem_cube_of_subset hw (fun v hv => ⟨hv.1, ha.trans hv.2⟩))
  obtain ⟨r1, k1, k2⟩ := hG i (cube (superlevelSet K ψ (c - d)) B i) (ψ.pullbackFromBase i) (c + d / 2) (c + d) r0 t
    ((hK.superlevelSet ψ _).cube B i).1 (by linarith)
    (by rw [sublevelSet_cube]; exact fun w hw => mem_qFunctionSeenLocus_of_mem_seenLocus_mul (g0 hw))
    (fun w hw => mem_qFunctionSeenLocus_of_mem_seenLocus_mul (tt hx.le w hw.1))
    (by rw [sublevelSet_cube, superlevelSet_cube]; exact g2)
  rw [sublevelSet_cube] at k1
  rw [superlevelSet_cube] at k2
  have r1I : ∀ w ∈ cube (superlevelSet K ψ (c - d)) B i, w ∈ G.See r1 (pullbackFromBase i I) := fun w hw => by
    rcases le_total (ψ.log (baseProjection i w)) (c + d) with h | h
    · have hw' : w ∈ cube Kd B i := cube.of_baseProjection_mem hw ⟨cube.baseProjection_mem hw, h⟩
      exact equivalenceLocus.mem_seenLocus (k1 hw') (g0 hw')
    · exact equivalenceLocus.mem_seenLocus (k2 (cube.of_baseProjection_mem hw ⟨cube.baseProjection_mem hw, by linarith⟩)) (tt hx.le w hw)
  have ss : ∀ w ∈ cube (sublevelSet (superlevelSet K ψ x) ψ (c - d / 2)) B i, w ∈ G.See s (pullbackFromBase i I) := fun w hw =>
    hs (mem_cube_of_subset hw (fun v hv => ⟨hv.1.1, by have := hv.2; linarith⟩))
  obtain ⟨r, l1, l2⟩ := hG i (cube (superlevelSet K ψ x) B i) (ψ.pullbackFromBase i) (c - d) (c - d / 2) s r1
    ((hK.superlevelSet ψ _).cube B i).1 (by linarith)
    (by rw [sublevelSet_cube]; exact fun w hw => mem_qFunctionSeenLocus_of_mem_seenLocus_mul (ss w hw))
    (by rw [superlevelSet_cube]; exact fun w hw => mem_qFunctionSeenLocus_of_mem_seenLocus_mul (r1I w (mem_cube_of_subset hw (fun v hv => ⟨hv.1.1, hv.2⟩))))
    (by
      rw [sublevelSet_cube, superlevelSet_cube]
      intro w hw
      have hb := cube.baseProjection_mem hw
      have hw' : w ∈ cube (sublevelSet Kd ψ (c - d / 2)) B i :=
        cube.of_baseProjection_mem hw ⟨⟨⟨hb.1.1.1, hb.2⟩, by have := hb.1.2; linarith⟩, hb.1.2⟩
      exact equivalenceLocus.symm (equivalenceLocus.trans (k1 (c1 (Or.inl hw'))) (g1 (Or.inl hw'))))
  rw [sublevelSet_cube] at l1
  rw [superlevelSet_cube] at l2
  have far : ∀ w ∈ cube (superlevelSet K ψ (c + d / 2)) B i, w ∈ equivalenceLocus r t := fun w hw => by
    have hb := cube.baseProjection_mem hw
    have h2 := hb.2
    exact equivalenceLocus.trans (l2 (cube.of_baseProjection_mem hw ⟨⟨hb.1, by linarith⟩, by linarith⟩))
      (k2 (cube.of_baseProjection_mem hw ⟨⟨hb.1, by linarith⟩, h2⟩))
  refine ⟨c - d / 2, c + d / 2, r, by linarith, by linarith, by linarith, fun w hw => ?_, fun w hw => ?_,
    far, fun w hw => ?_⟩
  · have hb := cube.baseProjection_mem hw
    rcases le_total (ψ.log (baseProjection i w)) (c - d / 2) with h | h
    · have hw' : w ∈ cube (sublevelSet (superlevelSet K ψ x) ψ (c - d / 2)) B i := cube.of_baseProjection_mem hw ⟨hb, h⟩
      exact equivalenceLocus.mem_seenLocus (l1 hw') (ss w hw')
    · exact equivalenceLocus.mem_seenLocus (l2 (cube.of_baseProjection_mem hw ⟨hb, by linarith⟩)) (r1I w (cube.of_baseProjection_mem hw ⟨hb.1, by linarith⟩))
  · have hb := cube.baseProjection_mem hw
    exact l1 (cube.of_baseProjection_mem hw ⟨⟨hb.1.1, hb.2⟩, hb.1.2⟩)
  · have hb := cubeBoundary.baseProjection_mem hw
    have hc := cubeBoundary_subset_cube hw
    rcases le_total (ψ.log (baseProjection i w)) (c + d / 2) with h | h
    · have hst' : w ∈ equivalenceLocus s t := hst (cubeBoundary.of_baseProjection_mem hw ⟨⟨hb.1, by linarith⟩, hb.2⟩)
      refine equivalenceLocus.trans ?_ hst'
      rcases le_total (ψ.log (baseProjection i w)) (c - d / 2) with h' | h'
      · exact l1 (cube.of_baseProjection_mem hc ⟨hb, h'⟩)
      · have hk : baseProjection i w ∈ Kd := ⟨⟨hb.1, by linarith⟩, by linarith⟩
        exact equivalenceLocus.trans (l2 (cube.of_baseProjection_mem hc ⟨hb, by linarith⟩))
          (equivalenceLocus.trans (k1 (cube.of_baseProjection_mem hc hk)) (g1 (Or.inr (cubeBoundary.of_baseProjection_mem hw hk))))
    · exact far w (cube.of_baseProjection_mem hc ⟨hb.1, h⟩)
end Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ValuationSpaceTower

end JoinAcrossWall

section IdealsResolvedOnWalls

namespace Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ValuationSpaceTower
open Set
variable {G : ValuationSpaceTower}
namespace WallJoining

theorem isSaturated_biUnion {ι} {i} (t : Finset ι) (K : ι → Set (G.L i)) (h : ∀ l, IsSaturated (K l)) : IsSaturated (⋃ l ∈ t, K l) :=
  ⟨t.isCompact_biUnion fun l _ => (h l).1, fun w hw => by
    obtain ⟨l, hl, hw⟩ := mem_iUnion₂.1 hw
    exact ((h l).2 w hw).trans (subset_biUnion_of_mem (u := K) hl)⟩

theorem exists_model_of_joinAcrossWall_zero {k} (hJ : G.JoinAcrossWall 0 k) {K : Set (G.L 0)} (hK : IsSaturated K) (hW : HasWalls K k) (ψ : G.QFunction 0) {x y : ℝ}
    (J : G.LogFunctionIndex 0) (s t : G.Str 0) (hxy : x < y) (hs : sublevelSet K ψ y ⊆ G.See s (G.mul J (G.mul ψ.num ψ.den)))
    (ht : superlevelSet K ψ x ⊆ G.See t (G.mul J (G.mul ψ.num ψ.den))) :
    ∃ (x' : ℝ) (r : G.Str 0), x < x' ∧ x' < y ∧ superlevelSet K ψ x ⊆ G.See r J ∧ sublevelSet K ψ x' ⊆ qFunctionSeenLocus s ψ ∧
      superlevelSet K ψ x ⊆ qFunctionSeenLocus r ψ ∧ superlevelSet (sublevelSet K ψ x') ψ x ⊆ equivalenceLocus s r := by
  obtain ⟨x', y', r, h1, h2, h3, h4, h5, -, -⟩ := hJ K hK hW
    ⟨fun _ => -2/3, fun _ => -1/3, fun _ => by norm_num⟩ ψ x y J s t hxy hs ht (empty_subset _)
  exact ⟨x', r, h1, h2.trans h3, fun w hw => (mem_seenLocus_mul_iff.1 (h4 hw)).1,
    fun w hw => mem_seenLocus_mul_iff.1 (mem_seenLocus_mul_iff.1 (hs ⟨hw.1, hw.2.trans (h2.trans h3).le⟩)).2,
    fun w hw => mem_seenLocus_mul_iff.1 (mem_seenLocus_mul_iff.1 (h4 hw)).2, fun w hw => equivalenceLocus.symm (h5 hw)⟩

theorem subset_seenLocus_of_subset_equivalenceLocus {K : Set (G.L 0)} {ψ : G.QFunction 0} {x x' : ℝ} {J} {s r r' : G.Str 0} (h : x < x')
    (hs : sublevelSet K ψ x' ⊆ G.See s J) (hr : superlevelSet K ψ x ⊆ G.See r J) (h1 : sublevelSet K ψ x' ⊆ equivalenceLocus r' s)
    (h2 : superlevelSet K ψ x ⊆ equivalenceLocus r' r) : K ⊆ G.See r' J := fun w hw => by
  rcases le_total (ψ.log w) x' with h' | h'
  · exact equivalenceLocus.mem_seenLocus (h1 ⟨hw, h'⟩) (hs ⟨hw, h'⟩)
  · exact equivalenceLocus.mem_seenLocus (h2 ⟨hw, h.le.trans h'⟩) (hr ⟨hw, h.le.trans h'⟩)

theorem exists_subset_seenLocus_of_subset_seenLocus_one {i} (hP : G.ResolutionFamilyProperty i) {K : Set (G.L i)} (hK : IsSaturated K) {s : G.Str i}
    (hs : K ⊆ G.See s (G.one i)) (J) : ∃ t : G.Str i, K ⊆ G.See t J := by
  obtain ⟨t, -, h, -⟩ := hP 0 K Fin.elim0 (QFunction.one G i) 0 1 J s Fin.elim0 hK (fun l => l.elim0) one_pos
    (fun w hw => mem_qFunctionSeenLocus_one (hs hw)) (fun l => l.elim0) (fun l => l.elim0)
  exact ⟨t, h.1⟩

theorem idealsResolvedOnWalls_of_joinAcrossWall (hB : G.HasSeparatingQFunction) (hG : G.GluingProperty) (hC : G.HasChartsAtIrrationalPoints) (hP : G.ResolutionFamilyProperty 0) {k} (hk : 1 ≤ k) (hJ : G.JoinAcrossWall 0 k) : G.IdealsResolvedOnWalls k := by
  classical
  intro K hK hW
  have hirr : ∀ w ∈ K, ∃ φ : G.QFunction 0, Irrational (φ.log w) := by
    obtain ⟨φ, c, h1, h2⟩ := hW
    intro w hw
    refine ⟨φ ⟨0, hk⟩, ?_⟩
    rw [h1 _ w hw]
    rintro ⟨q, hq⟩
    have hne : (Fin.succ ⟨0, hk⟩ : Fin (k + 1)) ∉ ({0} : Set (Fin (k + 1))) := Fin.succ_ne_zero _
    refine h2.notMem_span_image hne ?_
    rw [Set.image_singleton, Submodule.mem_span_singleton]
    exact ⟨q, by rw [Fin.cons_zero, Fin.cons_succ, Rat.smul_def, mul_one]; exact hq⟩
  have hC' : ∀ w, ∃ s : G.Str 0, w ∈ K → levelClass w ⊆ G.See s (G.one 0) := fun w => by
    by_cases hw : w ∈ K
    · obtain ⟨s, hs⟩ := hC w (G.one 0) (hirr w hw); exact ⟨s, fun _ => hs⟩
    · exact ⟨(G.str_ne 0).some, fun h => absurd h hw⟩
  choose s hs using hC'
  have hB' : ∀ w, ∃ β : G.QFunction 0, (∀ w' ∈ levelClass w, β.log w' < 0) ∧
      (w ∈ K → ∀ w', β.log w' ≤ 0 → w' ∈ G.See (s w) (G.one 0)) := fun w => by
    by_cases hw : w ∈ K
    · obtain ⟨β, h1, h2⟩ := hB w _ (G.see_open (s w) _) (hs w hw); exact ⟨β, h1, fun _ => h2⟩
    · obtain ⟨β, h1, -⟩ := hB w univ isOpen_univ (subset_univ _); exact ⟨β, h1, fun h => absurd h hw⟩
  choose β hβ1 hβ2 using hB'
  have hneg : ∀ w, (β w).log w < 0 := fun w => hβ1 w w (mem_levelClass_self w)
  have key : ∀ t : Finset (G.L 0), (∀ v ∈ t, v ∈ K) → ∀ J, ∃ r : G.Str 0,
      (⋃ v ∈ t, sublevelSet K (β v) ((β v).log v / 2)) ⊆ G.See r J := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact fun _ J => ⟨(G.str_ne 0).some, by simp⟩
    | insert v t hv ih =>
      intro htK J
      replace ih := ih fun x hx => htK x (Finset.mem_insert_of_mem hx)
      have hsat := isSaturated_biUnion (insert v t) _ fun v => hK.sublevelSet (β v) ((β v).log v / 2)
      have hsub : (⋃ l ∈ insert v t, sublevelSet K (β l) ((β l).log l / 2)) ⊆ K := iUnion₂_subset fun _ _ _ h => h.1
      set K' := ⋃ l ∈ insert v t, sublevelSet K (β l) ((β l).log l / 2) with hK'
      obtain ⟨r₀, hr₀⟩ := ih (G.mul J (G.mul (β v).num (β v).den))
      obtain ⟨s', hs'⟩ := exists_subset_seenLocus_of_subset_seenLocus_one hP (hsat.sublevelSet (β v) 0) (fun w hw => hβ2 v (htK v (Finset.mem_insert_self v t)) w hw.2)
        (G.mul J (G.mul (β v).num (β v).den))
      have := hneg v
      obtain ⟨x', r, h1, h2, h3, h4, h5, h6⟩ := exists_model_of_joinAcrossWall_zero hJ hsat (hW.mono hsub) (β v) (x := (β v).log v / 4) (y := 0)
        J s' r₀ (by linarith) hs' (fun w hw => by
          have h := hw.1
          rw [hK', Finset.set_biUnion_insert] at h
          rcases h with h | h
          · have h1 := h.2
            have h2 := hw.2
            linarith
          · exact hr₀ h)
      obtain ⟨r', g1, g2⟩ := hG 0 K' (β v) _ _ s' r hsat.1 h1 h4 h5 h6
      exact ⟨r', subset_seenLocus_of_subset_equivalenceLocus h1 (fun w hw => (mem_seenLocus_mul_iff.1 (hs' ⟨hw.1, hw.2.trans h2.le⟩)).1) h3 g1 g2⟩
  obtain ⟨t, htK, ht⟩ := hK.1.elim_nhds_subcover (fun v => {w | (β v).log w < (β v).log v / 2}) fun v _ =>
    (isOpen_lt (β v).continuous_log continuous_const).mem_nhds (by have := hneg v; show (β v).log v < _; linarith)
  intro J
  obtain ⟨r, hr⟩ := key t htK J
  refine ⟨r, fun w hw => hr ?_⟩
  obtain ⟨v, hv, h⟩ := mem_iUnion₂.1 (ht hw)
  exact mem_iUnion₂.2 ⟨v, hv, hw, le_of_lt h⟩

theorem idealsResolvedOnWallsRelative_of_idealsResolvedOnWalls (hG : G.GluingProperty) (hGS : G.StrongGluingProperty) {k} (hE : G.IdealsResolvedOnWalls k) (hJ : G.JoinAcrossWall 0 k) : G.IdealsResolvedOnWallsRelative k := by
  intro K hK hW J ψ a' a s₀ ha hs
  obtain ⟨t, ht⟩ := hE _ (hK.superlevelSet ψ a') (hW.mono fun _ h => h.1) (G.mul J (G.mul ψ.num ψ.den))
  obtain ⟨x', r, h1, h2, h3, h4, h5, h6⟩ := exists_model_of_joinAcrossWall_zero hJ hK hW ψ J s₀ t ha
    (fun w hw => mem_seenLocus_mul_iff.2 ⟨(hs hw).1, mem_seenLocus_mul_iff.2 (hs hw).2⟩) ht
  have hs' : sublevelSet K ψ x' ⊆ G.See s₀ J := fun w hw => (hs ⟨hw.1, hw.2.trans h2.le⟩).1
  refine ⟨?_, fun q hq hp => ?_⟩
  · obtain ⟨r', g1, g2⟩ := hG 0 K ψ _ _ s₀ r hK.1 h1 h4 h5 h6
    exact ⟨r', subset_seenLocus_of_subset_equivalenceLocus h1 hs' h3 g1 g2, fun w hw => g1 ⟨hw.1, hw.2.trans h1.le⟩⟩
  · obtain ⟨r', g1, g2, g3⟩ := hGS K ψ _ _ s₀ r q hK.1 h1 h4 h5 h6 hq hp
    exact ⟨r', subset_seenLocus_of_subset_equivalenceLocus h1 hs' h3 g1 g2, fun w hw => g1 ⟨hw.1, hw.2.trans h1.le⟩, g3⟩

theorem idealsResolvedOfJoin_of_hasBumpFunctions (hB : G.HasSeparatingQFunction) : G.IdealsResolvedOfJoin := fun hG hGS hC hP _ hk hJ =>
  ⟨idealsResolvedOnWalls_of_joinAcrossWall hB hG hC hP hk hJ, idealsResolvedOnWallsRelative_of_idealsResolvedOnWalls hG hGS (idealsResolvedOnWalls_of_joinAcrossWall hB hG hC hP hk hJ) hJ⟩
end WallJoining

theorem idealsResolvedOfJoin (G : ValuationSpaceTower) : G.IdealsResolvedOfJoin := WallJoining.idealsResolvedOfJoin_of_hasBumpFunctions (bumpFunctionsExist G)
end Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ValuationSpaceTower

end IdealsResolvedOnWalls

section LevelSetGluing

namespace Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ValuationSpaceTower.UniversallySeenLoci
open Set
variable {G : ValuationSpaceTower}

theorem exists_pos_forall_of_finite {ι : Type*} [Finite ι] (p : ι → ℝ → Prop) (h : ∀ l, ∃ d > 0, ∀ e, 0 < e → e ≤ d → p l e) :
    ∃ d > 0, ∀ l, p l d := by
  choose d h1 h2 using h
  rcases isEmpty_or_nonempty ι with _ | _
  · exact ⟨1, one_pos, fun l => isEmptyElim l⟩
  · obtain ⟨m, hm⟩ := Finite.exists_min d
    exact ⟨d m, h1 m, fun l => h2 l _ (h1 m) (hm l)⟩

theorem exists_pos_forall_lt_mem_of_isCompact {X : Type*} [TopologicalSpace X] {C U : Set X} (hC : IsCompact C) (hU : IsOpen U)
    {f : X → ℝ} (hf : Continuous f) (h : ∀ u ∈ C, f u ≤ 0 → u ∈ U) :
    ∃ d > 0, ∀ u ∈ C, f u < d → u ∈ U := by
  obtain ⟨d, h1, h2⟩ := (hC.diff hU).exists_forall_le' hf.continuousOn (a := 0)
    (fun u hu => by by_contra h'; exact hu.2 (h u hu.1 (not_lt.1 h')))
  exact ⟨d, h1, fun u hu h' => by by_contra h''; exact absurd (h2 u ⟨hu, h''⟩) (not_le.2 h')⟩

theorem exists_qFunction_cutting_cube {K₀ : Set (G.L 0)} (hK : IsCompact K₀) (B : LogBox) (i) {U : Set (G.L (i+1))} (hU : IsOpen U)
    (h : cubeBoundary K₀ B (i+1) ⊆ U) :
    ∃ (ψ : G.QFunction (i+1)) (f₀ : ℝ), 0 < f₀ ∧ IsUniversallySeenFraction ψ ∧ sublevelSet (cube K₀ B (i+1)) ψ f₀ ⊆ U ∧
      (∀ K, ∀ u ∈ cubeBoundary K B (i+1), ψ.log u ≤ 0) ∧
      ∀ f, 0 < f → f ≤ f₀ → ∃ B' : LogBox, ∀ K, cube K B' (i+1) = superlevelSet (cube K B (i+1)) ψ f ∧
        cubeBoundary K B' (i+1) = {u ∈ cube K B (i+1) | ψ.log u = f} := by
  set x : Fin (i+1) → G.L (i+1) → ℝ := fun l => G.lg (G.crd (i+1) l) with hx
  obtain ⟨d, hd, hd'⟩ := exists_pos_forall_of_finite (fun (l : Fin (i+1)) e => 2 * e ≤ B.hi l - B.lo l ∧
      ∀ u ∈ cube K₀ B (i+1), min (x l u - B.lo l) (B.hi l - x l u) < e → u ∈ U) (by
    intro l
    obtain ⟨d, h1, h2⟩ := exists_pos_forall_lt_mem_of_isCompact (isCompact_cube hK B (i+1)) hU
      (f := fun u => min (x l u - B.lo l) (B.hi l - x l u))
      (((G.lg_cont _).sub continuous_const).min (continuous_const.sub (G.lg_cont _))) (by
        intro u hu h'
        refine h ((mem_cubeBoundary_iff _ _ _ _).2 ⟨hu, l, ?_⟩)
        have := ((mem_cube_iff _ _ _ _).1 hu).2 l
        rcases min_le_iff.1 h' with h' | h'
        · left; simp only [hx] at h'; linarith [this.1]
        · right; simp only [hx] at h'; linarith [this.2])
    have := (B.h l).2.1
    refine ⟨min d ((B.hi l - B.lo l) / 2), lt_min h1 (by linarith), fun e _ he => ⟨?_, fun u hu h' => ?_⟩⟩
    · linarith [he.trans (min_le_right _ _)]
    · exact h2 u hu (h'.trans_le (he.trans (min_le_left _ _))))
  have ha : ∀ l : ℕ, ∃ a : ℚ, B.lo l < a ∧ (a:ℝ) < B.lo l + d / 2 := fun l => exists_rat_btwn (by linarith)
  have hb : ∀ l : ℕ, ∃ a : ℚ, B.hi l - d / 2 < a ∧ (a:ℝ) < B.hi l := fun l => exists_rat_btwn (by linarith)
  choose a ha1 ha2 using ha
  choose b hb1 hb2 using hb
  have hφ : ∀ l : Fin (i+1), ∃ φ : G.QFunction (i+1), IsUniversallySeenFraction φ ∧ ∀ u, φ.log u = min (x l u - a l) (b l - x l u) := by
    intro l
    obtain ⟨ca, h1, h2⟩ := exists_const_isUniversallySeenFraction (G := G) (i+1) (a l)
    obtain ⟨cb, h3, h4⟩ := exists_const_isUniversallySeenFraction (G := G) (i+1) (b l)
    have h5 : IsUniversallySeenFraction (ofIdeal (G.crd (i+1) l)) := ⟨IsUniversallySeen.coordinate _ _, IsUniversallySeen.one _⟩
    exact ⟨minFraction (divFraction (ofIdeal (G.crd _ l)) ca) (divFraction cb (ofIdeal (G.crd _ l))), (h5.divFraction h1).minFraction (h3.divFraction h5),
      fun u => by simp only [log_minFraction, log_divFraction, log_ofIdeal, h2, h4, hx]⟩
  choose φ hφ1 hφ2 using hφ
  obtain ⟨ψ, h1, h2⟩ := exists_finset_min φ Finset.univ Finset.univ_nonempty
  simp only [Finset.mem_univ, true_and, forall_true_left, hφ2, le_min_iff] at h2
  refine ⟨ψ, d / 2, by linarith, h1 fun l _ => hφ1 l, ?_, ?_, ?_⟩
  · rintro u ⟨hu, h'⟩
    obtain ⟨l, e⟩ := (h2 u).2
    refine (hd' l).2 u hu ?_
    rw [e] at h'
    rcases min_le_iff.1 h' with h' | h'
    · exact (min_le_left _ _).trans_lt (by linarith [ha2 l])
    · exact (min_le_right _ _).trans_lt (by linarith [hb1 l])
  · intro K u hu
    obtain ⟨-, l, h' | h'⟩ := (mem_cubeBoundary_iff _ _ _ _).1 hu
    · have := ((h2 u).1 l).1; simp only [hx] at this; linarith [ha1 l]
    · have := ((h2 u).1 l).2; simp only [hx] at this; linarith [hb2 l]
  · intro f hf hf'
    let B' : LogBox := ⟨fun l => if l < i+1 then a l + f else B.lo l, fun l => if l < i+1 then b l - f else B.hi l, by
      intro l
      have := B.h l
      split_ifs with hl
      · have := (hd' ⟨l, hl⟩).1
        simp only at this
        refine ⟨?_, ?_, ?_⟩ <;> linarith [ha1 l, ha2 l, hb1 l, hb2 l]
      · exact this⟩
    have e1 : ∀ l : Fin (i+1), B'.lo l = a l + f := fun l => if_pos l.2
    have e2 : ∀ l : Fin (i+1), B'.hi l = b l - f := fun l => if_pos l.2
    have hc : ∀ K, cube K B' (i+1) = superlevelSet (cube K B (i+1)) ψ f := by
      intro K; ext u
      simp only [superlevelSet, mem_setOf_eq, mem_cube_iff, e1, e2]
      constructor
      · rintro ⟨hK, h3⟩
        refine ⟨⟨hK, fun l => ⟨?_, ?_⟩⟩, ?_⟩
        · linarith [ha1 l, (h3 l).1]
        · linarith [hb2 l, (h3 l).2]
        · obtain ⟨l, e⟩ := (h2 u).2
          rw [e]; simp only [hx]
          exact le_min (by linarith [(h3 l).1]) (by linarith [(h3 l).2])
      · rintro ⟨⟨hK, -⟩, h3⟩
        refine ⟨hK, fun l => ?_⟩
        have := (h2 u).1 l
        simp only [hx] at this
        exact ⟨by linarith [this.1], by linarith [this.2]⟩
    refine ⟨B', fun K => ⟨hc K, ?_⟩⟩
    ext u
    rw [mem_cubeBoundary_iff, hc]
    simp only [superlevelSet, mem_setOf_eq, e1, e2]
    constructor
    · rintro ⟨⟨h3, h4⟩, l, h5⟩
      refine ⟨h3, le_antisymm ?_ h4⟩
      have := (h2 u).1 l
      simp only [hx] at this
      rcases h5 with h5 | h5 <;> linarith [this.1, this.2]
    · rintro ⟨h3, h4⟩
      refine ⟨⟨h3, h4.ge⟩, ?_⟩
      obtain ⟨l, e⟩ := (h2 u).2
      refine ⟨l, ?_⟩
      simp only [hx] at e
      rcases min_choice (G.lg (G.crd (i+1) l) u - a l) (b l - G.lg (G.crd (i+1) l) u) with h5 | h5
      · left; linarith
      · right; linarith

theorem exists_bound_log {i} (φ : G.QFunction i) : ∃ M : ℝ, ∀ u, -M < φ.log u ∧ φ.log u < M := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn (continuous_log φ).continuousOn
  refine ⟨M + 1, fun u => ?_⟩
  have := abs_le.1 (hM u trivial)
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

theorem exists_cutoff_stableQIdeal {i} {ψ : G.QFunction i} (hψ : IsUniversallySeenFraction ψ) (J : G.LogFunctionIndex i) {f₁ f₂ : ℝ} (h : f₁ < f₂) :
    ∃ I : G.LogFunctionIndex i, ∀ (s : G.Str i), (∀ u ∈ G.See s (G.one i), ψ.log u < f₁ → u ∈ G.See s I) ∧
      ∀ u ∈ G.See s I, f₂ < ψ.log u → u ∈ G.See s J := by
  obtain ⟨r, h1, h2⟩ := exists_rat_btwn h
  obtain ⟨M, hM⟩ := exists_bound_log (ofIdeal J)
  obtain ⟨M', hM'⟩ := exists_bound_log ψ
  simp only [log_ofIdeal] at hM
  obtain ⟨c, hc⟩ := exists_rat_gt (max (M / (f₂ - r)) 0)
  have c0 : (0:ℝ) < c := (le_max_right _ _).trans_lt hc
  have c1 : M < c * (f₂ - r) := by
    rw [← div_lt_iff₀ (by linarith)]; exact (le_max_left _ _).trans_lt hc
  obtain ⟨k, hk1, hk2⟩ := exists_const_isUniversallySeenFraction (G := G) i r
  let φ := powPosRat (divFraction ψ k) ⟨c, by exact_mod_cast c0⟩
  have hφ : IsUniversallySeenFraction φ := ⟨(hψ.divFraction hk1).1.ratPow _, (hψ.divFraction hk1).2.ratPow _⟩
  have e : ∀ u, G.lg φ.num u - G.lg φ.den u = c * (ψ.log u - r) := fun u => by
    have := log_powPosRat (divFraction ψ k) ⟨c, by exact_mod_cast c0⟩ u
    rw [log_divFraction, hk2] at this; exact this
  refine ⟨G.sup (G.mul J φ.num) φ.den, fun s => ⟨fun u hu h' => ?_, fun u hu h' => ?_⟩⟩
  · refine G.see_loc s ψ.num ψ.den φ.den _ (-M') f₁ u (hψ.1 s hu) (hψ.2 s hu) (hM' u).1 h' ?_ (hφ.2 s hu)
    intro u' _ h3
    have h3' : ψ.log u' < f₁ := h3
    rw [G.lg_sup, G.lg_mul, max_eq_right]
    have := e u'
    have := G.lg_nonpos J u'
    nlinarith
  · have hu1 := G.see_sub s _ hu
    have : u ∈ G.See s (G.mul J φ.num) := by
      refine G.see_loc s ψ.num ψ.den _ _ f₂ M' u (hψ.1 s hu1) (hψ.2 s hu1) h' (hM' u).2 ?_ hu
      intro u' h3 _
      have h3' : f₂ < ψ.log u' := h3
      rw [G.lg_sup, max_eq_left]
      rw [G.lg_mul]
      have := e u'
      have := (hM u').1
      nlinarith
    rw [G.see_mul] at this
    exact this.1

theorem exists_model_glued_along_level (hg : G.GluingProperty) {i} {C : Set (G.L i)} (hC : IsCompact C) {ψ : G.QFunction i} (hψ : IsUniversallySeenFraction ψ)
    {f f₀ : ℝ} (hf : f < f₀) {s t : G.Str i} (hs : sublevelSet C ψ f₀ ⊆ G.See s (G.one i))
    (ht : superlevelSet C ψ f ⊆ G.See t (G.one i)) (hst : {u ∈ C | ψ.log u = f} ⊆ equivalenceLocus t s) :
    ∃ r : G.Str i, sublevelSet C ψ f ⊆ equivalenceLocus r s ∧ superlevelSet C ψ f ⊆ equivalenceLocus r t := by
  obtain ⟨d, hd, h⟩ := exists_pos_forall_lt_mem_of_isCompact (isCompact_superlevelSet hC ψ f) (isOpen_equivalenceLocus t s) (f := fun u => ψ.log u - f)
    ((continuous_log ψ).sub continuous_const) (fun u hu h' => hst ⟨hu.1, by linarith [hu.2]⟩)
  obtain ⟨r, h1, h2⟩ := hg i C ψ f (min (f + d/2) f₀) s t hC (lt_min (by linarith) hf)
    (fun u hu => hψ.seenLocus_one_subset_qFunctionSeenLocus s (hs ⟨hu.1, hu.2.trans (min_le_right _ _)⟩)) (fun u hu => hψ.seenLocus_one_subset_qFunctionSeenLocus t (ht hu))
    (fun u hu => mem_equivalenceLocus_symm (h u ⟨hu.1.1, hu.2⟩ (by linarith [hu.1.2.trans (min_le_left _ _)])))
  exact ⟨r, fun u hu => h1 ⟨hu.1, hu.2.trans (le_min (by linarith) hf.le)⟩, h2⟩
end Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ValuationSpaceTower.UniversallySeenLoci

end LevelSetGluing

section CubeBoundaryExtension

namespace Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ValuationSpaceTower.UniversallySeenLoci
open Set
variable {G : ValuationSpaceTower}

theorem exists_isResolutionOutput_family_of_finite {i} (hP : G.ResolutionFamilyProperty i) {ι : Type*} [Finite ι] (K₀ : Set (G.L i)) (K : ι → Set (G.L i))
    (ψ : G.QFunction i) (a' a : ℝ) (I : G.LogFunctionIndex i) (s₀ : G.Str i) (s : ι → G.Str i) (h0 : IsSaturated K₀) (h1 : ∀ l, IsSaturated (K l))
    (h2 : a' < a) (h3 : K₀ ⊆ qFunctionSeenLocus s₀ ψ) (h4 : ∀ l, K l ⊆ qFunctionSeenLocus (s l) ψ)
    (h5 : ∀ l, sublevelSet (K l) ψ a ⊆ K₀ ∩ equivalenceLocus (s l) s₀) :
    ∃ (t₀ : G.Str i) (t : ι → G.Str i), IsResolutionOutput s₀ K₀ I t₀ ∧
      ∀ l, IsResolutionOutput (s l) (K l) I (t l) ∧ sublevelSet (K l) ψ a' ⊆ equivalenceLocus (t l) t₀ := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  obtain ⟨t₀, t, h6, h7⟩ := hP n K₀ (K ∘ e.symm) ψ a' a I s₀ (s ∘ e.symm) h0 (fun l => h1 _) h2 h3
    (fun l => h4 _) (fun l => h5 _)
  exact ⟨t₀, t ∘ e, h6, fun l => by simpa using h7 (e l)⟩

theorem exists_model_on_levelClass_cube (hg : G.GluingProperty) {i} (hP : G.ResolutionFamilyProperty (i+1)) (w : G.L 0) (Ψ : G.LogFunctionIndex 0)
    (hF : ∀ (B : LogBox) (Ξ : G.Str (i+1)) (J : G.LogFunctionIndex 0),
      cubeBoundary (levelClass w) B (i+1) ⊆ G.See Ξ (pullbackFromBase (i+1) J) ∩ G.See Ξ (pullbackFromBase (i+1) Ψ) →
      ∃ Ξ' : G.Str (i+1), cube (levelClass w) B (i+1) ⊆ G.See Ξ' (pullbackFromBase (i+1) J) ∧ cubeBoundary (levelClass w) B (i+1) ⊆ equivalenceLocus Ξ' Ξ)
    (B : LogBox) (Ξ : G.Str (i+1)) (h : cubeBoundary (levelClass w) B (i+1) ⊆ G.See Ξ (G.one _)) :
    ∃ s : G.Str (i+1), cube (levelClass w) B (i+1) ⊆ G.See s (G.one _) ∧ cubeBoundary (levelClass w) B (i+1) ⊆ equivalenceLocus s Ξ := by
  obtain ⟨ψ, f, hf, hψ, h1, h2, h3⟩ := exists_qFunction_cutting_cube (isSaturated_levelClass w).1 B i (G.see_open _ _) h
  obtain ⟨I, hI⟩ := exists_cutoff_stableQIdeal hψ (pullbackFromBase (i+1) Ψ) (show f/4 < f/3 by linarith)
  have hC := isSaturated_cube (isSaturated_levelClass w) B (i+1)
  obtain ⟨t₀, -, ⟨p1, p2, p3⟩, -⟩ := exists_isResolutionOutput_family_of_finite hP (ι := PEmpty.{1}) _ (fun _ => ∅) ψ 0 1 I Ξ (fun _ => Ξ)
    (isSaturated_sublevelSet hC ψ f) (fun l => l.elim) one_pos (fun u hu => hψ.seenLocus_one_subset_qFunctionSeenLocus Ξ (h1 hu)) (fun l => l.elim) (fun l => l.elim)
  obtain ⟨B', hB'⟩ := h3 (f/2) (by linarith) (by linarith)
  obtain ⟨e1, e2⟩ := hB' (levelClass w)
  have : cubeBoundary (levelClass w) B' (i+1) ⊆ G.See t₀ (pullbackFromBase (i+1) Ψ) := by
    rw [e2]; rintro u ⟨hu, e⟩
    exact (hI t₀).2 u (p1 ⟨hu, by linarith⟩) (by linarith)
  obtain ⟨t, q1, q2⟩ := hF B' t₀ Ψ (subset_inter this this)
  rw [e1] at q1; rw [e2] at q2
  obtain ⟨r, r1, r2⟩ := exists_model_glued_along_level hg hC.1 hψ (show f/2 < f by linarith)
    (fun u hu => G.see_sub _ _ (p1 hu)) (fun u hu => G.see_sub _ _ (q1 hu)) q2
  refine ⟨r, fun u hu => ?_, fun u hu => ?_⟩
  · rcases le_total (ψ.log u) (f/2) with h' | h'
    · exact G.see_sub _ _ (r1 ⟨hu, h'⟩).1
    · exact G.see_sub _ _ (r2 ⟨hu, h'⟩).1
  · have h4 := h2 _ u hu
    have h5 : u ∈ sublevelSet (cube (levelClass w) B (i+1)) ψ f := ⟨mem_cube_of_mem_cubeBoundary hu, by linarith⟩
    exact mem_equivalenceLocus_trans (r1 ⟨mem_cube_of_mem_cubeBoundary hu, by linarith⟩)
      ⟨p2 h5, p3 ⟨h5, (hI Ξ).1 u (h hu) (by linarith)⟩⟩

theorem exists_qFunction_sublevelSet_cube_subset {K : Set (G.L 0)} (hK : IsCompact K) (w : G.L 0) (B : LogBox) {i} {U V : Set (G.L i)}
    (hU : IsOpen U) (hV : IsOpen V) (h1 : cube (levelClass w) B i ⊆ U) (h2 : cubeBoundary (levelClass w) B i ⊆ V) :
    ∃ β : G.QFunction 0, β.log w < 0 ∧ cube (sublevelSet K β 0) B i ⊆ U ∧ cubeBoundary (sublevelSet K β 0) B i ⊆ V := by
  have c1 := (((isCompact_cube hK B i).diff hU).image (UniversallySeenLoci.continuous_baseProjection i)).isClosed
  have c2 := (((isCompact_cubeBoundary hK B i).diff hV).image (UniversallySeenLoci.continuous_baseProjection i)).isClosed
  obtain ⟨β, b1, b2⟩ := bumpFunctionsExist G w _ (c1.union c2).isOpen_compl (by
    rintro w' hw' (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
    · exact hu.2 (h1 (mem_cube_of_baseProjection_mem hu.1 hw'))
    · exact hu.2 (h2 (mem_cubeBoundary_of_baseProjection_mem hu.1 hw')))
  refine ⟨β, b1 w fun _ => rfl, fun u hu => ?_, fun u hu => ?_⟩
  · by_contra h
    exact b2 _ (baseProjection_mem_of_mem_cube hu).2 (Or.inl ⟨u, ⟨mem_cube_of_baseProjection_mem hu (baseProjection_mem_of_mem_cube hu).1, h⟩, rfl⟩)
  · by_contra h
    have := baseProjection_mem_of_mem_cube (mem_cube_of_mem_cubeBoundary hu)
    exact b2 _ this.2 (Or.inr ⟨u, ⟨mem_cubeBoundary_of_baseProjection_mem hu this.1, h⟩, rfl⟩)

theorem exists_stableQIdeal_seenLocus_subset {ι : Type*} (i) (J : G.LogFunctionIndex 0) (β : ι → G.QFunction 0) (S : Finset ι) :
    ∃ J' : G.LogFunctionIndex 0, ∀ s : G.Str i, G.See s (pullbackFromBase i J') ⊆ G.See s (pullbackFromBase i J) ∧
      ∀ l ∈ S, G.See s (pullbackFromBase i J') ⊆ qFunctionSeenLocus s (pullbackToLevel i (β l)) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨J, fun s => ⟨Subset.rfl, by simp⟩⟩
  | insert a S _ ih =>
    obtain ⟨J', h⟩ := ih
    refine ⟨G.mul J' (G.mul (β a).num (β a).den), fun s => ?_⟩
    rw [seenLocus_pullbackFromBase_mul, seenLocus_pullbackFromBase_mul]
    refine ⟨fun u hu => (h s).1 hu.1, fun l hl u hu => ?_⟩
    rcases Finset.mem_insert.1 hl with rfl | hl
    · exact hu.2
    · exact (h s).2 l hl hu.1

theorem exists_model_on_cube_of_finset_cover (hg : G.GluingProperty) {i k} (hJ : G.JoinAcrossWall i k) {K : Set (G.L 0)} (hW : HasWalls K k) (B : LogBox)
    (J : G.LogFunctionIndex 0) (t₀ : G.Str i) {ι : Type*} (β : ι → G.QFunction 0) (b : ι → ℝ) (hb : ∀ l, b l < 0)
    (t : ι → G.Str i) (S : Finset ι)
    (h0 : ∀ l ∈ S, ∀ s : G.Str i, G.See s (pullbackFromBase i J) ⊆ qFunctionSeenLocus s (pullbackToLevel i (β l)))
    (h1 : ∀ l ∈ S, cube (sublevelSet K (β l) 0) B i ⊆ G.See (t l) (pullbackFromBase i J))
    (h2 : ∀ l ∈ S, cubeBoundary (sublevelSet K (β l) 0) B i ⊆ equivalenceLocus (t l) t₀) :
    ∀ K', IsSaturated K' → K' ⊆ K → (∀ w ∈ K', ∃ l ∈ S, (β l).log w < b l) →
      ∃ r : G.Str i, cube K' B i ⊆ G.See r (pullbackFromBase i J) ∧ cubeBoundary K' B i ⊆ equivalenceLocus r t₀ := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro K' _ _ h
    exact ⟨t₀, fun u hu => by simpa using h _ (baseProjection_mem_of_mem_cube hu),
      fun u hu => by simpa using h _ (baseProjection_mem_of_mem_cube (mem_cube_of_mem_cubeBoundary hu))⟩
  | insert a S _ ih =>
    intro K' hs hK h
    have ha := Finset.mem_insert_self a S
    obtain ⟨r, r1, r2⟩ := ih (fun l hl => h0 l (Finset.mem_insert_of_mem hl))
      (fun l hl => h1 l (Finset.mem_insert_of_mem hl)) (fun l hl => h2 l (Finset.mem_insert_of_mem hl))
      (superlevelSet K' (β a) (b a)) (isSaturated_superlevelSet hs _ _) (fun w hw => hK hw.1) (by
        intro w hw
        obtain ⟨l, hl, e⟩ := h w hw.1
        rcases Finset.mem_insert.1 hl with rfl | hl
        · exact absurd hw.2 (not_le.2 e)
        · exact ⟨l, hl, e⟩)
    have up : ∀ s : G.Str i, G.See s (pullbackFromBase i (G.mul J (G.mul (β a).num (β a).den))) = G.See s (pullbackFromBase i J) := by
      intro s
      rw [seenLocus_pullbackFromBase_mul, seenLocus_pullbackFromBase_mul]
      exact inter_eq_left.2 (h0 a ha s)
    have c1 : ∀ u ∈ cube K' B i, (β a).log (UniversallySeenLoci.baseProjection i u) ≤ 0 → u ∈ G.See (t a) (pullbackFromBase i J) :=
      fun u hu e => h1 a ha (mem_cube_of_baseProjection_mem hu ⟨hK (baseProjection_mem_of_mem_cube hu), e⟩)
    have c2 : ∀ u ∈ cubeBoundary K' B i, (β a).log (UniversallySeenLoci.baseProjection i u) ≤ 0 → u ∈ equivalenceLocus (t a) t₀ :=
      fun u hu e => h2 a ha (mem_cubeBoundary_of_baseProjection_mem hu ⟨hK (baseProjection_mem_of_mem_cube (mem_cube_of_mem_cubeBoundary hu)), e⟩)
    obtain ⟨x', y', p, p1, p2, p3, p4, p5, -, p6⟩ := hJ K' hs (hasWalls_of_subset hW hK) B (β a) (b a) 0 J (t a) r (hb a)
      (by rw [up]; exact fun u hu => c1 u (mem_cube_of_baseProjection_mem hu (baseProjection_mem_of_mem_cube hu).1) (baseProjection_mem_of_mem_cube hu).2)
      (by rw [up]; exact r1)
      (fun u hu => by
        have := baseProjection_mem_of_mem_cube (mem_cube_of_mem_cubeBoundary hu)
        exact mem_equivalenceLocus_trans (c2 u (mem_cubeBoundary_of_baseProjection_mem hu this.1.1) this.1.2)
          (mem_equivalenceLocus_symm (r2 (mem_cubeBoundary_of_baseProjection_mem hu ⟨this.1.1, this.2⟩))))
    rw [up] at p4
    have d1 : sublevelSet (cube K' B i) (pullbackToLevel i (β a)) x' ⊆ G.See (t a) (pullbackFromBase i J) := fun u hu =>
      c1 u hu.1 (by have := hu.2; rw [log_pullbackToLevel] at this; linarith)
    have d2 : superlevelSet (cube K' B i) (pullbackToLevel i (β a)) (b a) ⊆ G.See p (pullbackFromBase i J) := fun u hu =>
      p4 (mem_cube_of_baseProjection_mem hu.1 ⟨baseProjection_mem_of_mem_cube hu.1, by have := hu.2; rwa [log_pullbackToLevel] at this⟩)
    obtain ⟨q, q1, q2⟩ := hg i (cube K' B i) (pullbackToLevel i (β a)) (b a) x' (t a) p (isCompact_cube hs.1 B i) p1
      (fun u hu => h0 a ha _ (d1 hu)) (fun u hu => h0 a ha _ (d2 hu))
      (fun u hu => mem_equivalenceLocus_symm (p5 (mem_cube_of_baseProjection_mem hu.1.1 ⟨⟨baseProjection_mem_of_mem_cube hu.1.1, by
        have := hu.1.2; rwa [log_pullbackToLevel] at this⟩, by have := hu.2; rwa [log_pullbackToLevel] at this⟩)))
    refine ⟨q, fun u hu => ?_, fun u hu => ?_⟩
    · rcases le_total ((pullbackToLevel i (β a)).log u) (b a) with h' | h'
      · exact mem_seenLocus_of_mem_equivalenceLocus (q1 ⟨hu, by linarith⟩) (d1 ⟨hu, by linarith⟩)
      · exact mem_seenLocus_of_mem_equivalenceLocus (q2 ⟨hu, h'⟩) (d2 ⟨hu, h'⟩)
    · have hu' := mem_cube_of_mem_cubeBoundary hu
      rcases le_total ((pullbackToLevel i (β a)).log u) (b a) with h' | h'
      · refine mem_equivalenceLocus_trans (q1 ⟨hu', by linarith⟩) (c2 u hu ?_)
        rw [log_pullbackToLevel] at h'; linarith [hb a]
      · have : u ∈ cubeBoundary (superlevelSet K' (β a) (b a)) B i :=
          mem_cubeBoundary_of_baseProjection_mem hu ⟨baseProjection_mem_of_mem_cube hu', by rwa [log_pullbackToLevel] at h'⟩
        exact mem_equivalenceLocus_trans (q2 ⟨hu', h'⟩) (mem_equivalenceLocus_trans (p6 this) (r2 this))
end Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ValuationSpaceTower.UniversallySeenLoci

namespace Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ValuationSpaceTower
open Set Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ValuationSpaceTower.UniversallySeenLoci
theorem cubeBoundaryExtensionOfFill (G : ValuationSpaceTower) : G.CubeBoundaryExtensionOfFill := by
  intro hg i k hP hF hJ K hK hW B Ξ J h
  have loc : ∀ w : K, ∃ (s : G.Str (i+1)) (β : G.QFunction 0), β.log w.1 < 0 ∧
      cube (sublevelSet K β 0) B (i+1) ⊆ G.See s (G.one _) ∧ cubeBoundary (sublevelSet K β 0) B (i+1) ⊆ equivalenceLocus s Ξ := by
    rintro ⟨w, hw⟩
    obtain ⟨Ψ, hΨ⟩ := hF K hK hW w hw
    obtain ⟨s, s1, s2⟩ := exists_model_on_levelClass_cube hg hP w Ψ hΨ B Ξ (fun u hu =>
      G.see_sub _ _ (h (mem_cubeBoundary_of_baseProjection_mem hu (hK.2 w hw (baseProjection_mem_of_mem_cube (mem_cube_of_mem_cubeBoundary hu))))))
    obtain ⟨β, hβ⟩ := exists_qFunction_sublevelSet_cube_subset hK.1 w B (G.see_open _ _) (UniversallySeenLoci.isOpen_equivalenceLocus _ _) s1 s2
    exact ⟨s, β, hβ⟩
  choose s β l1 l2 l3 using loc
  obtain ⟨S, hS⟩ := hK.1.elim_finite_subcover (fun w : K => {x | (β w).log x < (β w).log w.1 / 2})
    (fun w => isOpen_lt (continuous_log _) continuous_const)
    (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, by have := l1 ⟨x, hx⟩; show (β ⟨x, hx⟩).log x < (β ⟨x, hx⟩).log x / 2; linarith⟩)
  have hU : IsOpen (G.See Ξ (pullbackFromBase (i+1) J) ∩
      ⋂ l : S, (equivalenceLocus (s l) Ξ ∪ (UniversallySeenLoci.baseProjection (i+1) ⁻¹' sublevelSet K (β l) 0)ᶜ)) :=
    (G.see_open _ _).inter (isOpen_iInter_of_finite fun l => (UniversallySeenLoci.isOpen_equivalenceLocus _ _).union
      ((isCompact_sublevelSet hK.1 _ _).isClosed.preimage (UniversallySeenLoci.continuous_baseProjection _)).isOpen_compl)
  obtain ⟨ψ, f, hf, hψ, h1, h2, h3⟩ := exists_qFunction_cutting_cube hK.1 B i hU (fun u hu => ⟨h hu, mem_iInter.2 fun l => by
    by_cases e : UniversallySeenLoci.baseProjection (i+1) u ∈ sublevelSet K (β l) 0
    · exact Or.inl (l3 l (mem_cubeBoundary_of_baseProjection_mem hu e))
    · exact Or.inr e⟩)
  obtain ⟨J', hJ'⟩ := exists_stableQIdeal_seenLocus_subset (i+1) J (fun l : S => β l) Finset.univ
  obtain ⟨I, hI⟩ := exists_cutoff_stableQIdeal hψ (pullbackFromBase (i+1) J') (show f/4 < f/3 by linarith)
  have hC := isSaturated_cube hK B (i+1)
  obtain ⟨t₀, t, ⟨p1, p2, p3⟩, ht⟩ := exists_isResolutionOutput_family_of_finite hP (ι := S) _ (fun l => cube (sublevelSet K (β l) 0) B (i+1)) ψ (f/2) f I
    Ξ (fun l => s l) (isSaturated_sublevelSet hC ψ f) (fun l => isSaturated_cube (isSaturated_sublevelSet hK _ _) B _) (by linarith)
    (fun u hu => hψ.seenLocus_one_subset_qFunctionSeenLocus Ξ (G.see_sub _ _ (h1 hu).1)) (fun l u hu => hψ.seenLocus_one_subset_qFunctionSeenLocus _ (l2 l hu))
    (fun l u hu => by
      have e : u ∈ sublevelSet (cube K B (i+1)) ψ f := ⟨mem_cube_of_baseProjection_mem hu.1 (baseProjection_mem_of_mem_cube hu.1).1, hu.2⟩
      refine ⟨e, ?_⟩
      rcases mem_iInter.1 (h1 e).2 l with e' | e'
      · exact e'
      · exact absurd (baseProjection_mem_of_mem_cube hu.1) e')
  obtain ⟨B', hB'⟩ := h3 (f/2) (by linarith) (by linarith)
  obtain ⟨r, r1, r2⟩ := exists_model_on_cube_of_finset_cover hg hJ hW B' J' t₀ (fun l : S => β l) (fun l => (β l).log l.1.1 / 2)
    (fun l => by have := l1 l; linarith) t Finset.univ (fun l hl s => (hJ' s).2 l hl)
    (fun l _ => by
      rw [(hB' _).1]
      exact fun u hu => (hI _).2 u ((ht l).1.1 hu.1) (by linarith [hu.2]))
    (fun l _ => by
      rw [(hB' _).2]
      exact fun u hu => (ht l).2 ⟨hu.1, hu.2.le⟩)
    K hK Subset.rfl (fun w hw => by
      obtain ⟨l, hl, e⟩ := mem_iUnion₂.1 (hS hw)
      exact ⟨⟨l, hl⟩, Finset.mem_univ _, e⟩)
  rw [(hB' _).1] at r1; rw [(hB' _).2] at r2
  obtain ⟨q, q1, q2⟩ := exists_model_glued_along_level hg hC.1 hψ (show f/2 < f by linarith)
    (fun u hu => G.see_sub _ _ (p1 hu)) (fun u hu => G.see_sub _ _ (r1 hu)) r2
  refine ⟨q, fun u hu => ?_, fun u hu => ?_⟩
  · rcases le_total (ψ.log u) (f/2) with h' | h'
    · have e : u ∈ sublevelSet (cube K B (i+1)) ψ f := ⟨hu, by linarith⟩
      exact mem_seenLocus_of_mem_equivalenceLocus (q1 ⟨hu, h'⟩) (G.see_trans _ _ _ ⟨p2 e, (h1 e).1⟩)
    · exact mem_seenLocus_of_mem_equivalenceLocus (q2 ⟨hu, h'⟩) ((hJ' r).1 (r1 ⟨hu, h'⟩))
  · have h4 := h2 _ u hu
    have h5 : u ∈ sublevelSet (cube K B (i+1)) ψ f := ⟨mem_cube_of_mem_cubeBoundary hu, by linarith⟩
    exact mem_equivalenceLocus_trans (q1 ⟨mem_cube_of_mem_cubeBoundary hu, by linarith⟩)
      ⟨p2 h5, p3 ⟨h5, (hI Ξ).1 u (G.see_sub _ _ (h hu)) (by linarith)⟩⟩
end Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ValuationSpaceTower

end CubeBoundaryExtension

namespace Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ValuationSpaceTower
open Set
variable {G : ValuationSpaceTower}
namespace CubeBoundaryExtension

theorem cubeBoundaryExtension_of_fillsCubeNearClass (hc : G.CubeBoundaryExtensionOfFill) (hG : G.GluingProperty) (hS : G.SliceGluing) {D} (hD : G.WallsEmptyOfDimLe D) (hP : ∀ i, G.ResolutionFamilyProperty i)
    (hF : ∀ i k, i + 2 ≤ k → G.FillsCubeNearClass i k) : ∀ n k, D ≤ k + n → ∀ i, i + 2 ≤ k → G.CubeBoundaryExtension i k := by
  intro n
  induction n with
  | zero =>
    intro k hk i _ K _ hW B Ξ J _
    obtain rfl := hD K k hk hW
    exact ⟨Ξ, by rw [cube_empty]; exact empty_subset _, by rw [cubeBoundary_empty]; exact empty_subset _⟩
  | succ n ih =>
    intro k hk i hi
    exact hc hG i k (hP _) (hF i k hi) (joinOfCubeBoundaryExtension G hG hS _ _ (ih (k+1) (by omega) (i+1) (by omega)))
end CubeBoundaryExtension

theorem idealsResolvedOfGeometricInputs (G : ValuationSpaceTower) : G.IdealsResolvedOfGeometricInputs := fun hG hGS hS D hD hC hP hF k hk =>
  idealsResolvedOfJoin G hG hGS hC (hP 0) k hk
    (joinOfCubeBoundaryExtension G hG hS 0 k (CubeBoundaryExtension.cubeBoundaryExtension_of_fillsCubeNearClass (cubeBoundaryExtensionOfFill G) hG hS hD hP hF D (k+1) (by omega) 0 (by omega)))
end Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ValuationSpaceTower
