module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.RadiusFunction
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.NormalizedTube

@[expose] public section

section LogOrderReductionBase

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
namespace PointwiseLogOrderReduction
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem lower_of_dim_eq {A B : LocalizedFrame k} {m : ℕ} (h : B.effectiveDim = A.effectiveDim) (hA : A.ResolvedInLowerCodim m) : B.ResolvedInLowerCodim m :=
  fun C m' hC => hA C m' (hC.trans h)

theorem isLogRegularAtCenter_of_isDominatedAt (C : OrderCalculus k) {A : LocalizedFrame k} {s a : IdealSheaf k A.K} (hs : A.IsStable s) (ha : A.IsStable a) {w : A.Point}
    (hw : w ∈ A.F.tube A.space) (h : A.IsDominatedAt s a w) : IsLogRegularAtCenter A.F s w :=
  ((C.see.ops A s a a hs.1 ha.1 ha.1 w hw).2.2.2.2.1) h

theorem isDominatedAt_self (C : OrderCalculus k) {A : LocalizedFrame k} {s a : IdealSheaf k A.K} (hs : A.IsStable s) (ha : A.IsStable a) {w : A.Point}
    (hw : w ∈ A.F.tube A.space) (h : A.IsDominatedAt s a w) : A.IsDominatedAt s s w :=
  ((C.see.ops A s a a hs.1 ha.1 ha.1 w hw).2.2.2.2.2 (isLogRegularAtCenter_of_isDominatedAt C hs ha hw h)).1

theorem pointwiseLogOrderReductionAt_of_isDominatedAt_self (C : OrderCalculus k) (A : LocalizedFrame k) (ν : ℕ)
    (H : ∀ (a I s : IdealSheaf k A.K), A.IsStable a → A.IsStable I → A.IsStable s → ∀ w ∈ A.F.normalizedTube, A.IsDominatedAt s a w →
      maxDerivNorm A.F s I ν w = ballSup A.F s I 1 w → A.IsDominatedAt s I w) : A.PointwiseLogOrderReduction ν := by
  intro n a b I s₀ s x' x ha hb hI hs₀ hs hxx
  dsimp only
  refine ⟨s₀, s, hs₀, hs, fun w hw => ⟨fun hO => ?_, fun l hO hE => ⟨?_, fun hle => hE (hle.trans hxx.le)⟩⟩⟩
  · have e := isDominatedAt_self C hs₀ ha hw.1 hO.1
    exact ⟨H a I s₀ ha hI hs₀ w hw hO.1 hO.2.2, e, fun _ => e⟩
  · have e := isDominatedAt_self C (hs l) ha hw.1 hO.1
    exact ⟨H a I (s l) ha hI (hs l) w hw hO.1 hO.2.2, e, fun _ => e⟩

theorem pointwiseLogOrderReductionAt_zero (C : OrderCalculus k) (A : LocalizedFrame k) : A.PointwiseLogOrderReduction 0 := by
  refine pointwiseLogOrderReductionAt_of_isDominatedAt_self C A 0 fun a I s ha hI hs w hw hsa hD => ?_
  have hg := isLogRegularAtCenter_of_isDominatedAt C hs ha hw.1 hsa
  obtain ⟨hiff, hG⟩ := C.num A.K A.j A.F s I hs.1 hI.1 w hw.1
  have h0 := (hG hg).1
  exact hiff.2 ⟨hg, by rw [← hD, h0]⟩

theorem pointwiseLogOrderReductionAt_of_codim_zero (C : OrderCalculus k) (Fm : FamilyProperties k) (A : LocalizedFrame k) (hc : A.HasCodimLE 0) (ν : ℕ) : A.PointwiseLogOrderReduction ν :=
  pointwiseLogOrderReductionAt_of_isDominatedAt_self C A ν fun a I s ha hI hs w hw hsa _ =>
    Fm.cod0 A hc s I hs hI w hw.1 (isLogRegularAtCenter_of_isDominatedAt C hs ha hw.1 hsa)

theorem pointwiseLogOrderReductionAt_of_lower (C : OrderCalculus k) (Fm : FamilyProperties k) (h : PointwiseLogOrderReductionSucc k) :
    ∀ (ν : ℕ) (A : LocalizedFrame k) (m : ℕ), A.HasCodimLE m → A.ResolvedInLowerCodim m → A.PointwiseLogOrderReduction ν := by
  intro ν
  induction ν with
  | zero => exact fun A _ _ _ => pointwiseLogOrderReductionAt_zero C A
  | succ ν ih =>
    intro A m hc hL
    cases m with
    | zero => exact pointwiseLogOrderReductionAt_of_codim_zero C Fm A hc _
    | succ m =>
      exact h A m ν hc hL fun B hB hcB => ih B (m + 1) hcB (lower_of_dim_eq hB hL)

theorem exists_isOpen_nhds_sub_mem (L : CommutativeAlgebraHypotheses k) {A : LocalizedFrame k} {a b : IdealSheaf k A.K} (ha : A.IsStable a) (hb : A.IsStable b) {w : A.Point}
    (hw : w ∈ A.F.tube A.space) {U : Set ℝ} (hU : IsOpen U) (hwU : A.logIdealNorm a w - A.logIdealNorm b w ∈ U) :
    ∃ N, @IsOpen _ A.F.normTopology N ∧ w ∈ N ∧ ∀ w' ∈ N, A.logIdealNorm a w' - A.logIdealNorm b w' ∈ U := by
  letI : TopologicalSpace A.Point := A.F.normTopology
  have hca : Continuous (A.idealNorm a) :=
    continuous_iInf_dom (i := (⟨a, TubeGluing.isCoherentIdeal_and_isCosupportedIn_of_isAdmissibleIdeal ha.1⟩ : {J : IdealSheaf k A.K // IsCoherentIdeal A.F.X J ∧ IsCosupportedIn A.F.X J A.F.π}))
      continuous_induced_dom
  have hcb : Continuous (A.idealNorm b) :=
    continuous_iInf_dom (i := (⟨b, TubeGluing.isCoherentIdeal_and_isCosupportedIn_of_isAdmissibleIdeal hb.1⟩ : {J : IdealSheaf k A.K // IsCoherentIdeal A.F.X J ∧ IsCosupportedIn A.F.X J A.F.π}))
      continuous_induced_dom
  have hc : ContinuousAt (fun w' => A.logIdealNorm a w' - A.logIdealNorm b w') w :=
    (hca.continuousAt.log (TubeGluing.idealNorm_pos L ha.1 hw).ne').sub (hcb.continuousAt.log (TubeGluing.idealNorm_pos L hb.1 hw).ne')
  obtain ⟨N, hNs, hNo, hwN⟩ := mem_nhds_iff.1 (hc.preimage_mem_nhds (hU.mem_nhds hwU))
  exact ⟨N, hNo, hwN, fun w' h => hNs h⟩

end PointwiseLogOrderReduction
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending

end LogOrderReductionBase

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
namespace PointwiseLogOrderReduction
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem maxDerivNorm_eq_ballSup_of_le (C : OrderCalculus k) {A : LocalizedFrame k} {s a I : IdealSheaf k A.K} (hs : A.IsStable s) (ha : A.IsStable a) (hI : A.IsStable I) {ν₀ ν : ℕ}
    (hle : ν₀ ≤ ν) (h0 : ∀ w ∈ A.F.tube A.F.X, IsLogRegularAtCenter A.F s w → maxDerivNorm A.F s I ν₀ w = ballSup A.F s I 1 w) {w : A.Point}
    (hw : w ∈ A.F.tube A.space) (hsa : A.IsDominatedAt s a w) : maxDerivNorm A.F s I ν w = ballSup A.F s I 1 w := by
  have hg := isLogRegularAtCenter_of_isDominatedAt C hs ha hw hsa
  obtain ⟨-, hG⟩ := C.num A.K A.j A.F s I hs.1 hI.1 w hw
  obtain ⟨-, -, hmono, hle1, -⟩ := hG hg
  exact le_antisymm (hle1 ν) ((h0 w hw hg).symm.le.trans (hmono hle))

theorem pointwiseLogOrderReduction_of_forall_order (L : CommutativeAlgebraHypotheses k) (C : OrderCalculus k) (A : LocalizedFrame k) (hP : ∀ ν, A.PointwiseLogOrderReduction ν) : A.ExistsSeeingIdealFamily := by
  intro n K₀ K a b I s₀ s x' x ha hb hI hs₀ hs hxx hK₀ hK hN₀ hN hKx
  dsimp only
  obtain ⟨ν₀, hν₀⟩ := C.bound A.K A.j A.F s₀ I hs₀.1 hI.1
  choose νs hνs using fun l => C.bound A.K A.j A.F (s l) I (hs l).1 hI.1
  have hle0 : ν₀ ≤ max ν₀ (Finset.univ.sup νs) := le_max_left _ _
  have hlel : ∀ l, νs l ≤ max ν₀ (Finset.univ.sup νs) := fun l =>
    (Finset.le_sup (Finset.mem_univ l)).trans (le_max_right _ _)
  obtain ⟨t₀, t, ht₀, ht, hPT⟩ :=
    hP (max ν₀ (Finset.univ.sup νs)) n a b I s₀ s ((x' + x) / 2) x ha hb hI hs₀ hs (by linarith)
  have hK' : ∀ l, ∀ w ∈ K l, ∃ M, @IsOpen _ A.F.normTopology M ∧ w ∈ M ∧ ∀ w' ∈ M ∩ A.F.normalizedTube,
      (A.IsDominatedAt (t l) I w' ∧ A.IsDominatedAt (t l) (s l) w' ∧ (A.IsDominatedAt (s l) I w' → A.IsDominatedAt (s l) (t l) w')) ∧
      (A.logIdealNorm a w' - A.logIdealNorm b w' ≤ (x' + x) / 2 → A.IsEquivalentAt (t l) t₀ w') := by
    intro l w hw
    obtain ⟨N₁, hN₁o, hwN₁, hN₁P⟩ := hN l w hw
    have hE : ∃ N, @IsOpen _ A.F.normTopology N ∧ w ∈ N ∧ ∀ w' ∈ N ∩ A.F.normalizedTube,
        A.logIdealNorm a w' - A.logIdealNorm b w' ≤ x → A.IsEquivalentAt (s l) s₀ w' := by
      by_cases hp : A.logIdealNorm a w - A.logIdealNorm b w ≤ x
      · obtain ⟨N, hNo, hwN, hNP⟩ := (hKx l w hw hp).2
        exact ⟨N, hNo, hwN, fun w' h _ => hNP w' h⟩
      · obtain ⟨N, hNo, hwN, hNP⟩ := exists_isOpen_nhds_sub_mem L ha hb (hK l hw).1 isOpen_Ioi
          (show _ ∈ Set.Ioi x from lt_of_not_ge hp)
        exact ⟨N, hNo, hwN, fun w' h h' => absurd (hNP w' h.1) (not_lt.2 h')⟩
    obtain ⟨N₂, hN₂o, hwN₂, hN₂P⟩ := hE
    refine ⟨N₁ ∩ N₂, @IsOpen.inter _ A.F.normTopology _ _ hN₁o hN₂o, ⟨hwN₁, hwN₂⟩, fun w' h => ?_⟩
    have h1 := hN₁P w' ⟨h.1.1, h.2⟩
    exact (hPT w' h.2).2 l ⟨h1.1, h1.2, maxDerivNorm_eq_ballSup_of_le C (hs l) ha hI (hlel l) (hνs l) h.2.1 h1.1⟩
      (hN₂P w' ⟨h.1.2, h.2⟩)
  refine ⟨t₀, t, ⟨ht₀, fun w hw => ?_⟩, fun l => ⟨⟨ht l, fun w hw => ?_⟩, fun w hw hle => ?_⟩⟩
  · obtain ⟨N, hNo, hwN, hNP⟩ := hN₀ w hw
    have hout : ∀ w' ∈ N ∩ A.F.normalizedTube, A.IsDominatedAt t₀ I w' ∧ A.IsDominatedAt t₀ s₀ w' ∧ (A.IsDominatedAt s₀ I w' → A.IsDominatedAt s₀ t₀ w') :=
      fun w' hw' => (hPT w' hw'.2).1
        ⟨(hNP w' hw').1, (hNP w' hw').2, maxDerivNorm_eq_ballSup_of_le C hs₀ ha hI hle0 hν₀ hw'.2.1 (hNP w' hw').1⟩
    refine ⟨⟨N, hNo, hwN, fun w' h => (hout w' h).1⟩, ⟨N, hNo, hwN, fun w' h => (hout w' h).2.1⟩, ?_⟩
    rintro ⟨N', hN'o, hwN', hN'P⟩
    exact ⟨N ∩ N', @IsOpen.inter _ A.F.normTopology _ _ hNo hN'o, ⟨hwN, hwN'⟩,
      fun w' h => (hout w' ⟨h.1.1, h.2⟩).2.2 (hN'P w' ⟨h.1.2, h.2⟩)⟩
  · obtain ⟨M, hMo, hwM, hMP⟩ := hK' l w hw
    refine ⟨⟨M, hMo, hwM, fun w' h => (hMP w' h).1.1⟩, ⟨M, hMo, hwM, fun w' h => (hMP w' h).1.2.1⟩, ?_⟩
    rintro ⟨N', hN'o, hwN', hN'P⟩
    exact ⟨M ∩ N', @IsOpen.inter _ A.F.normTopology _ _ hMo hN'o, ⟨hwM, hwN'⟩,
      fun w' h => (hMP w' ⟨h.1.1, h.2⟩).1.2.2 (hN'P w' ⟨h.1.2, h.2⟩)⟩
  · obtain ⟨M, hMo, hwM, hMP⟩ := hK' l w hw
    obtain ⟨N, hNo, hwN, hNP⟩ := exists_isOpen_nhds_sub_mem L ha hb (hK l hw).1 isOpen_Iio
      (show _ ∈ Set.Iio ((x' + x) / 2) by simp only [Set.mem_Iio]; linarith)
    exact ⟨M ∩ N, @IsOpen.inter _ A.F.normTopology _ _ hMo hNo, ⟨hwM, hwN⟩,
      fun w' h => (hMP w' ⟨h.1.1, h.2⟩).2 (le_of_lt (hNP w' h.1.2))⟩

end PointwiseLogOrderReduction

universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem pointwiseLogOrderReduction_of_succ (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (C : OrderCalculus k) (h : PointwiseLogOrderReductionSucc k) : PrincipalFamilyOfLowerCodim k :=
  fun A m hc hL => PointwiseLogOrderReduction.pointwiseLogOrderReduction_of_forall_order L C A fun ν => PointwiseLogOrderReduction.pointwiseLogOrderReductionAt_of_lower C Fm h ν A m hc hL

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
