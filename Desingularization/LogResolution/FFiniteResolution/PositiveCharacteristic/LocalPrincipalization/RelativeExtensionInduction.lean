module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.RelativeExtension
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.PointwiseTowerGerms
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.IdealsResolvedOfGeometricInputs
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.LogQFunctions
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.UniversallySeenFunctions
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

@[expose] public section

section PointwiseTowerGluing

namespace Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.PointwiseTower
open Set
variable {G : PointwiseTower}

theorem equivalenceLocus_comm {S : Finset Variable} (s t : G.Mod S) : equivalenceLocus s t = equivalenceLocus t s := inter_comm _ _

theorem equivalenceLocus_inter_subset {S : Finset Variable} (r s t : G.Mod S) : equivalenceLocus r s ∩ equivalenceLocus s t ⊆ equivalenceLocus r t :=
  fun _ ⟨⟨h1, h2⟩, h3, h4⟩ => ⟨G.ps_trans r s _ ⟨h1, h3⟩, G.ps_trans t s _ ⟨h4, h2⟩⟩

theorem mem_interior_equivalenceLocus_trans {S : Finset Variable} {r s t : G.Mod S} {w} (h : w ∈ interior (equivalenceLocus r s))
    (h' : w ∈ interior (equivalenceLocus s t)) : w ∈ interior (equivalenceLocus r t) :=
  interior_mono (equivalenceLocus_inter_subset r s t) (by rw [interior_inter]; exact ⟨h, h'⟩)

theorem exists_model_mem_interior_equivalenceLocus {S : Finset Variable} (K : Set (G.L S)) (a b : G.LogFunctionIndex S) (x y : ℝ) (s t : G.Mod S) (hxy : x < y)
    (P : G.Mod S → Prop)
    (hs : ∀ w ∈ K, G.lg a w - G.lg b w ≤ y → w ∈ interior (G.PS s a) ∩ interior (G.PS s b))
    (ht : ∀ w ∈ K, x ≤ G.lg a w - G.lg b w → w ∈ interior (G.PS t a) ∩ interior (G.PS t b))
    (he : ∀ w ∈ K, x ≤ G.lg a w - G.lg b w → G.lg a w - G.lg b w ≤ y → w ∈ interior (equivalenceLocus s t))
    (H : ∀ (C : Set (G.L S)) (x' y' : ℝ), x < x' → x' < y' →
      (∀ w ∈ C, G.lg a w - G.lg b w ≤ y' → w ∈ G.PS s a ∩ G.PS s b) →
      (∀ w ∈ C, x' ≤ G.lg a w - G.lg b w → w ∈ G.PS t a ∩ G.PS t b) →
      (∀ w ∈ C, x' ≤ G.lg a w - G.lg b w → G.lg a w - G.lg b w ≤ y' → w ∈ equivalenceLocus s t) →
      ∃ r : G.Mod S, (∀ w ∈ C, G.lg a w - G.lg b w ≤ y' → w ∈ equivalenceLocus r s) ∧
        (∀ w ∈ C, x' ≤ G.lg a w - G.lg b w → w ∈ equivalenceLocus r t) ∧ P r) :
    ∃ r : G.Mod S, (∀ w ∈ K, G.lg a w - G.lg b w ≤ y → w ∈ interior (equivalenceLocus r s)) ∧
      (∀ w ∈ K, x ≤ G.lg a w - G.lg b w → w ∈ interior (equivalenceLocus r t)) ∧ P r := by
  set φ : G.L S → ℝ := fun w => G.lg a w - G.lg b w with hφ
  have hc : Continuous φ := (G.lg_cont a).sub (G.lg_cont b)
  obtain ⟨x', h1, h2'⟩ := exists_between hxy
  obtain ⟨y', h2, h3⟩ := exists_between h2'
  let C : Set (G.L S) := ((φ ⁻¹' Ioi y' ∪ interior (G.PS s a) ∩ interior (G.PS s b)) ∩
    (φ ⁻¹' Iio x' ∪ interior (G.PS t a) ∩ interior (G.PS t b))) ∩
    (φ ⁻¹' Iio x' ∪ φ ⁻¹' Ioi y' ∪ interior (equivalenceLocus s t))
  have hC : IsOpen C :=
    (((isOpen_Ioi.preimage hc).union (isOpen_interior.inter isOpen_interior)).inter
      ((isOpen_Iio.preimage hc).union (isOpen_interior.inter isOpen_interior))).inter
      (((isOpen_Iio.preimage hc).union (isOpen_Ioi.preimage hc)).union isOpen_interior)
  have hKC : ∀ w ∈ K, w ∈ C := by
    intro w hw
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · by_cases h : y' < φ w
      · exact Or.inl h
      · exact Or.inr (hs w hw (by push Not at h; exact h.trans h3.le))
    · by_cases h : φ w < x'
      · exact Or.inl h
      · exact Or.inr (ht w hw (by push Not at h; exact h1.le.trans h))
    · by_cases h : φ w < x'
      · exact Or.inl (Or.inl h)
      by_cases h' : y' < φ w
      · exact Or.inl (Or.inr h')
      push Not at h h'
      exact Or.inr (he w hw (h1.le.trans h) (h'.trans h3.le))
  obtain ⟨r, hr1, hr2, hP⟩ := H C x' y' h1 h2
    (fun w hw h => by
      rcases hw.1.1 with h' | h'
      · exact absurd h (not_le.2 h')
      · exact ⟨interior_subset h'.1, interior_subset h'.2⟩)
    (fun w hw h => by
      rcases hw.1.2 with h' | h'
      · exact absurd h (not_le.2 h')
      · exact ⟨interior_subset h'.1, interior_subset h'.2⟩)
    (fun w hw h h0 => by
      rcases hw.2 with (h' | h') | h'
      · exact absurd h (not_le.2 h')
      · exact absurd h0 (not_le.2 h')
      · exact interior_subset h')
  have A : ∀ w ∈ K, φ w < y' → w ∈ interior (equivalenceLocus r s) := fun w hw h =>
    mem_interior.2 ⟨C ∩ φ ⁻¹' Iio y', fun u hu => hr1 u hu.1 (le_of_lt hu.2),
      hC.inter (isOpen_Iio.preimage hc), hKC w hw, h⟩
  have B : ∀ w ∈ K, x' < φ w → w ∈ interior (equivalenceLocus r t) := fun w hw h =>
    mem_interior.2 ⟨C ∩ φ ⁻¹' Ioi x', fun u hu => hr2 u hu.1 (le_of_lt hu.2),
      hC.inter (isOpen_Ioi.preimage hc), hKC w hw, h⟩
  refine ⟨r, fun w hw h => ?_, fun w hw h => ?_, hP⟩
  · by_cases h' : φ w < y'
    · exact A w hw h'
    · push Not at h'
      exact mem_interior_equivalenceLocus_trans (B w hw (h2.trans_le h'))
        (equivalenceLocus_comm s t ▸ he w hw (h1.le.trans (h2.le.trans h')) h)
  · by_cases h' : x' < φ w
    · exact B w hw h'
    · push Not at h'
      exact mem_interior_equivalenceLocus_trans (A w hw (h'.trans_lt h2)) (he w hw h (h'.trans h2'.le))

theorem gluingProperty_toGerm (H : G.GluingProperty) : G.toGerm.GluingProperty := by
  intro i K φ b c s t _ hbc hs ht he
  obtain ⟨r, h1, h2, -⟩ := exists_model_mem_interior_equivalenceLocus (G := G) (S := cubeVariables i) K φ.num φ.den b c s t hbc (fun _ => True)
    (fun w hw h => hs ⟨hw, h⟩) (fun w hw h => ht ⟨hw, h⟩)
    (fun w hw h h' => G.toGerm_equivalenceLocus s t ▸ he ⟨⟨hw, h'⟩, h⟩)
    (fun C x' y' _ h a1 a2 a3 => by
      obtain ⟨r, b1, b2⟩ := H _ C φ.num φ.den x' y' s t h a1 a2 a3
      exact ⟨r, b1, b2, trivial⟩)
  exact ⟨r, fun w hw => G.toGerm_equivalenceLocus r s ▸ h1 w hw.1 hw.2, fun w hw => G.toGerm_equivalenceLocus r t ▸ h2 w hw.1 hw.2⟩

theorem isOpen_setOf_forall_lift_mem {S T : Finset Variable} (h : S ⊆ T) (f : G.L T → ℝ) (g : G.L S → ℝ) (hf : Continuous f)
    (hg : Continuous g) {O : Set (G.L T)} (hO : IsOpen O) :
    IsOpen {w | ∀ u, G.pr h u = w → f u = g w → u ∈ O} := by
  have hp : Continuous (G.pr h) := G.pr_cont h
  have : IsClosed (G.pr h '' ({u | f u = g (G.pr h u)} ∩ Oᶜ)) :=
    hp.isClosedMap _ ((isClosed_eq hf (hg.comp hp)).inter hO.isClosed_compl)
  convert this.isOpen_compl using 1
  ext w
  simp only [mem_ofPred_eq, mem_compl_iff, mem_image, mem_inter_iff]
  constructor
  · rintro H ⟨u, ⟨h1, h2⟩, rfl⟩
    exact h2 (H u rfl h1)
  · rintro H u rfl h1
    by_contra h2
    exact H ⟨u, ⟨h1, h2⟩, rfl⟩

theorem sliceGluing_toGerm (H : G.SliceGluing) : G.toGerm.SliceGluing := by
  intro i K C₁ C₂ m J Ξ s₁ s₂ _ _ _ h1 h2 hm hK hs1 hs2 he1 he2
  obtain ⟨r, hr⟩ := H (cubeVariables i) (cubeVariables (i+1)) (cubeVariables_subset_succ i) (Sum.inl i) (inl_mem_cubeVariables_succ i) (inl_not_mem_cubeVariables i)
    (fun x hx => (Finset.mem_insert.1 hx).symm) m.num m.den J Ξ s₁ s₂
  set φ : G.L (cubeVariables i) → ℝ := fun w => G.lg m.num w - G.lg m.den w with hφ
  have hc : Continuous φ := (G.lg_cont _).sub (G.lg_cont _)
  have hmu : Continuous (G.lg (G.mu (Sum.inl i) (inl_mem_cubeVariables_succ i))) := G.lg_cont _
  let U : Set (G.L (cubeVariables i)) := φ ⁻¹' Ioo (-1) 0 ∩ {w | ∀ u, G.pr (cubeVariables_subset_succ i) u = w →
    G.lg (G.mu (Sum.inl i) (inl_mem_cubeVariables_succ i)) u = φ w → u ∈ interior (G.PS Ξ (G.pull (cubeVariables_subset_succ i) m.num)) ∩
      (interior (G.PS Ξ (G.pull (cubeVariables_subset_succ i) m.den)) ∩ interior (G.PS Ξ (G.pull (cubeVariables_subset_succ i) J)))}
  have hU : IsOpen U := (isOpen_Ioo.preimage hc).inter
    (isOpen_setOf_forall_lift_mem _ _ _ hmu hc (isOpen_interior.inter (isOpen_interior.inter isOpen_interior)))
  have hCompactSubsetOpen : K ⊆ U := fun w hw => ⟨hm w hw, by rintro u rfl hu; exact hK u hw hu⟩
  have hr' := fun w (hw : w ∈ U) => hr w hw.1.1 hw.1.2 fun u e e' =>
    ⟨interior_subset (hw.2 u e e').1, interior_subset (hw.2 u e e').2.1, interior_subset (hw.2 u e e').2.2⟩
  have key : ∀ (s : G.Mod (cubeVariables i)) (C : Set (G.L (cubeVariables i))), (s = s₁ ∨ s = s₂) → C ⊆ K →
      C ⊆ interior (G.PS s m.num) ∩ interior (G.PS s m.den) →
      (∀ u, G.pr (cubeVariables_subset_succ i) u ∈ C → G.lg (G.mu (Sum.inl i) (inl_mem_cubeVariables_succ i)) u = φ (G.pr (cubeVariables_subset_succ i) u) →
        u ∈ interior (equivalenceLocus Ξ (G.up (cubeVariables_subset_succ i) s))) → C ⊆ interior (equivalenceLocus r s) := by
    intro s C hs hCK hC he w hw
    refine mem_interior.2 ⟨(U ∩ (interior (G.PS s m.num) ∩ interior (G.PS s m.den))) ∩
      {w | ∀ u, G.pr (cubeVariables_subset_succ i) u = w → G.lg (G.mu (Sum.inl i) (inl_mem_cubeVariables_succ i)) u = φ w →
        u ∈ interior (equivalenceLocus Ξ (G.up (cubeVariables_subset_succ i) s))}, ?_,
      (hU.inter (isOpen_interior.inter isOpen_interior)).inter (isOpen_setOf_forall_lift_mem _ _ _ hmu hc isOpen_interior),
      ⟨hCompactSubsetOpen (hCK hw), hC hw⟩, by rintro u rfl hu; exact he u hw hu⟩
    rintro w' ⟨⟨a1, a2, a3⟩, a4⟩
    exact (hr' w' a1).2 s hs (interior_subset a2) (interior_subset a3) fun u e e' => interior_subset (a4 u e e')
  refine ⟨r, fun w hw => mem_interior.2 ⟨U, fun w' hw' => (hr' w' hw').1, hU, hCompactSubsetOpen hw⟩, ?_, ?_⟩
  · refine Subset.trans ?_ (G.toGerm_equivalenceLocus (i := i) r s₁).symm.subset
    exact key s₁ C₁ (Or.inl rfl) h1 hs1 fun u a b => G.toGerm_equivalenceLocus (i := i+1) Ξ (G.toGerm.up s₁) ▸ he1 u a b
  · refine Subset.trans ?_ (G.toGerm_equivalenceLocus (i := i) r s₂).symm.subset
    exact key s₂ C₂ (Or.inr rfl) h2 hs2 fun u a b => G.toGerm_equivalenceLocus (i := i+1) Ξ (G.toGerm.up s₂) ▸ he2 u a b

theorem wallsEmptyOfDimLe_of_rationalRankLe {D : ℕ} (H : G.RationalRankLe D) : G.toGerm.WallsEmptyOfDimLe D := by
  rintro K k hk ⟨φ, c, h1, h2⟩
  by_contra hne
  obtain ⟨w, hw⟩ := nonempty_iff_ne_empty.2 hne
  have := H w (k+1) (Fin.cons (G.one ∅, G.pi ∅) fun l => ((φ l).num, (φ l).den)) (by
    convert h2 using 1
    funext l
    refine Fin.cases ?_ (fun l => ?_) l
    · exact (congrArg₂ (· - ·) (G.lg_one ∅ w) (G.lg_pi ∅ w)).trans (by norm_num)
    · exact h1 l w hw)
  omega
end Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.PointwiseTower

end PointwiseTowerGluing

section RelativeExtensionInductionOfFilling

namespace Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.FrameFamily

open Set

theorem hasRelativeExtensionOnIrrationalWall_of_idealsResolved (Ω : FrameFamily) (X : Ω.Fr) (h : (Ω.G X).toGerm.IdealsResolvedOnWallsRelative 1) : Ω.HasRelativeExtensionOnIrrationalWall X := by
  intro a₀ b₀ x₀ hx₀ J a b x' x s₀ hx hs
  let φ : (Ω.G X).toGerm.QFunction 0 := ⟨a₀, b₀⟩
  let K : Set ((Ω.G X).toGerm.L 0) := {w | φ.log w = x₀}
  have hS : ValuationSpaceTower.IsSaturated (G := (Ω.G X).toGerm) (i := 0) K := by
    refine ⟨(isClosed_eq (((Ω.G X).toGerm.lg_cont _).sub ((Ω.G X).toGerm.lg_cont _))
      continuous_const).isCompact, fun w hw w' hw' => ?_⟩
    show (Ω.G X).toGerm.lg φ.num w' - (Ω.G X).toGerm.lg φ.den w' = x₀
    rw [hw' φ.num, hw' φ.den]
    exact hw
  have hW : ValuationSpaceTower.HasWalls (G := (Ω.G X).toGerm) K 1 := by
    refine ⟨fun _ => φ, fun _ => x₀, fun _ w hw => hw, ?_⟩
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' : (g 0 : ℝ) + (g 1 : ℝ) * x₀ = 0 := by
      simpa [Fin.sum_univ_two, Rat.smul_def] using hg
    have h1 : g 1 = 0 := by
      by_contra h1
      have h1' : (g 1 : ℝ) ≠ 0 := by exact_mod_cast h1
      exact hx₀ ⟨-g 0 / g 1, by push_cast; field_simp; linarith⟩
    have h0 : g 0 = 0 := by
      rw [h1] at hg'
      exact_mod_cast (by simpa using hg' : (g 0 : ℝ) = 0)
    intro i
    fin_cases i
    exacts [h0, h1]
  obtain ⟨⟨s, h1, h2⟩, -⟩ := h K hS hW J ⟨a, b⟩ x' x s₀ hx (by
    intro w hw
    have := hs w hw.1 hw.2
    rw [interior_inter, interior_inter] at this
    exact ⟨this.1.1, this.1.2, this.2⟩)
  refine ⟨s, fun w hw₀ => ⟨h1 hw₀, fun hw => ?_⟩⟩
  have := h2 (show w ∈ ValuationSpaceTower.sublevelSet (G := (Ω.G X).toGerm) (i := 0) K ⟨a, b⟩ x' from ⟨hw₀, hw⟩)
  unfold PointwiseTower.equivalenceLocus
  rw [interior_inter]
  exact this

theorem relativeExtensionInductionPrinciple_of_fillsCubeNearClass (Ω : FrameFamily) (hfill : ∀ X D, (Ω.G X).GluingProperty → (Ω.G X).SliceGluing → (Ω.G X).RationalRankLe D → (Ω.G X).LocalCubeCharts →
    (Ω.G X).InterpolationAlongAdjoinedVariable → (Ω.G X).InteriorModelOfIndependentValues → ∀ i k, i + 2 ≤ k → (Ω.G X).toGerm.FillsCubeNearClass i k) : Ω.RelativeExtensionInductionPrinciple := by
  intro hB hLC hP hS2 hC hSt hRet
  have key : ∀ n m j, ∀ X, Ω.n X = n → Ω.j X = j → Ω.cod X m → Ω.HasRelativeExtension X := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ihn =>
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ihm =>
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ihj =>
    intro X₀ hn₀ hj₀ hc₀
    refine hRet X₀ m hc₀ fun X hA hn hj hc => ?_
    replace hn := hn.trans hn₀
    have hL : Ω.RelativeExtensionInLowerCodim X m := fun Y m' h1 h2 h3 => ihm m' (by omega) _ Y (h1.trans hn) rfl h3
    have hS : Ω.RelativeExtensionForSmallerInvariants X m := by
      rintro Y (h | ⟨h1, h2, h3⟩)
      · exact ihn _ (hn ▸ h) _ _ Y rfl rfl (Ω.cod_dim Y)
      · exact ihj _ (by omega) Y (h1.trans hn) rfl h3
    obtain ⟨g1, g2, g3⟩ := hB X
    have gs : (Ω.G X).toGerm.StrongGluingProperty := by
      intro K φ b c s t q _ _ _ _ _ _ hq
      exact absurd hq (Ω.noPrinc X _ _ _ _)
    exact hasRelativeExtensionOnIrrationalWall_of_idealsResolved Ω X (ValuationSpaceTower.idealsResolvedOfGeometricInputs _ (PointwiseTower.gluingProperty_toGerm g1) gs (PointwiseTower.sliceGluing_toGerm g2) _
      (PointwiseTower.wallsEmptyOfDimLe_of_rationalRankLe g3) (hC X m hA hc hS) (hP X m hc hL)
      (hfill X _ g1 g2 g3 (hLC X hA) (hS2 X m hc hL) (hSt X m hc hS)) 1 le_rfl).2
  exact fun X => key _ _ _ X rfl rfl (Ω.cod_dim X)

end Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.FrameFamily

end RelativeExtensionInductionOfFilling

section BoxBoundary

namespace Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.PointwiseTower.BoxBoundaryPoints
open Set
variable {G : PointwiseTower}

def varIndex : Variable → ℕ := Sum.elim id fun _ => 0
def radii {n} (z : G.L (cubeVariables n)) : cubeVariables n → ℝ := fun v => G.lg (G.mu v.1 v.2) z
def RadiiInBox (B : ValuationSpaceTower.LogBox) {n} (r : cubeVariables n → ℝ) : Prop := ∀ v, B.lo (varIndex v.1) ≤ r v ∧ r v ≤ B.hi (varIndex v.1)
def RadiusOnBoxBoundary (B : ValuationSpaceTower.LogBox) {n} (r : cubeVariables n → ℝ) : Prop := ∃ v, r v = B.lo (varIndex v.1) ∨ r v = B.hi (varIndex v.1)
def boxPoints (w : G.L ∅) (B : ValuationSpaceTower.LogBox) (n) : Set (G.L (cubeVariables n)) := {z | base z ∈ sameValueSet w ∧ RadiiInBox B (radii z)}
def boxBoundaryPoints (w : G.L ∅) (B : ValuationSpaceTower.LogBox) (n) : Set (G.L (cubeVariables n)) := {z ∈ boxPoints w B n | RadiusOnBoxBoundary B (radii z)}

theorem continuous_radii {n} : Continuous (radii (G := G) (n := n)) := continuous_pi fun _ => G.lg_cont _
theorem isCompact_setOf_radiiInBox (B : ValuationSpaceTower.LogBox) (n) : IsCompact {r : cubeVariables n → ℝ | RadiiInBox B r} := by
  convert isCompact_univ_pi fun v : cubeVariables n => isCompact_Icc (a := B.lo (varIndex v.1)) (b := B.hi (varIndex v.1)) using 1
  ext r; simp only [RadiiInBox, mem_ofPred_eq, mem_univ_pi, mem_Icc]
theorem isClosed_setOf_radiusOnBoxBoundary (B : ValuationSpaceTower.LogBox) (n) : IsClosed {r : cubeVariables n → ℝ | RadiusOnBoxBoundary B r} := by
  simp only [RadiusOnBoxBoundary, ofPred_exists]
  exact isClosed_iUnion_of_finite fun v => (isClosed_eq (continuous_apply v) continuous_const).union
    (isClosed_eq (continuous_apply v) continuous_const)
theorem isClosed_sameValueSet (w : G.L ∅) : IsClosed (sameValueSet w) := by
  simp only [sameValueSet, ofPred_forall]
  exact isClosed_iInter fun J => isClosed_eq (G.lg_cont J) continuous_const
theorem isClosed_boxPoints (w : G.L ∅) (B n) : IsClosed (boxPoints w B n) :=
  ((isClosed_sameValueSet w).preimage (G.pr_cont _)).inter ((isCompact_setOf_radiiInBox B n).isClosed.preimage continuous_radii)
theorem isClosed_boxBoundaryPoints (w : G.L ∅) (B n) : IsClosed (boxBoundaryPoints w B n) :=
  (isClosed_boxPoints w B n).inter ((isClosed_setOf_radiusOnBoxBoundary B n).preimage continuous_radii)

noncomputable def distToBoxBoundary {i} (lo hi : ℕ → ℝ) (r : cubeVariables (i+1) → ℝ) : ℝ :=
  Finset.univ.inf' ⟨⟨_, inl_mem_cubeVariables_succ i⟩, Finset.mem_univ _⟩ fun v => min (r v - lo (varIndex v.1)) (hi (varIndex v.1) - r v)
theorem continuous_distToBoxBoundary {i} (lo hi : ℕ → ℝ) : Continuous (distToBoxBoundary (i := i) lo hi) :=
  Continuous.finset_inf'_apply _ fun v _ => by fun_prop
theorem distToBoxBoundary_le_iff {i} {lo hi : ℕ → ℝ} {r : cubeVariables (i+1) → ℝ} {x} :
    distToBoxBoundary lo hi r ≤ x ↔ ∃ v, r v - lo (varIndex v.1) ≤ x ∨ hi (varIndex v.1) - r v ≤ x := by
  simp [distToBoxBoundary, Finset.inf'_le_iff]

theorem exists_gauge_of_boxBoundaryPoints_subset (w : G.L ∅) (B : ValuationSpaceTower.LogBox) (i) {N : Set (G.L (cubeVariables (i+1)))} (hN : IsOpen N)
    (h : boxBoundaryPoints w B (i+1) ⊆ N) : ∃ γ : (cubeVariables (i+1) → ℝ) → ℝ, Continuous γ ∧
      IsLogQFunction (G.one _) (fun z => γ (radii z)) ∧ (∀ r, RadiusOnBoxBoundary B r → γ r < 1) ∧
      ∀ z ∈ boxPoints w B (i+1), γ (radii z) ≤ 3 → z ∈ N := by
  obtain ⟨d, hd, H⟩ := ValuationSpaceTower.exists_pos_le_imp_mem_of_isCompact (isClosed_boxPoints w B (i+1)).isCompact hN
    ((continuous_distToBoxBoundary B.lo B.hi).comp continuous_radii) fun z hz h0 => by
      obtain ⟨v, hv⟩ := distToBoxBoundary_le_iff.1 h0
      have := hz.2 v
      refine h ⟨hz, v, hv.imp (fun _ => ?_) fun _ => ?_⟩ <;> linarith [this.1, this.2]
  obtain ⟨e, he0, he⟩ := exists_rat_btwn (show 0 < d / 4 by linarith)
  choose lo hlo using fun l => exists_rat_btwn (show B.lo l < B.lo l + e by linarith)
  choose hi hhi using fun l => exists_rat_btwn (show B.hi l - e < B.hi l by linarith)
  refine ⟨fun r => ((e⁻¹ : ℚ) : ℝ) * distToBoxBoundary (fun l => lo l) (fun l => hi l) r,
    continuous_const.mul (continuous_distToBoxBoundary _ _), IsLogQFunction.const_mul (IsLogQFunction.finset_inf _ fun v => ?_) _, fun r ⟨v, hv⟩ => ?_,
    fun z hz h3 => H z hz ?_⟩
  · exact ((IsLogQFunction.logNorm (seeingDominates_varIdeal v.2)).sub (IsLogQFunction.const _)).min ((IsLogQFunction.const _).sub (IsLogQFunction.logNorm (seeingDominates_varIdeal v.2)))
  · have : distToBoxBoundary (fun l => lo l) (fun l => hi l) r ≤ 0 := distToBoxBoundary_le_iff.2 ⟨v, hv.imp
      (fun _ => by linarith [(hlo (varIndex v.1)).1]) fun _ => by linarith [(hhi (varIndex v.1)).2]⟩
    have := mul_nonpos_of_nonneg_of_nonpos (inv_pos.2 he0).le this
    push_cast; linarith
  · have : distToBoxBoundary (fun l => lo l) (fun l => hi l) (radii z) ≤ 3 * e := by
      push_cast at h3
      rwa [inv_mul_le_iff₀ he0, mul_comm] at h3
    obtain ⟨v, hv⟩ := distToBoxBoundary_le_iff.1 this
    exact distToBoxBoundary_le_iff.2 ⟨v, hv.imp (fun _ => by linarith [(hlo (varIndex v.1)).2])
      fun _ => by linarith [(hhi (varIndex v.1)).1]⟩

theorem exists_extended_model_of_boxBoundaryPoints_subset (hG : G.GluingProperty) (hS : G.SliceGluing) (hL : G.LocalCubeCharts) (h2 : G.InterpolationAlongAdjoinedVariable) (w : G.L ∅) (B : ValuationSpaceTower.LogBox) (i)
    (Ξ : G.Mod (cubeVariables (i+1))) (J₀ : G.LogFunctionIndex ∅)
    (h : boxBoundaryPoints w B (i+1) ⊆ interior (G.PS Ξ (G.pull (Finset.empty_subset _) J₀))) :
    ∃ (U : Finset Variable) (c : Variable → ℝ) (Z₀ : G.Mod (cubeVariables (i+1) ∪ U)) (O : Set (G.L (cubeVariables (i+1)))),
      (∀ u ∈ U, u ∉ cubeVariables (i+1)) ∧ (∀ u ∈ U, -logBound u < c u ∧ c u < 0) ∧ IsOpen O ∧ boxBoundaryPoints w B (i+1) ⊆ O ∧
      O ⊆ G.PS Ξ (G.pull (Finset.empty_subset _) J₀) ∧
      (∀ z, G.pr Finset.subset_union_left z ∈ boxPoints w B (i+1) → (∀ u ∈ U, ∀ hu, G.lg (G.mu u hu) z = c u) →
        z ∈ G.PS Z₀ (G.pull (Finset.empty_subset _) J₀)) ∧
      ∀ z, G.pr Finset.subset_union_left z ∈ O → z ∈ equivalenceLocus Z₀ (G.up Finset.subset_union_left Ξ) := by
  obtain ⟨γ, hγ, hF, hγ1, hγ3⟩ := exists_gauge_of_boxBoundaryPoints_subset w B i isOpen_interior h
  obtain ⟨U, c, W, hU, hW⟩ := hL (i+1) w Ξ J₀ ({r | RadiiInBox B r} ∩ {r | γ r ≤ 3}) B
    ((isCompact_setOf_radiiInBox B _).inter_right (isClosed_le hγ continuous_const))
    ⟨fun v => B.lo (varIndex v.1), fun v => ⟨le_rfl, (B.h _).2.1.le⟩,
      (hγ1 _ ⟨⟨_, inl_mem_cubeVariables_succ i⟩, Or.inl rfl⟩).le.trans (by norm_num)⟩
    (fun r hr v => by
      have := hr.1 v
      have h' := B.h (varIndex v.1)
      constructor <;> linarith [this.1, this.2, h'.1, h'.2.2])
    fun z hz hq => interior_mono (G.ps_sub _ _) (hγ3 z ⟨hz, hq.1⟩ hq.2)
  have hT : cubeVariables (i+1) ⊆ cubeVariables (i+1) ∪ U := Finset.subset_union_left
  let J := G.pull (Finset.empty_subset (cubeVariables (i+1) ∪ U)) J₀
  let t := G.up hT Ξ
  let F : G.L (cubeVariables (i+1) ∪ U) → ℝ := fun z => γ (radii (G.pr hT z))
  have hF' : IsLogQFunction (G.one _) F := (hF.pullback hT).mono (seeingDominates_of_logNorm_eq fun w => by simp only [G.lg_pull, G.lg_one])
  let C₁ : Set (G.L (cubeVariables (i+1) ∪ U)) :=
    {z | G.pr hT z ∈ boxPoints w B (i+1) ∧ ∀ u ∈ U, ∀ hu, G.lg (G.mu u hu) z = c u}
  let O : Set (G.L (cubeVariables (i+1))) :=
    interior (G.PS Ξ (G.pull (Finset.empty_subset _) J₀)) ∩ {z | γ (radii z) < 1}
  have tJ : ∀ z, G.pr hT z ∈ interior (G.PS Ξ (G.pull (Finset.empty_subset _) J₀)) → z ∈ G.PS t J := fun z hz =>
    mem_seenLocus_of_logNorm_eq (fun w => by simp only [J, G.lg_pull, G.pr_pr]) (G.ps_up hT Ξ _ (show G.pr hT z ∈ _ from interior_subset hz))
  have hW' : ∀ z ∈ C₁, z ∈ G.PS W J ∧ (F z ≤ 3 → G.Rho t W z) := fun z hz => by
    have e : (fun v : cubeVariables (i+1) => G.lg (G.mu v.1 (Finset.mem_union_left U v.2)) z) = radii (G.pr hT z) :=
      funext fun v => G.lg_mu hT _ _ _
    have := hW z (by have := hz.1.1; simpa only [base, G.pr_pr] using this) (fun u hu => hz.2 u hu _)
      fun l hl => by have := hz.1.2 ⟨_, hl⟩; rw [← e] at this; exact this
    exact ⟨this.1, fun h3 => this.2 (by rw [e]; exact ⟨hz.1.2, h3⟩)⟩
  obtain ⟨v, α, α₁, X, hv, hα, hα', hα₁, hX⟩ := h2 _ t W {z ∈ C₁ | F z ≤ 3}
    (fun z hz => G.ps_sub _ _ (tJ z (hγ3 _ hz.1.1 hz.2))) fun z hz => (hW' z hz.1).2 hz.2
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn hα'
  let m : G.L (cubeVariables (i+1) ∪ U) → ℝ := fun z =>
    max (a : ℝ) (min ((-1/2 : ℚ) : ℝ) (((-1/2 : ℚ) : ℝ) + ((a + 1/2 : ℚ) : ℝ) * (F z - (1 : ℚ))))
  have hm : IsLogQFunction (G.one _) m :=
    (IsLogQFunction.const _).max ((IsLogQFunction.const _).min ((IsLogQFunction.const _).add ((hF'.sub (IsLogQFunction.const _)).const_mul _)))
  have m1 : ∀ z, α ≤ m z := fun z => ha1.le.trans (le_max_left _ _)
  have m2 : ∀ z, m z < 0 := fun z => max_lt (by linarith) ((min_le_left _ _).trans_lt (by norm_num))
  have m3 : ∀ z, F z < 1 → -1 ≤ m z := fun z hz =>
    le_max_of_le_right (le_min (by norm_num) (by push_cast; nlinarith))
  have m4 : ∀ z, 2 ≤ F z → m z ≤ α₁ := fun z hz =>
    max_le ha2.le ((min_le_right _ _).trans (by push_cast; nlinarith))
  obtain ⟨W₁, hW₁⟩ := exists_model_slicing_one_variable hS (Finset.subset_insert v _) (Finset.mem_insert_self v _) hv
    (fun x hx => (Finset.mem_insert.1 hx).symm) (J := G.idl t) (Or.inl hm) X t W
  have k1 : ∀ z ∈ C₁, F z ≤ 3 → z ∈ G.PS W₁ J ∧ (2 ≤ F z → z ∈ equivalenceLocus W₁ W) := fun z hz h3 => by
    have := hW₁ z (hα.trans_le (m1 z)) (m2 z) fun u hu hl =>
      (hX u).1 (by rw [hu]; exact ⟨hz, h3⟩) (by rw [hl]; exact m1 z)
    refine ⟨G.ps_trans _ t _ ⟨this.1, tJ z (hγ3 _ hz.1 h3)⟩, fun h2 => this.2 W (Or.inr rfl)
      (G.ps_sub _ _ (hW' z hz).1) (fun u hu hl => ?_) (Or.inl hm)⟩
    exact (hX u).2.2 (by rw [hu]; exact ⟨hz, h3⟩) (by rw [hl]; exact m1 z) (by rw [hl]; exact m4 z h2)
  have k2 : ∀ z, G.pr hT z ∈ O → z ∈ equivalenceLocus W₁ t := fun z hz => by
    have ht := G.ps_sub _ _ (tJ z hz.1)
    have hq : ∀ u, G.pr (Finset.subset_insert v _) u = z → G.lg (G.mu v (Finset.mem_insert_self v _)) u = m z →
        u ∈ equivalenceLocus X (G.up (Finset.subset_insert v _) t) := fun u hu hl =>
      (hX u).2.1 (by rw [hu]; exact ht) (by rw [hl]; exact m3 z hz.2)
    exact (hW₁ z (hα.trans_le (m1 z)) (m2 z) fun u hu hl => by
      rw [← G.idl_up]; exact (hq u hu hl).1).2 t (Or.inl rfl) ht hq (Or.inl hm)
  obtain ⟨p, q, hp, hq, hpq⟩ := hF'
  have big : ∀ z ∈ C₁ ∪ G.pr hT ⁻¹' O, 2 ≤ F z → z ∈ C₁ := fun z hz h2 =>
    hz.resolve_right fun ho => by have : F z < 1 := ho.2; linarith
  obtain ⟨Z₀, z1, z2⟩ := hG _ (C₁ ∪ G.pr hT ⁻¹' O) p q 2 3 W₁ W (by norm_num)
    (fun z hz h3 => by
      rw [hpq] at h3
      have : z ∈ G.PS W₁ (G.one _) := hz.elim (fun hz => G.ps_sub _ _ (k1 z hz h3).1)
        fun hz => G.ps_sub _ _ (k2 z hz).1
      exact ⟨hp.mem_seenLocus this, hq.mem_seenLocus this⟩)
    (fun z hz h2 => by
      rw [hpq] at h2
      have := G.ps_sub _ _ (hW' z (big z hz h2)).1
      exact ⟨hp.mem_seenLocus this, hq.mem_seenLocus this⟩)
    fun z hz h2 h3 => by
      rw [hpq] at h2 h3
      exact (k1 z (big z hz h2) h3).2 h2
  simp only [hpq] at z1 z2
  refine ⟨U, c, Z₀, O, fun u hu hc => ?_, fun u hu => (hU u hu).2,
    isOpen_interior.inter (isOpen_lt (hγ.comp continuous_radii) continuous_const), fun z hz => ⟨h hz, hγ1 _ hz.2⟩,
    fun z hz => interior_subset hz.1, fun z hz hc => ?_, fun z hz => ?_⟩
  · obtain ⟨l, -, rfl⟩ := mem_cubeVariables.1 hc
    simpa using (hU _ hu).1
  · rcases le_total (F z) 3 with h3 | h3
    · exact mem_seenLocus_of_mem_equivalenceLocus (z1 z (Or.inl ⟨hz, hc⟩) h3) (k1 z ⟨hz, hc⟩ h3).1
    · exact mem_seenLocus_of_mem_equivalenceLocus (z2 z (Or.inl ⟨hz, hc⟩) (by linarith)) (hW' z ⟨hz, hc⟩).1
  · exact mem_equivalenceLocus_trans (z1 z (Or.inr hz) (by have : F z < 1 := hz.2; linarith)) (k2 z hz)
end Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.PointwiseTower.BoxBoundaryPoints

end BoxBoundary

section LinearlyIndependentLogNorms

namespace Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.PointwiseTower.BoxBoundaryPoints
open Set
variable {G : PointwiseTower}

theorem exists_linearIndependent_sumElim_subset {m} {e : Fin m → ℝ} (he : LinearIndependent ℚ e) (U : Finset Variable) (c : Variable → ℝ) :
    ∃ U₁ ⊆ U, LinearIndependent ℚ (Sum.elim e fun u : U₁ => c u) ∧
      ∀ u ∈ U, ∃ (α : Fin m → ℚ) (β : U₁ → ℚ), c u = ∑ l, α l * e l + ∑ x, β x * c x := by
  classical
  have h0 : LinearIndepOn ℚ (Sum.elim e c) (range Sum.inl) := by
    rw [← image_univ]
    exact LinearIndepOn.image_of_comp Sum.inl (Sum.elim e c) (linearIndepOn_univ_iff.2 he)
  obtain ⟨b, hb1, hb2, hb3, hb4⟩ := exists_linearIndepOn_extension h0
    (subset_union_left (t := Sum.inr '' (U : Set Variable)))
  refine ⟨U.filter fun u => Sum.inr u ∈ b, Finset.filter_subset _ _, ?_, fun u hu => ?_⟩
  · let ι : Fin m ⊕ (U.filter fun u => Sum.inr u ∈ b) → b := Sum.elim (fun l => ⟨.inl l, hb2 ⟨l, rfl⟩⟩)
      fun u => ⟨.inr u.1, (Finset.mem_filter.1 u.2).2⟩
    have hι : Function.Injective ι := by
      rintro (x | x) (y | y) hxy <;> simp [ι] at hxy ⊢ <;> exact hxy
    have e1 : (Sum.elim e fun u : (U.filter fun u => Sum.inr u ∈ b) => c u) =
        (fun x : b => Sum.elim e c x) ∘ ι := by ext (x | x) <;> rfl
    rw [e1]; exact LinearIndependent.comp hb4 ι hι
  · have h1 : c u ∈ Submodule.span ℚ (range (Sum.elim e fun x : (U.filter fun u => Sum.inr u ∈ b) => c x)) := by
      refine Submodule.span_mono ?_ (hb3 ⟨.inr u, Or.inr ⟨u, hu, rfl⟩, rfl⟩)
      rintro _ ⟨x | x, hx, rfl⟩
      · exact ⟨.inl x, rfl⟩
      · refine ⟨.inr ⟨x, Finset.mem_filter.2 ⟨?_, hx⟩⟩, rfl⟩
        simpa using hb1 hx
    obtain ⟨f, hf⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 h1
    refine ⟨fun l => f (.inl l), fun x => f (.inr x), ?_⟩
    rw [← hf, Fintype.sum_sum_type]; simp [Rat.smul_def]

theorem exists_model_of_slice_at_constants (hS : G.SliceGluing) {R U : Finset Variable} (hd : ∀ u ∈ U, u ∉ R) (c : Variable → ℝ)
    (hc : ∀ u ∈ U, -logBound u < c u ∧ c u < 0) (J : G.LogFunctionIndex R) (Ξ : G.Mod R) (Z : G.Mod (R ∪ U))
    {A Bd O : Set (G.L R)} (hA : IsClosed A) (hB : IsClosed Bd) (hO : IsOpen O) (hBO : Bd ⊆ O)
    (hBA : Bd ⊆ A) (hOΞ : O ⊆ G.PS Ξ J)
    (h1 : ∀ z, G.pr Finset.subset_union_left z ∈ A → (∀ u ∈ U, ∀ hu, G.lg (G.mu u hu) z = c u) →
      z ∈ interior (G.PS Z (G.pull Finset.subset_union_left J)))
    (h2 : ∀ z, G.pr Finset.subset_union_left z ∈ Bd → (∀ u ∈ U, ∀ hu, G.lg (G.mu u hu) z = c u) →
      z ∈ interior (equivalenceLocus Z (G.up Finset.subset_union_left Ξ))) :
    ∃ Z' : G.Mod R, A ⊆ interior (G.PS Z' J) ∧ Bd ⊆ interior (equivalenceLocus Z' Ξ) := by
  have hp : Continuous (G.pr (Finset.subset_union_left : R ⊆ R ∪ U)) := G.pr_cont _
  let f : G.L (R ∪ U) → ℝ := fun z => ‖fun u : U => G.lg (G.mu u.1 (Finset.mem_union_right R u.2)) z - c u‖
  have hf : Continuous f := (continuous_pi fun u => (G.lg_cont _).sub continuous_const).norm
  have f0 : ∀ z, f z ≤ 0 → ∀ u ∈ U, ∀ hu, G.lg (G.mu u hu) z = c u := fun z hz u hu _ =>
    sub_eq_zero.1 (congrFun (norm_le_zero_iff.1 hz) ⟨u, hu⟩)
  obtain ⟨d₁, hd₁, H₁⟩ := ValuationSpaceTower.exists_pos_le_imp_mem_of_isCompact (hA.preimage hp).isCompact isOpen_interior hf
    fun z hz h0 => h1 z hz (f0 z h0)
  obtain ⟨d₂, hd₂, H₂⟩ := ValuationSpaceTower.exists_pos_le_imp_mem_of_isCompact (hB.preimage hp).isCompact isOpen_interior hf
    fun z hz h0 => h2 z hz (f0 z h0)
  have hq : ∀ u, ∃ q : ℚ, u ∈ U → c u < q ∧ (q:ℝ) < min 0 (c u + min d₁ d₂) := fun u => by
    by_cases hu : u ∈ U
    · obtain ⟨q, hq⟩ := exists_rat_btwn (lt_min (hc u hu).2 (lt_add_of_pos_right (c u) (lt_min hd₁ hd₂)))
      exact ⟨q, fun _ => hq⟩
    · exact ⟨0, fun h => (hu h).elim⟩
  choose q hq using hq
  have hl : ∀ w z, IsLiftWithRadii Finset.subset_union_left U (fun u _ => (q u : ℝ)) w z → f z ≤ min d₁ d₂ := fun w z hz => by
    refine (pi_norm_le_iff_of_nonneg (lt_min hd₁ hd₂).le).2 fun u => ?_
    have := hq u u.2
    have h3 := lt_min_iff.1 this.2
    rw [hz.2 u u.2, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [this.1, h3.2, lt_min hd₁ hd₂]
  obtain ⟨Z', hZ⟩ := exists_model_slicing_variables hS (J := J) Ξ (fun u _ => (q u : ℝ)) U (R ∪ U) Finset.subset_union_left hd
    Finset.subset_union_right (fun x hx => Finset.mem_union.1 hx) (fun u _ => IsLogQFunction.const _) Z
  have hb : ∀ u ∈ U, -logBound u < q u ∧ (q u : ℝ) < 0 := fun u hu =>
    ⟨(hc u hu).1.trans (hq u hu).1, (lt_min_iff.1 (hq u hu).2).1⟩
  have o1 := isOpen_setOf_forall_isLiftWithRadii_mem (Finset.subset_union_left : R ⊆ R ∪ U) U (fun u => (q u : ℝ))
    (isOpen_interior (s := G.PS Z (G.pull Finset.subset_union_left J)))
  have o2 := isOpen_setOf_forall_isLiftWithRadii_mem (Finset.subset_union_left : R ⊆ R ∪ U) U (fun u => (q u : ℝ))
    (isOpen_interior (s := equivalenceLocus Z (G.up Finset.subset_union_left Ξ)))
  refine ⟨Z', fun w hw => mem_interior.2 ⟨_, fun w' hw' => ?_, o1, fun z hz => H₁ z (by rw [mem_preimage, hz.1]; exact hw) ((hl w z hz).trans (min_le_left _ _))⟩,
    fun w hw => mem_interior.2 ⟨_, fun w' hw' => ?_, (o1.inter o2).inter hO, ⟨fun z hz => ?_, fun z hz => ?_⟩,
      hBO hw⟩⟩
  · exact (hZ w' hb fun z hz => interior_subset (hw' z hz)).1
  · exact (hZ w' hb fun z hz => interior_subset (hw'.1.1 z hz)).2 (hOΞ hw'.2)
      fun z hz => interior_subset (hw'.1.2 z hz)
  · exact H₁ z (by rw [mem_preimage, hz.1]; exact hBA hw) ((hl w z hz).trans (min_le_left _ _))
  · exact H₂ z (by rw [mem_preimage, hz.1]; exact hw) ((hl w z hz).trans (min_le_right _ _))

theorem exists_model_of_linearIndependent_logNorm (hS : G.SliceGluing) (hSt : G.InteriorModelOfIndependentValues) {R U : Finset Variable} (hd : ∀ u ∈ U, u ∉ R) (c : Variable → ℝ)
    (hc : ∀ u ∈ U, -logBound u < c u ∧ c u < 0) (J₀ : G.LogFunctionIndex ∅) (w : G.L ∅) (n : ℕ) (hR : R.card + 1 ≤ n)
    (ψ : Fin (n+1) → G.LogFunctionIndex ∅) (hψ : ∀ l, SeeingDominates J₀ (ψ l)) (hind : LinearIndependent ℚ fun l => G.lg (ψ l) w)
    (Ξ : G.Mod R) (Z₀ : G.Mod (R ∪ U)) {A Bd O : Set (G.L R)} (hA : IsClosed A) (hB : IsClosed Bd)
    (hO : IsOpen O) (hBO : Bd ⊆ O) (hBA : Bd ⊆ A) (hAw : ∀ z ∈ A, base z ∈ sameValueSet w)
    (hOΞ : O ⊆ G.PS Ξ (G.pull (Finset.empty_subset R) J₀))
    (h1 : ∀ z, G.pr Finset.subset_union_left z ∈ A → (∀ u ∈ U, ∀ hu, G.lg (G.mu u hu) z = c u) →
      z ∈ G.PS Z₀ (G.pull (Finset.empty_subset _) J₀))
    (h2 : ∀ z, G.pr Finset.subset_union_left z ∈ O → z ∈ equivalenceLocus Z₀ (G.up Finset.subset_union_left Ξ)) :
    ∃ Z' : G.Mod R, A ⊆ interior (G.PS Z' (G.pull (Finset.empty_subset R) J₀)) ∧ Bd ⊆ interior (equivalenceLocus Z' Ξ) := by
  obtain ⟨U₁, hU₁, hli, hsp⟩ := exists_linearIndependent_sumElim_subset hind U c
  have hsp' : ∀ u, ∃ (α : Fin (n+1) → ℚ) (β : U₁ → ℚ),
      u ∈ U → c u = ∑ l, α l * G.lg (ψ l) w + ∑ x, β x * c x := fun u => by
    by_cases hu : u ∈ U
    · obtain ⟨α, β, h⟩ := hsp u hu; exact ⟨α, β, fun _ => h⟩
    · exact ⟨0, 0, fun h => (hu h).elim⟩
  choose α β hαβ using hsp'
  have hR₁ : R ⊆ R ∪ U₁ := Finset.subset_union_left
  have hST : R ∪ U₁ ⊆ R ∪ U := Finset.union_subset_union_right hU₁
  have h0 : ∅ ⊆ R ∪ U₁ := Finset.empty_subset _
  let a : Fin (n+1) ⊕ U₁ → G.LogFunctionIndex (R ∪ U₁) := Sum.elim (fun l => G.pull h0 (ψ l))
    fun x => G.mu x.1 (Finset.mem_union_right R x.2)
  have ha : ∀ x, SeeingDominates (G.pull h0 J₀) (a x) := by
    rintro (l | x)
    exacts [(hψ l).pullback h0, seeingDominates_varIdeal _]
  let m : Variable → G.L (R ∪ U₁) → ℝ := fun u z =>
    ∑ l, α u l * G.lg (a (.inl l)) z + ∑ x, β u x * G.lg (a (.inr x)) z
  have hm : ∀ u, IsLogQFunction (G.pull h0 J₀) (m u) := fun u =>
    (IsLogQFunction.sum _ fun l => (IsLogQFunction.logNorm (ha _)).const_mul _).add (IsLogQFunction.sum _ fun l => (IsLogQFunction.logNorm (ha _)).const_mul _)
  let C : Set (G.L (R ∪ U₁)) := {z | G.pr hR₁ z ∈ A ∧ ∀ u ∈ U₁, ∀ hu, G.lg (G.mu u hu) z = c u}
  have haC : ∀ z ∈ C, ∀ x, G.lg (a x) z = Sum.elim (fun l => G.lg (ψ l) w) (fun u : U₁ => c u) x := by
    rintro z hz (l | x)
    · have := hAw _ hz.1 (ψ l)
      simp only [base, G.pr_pr] at this
      simp only [a, Sum.elim_inl, G.lg_pull]; exact this
    · exact hz.2 x x.2 _
  have hmC : ∀ z ∈ C, ∀ u ∈ U, m u z = c u := fun z hz u hu => by
    simp only [m, haC z hz, Sum.elim_inl, Sum.elim_inr]; exact (hαβ u hu).symm
  obtain ⟨Z₁, hZ₁⟩ := exists_model_slicing_variables hS (J := G.pull h0 J₀) (G.up hR₁ Ξ) m (U \ U₁) (R ∪ U) hST
    (fun u hu h => by
      have := Finset.mem_sdiff.1 hu
      exact (Finset.mem_union.1 h).elim (hd u this.1) this.2)
    (Finset.sdiff_subset.trans Finset.subset_union_right)
    (fun x hx => by simp only [Finset.mem_union, Finset.mem_sdiff] at hx ⊢; tauto) (fun u _ => hm u) Z₀
  have hC : C ⊆ G.PS Z₁ (G.pull h0 J₀) := fun z hz => by
    refine (hZ₁ z (fun u hu => ?_) fun y hy => ?_).1
    · have := (Finset.mem_sdiff.1 hu).1
      rw [hmC z hz u this]; exact hc u this
    · refine mem_seenLocus_of_logNorm_eq (fun w => by simp only [G.lg_pull, G.pr_pr]) (h1 y ?_ fun u hu hu' => ?_)
      · have := hz.1; rwa [← hy.1, G.pr_pr] at this
      · by_cases hu1 : u ∈ U₁
        · rw [← hz.2 u hu1 (Finset.mem_union_right _ hu1), ← hy.1, ← G.lg_mu hST]
        · rw [hy.2 u (Finset.mem_sdiff.2 ⟨hu, hu1⟩), hmC z hz u hu]
  let O' : Set (G.L (R ∪ U₁)) := G.pr hR₁ ⁻¹' O ∩ ⋂ u ∈ U, m u ⁻¹' Ioo (-logBound u) 0
  have hp : Continuous (G.pr hR₁) := G.pr_cont _
  have hO' : IsOpen O' := (hO.preimage hp).inter
    (isOpen_biInter_finset fun u _ => isOpen_Ioo.preimage (hm u).continuous)
  have hO'' : ∀ z ∈ O', z ∈ G.PS Z₁ (G.pull h0 J₀) ∧ z ∈ equivalenceLocus Z₁ (G.up hR₁ Ξ) := fun z hz => by
    have hl : ∀ y, IsLiftWithRadii hST (U \ U₁) m z y → G.pr Finset.subset_union_left y ∈ O := fun y hy => by
      have := hz.1; rwa [← hy.1, mem_preimage, G.pr_pr] at this
    have := hZ₁ z (fun u hu => mem_iInter₂.1 hz.2 u (Finset.mem_sdiff.1 hu).1) fun y hy =>
      mem_seenLocus_of_mem_equivalenceLocus (h2 y (hl y hy)) (mem_seenLocus_of_logNorm_eq (fun w => by simp only [G.lg_pull, G.pr_pr])
        (G.ps_up Finset.subset_union_left Ξ _ (hOΞ (hl y hy))))
    refine ⟨this.1, this.2 (mem_seenLocus_of_logNorm_eq (fun w => by simp only [G.lg_pull, G.pr_pr])
      (G.ps_up hR₁ Ξ _ (hOΞ hz.1))) fun y hy => ?_⟩
    exact mem_equivalenceLocus_trans (h2 y (hl y hy)) (mem_equivalenceLocus_extend_extend hR₁ hST (G.ps_sub _ _ (hOΞ (hl y hy))))
  obtain ⟨e⟩ : Nonempty (Fin ((R ∪ U₁).card + 2) ↪ Fin (n+1) ⊕ U₁) := by
    apply Function.Embedding.nonempty_of_card_le
    have := Finset.card_union_le R U₁
    simp only [Fintype.card_fin, Fintype.card_sum, Fintype.card_coe]; omega
  obtain ⟨Z₂, hZ₂, hZ₂'⟩ := hSt _ Z₁ (G.pull h0 J₀) C hC fun z hz =>
    ⟨fun l => a (e l), fun l => (ha _).mem_seenLocus (hC hz), by
      simp only [haC z hz]; exact hli.comp e e.injective⟩
  refine exists_model_of_slice_at_constants hS (fun u hu => hd u (hU₁ hu)) c (fun u hu => hc u (hU₁ hu)) _ Ξ Z₂ hA hB hO hBO hBA hOΞ
    (fun z hz hu => ?_) fun z hz hu => ?_
  · exact interior_mono (fun y hy => mem_seenLocus_of_logNorm_eq (fun w => by simp only [G.lg_pull, G.pr_pr]) hy) (hZ₂ ⟨hz, hu⟩)
  · refine mem_interior.2 ⟨O', fun y hy => mem_equivalenceLocus_trans (hZ₂' (hO'' y hy).1) (hO'' y hy).2, hO', hBO hz,
      mem_iInter₂.2 fun u hu' => ?_⟩
    rw [mem_preimage, hmC z ⟨hBA hz, hu⟩ u hu']; exact hc u hu'
end Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.PointwiseTower.BoxBoundaryPoints

end LinearlyIndependentLogNorms

section CubeFilling

namespace Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.PointwiseTower
open Set
namespace BoxBoundaryPoints
variable {G : PointwiseTower}

theorem exists_linearIndependent_comp_of_mem_span {ι : Type*} (v : ι → ℝ) {m} {u : Fin m → ℝ} (hu : LinearIndependent ℚ u)
    (h : ∀ j, u j ∈ Submodule.span ℚ (range v)) : ∃ e : Fin m → ι, LinearIndependent ℚ fun j => v (e j) := by
  classical
  obtain ⟨κ, a, -, hs, hli⟩ := exists_linearIndependent' ℚ v
  obtain ⟨e⟩ : Nonempty (Fin m ↪ κ) := by
    rcases finite_or_infinite κ with hκ | hκ
    · let := Fintype.ofFinite κ
      apply Function.Embedding.nonempty_of_card_le
      refine (linearIndependent_le_span_aux' u hu (range (v ∘ a)) ?_).trans (Fintype.card_range_le _)
      rintro _ ⟨j, rfl⟩
      rw [hs]; exact h j
    · exact ⟨Fin.valEmbedding.trans (Infinite.natEmbedding κ)⟩
  exact ⟨fun j => a (e j), hli.comp e e.injective⟩

theorem exists_linearIndependent_logNorm_of_hasWalls {K : Set (G.toGerm.L 0)} {k} (h : ValuationSpaceTower.HasWalls K k) {w} (hw : w ∈ K) {n} (hn : n ≤ k) :
    ∃ ψ : Fin (n+1) → G.LogFunctionIndex ∅, LinearIndependent ℚ fun l => G.lg (ψ l) w := by
  obtain ⟨φ, c, h1, h2⟩ := h
  obtain ⟨e, he⟩ := exists_linearIndependent_comp_of_mem_span (fun J : G.LogFunctionIndex ∅ => G.lg J w) h2 fun j => by
    refine Fin.cases ?_ (fun l => ?_) j
    · have : G.lg (G.pi ∅) w ∈ Submodule.span ℚ (range fun J : G.LogFunctionIndex ∅ => G.lg J w) :=
        Submodule.subset_span ⟨_, rfl⟩
      rw [G.lg_pi ∅ w] at this
      simpa using this
    · rw [Fin.cons_succ, ← h1 l w hw]
      exact Submodule.sub_mem _ (Submodule.subset_span ⟨(φ l).num, rfl⟩) (Submodule.subset_span ⟨(φ l).den, rfl⟩)
  exact ⟨_, he.comp (Fin.castLE (Nat.succ_le_succ hn)) (Fin.castLE_injective _)⟩

theorem baseProjection_eq_base : ∀ n (z : G.L (cubeVariables n)), ValuationSpaceTower.UniversallySeenLoci.baseProjection (G := G.toGerm) n z = base z
  | 0, z => (G.pr_refl _ z).symm
  | n+1, z => (baseProjection_eq_base n (G.pr (cubeVariables_subset_succ n) z)).trans (G.pr_pr _ _ _)

theorem logNorm_pullbackFromBase (n) (J : G.LogFunctionIndex ∅) (z : G.L (cubeVariables n)) :
    G.lg (S := cubeVariables n) (ValuationSpaceTower.pullbackFromBase (G := G.toGerm) n J) z = G.lg (G.pull (Finset.empty_subset _) J) z := by
  have := ValuationSpaceTower.UniversallySeenLoci.log_pullbackFromBase (G := G.toGerm) J n z
  rw [baseProjection_eq_base] at this
  rw [G.lg_pull]; exact this

theorem cube_levelClass_eq_boxPoints (w : G.L ∅) (B n) : ValuationSpaceTower.cube (G := G.toGerm) (ValuationSpaceTower.levelClass (G := G.toGerm) (i := 0) w) B n = boxPoints w B n := by
  refine Set.ext fun z => ?_
  rw [ValuationSpaceTower.UniversallySeenLoci.mem_cube_iff, baseProjection_eq_base n z]
  refine and_congr Iff.rfl ⟨fun h v => ?_, fun h l => ?_⟩
  · obtain ⟨l, hl, e⟩ := mem_cubeVariables.1 v.2
    obtain ⟨v, hv⟩ := v
    subst e
    have := h ⟨l, hl⟩
    rw [G.toGerm_log] at this
    erw [G.logNorm_coordinates] at this
    exact this
  · rw [G.toGerm_log]
    erw [G.logNorm_coordinates]
    exact h ⟨_, inl_mem_cubeVariables.2 l.2⟩

theorem cubeBoundary_levelClass_eq_boxBoundaryPoints (w : G.L ∅) (B n) : ValuationSpaceTower.cubeBoundary (G := G.toGerm) (ValuationSpaceTower.levelClass (G := G.toGerm) (i := 0) w) B n = boxBoundaryPoints w B n := by
  refine Set.ext fun z => ?_
  rw [ValuationSpaceTower.UniversallySeenLoci.mem_cubeBoundary_iff, cube_levelClass_eq_boxPoints w B n]
  refine and_congr Iff.rfl ⟨fun ⟨l, h⟩ => ⟨⟨_, inl_mem_cubeVariables.2 l.2⟩, ?_⟩, fun ⟨v, h⟩ => ?_⟩
  · rw [G.toGerm_log] at h
    erw [G.logNorm_coordinates] at h
    exact h
  · obtain ⟨l, hl, e⟩ := mem_cubeVariables.1 v.2
    obtain ⟨v, hv⟩ := v
    subst e
    refine ⟨⟨l, hl⟩, ?_⟩
    rw [G.toGerm_log]
    erw [G.logNorm_coordinates]
    exact h

theorem card_cubeVariables_le : ∀ n, (cubeVariables n).card ≤ n
  | 0 => le_rfl
  | n+1 => (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (card_cubeVariables_le n))
end BoxBoundaryPoints
open Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.PointwiseTower.BoxBoundaryPoints

theorem fillsCubeNearClass (G : PointwiseTower) (hG : G.GluingProperty) (hS : G.SliceGluing) (hL : G.LocalCubeCharts) (h2 : G.InterpolationAlongAdjoinedVariable) (hSt : G.InteriorModelOfIndependentValues)
    (i k : ℕ) (hik : i + 2 ≤ k) : G.toGerm.FillsCubeNearClass i k := by
  intro K _ hW w hw
  obtain ⟨ψ, hψ⟩ := exists_linearIndependent_logNorm_of_hasWalls hW hw hik
  obtain ⟨Ψ, hΨ⟩ := exists_seeingDominates_forall ψ Finset.univ
  refine ⟨Ψ, fun B Ξ J hb => ?_⟩
  rw [cubeBoundary_levelClass_eq_boxBoundaryPoints (G := G) w B (i+1)] at hb ⊢
  rw [cube_levelClass_eq_boxPoints (G := G) w B (i+1)]
  have h0 : boxBoundaryPoints w B (i+1) ⊆ interior (G.PS (S := cubeVariables (i+1)) Ξ
      (G.pull (Finset.empty_subset _) (G.mul (S := ∅) J Ψ))) := by
    refine (hb.trans interior_inter.ge).trans
      (interior_mono fun z hz => BoxBoundaryPoints.mem_seenLocus_of_logNorm_eq (fun y => ?_) (mem_seenLocus_mul_iff.2 hz))
    exact (G.lg_mul _ _ _).trans ((congrArg₂ (· + ·) ((logNorm_pullbackFromBase _ J y).trans (G.lg_pull _ _ _))
      ((logNorm_pullbackFromBase _ Ψ y).trans (G.lg_pull _ _ _))).trans ((G.lg_mul _ _ _).symm.trans (G.lg_pull _ _ _).symm))
  obtain ⟨U, c, Z₀, O, a1, a2, a3, a4, a5, a6, a7⟩ := exists_extended_model_of_boxBoundaryPoints_subset hG hS hL h2 w B i Ξ _ h0
  obtain ⟨Z, z1, z2⟩ := exists_model_of_linearIndependent_logNorm hS hSt a1 c a2 _ w (i+2) (Nat.succ_le_succ (card_cubeVariables_le _)) ψ
    (fun l => seeingDominates_mul_right.trans (hΨ l (Finset.mem_univ _))) hψ Ξ Z₀ (isClosed_boxPoints w B _) (isClosed_boxBoundaryPoints w B _)
    a3 a4 (fun _ hz => hz.1) (fun _ hz => hz.1) a5 a6 a7
  refine ⟨Z, ?_, ?_⟩
  · exact z1.trans (interior_mono fun z hz => BoxBoundaryPoints.mem_seenLocus_of_logNorm_eq (fun y => (logNorm_pullbackFromBase _ _ y).symm)
      (seeingDominates_mul_left _ _ _ hz))
  · exact z2.trans (G.toGerm_equivalenceLocus (i := i+1) Z Ξ).ge

theorem fillsCubeNearClass_of_rationalRankLe (G : PointwiseTower) (D : ℕ) : G.GluingProperty → G.SliceGluing → G.RationalRankLe D → G.LocalCubeCharts → G.InterpolationAlongAdjoinedVariable → G.InteriorModelOfIndependentValues →
    ∀ i k, i + 2 ≤ k → G.toGerm.FillsCubeNearClass i k :=
  fun hG hS _ hL h2 hSt => fillsCubeNearClass G hG hS hL h2 hSt
end Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.PointwiseTower

end CubeFilling

namespace Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.FrameFamily
theorem relativeExtensionInductionPrinciple (Ω : FrameFamily) : Ω.RelativeExtensionInductionPrinciple := relativeExtensionInductionPrinciple_of_fillsCubeNearClass Ω fun X D => PointwiseTower.fillsCubeNearClass_of_rationalRankLe (Ω.G X) D
end Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.FrameFamily
