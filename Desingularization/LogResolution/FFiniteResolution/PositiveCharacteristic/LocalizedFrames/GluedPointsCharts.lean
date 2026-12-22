module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.GluedFrameLogBounds
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.GluedModel

@[expose] public section

section GluedPointsPrincipal

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Submodule
open Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables (Variable)
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.TubeGluing
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]
variable (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (C : OrderCalculus k) (Y : CubeSystem k)
include L Fm C

theorem principalGlue_gluedPoints : (toPointwiseCalculus L Fm C Y).GluingProperty := by
  intro S Cs a b x y s t hxy h1 h2 h3
  have hM : (0 : ℝ) < ((a.1.2 * b.1.2 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.mul_pos a.2.2 b.2.2)
  obtain ⟨I, hI, hw⟩ := existsGluedModel_of_localResolutionHypotheses L.localResolutionHypotheses (Y.A S).K (Y.A S).j (Y.A S).F (Y.A S).c (powIdeal a.1.1 b.1.2)
    (powIdeal b.1.1 a.1.2) s.1 t.1 (Real.exp (x * _)) (Real.exp (y * _)) (Y.A S).pp (isStable_powIdeal C a.2.1 _)
    (isStable_powIdeal C b.2.1 _) s.2 t.2 (Real.exp_pos _) (Real.exp_lt_exp.2 (mul_lt_mul_of_pos_right hxy hM))
  have K : ∀ w : NormalizedTube (Y.A S), w ∈ Cs → _ := fun w hw' => hw w.1 w.2
    (fun l => have hl := (logNorm_sub_le_iff L a b w y).2 l
      ⟨(isDominatedAt_powIdeal_iff L C a.2.1 b.2.2).2 (h1 w hw' hl).1, (isDominatedAt_powIdeal_iff L C b.2.1 a.2.2).2 (h1 w hw' hl).2⟩)
    (fun l => have hl := (le_logNorm_sub_iff L a b w x).2 l
      ⟨(isDominatedAt_powIdeal_iff L C a.2.1 b.2.2).2 (h2 w hw' hl).1, (isDominatedAt_powIdeal_iff L C b.2.1 a.2.2).2 (h2 w hw' hl).2⟩)
    (fun l l' => h3 w hw' ((le_logNorm_sub_iff L a b w x).2 l') ((logNorm_sub_le_iff L a b w y).2 l))
  exact ⟨⟨I, hI⟩, fun w hw' hl => (K w hw').1 ((logNorm_sub_le_iff L a b w y).1 hl),
    fun w hw' hl => (K w hw').2 ((le_logNorm_sub_iff L a b w x).1 hl)⟩

theorem isDominatedAt_pullbackIdeal_powIdeal {S T : Finset Variable} (h : S ⊆ T) (Ξ : StableIdeal (Y.A T)) (a : StableRationalIdeal (Y.A S)) {n : ℕ} (hn : 0 < n)
    (u : NormalizedTube (Y.A T)) : (Y.A T).IsDominatedAt Ξ.1 (pullbackIdeal (Y.i h) (Y.A S).space a.1.1) u.1 →
    (Y.A T).IsDominatedAt Ξ.1 (pullbackIdeal (Y.i h) (Y.A S).space (powIdeal a.1.1 n)) u.1 := by
  intro hs
  have h1 := (isDominatedAt_powIdeal_iff L C (pullbackRationalIdeal Fm Y h a).2.1 hn).2 hs
  have hst := (Fm.cubeProperties _ _ _ _ _ _ (Y.cube h)).2.2.2.1 _ (isStable_powIdeal C a.2.1 n)
  refine isDominatedAt_of_idealNorm_eq L C Ξ (isStable_powIdeal C (pullbackRationalIdeal Fm Y h a).2.1 n).1 hst.1 (fun z => ?_) u h1
  rw [idealNorm_powIdeal L (pullbackRationalIdeal Fm Y h a).2.1.1.1 z.2.1]
  show (Y.A T).idealNorm (pullbackIdeal (Y.i h) (Y.A S).space a.1.1) z.1 ^ n = _
  rw [idealNorm_pullbackIdeal_eq_restrictPoint Fm Y h a.1.1 (isAdmissibleIdeal_stableRationalIdeal a).1 z,
    idealNorm_pullbackIdeal_eq_restrictPoint Fm Y h _ (isStable_powIdeal C a.2.1 n).1.1 z, idealNorm_powIdeal L (isAdmissibleIdeal_stableRationalIdeal a).1 (restrictPoint Fm Y h z).2.1]

theorem principalSlice_gluedPoints (h2 : PrincipalSliceForAll k) : (toPointwiseCalculus L Fm C Y).SliceGluing := by
  intro S T h v hv hvS hT a b J Ξ s₁ s₂
  letI := uniqueSdiffOfSingleVar hv hvS hT
  obtain ⟨r, hr, H⟩ := h2 (Y.A S) (Y.A T) (Y.i h) ↥(T \ S) (fun a => Y.μ a.1 (Finset.mem_sdiff.1 a.2).1)
    (fun a => variableExponent a.1) (Y.cube h) (powIdeal a.1.1 b.1.2) (powIdeal b.1.1 a.1.2) J.1.1 s₁.1 s₂.1 (a.1.2 * b.1.2) Ξ.1
    (isStable_powIdeal C a.2.1 _) (isStable_powIdeal C b.2.1 _) J.2.1 s₁.2 s₂.2 (Nat.mul_pos a.2.2 b.2.2) Ξ.2
  refine ⟨⟨r, hr⟩, fun w hlo hhi hov => ?_⟩
  have ov : ∀ (u : (Y.A T).Point) (hu : u ∈ (Y.A T).F.normalizedTube), IsRestriction (Y.i h) u w.1 →
      Real.log (u.v (Y.μ v hv)) = (Real.log ((Y.A S).idealNorm (powIdeal a.1.1 b.1.2) w.1) -
        Real.log ((Y.A S).idealNorm (powIdeal b.1.1 a.1.2) w.1)) / ((a.1.2 * b.1.2 : ℕ) : ℝ) →
      restrictPoint Fm Y h (NormalizedTube.mk u hu) = w ∧ (toPointwiseCalculus L Fm C Y).lg ((toPointwiseCalculus L Fm C Y).mu v hv) (NormalizedTube.mk u hu) =
        (toPointwiseCalculus L Fm C Y).lg a w - (toPointwiseCalculus L Fm C Y).lg b w := fun u hu hr e =>
    ⟨restrictPoint_eq_of_isRestriction Fm Y h (NormalizedTube.mk u hu) hr, by
      show logNorm (variableRationalIdeal L Fm C Y v hv) (NormalizedTube.mk u hu) = logNorm a w - logNorm b w
      rw [logNorm_variableRationalIdeal L Fm C Y, logNorm_sub_eq L a b w]; exact e⟩
  have R := H w.1 w.2 (by rw [← natCast_bound_eq v, ← logNorm_sub_eq L a b w] at *; exact hlo.le)
    (by rw [← logNorm_sub_eq L a b w]; exact hhi.le)
    (fun u ⟨hu, hr, e⟩ => by
      obtain ⟨p, q⟩ := ov u hu hr e
      obtain ⟨o1, o2, o3⟩ := hov (NormalizedTube.mk u hu) p q
      exact ⟨isDominatedAt_pullbackIdeal_powIdeal L Fm C Y h Ξ a b.2.2 (NormalizedTube.mk u hu) o1,
        isDominatedAt_pullbackIdeal_powIdeal L Fm C Y h Ξ b a.2.2 (NormalizedTube.mk u hu) o2, o3⟩)
  refine ⟨R.1, fun s hs hsa hsb hsE => R.2 s.1
    (hs.elim (fun e => Or.inl (congrArg Subtype.val e)) (fun e => Or.inr (congrArg Subtype.val e)))
    ((isDominatedAt_powIdeal_iff L C a.2.1 b.2.2).2 hsa) ((isDominatedAt_powIdeal_iff L C b.2.1 a.2.2).2 hsb) (fun u ⟨hu, hr, e⟩ => ?_)⟩
  obtain ⟨p, q⟩ := ov u hu hr e
  exact hsE (NormalizedTube.mk u hu) p q

theorem rankLE_gluedPoints (h1 : RankLEForAll k) : (toPointwiseCalculus L Fm C Y).RationalRankLe ((Y.A ∅).effectiveDim + (Y.A ∅).rank) := by
  intro w r f hli
  refine h1 (Y.A ∅) w.1 w.2 r (fun l => powIdeal (f l).1.1.1 (f l).2.1.2) (fun l => powIdeal (f l).2.1.1 (f l).1.1.2)
    (fun l => ⟨isStable_powIdeal C (f l).1.2.1 _, isStable_powIdeal C (f l).2.2.1 _⟩) ?_
  have e : (fun l => (Y.A ∅).logIdealNorm (powIdeal (f l).1.1.1 (f l).2.1.2) w.1 - (Y.A ∅).logIdealNorm (powIdeal (f l).2.1.1 (f l).1.1.2) w.1) =
      fun l => (((f l).1.1.2 * (f l).2.1.2 : ℕ) : ℝ) * (logNorm (f l).1 w - logNorm (f l).2 w) := by
    funext l
    rw [logNorm_sub_eq L (f l).1 (f l).2 w]
    have : (0 : ℝ) < (((f l).1.1.2 * (f l).2.1.2 : ℕ) : ℝ) :=
      Nat.cast_pos.2 (Nat.mul_pos (f l).1.2.2 (f l).2.2.2)
    field_simp
  rw [e]
  exact linearIndependent_natCast_mul _ (fun l => Nat.mul_pos (f l).1.2.2 (f l).2.2.2) hli

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.TubeGluing

end GluedPointsPrincipal

section GluedPointsCharts

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Submodule
open Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables (Variable)
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.TubeGluing
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

section
variable {A : LocalizedFrame k}

theorem mem_interior_of_near (P : A.Point → Prop) (S : Set (NormalizedTube A)) (hPS : ∀ u : NormalizedTube A, P u.1 → u ∈ S) (u : NormalizedTube A)
    (h : IsEventuallyOnNormalizedTube A.F P u.1) : u ∈ interior S :=
  interior_mono (fun z hz => hPS z hz) ((near_iff_mem_interior P u).1 h)

theorem near_of_mem_interior (P : A.Point → Prop) (S : Set (NormalizedTube A)) (hSP : ∀ u ∈ S, P u.1) (u : NormalizedTube A)
    (h : u ∈ interior S) : IsEventuallyOnNormalizedTube A.F P u.1 :=
  (near_iff_mem_interior P u).2 (interior_mono (fun z hz => hSP z hz) h)

theorem log_sub_le_mul_iff_logNorm_sub_le (L : CommutativeAlgebraHypotheses k) (a b : StableRationalIdeal A) (w : NormalizedTube A) (y : ℝ) :
    A.logIdealNorm (powIdeal a.1.1 b.1.2) w.1 - A.logIdealNorm (powIdeal b.1.1 a.1.2) w.1 ≤ y * ((a.1.2 * b.1.2 : ℕ) : ℝ) ↔
      logNorm a w - logNorm b w ≤ y := by
  rw [logNorm_sub_le_iff L]
  exact log_sub_log_le_iff (idealNorm_powIdeal_pos L a _ w) (idealNorm_powIdeal_pos L b _ w)

theorem linearIndependent_log_of_logNorm {r : ℕ} (a : Fin r → StableRationalIdeal A) (w : NormalizedTube A) (h : LinearIndependent ℚ fun l => logNorm (a l) w) :
    LinearIndependent ℚ fun l => A.logIdealNorm (a l).1.1 w.1 := by
  have hs := linearIndependent_natCast_mul (fun l => (a l).1.2) (fun l => (a l).2.2) h
  convert hs using 1
  funext l
  have := stableRationalIdeal_exponent_pos (a l)
  unfold logNorm
  field_simp
end

variable (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (C : OrderCalculus k) (Y : CubeSystem k)
include L Fm C

theorem strictDecrease_gluedPoints (h5 : StrictDecreaseOfSmallerCodim k) (m : ℕ) (hc : (Y.A ∅).HasCodimLE m) (hs : ∀ S, (Y.A S).ResolvedForSmaller m S.card) :
    (toPointwiseCalculus L Fm C Y).InteriorModelOfIndependentValues := by
  intro S Z Ψ Cs hC hind
  obtain ⟨Z', hZ', hnear, heq⟩ := h5 (Y.A S) m S.card (codim_frame_of_codim_frame_empty Fm Y S hc) (hs S) Z.1 Ψ.1.1
    ((fun u : NormalizedTube (Y.A S) => u.1) '' Cs) Z.2 Ψ.2.1 (by rintro _ ⟨u, -, rfl⟩; exact u.2)
    (by rintro _ ⟨u, hu, rfl⟩; exact hC hu)
    (by
      rintro _ ⟨u, hu, rfl⟩
      obtain ⟨a, ha, hli⟩ := hind u hu
      exact ⟨fun l => (a l).1.1, fun l => ⟨(a l).2.1, ha l⟩, linearIndependent_log_of_logNorm a u hli⟩)
  exact ⟨⟨Z', hZ'⟩, fun u hu => mem_interior_of_near _ _ (fun z hz => hz) u (hnear u.1 ⟨u, hu, rfl⟩),
    fun w hw => heq w.1 w.2 hw⟩

theorem hasCharts_gluedPoints (n : ℕ) (h6 : HasChartsOfEffectiveDimLE k n) (hn : (Y.A ∅).effectiveDim ≤ n) (hA : (Y.A ∅).IsAdmissible) (m : ℕ) (hc : (Y.A ∅).HasCodimLE m)
    (hs : (Y.A (CubeVariables.cubeVariables 0)).ResolvedForSmaller m 0) : (toPointwiseCalculus L Fm C Y).toGerm.HasChartsAtIrrationalPoints := by
  rintro w J ⟨φ, hφ⟩
  have hI : (Y.A (CubeVariables.cubeVariables 0)).HasIrrationalLevel w.1 := by
    refine ⟨powIdeal φ.num.1.1 φ.den.1.2, powIdeal φ.den.1.1 φ.num.1.2, isStable_powIdeal C φ.num.2.1 _, isStable_powIdeal C φ.den.2.1 _, ?_⟩
    have e : φ.log w = _ := logNorm_sub_eq L φ.num φ.den w
    rw [e] at hφ
    exact hφ.of_div_natCast _
  obtain ⟨I, hI, hcl⟩ := h6 (Y.A (CubeVariables.cubeVariables 0)) m (by rw [effectiveDim_frame_eq Fm]; exact hn) hA (codim_frame_of_codim_frame_empty Fm Y _ hc) hs
    w.1 w.2 hI J.1.1 J.2.1
  refine ⟨⟨I, hI⟩, fun w' hw' => mem_interior_of_near _ _ (fun z hz => hz) w' (hcl w'.1 ⟨w'.2, fun J' hJ' => ?_⟩)⟩
  have e : logNorm (⟨(J', 1), hJ', one_pos⟩ : StableRationalIdeal (Y.A (CubeVariables.cubeVariables 0))) w' =
      logNorm (⟨(J', 1), hJ', one_pos⟩ : StableRationalIdeal (Y.A (CubeVariables.cubeVariables 0))) w := hw' ⟨(J', 1), hJ', one_pos⟩
  unfold logNorm at e
  simp only [Nat.cast_one, div_one] at e
  exact idealNorm_eq_of_log_eq L hJ'.1 hJ'.1 w'.2.1 w.2.1 e

theorem principalFamily_gluedPoints (h3 : PrincipalFamilyOfLowerCodim k) (m : ℕ) (hc : (Y.A ∅).HasCodimLE m) (hl : ∀ S, (Y.A S).ResolvedInLowerCodim m) (i : ℕ) :
    (toPointwiseCalculus L Fm C Y).toGerm.ResolutionFamilyProperty i := by
  intro nn K₀ K ψ a' a I s₀ s _ _ ha hK₀ hK hle
  have hM : (0 : ℝ) < ((ψ.num.1.2 * ψ.den.1.2 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.mul_pos ψ.num.2.2 ψ.den.2.2)
  have see2 : ∀ (t : StableIdeal (Y.A (CubeVariables.cubeVariables i))) (u : NormalizedTube (Y.A (CubeVariables.cubeVariables i))),
      u ∈ interior (dominatedLocus t ψ.num) ∩ interior (dominatedLocus t ψ.den) →
      IsEventuallyOnNormalizedTube (Y.A (CubeVariables.cubeVariables i)).F (fun z => (Y.A (CubeVariables.cubeVariables i)).IsDominatedAt t.1 (powIdeal ψ.num.1.1 ψ.den.1.2) z ∧
        (Y.A (CubeVariables.cubeVariables i)).IsDominatedAt t.1 (powIdeal ψ.den.1.1 ψ.num.1.2) z) u.1 := fun t u hu => by
    rw [← interior_inter] at hu
    exact near_of_mem_interior _ _ (fun z hz => ⟨(isDominatedAt_powIdeal_iff L C ψ.num.2.1 ψ.den.2.2).2 hz.1,
      (isDominatedAt_powIdeal_iff L C ψ.den.2.1 ψ.num.2.2).2 hz.2⟩) u hu
  obtain ⟨t₀, t, ht₀, ht⟩ := h3 (Y.A (CubeVariables.cubeVariables i)) m (codim_frame_of_codim_frame_empty Fm Y _ hc) (hl _) nn
    ((fun u : NormalizedTube (Y.A (CubeVariables.cubeVariables i)) => u.1) '' K₀) (fun l => (fun u : NormalizedTube (Y.A (CubeVariables.cubeVariables i)) => u.1) '' K l)
    (powIdeal ψ.num.1.1 ψ.den.1.2) (powIdeal ψ.den.1.1 ψ.num.1.2) I.1.1 s₀.1 (fun l => (s l).1)
    (a' * _) (a * _) (isStable_powIdeal C ψ.num.2.1 _) (isStable_powIdeal C ψ.den.2.1 _) I.2.1 s₀.2 (fun l => (s l).2)
    (mul_lt_mul_of_pos_right ha hM) (by rintro _ ⟨u, -, rfl⟩; exact u.2)
    (fun l => by rintro _ ⟨u, -, rfl⟩; exact u.2)
    (by rintro _ ⟨u, hu, rfl⟩; exact see2 s₀ u (hK₀ hu))
    (fun l => by rintro _ ⟨u, hu, rfl⟩; exact see2 (s l) u (hK l hu))
    (fun l => by
      rintro _ ⟨u, hu, rfl⟩ hx
      obtain ⟨h1, h2⟩ := hle l ⟨hu, (log_sub_le_mul_iff_logNorm_sub_le L ψ.num ψ.den u a).1 hx⟩
      refine ⟨⟨u, h1, rfl⟩, ?_⟩
      have h2' : u ∈ interior (dominatedLocus (s l) (toRationalIdeal s₀) ∩ dominatedLocus s₀ (toRationalIdeal (s l))) := by
        rw [interior_inter]; exact h2
      exact near_of_mem_interior _ _ (fun z hz => hz) u h2')
  have pout : ∀ (s' t' : StableIdeal (Y.A (CubeVariables.cubeVariables i))) (K' : Set (NormalizedTube (Y.A (CubeVariables.cubeVariables i)))),
      (∀ w ∈ (fun u : NormalizedTube (Y.A (CubeVariables.cubeVariables i)) => u.1) '' K',
        IsEventuallyOnNormalizedTube (Y.A (CubeVariables.cubeVariables i)).F ((Y.A (CubeVariables.cubeVariables i)).IsDominatedAt t'.1 I.1.1) w ∧
        IsEventuallyOnNormalizedTube (Y.A (CubeVariables.cubeVariables i)).F ((Y.A (CubeVariables.cubeVariables i)).IsDominatedAt t'.1 s'.1) w ∧
        (IsEventuallyOnNormalizedTube (Y.A (CubeVariables.cubeVariables i)).F ((Y.A (CubeVariables.cubeVariables i)).IsDominatedAt s'.1 I.1.1) w →
          IsEventuallyOnNormalizedTube (Y.A (CubeVariables.cubeVariables i)).F ((Y.A (CubeVariables.cubeVariables i)).IsDominatedAt s'.1 t'.1) w)) →
      K' ⊆ interior (dominatedLocus t' I) ∧ K' ⊆ interior (dominatedLocus t' (toRationalIdeal s')) ∧
        K' ∩ interior (dominatedLocus s' I) ⊆ interior (dominatedLocus s' (toRationalIdeal t')) := fun s' t' K' h =>
    ⟨fun u hu => mem_interior_of_near _ _ (fun z hz => hz) u (h u.1 ⟨u, hu, rfl⟩).1,
     fun u hu => mem_interior_of_near _ _ (fun z hz => hz) u (h u.1 ⟨u, hu, rfl⟩).2.1,
     fun u hu => mem_interior_of_near _ _ (fun z hz => hz) u ((h u.1 ⟨u, hu.1, rfl⟩).2.2
       (near_of_mem_interior _ _ (fun z hz => hz) u hu.2))⟩
  refine ⟨⟨t₀, ht₀.1⟩, fun l => ⟨t l, (ht l).1.1⟩, pout s₀ ⟨t₀, ht₀.1⟩ K₀ ht₀.2, fun l =>
    ⟨pout (s l) ⟨t l, (ht l).1.1⟩ (K l) (ht l).1.2, fun u hu => ?_⟩⟩
  have hnr := (ht l).2 u.1 ⟨u, hu.1, rfl⟩ ((log_sub_le_mul_iff_logNorm_sub_le L ψ.num ψ.den u a').2 hu.2)
  show u ∈ interior (dominatedLocus (⟨t l, (ht l).1.1⟩ : StableIdeal _) (toRationalIdeal ⟨t₀, ht₀.1⟩)) ∩
    interior (dominatedLocus (⟨t₀, ht₀.1⟩ : StableIdeal _) (toRationalIdeal ⟨t l, (ht l).1.1⟩))
  rw [← interior_inter]
  exact mem_interior_of_near _ _ (fun z hz => hz) u hnr

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.TubeGluing

end GluedPointsCharts
