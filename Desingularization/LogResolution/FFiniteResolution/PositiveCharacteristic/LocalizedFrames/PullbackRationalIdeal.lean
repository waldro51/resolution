module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.NormalizedTube

@[expose] public section

section DominatedLocus

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Submodule
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.TubeGluing
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] {A : LocalizedFrame k}

abbrev StableRationalIdeal (A : LocalizedFrame k) : Type u := {p : IdealSheaf k A.K × ℕ // A.IsStable p.1 ∧ 0 < p.2}
abbrev StableIdeal (A : LocalizedFrame k) : Type u := {J : IdealSheaf k A.K // A.IsStable J}
noncomputable def logNorm (J : StableRationalIdeal A) (w : NormalizedTube A) : ℝ := Real.log (A.idealNorm J.1.1 w.1) / J.1.2
def dominatedLocus (s : StableIdeal A) (J : StableRationalIdeal A) : Set (NormalizedTube A) := {w | A.IsDominatedAt s.1 J.1.1 w.1}

theorem isAdmissibleIdeal_stableRationalIdeal (J : StableRationalIdeal A) : A.F.IsAdmissibleIdeal A.space J.1.1 := J.2.1.1
theorem isAdmissibleIdeal_stableIdeal (s : StableIdeal A) : A.F.IsAdmissibleIdeal A.space s.1 := s.2.1
theorem stableRationalIdeal_exponent_pos (J : StableRationalIdeal A) : (0 : ℝ) < J.1.2 := Nat.cast_pos.2 J.2.2

theorem isStable_powIdeal (C : OrderCalculus k) {a : IdealSheaf k A.K} (h : A.IsStable a) (n : ℕ) : A.IsStable (powIdeal a n) :=
  ((C.see.st A).2.2 a a h h).2.2 n
theorem isStable_mulIdeal (C : OrderCalculus k) {a b : IdealSheaf k A.K} (ha : A.IsStable a) (hb : A.IsStable b) : A.IsStable (mulIdeal a b) :=
  ((C.see.st A).2.2 a b ha hb).1
theorem isStable_addIdeal (C : OrderCalculus k) {a b : IdealSheaf k A.K} (ha : A.IsStable a) (hb : A.IsStable b) : A.IsStable (addIdeal a b) :=
  ((C.see.st A).2.2 a b ha hb).2.1

def rationalIdealOne (C : OrderCalculus k) : StableRationalIdeal A := ⟨(A.oneIdeal, 1), (C.see.st A).1, one_pos⟩
def rationalIdealBoundary (C : OrderCalculus k) : StableRationalIdeal A := ⟨(A.F.π, 1), (C.see.st A).2.1, one_pos⟩
def rationalIdealMul (C : OrderCalculus k) (a b : StableRationalIdeal A) : StableRationalIdeal A :=
  ⟨(mulIdeal (powIdeal a.1.1 b.1.2) (powIdeal b.1.1 a.1.2), a.1.2 * b.1.2),
    isStable_mulIdeal C (isStable_powIdeal C a.2.1 _) (isStable_powIdeal C b.2.1 _), Nat.mul_pos a.2.2 b.2.2⟩
def rationalIdealSup (C : OrderCalculus k) (a b : StableRationalIdeal A) : StableRationalIdeal A :=
  ⟨(addIdeal (powIdeal a.1.1 b.1.2) (powIdeal b.1.1 a.1.2), a.1.2 * b.1.2),
    isStable_addIdeal C (isStable_powIdeal C a.2.1 _) (isStable_powIdeal C b.2.1 _), Nat.mul_pos a.2.2 b.2.2⟩
def rationalIdealPow (C : OrderCalculus k) (a : StableRationalIdeal A) (q : {q : ℚ // 0 < q}) : StableRationalIdeal A :=
  ⟨(powIdeal a.1.1 q.1.num.toNat, a.1.2 * q.1.den), isStable_powIdeal C a.2.1 _, Nat.mul_pos a.2.2 q.1.den_pos⟩
def toRationalIdeal (s : StableIdeal A) : StableRationalIdeal A := ⟨(s.1, 1), s.2, one_pos⟩
def stableIdealOne (C : OrderCalculus k) : StableIdeal A := ⟨A.oneIdeal, (C.see.st A).1⟩

section
variable (L : CommutativeAlgebraHypotheses k) (C : OrderCalculus k)
include L C

theorem logNorm_nonpos (J : StableRationalIdeal A) (w : NormalizedTube A) : logNorm J w ≤ 0 :=
  div_nonpos_iff.2 (Or.inr ⟨Real.log_nonpos (idealNorm_pos L (isAdmissibleIdeal_stableRationalIdeal J) w.2.1).le (idealNorm_le_one L (isAdmissibleIdeal_stableRationalIdeal J).1 w.2.1),
    Nat.cast_nonneg _⟩)

theorem logNorm_rationalIdealOne (w : NormalizedTube A) : logNorm (rationalIdealOne C) w = 0 := by
  show Real.log (A.idealNorm A.oneIdeal w.1) / ((1 : ℕ) : ℝ) = 0
  rw [idealNorm_oneIdeal L w.2.1 (isAdmissibleIdeal_stableRationalIdeal (rationalIdealOne C)).1]; simp

theorem logNorm_rationalIdealBoundary (w : NormalizedTube A) : logNorm (rationalIdealBoundary C) w = -1 := by
  show Real.log (A.idealNorm A.F.π w.1) / ((1 : ℕ) : ℝ) = -1
  rw [show A.idealNorm A.F.π w.1 = Real.exp (-1) from w.2.2, Real.log_exp]; simp

theorem logNorm_rationalIdealMul (a b : StableRationalIdeal A) (w : NormalizedTube A) : logNorm (rationalIdealMul C a b) w = logNorm a w + logNorm b w := by
  have ha := isAdmissibleIdeal_stableRationalIdeal a; have hb := isAdmissibleIdeal_stableRationalIdeal b
  have pa := idealNorm_pos L ha w.2.1; have pb := idealNorm_pos L hb w.2.1
  have na := stableRationalIdeal_exponent_pos a; have nb := stableRationalIdeal_exponent_pos b
  show Real.log (A.idealNorm (mulIdeal (powIdeal a.1.1 b.1.2) (powIdeal b.1.1 a.1.2)) w.1) / ((a.1.2 * b.1.2 : ℕ) : ℝ) =
    Real.log (A.idealNorm a.1.1 w.1) / a.1.2 + Real.log (A.idealNorm b.1.1 w.1) / b.1.2
  rw [idealNorm_mulIdeal L (isStable_powIdeal C a.2.1 _).1.1 (isStable_powIdeal C b.2.1 _).1.1 w.2.1, idealNorm_powIdeal L ha.1 w.2.1, idealNorm_powIdeal L hb.1 w.2.1,
    Real.log_mul (pow_pos pa _).ne' (pow_pos pb _).ne', Real.log_pow, Real.log_pow]
  push_cast
  field_simp

theorem logNorm_rationalIdealSup (a b : StableRationalIdeal A) (w : NormalizedTube A) : logNorm (rationalIdealSup C a b) w = max (logNorm a w) (logNorm b w) := by
  have ha := isAdmissibleIdeal_stableRationalIdeal a; have hb := isAdmissibleIdeal_stableRationalIdeal b
  have pa := idealNorm_pos L ha w.2.1; have pb := idealNorm_pos L hb w.2.1
  have na := stableRationalIdeal_exponent_pos a; have nb := stableRationalIdeal_exponent_pos b
  show Real.log (A.idealNorm (addIdeal (powIdeal a.1.1 b.1.2) (powIdeal b.1.1 a.1.2)) w.1) / ((a.1.2 * b.1.2 : ℕ) : ℝ) =
    max (Real.log (A.idealNorm a.1.1 w.1) / a.1.2) (Real.log (A.idealNorm b.1.1 w.1) / b.1.2)
  rw [idealNorm_addIdeal L (isStable_powIdeal C a.2.1 _).1.1 (isStable_powIdeal C b.2.1 _).1.1 w.2.1, idealNorm_powIdeal L ha.1 w.2.1, idealNorm_powIdeal L hb.1 w.2.1]
  have e1 : Real.log (A.idealNorm a.1.1 w.1) / a.1.2 =
      Real.log (A.idealNorm a.1.1 w.1 ^ b.1.2) / ((a.1.2 * b.1.2 : ℕ) : ℝ) := by
    rw [Real.log_pow]; push_cast; field_simp
  have e2 : Real.log (A.idealNorm b.1.1 w.1) / b.1.2 =
      Real.log (A.idealNorm b.1.1 w.1 ^ a.1.2) / ((a.1.2 * b.1.2 : ℕ) : ℝ) := by
    rw [Real.log_pow]; push_cast; field_simp
  rw [e1, e2, max_div_div_right (Nat.cast_nonneg _)]
  congr 1
  rcases le_total (A.idealNorm a.1.1 w.1 ^ b.1.2) (A.idealNorm b.1.1 w.1 ^ a.1.2) with h | h
  · rw [max_eq_right h, max_eq_right (Real.log_le_log (pow_pos pa _) h)]
  · rw [max_eq_left h, max_eq_left (Real.log_le_log (pow_pos pb _) h)]

theorem logNorm_rationalIdealPow (a : StableRationalIdeal A) (q : {q : ℚ // 0 < q}) (w : NormalizedTube A) : logNorm (rationalIdealPow C a q) w = (q.1 : ℝ) * logNorm a w := by
  have ha := isAdmissibleIdeal_stableRationalIdeal a
  have na := stableRationalIdeal_exponent_pos a
  have hn : (0 : ℤ) < q.1.num := Rat.num_pos.2 q.2
  show Real.log (A.idealNorm (powIdeal a.1.1 q.1.num.toNat) w.1) / ((a.1.2 * q.1.den : ℕ) : ℝ) =
    (q.1 : ℝ) * (Real.log (A.idealNorm a.1.1 w.1) / a.1.2)
  rw [idealNorm_powIdeal L ha.1 w.2.1, Real.log_pow]
  have e : ((q.1.num.toNat : ℕ) : ℝ) = (q.1.num : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hn.le]
  have hd : (0 : ℝ) < q.1.den := Nat.cast_pos.2 q.1.den_pos
  rw [e, Rat.cast_def]
  push_cast
  field_simp

theorem isLogRegularAtCenter_of_mem_dominatedLocus {s : StableIdeal A} {a : StableRationalIdeal A} {w : NormalizedTube A} (h : w ∈ dominatedLocus s a) : IsLogRegularAtCenter A.F s.1 w.1 :=
  (C.see.ops A s.1 a.1.1 a.1.1 (isAdmissibleIdeal_stableIdeal s) (isAdmissibleIdeal_stableRationalIdeal a) (isAdmissibleIdeal_stableRationalIdeal a) w.1 w.2.1).2.2.2.2.1 h

theorem isDominatedAt_powIdeal_iff {s : StableIdeal A} {a : IdealSheaf k A.K} (ha : A.IsStable a) {n : ℕ} (hn : 0 < n) {w : NormalizedTube A} :
    A.IsDominatedAt s.1 (powIdeal a n) w.1 ↔ A.IsDominatedAt s.1 a w.1 :=
  (C.see.ops A s.1 a a (isAdmissibleIdeal_stableIdeal s) ha.1 ha.1 w.1 w.2.1).2.2.1 n hn

theorem dominatedLocus_subset_one (s : StableIdeal A) (J : StableRationalIdeal A) : dominatedLocus s J ⊆ dominatedLocus s (rationalIdealOne C) := fun w h =>
  (C.see.ops A s.1 A.oneIdeal A.oneIdeal (isAdmissibleIdeal_stableIdeal s) (isAdmissibleIdeal_stableRationalIdeal (rationalIdealOne C)) (isAdmissibleIdeal_stableRationalIdeal (rationalIdealOne C)) w.1 w.2.1).2.2.2.1.2 (isLogRegularAtCenter_of_mem_dominatedLocus L C h)

theorem isLogRegularAtCenter_of_mem_dominatedLocus_one {s : StableIdeal A} {w : NormalizedTube A} (h : w ∈ dominatedLocus s (rationalIdealOne C)) : IsLogRegularAtCenter A.F s.1 w.1 := isLogRegularAtCenter_of_mem_dominatedLocus L C h

theorem dominatedLocus_one_subset_toRationalIdeal (s : StableIdeal A) : dominatedLocus s (rationalIdealOne C) ⊆ dominatedLocus s (toRationalIdeal s) := fun w h =>
  ((C.see.ops A s.1 A.oneIdeal A.oneIdeal (isAdmissibleIdeal_stableIdeal s) (isAdmissibleIdeal_stableRationalIdeal (rationalIdealOne C)) (isAdmissibleIdeal_stableRationalIdeal (rationalIdealOne C)) w.1 w.2.1).2.2.2.2.2 (isLogRegularAtCenter_of_mem_dominatedLocus_one L C h)).1

theorem dominatedLocus_one_subset_boundary (s : StableIdeal A) : dominatedLocus s (rationalIdealOne C) ⊆ dominatedLocus s (rationalIdealBoundary C) := fun w h =>
  ((C.see.ops A s.1 A.oneIdeal A.oneIdeal (isAdmissibleIdeal_stableIdeal s) (isAdmissibleIdeal_stableRationalIdeal (rationalIdealOne C)) (isAdmissibleIdeal_stableRationalIdeal (rationalIdealOne C)) w.1 w.2.1).2.2.2.2.2 (isLogRegularAtCenter_of_mem_dominatedLocus_one L C h)).2

theorem dominatedLocus_trans (t s : StableIdeal A) (J : StableRationalIdeal A) : dominatedLocus t (toRationalIdeal s) ∩ dominatedLocus s J ⊆ dominatedLocus t J := fun w h =>
  C.see.trans A t.1 s.1 J.1.1 t.2 s.2 J.2.1 w.1 w.2.1 h.1 h.2

theorem dominatedLocus_rationalIdealMul (s : StableIdeal A) (a b : StableRationalIdeal A) : dominatedLocus s (rationalIdealMul C a b) = dominatedLocus s a ∩ dominatedLocus s b := by
  ext w
  show A.IsDominatedAt s.1 (mulIdeal (powIdeal a.1.1 b.1.2) (powIdeal b.1.1 a.1.2)) w.1 ↔ A.IsDominatedAt s.1 a.1.1 w.1 ∧ A.IsDominatedAt s.1 b.1.1 w.1
  rw [(C.see.ops A s.1 _ _ (isAdmissibleIdeal_stableIdeal s) (isStable_powIdeal C a.2.1 _).1 (isStable_powIdeal C b.2.1 _).1 w.1 w.2.1).1,
    isDominatedAt_powIdeal_iff L C a.2.1 b.2.2, isDominatedAt_powIdeal_iff L C b.2.1 a.2.2]

theorem inter_dominatedLocus_subset_sup (s : StableIdeal A) (a b : StableRationalIdeal A) : dominatedLocus s a ∩ dominatedLocus s b ⊆ dominatedLocus s (rationalIdealSup C a b) := fun w h =>
  (C.see.ops A s.1 _ _ (isAdmissibleIdeal_stableIdeal s) (isStable_powIdeal C a.2.1 b.1.2).1 (isStable_powIdeal C b.2.1 a.1.2).1 w.1 w.2.1).2.1
    ((isDominatedAt_powIdeal_iff L C a.2.1 b.2.2).2 h.1) ((isDominatedAt_powIdeal_iff L C b.2.1 a.2.2).2 h.2)

theorem dominatedLocus_rationalIdealPow (s : StableIdeal A) (a : StableRationalIdeal A) (q : {q : ℚ // 0 < q}) : dominatedLocus s (rationalIdealPow C a q) = dominatedLocus s a := by
  ext w
  exact isDominatedAt_powIdeal_iff L C a.2.1 (Int.lt_toNat.2 (Rat.num_pos.2 q.2))

theorem mem_dominatedLocus_of_logNorm_eq (s : StableIdeal A) (a b J J' : StableRationalIdeal A) (w : NormalizedTube A) (ha : w ∈ dominatedLocus s a) (hb : w ∈ dominatedLocus s b)
    (h : ∀ w', logNorm a w' - logNorm b w' = logNorm a w - logNorm b w → logNorm J w' = logNorm J' w') (hJ : w ∈ dominatedLocus s J) :
    w ∈ dominatedLocus s J' := by
  obtain ⟨η, hη, he⟩ := C.see.gauss A s.1 (isAdmissibleIdeal_stableIdeal s) w.1 w.2 (isLogRegularAtCenter_of_mem_dominatedLocus L C ha)
  let η' : NormalizedTube A := ⟨η, hη⟩
  have la : logNorm a η' = logNorm a w := by
    show Real.log (A.idealNorm a.1.1 η) / _ = Real.log (A.idealNorm a.1.1 w.1) / _
    rw [(he a.1.1 (isAdmissibleIdeal_stableRationalIdeal a)).1 ha]
  have lb : logNorm b η' = logNorm b w := by
    show Real.log (A.idealNorm b.1.1 η) / _ = Real.log (A.idealNorm b.1.1 w.1) / _
    rw [(he b.1.1 (isAdmissibleIdeal_stableRationalIdeal b)).1 hb]
  have lJ : logNorm J η' = logNorm J w := by
    show Real.log (A.idealNorm J.1.1 η) / _ = Real.log (A.idealNorm J.1.1 w.1) / _
    rw [(he J.1.1 (isAdmissibleIdeal_stableRationalIdeal J)).1 hJ]
  have e1 := h η' (by rw [la, lb])
  have e2 := h w rfl
  have e3 : logNorm J' η' = logNorm J' w := by rw [← e1, ← e2, lJ]
  have e4 : Real.log (A.idealNorm J'.1.1 η) = Real.log (A.idealNorm J'.1.1 w.1) := by
    have := stableRationalIdeal_exponent_pos J'
    have e3' : Real.log (A.idealNorm J'.1.1 η) / J'.1.2 = Real.log (A.idealNorm J'.1.1 w.1) / J'.1.2 := e3
    field_simp at e3'
    exact e3'
  exact (he J'.1.1 (isAdmissibleIdeal_stableRationalIdeal J')).2 (idealNorm_eq_of_log_eq L (isAdmissibleIdeal_stableRationalIdeal J') (isAdmissibleIdeal_stableRationalIdeal J') hη.1 w.2.1 e4)

end
end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.TubeGluing

end DominatedLocus

section TubeRestriction

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Submodule
open Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables (Variable)
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.TubeGluing
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k] {A : LocalizedFrame k}

theorem compactSpace_normalizedTube (L : CommutativeAlgebraHypotheses k) : CompactSpace (NormalizedTube A) := by
  letI : TopologicalSpace A.Point := A.F.normTopology
  exact isCompact_iff_compactSpace.mp (L.tubeTopology.lcompact A.K A.j A.F).1

theorem hausdorffSpace_normalizedTube (L : CommutativeAlgebraHypotheses k) : T2Space (NormalizedTube A) := by
  letI : TopologicalSpace A.Point := A.F.normTopology
  let ι := {J : IdealSheaf k A.K // IsCoherentIdeal A.F.X J ∧ IsCosupportedIn A.F.X J A.F.π}
  refine T2Space.of_injective_continuous (f := fun (u : NormalizedTube A) (J : ι) => idealNorm A.space J.1 u.1) ?_
    (continuous_pi fun J => continuous_idealNorm J.1 J.2)
  intro u u' h
  have e : ∀ J : ι, idealNorm A.space J.1 u.1 = idealNorm A.space J.1 u'.1 := fun J => congrFun h J
  have hi : Inseparable u.1 u'.1 := by
    unfold Inseparable
    simp only [TorusVarietyWithBoundary.normTopology, nhds_iInf, nhds_induced, e]
  exact Subtype.ext ((L.tubeTopology.lcompact A.K A.j A.F).2.1 u.1 u.2 u'.1 u'.2 hi)

theorem seminormPoint_ext {K : Type u} [Field K] [Algebra k K] {w w' : GlobalPresentations.SeminormPoint k K} (hR : w.R = w'.R)
    (hv : ∀ f, w.v f = w'.v f) : w = w' := by
  cases w; cases w'
  cases hR
  have := funext hv
  subst this
  rfl

theorem isRestriction_unique {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] {i : K →ₐ[k] K'}
    {u : GlobalPresentations.SeminormPoint k K'} {w w' : GlobalPresentations.SeminormPoint k K} (h : IsRestriction i u w) (h' : IsRestriction i u w') : w = w' :=
  seminormPoint_ext (h.1.trans h'.1.symm) fun f => (h.2 f).trans (h'.2 f).symm

variable (Fm : FamilyProperties k) (Y : CubeSystem k)
include Fm

theorem exists_isRestriction {S T : Finset Variable} (h : S ⊆ T) (u : NormalizedTube (Y.A T)) :
    ∃ w : NormalizedTube (Y.A S), IsRestriction (Y.i h) u.1 w.1 := by
  obtain ⟨-, -, -, -, -, -, hres, -⟩ := Fm.cubeProperties _ _ _ _ _ _ (Y.cube h)
  obtain ⟨w, hw, hr, hπ, -⟩ := hres u.1 u.2.1
  exact ⟨⟨w, hw, hπ.symm.trans u.2.2⟩, hr⟩

noncomputable def restrictPoint {S T : Finset Variable} (h : S ⊆ T) (u : NormalizedTube (Y.A T)) : NormalizedTube (Y.A S) :=
  (exists_isRestriction Fm Y h u).choose

theorem isRestriction_restrictPoint {S T : Finset Variable} (h : S ⊆ T) (u : NormalizedTube (Y.A T)) : IsRestriction (Y.i h) u.1 (restrictPoint Fm Y h u).1 :=
  (exists_isRestriction Fm Y h u).choose_spec

theorem restrictPoint_eq_of_isRestriction {S T : Finset Variable} (h : S ⊆ T) (u : NormalizedTube (Y.A T)) {w : NormalizedTube (Y.A S)} (hw : IsRestriction (Y.i h) u.1 w.1) :
    restrictPoint Fm Y h u = w :=
  Subtype.ext (isRestriction_unique (isRestriction_restrictPoint Fm Y h u) hw)

theorem restrictPoint_refl {S : Finset Variable} (h : S ⊆ S) (z : NormalizedTube (Y.A S)) : restrictPoint Fm Y h z = z := by
  refine restrictPoint_eq_of_isRestriction Fm Y h z ⟨?_, fun f => by rw [Y.i_refl]⟩
  ext f; rw [Subalgebra.mem_comap, Y.i_refl]

theorem restrictPoint_restrictPoint {R S T : Finset Variable} (h : R ⊆ S) (h' : S ⊆ T) (z : NormalizedTube (Y.A T)) :
    restrictPoint Fm Y h (restrictPoint Fm Y h' z) = restrictPoint Fm Y (h.trans h') z := by
  have a := isRestriction_restrictPoint Fm Y h' z
  have b := isRestriction_restrictPoint Fm Y h (restrictPoint Fm Y h' z)
  refine (restrictPoint_eq_of_isRestriction Fm Y (h.trans h') z ⟨?_, fun f => ?_⟩).symm
  · rw [b.1, a.1]; ext f; rw [Subalgebra.mem_comap, Subalgebra.mem_comap, Subalgebra.mem_comap, Y.i_i]
  · rw [b.2, a.2, Y.i_i]

theorem idealNorm_pullbackIdeal_eq_restrictPoint {S T : Finset Variable} (h : S ⊆ T) (J : IdealSheaf k (Y.A S).K) (hJ : IsCoherentIdeal (Y.A S).space J)
    (u : NormalizedTube (Y.A T)) : (Y.A T).idealNorm (pullbackIdeal (Y.i h) (Y.A S).space J) u.1 = (Y.A S).idealNorm J (restrictPoint Fm Y h u).1 := by
  obtain ⟨-, -, -, -, -, -, hres, -⟩ := Fm.cubeProperties _ _ _ _ _ _ (Y.cube h)
  obtain ⟨w, hw, hr, hπ, hn, -⟩ := hres u.1 u.2.1
  rw [hn J hJ, isRestriction_unique hr (isRestriction_restrictPoint Fm Y h u)]

theorem continuous_restrictPoint {S T : Finset Variable} (h : S ⊆ T) : Continuous (restrictPoint Fm Y h) := by
  obtain ⟨-, -, -, -, hidl, -⟩ := Fm.cubeProperties _ _ _ _ _ _ (Y.cube h)
  apply continuous_induced_rng.2
  apply continuous_iInf_rng.2
  intro J
  apply continuous_induced_rng.2
  have := continuous_idealNorm _ (hidl J.1 J.2.1 J.2.2)
  convert this using 1
  funext u
  exact (idealNorm_pullbackIdeal_eq_restrictPoint Fm Y h J.1 J.2.1 u).symm

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.TubeGluing

end TubeRestriction

section PullbackRationalIdeal

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Submodule
open Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables (Variable)
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.TubeGluing
universe u
variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem idealNorm_principalIdeal (L : CommutativeAlgebraHypotheses k) {A : LocalizedFrame k} {f : A.K} (hf : ∀ R ∈ A.space, f ∈ monomials A.F.π R) {w : A.Point}
    (hw : w ∈ A.F.tube A.space) : A.idealNorm (principalIdeal f) w = w.v f := by
  obtain ⟨R, hR, c⟩ := hw.2.2
  obtain ⟨⟨g, hg, e⟩, -⟩ := L.valuation_point.norm (J := principalIdeal f) A.F.var hR c (Set.finite_singleton f)
    (Set.singleton_nonempty f) (Set.singleton_subset_iff.2 (hf R hR).1) rfl
  rw [Set.mem_singleton_iff.1 hg] at e
  exact e

def pullbackRationalIdeal (Fm : FamilyProperties k) (Y : CubeSystem k) {S T : Finset Variable} (h : S ⊆ T) (J : StableRationalIdeal (Y.A S)) : StableRationalIdeal (Y.A T) :=
  ⟨(pullbackIdeal (Y.i h) (Y.A S).space J.1.1, J.1.2), (Fm.cubeProperties _ _ _ _ _ _ (Y.cube h)).2.2.2.1 J.1.1 J.2.1, J.2.2⟩

def pullbackStableIdeal (Fm : FamilyProperties k) (Y : CubeSystem k) {S T : Finset Variable} (h : S ⊆ T) (s : StableIdeal (Y.A S)) : StableIdeal (Y.A T) :=
  ⟨pullbackIdeal (Y.i h) (Y.A S).space s.1, (Fm.cubeProperties _ _ _ _ _ _ (Y.cube h)).2.2.2.1 s.1 s.2⟩

variable (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (C : OrderCalculus k) (Y : CubeSystem k)
include L Fm C

theorem isStable_principalIdeal_variable_and_mem_monomials {S : Finset Variable} (v : Variable) (hv : v ∈ S) :
    (Y.A S).IsStable (principalIdeal (Y.μ v hv)) ∧ ∀ R ∈ (Y.A S).space, Y.μ v hv ∈ monomials (Y.A S).F.π R :=
  (Fm.cubeProperties _ _ _ _ _ _ (Y.cube (Finset.empty_subset S))).2.2.2.2.2.1
    ⟨v, Finset.mem_sdiff.2 ⟨hv, Finset.notMem_empty v⟩⟩

def variableRationalIdeal (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (C : OrderCalculus k) (Y : CubeSystem k) {S : Finset Variable} (v : Variable) (hv : v ∈ S) : StableRationalIdeal (Y.A S) :=
  ⟨(principalIdeal (Y.μ v hv), 1), (isStable_principalIdeal_variable_and_mem_monomials L Fm C Y v hv).1, one_pos⟩

theorem logNorm_variableRationalIdeal {S : Finset Variable} (v : Variable) (hv : v ∈ S) (w : NormalizedTube (Y.A S)) :
    logNorm (variableRationalIdeal L Fm C Y v hv) w = Real.log (w.1.v (Y.μ v hv)) := by
  show Real.log ((Y.A S).idealNorm (principalIdeal (Y.μ v hv)) w.1) / ((1 : ℕ) : ℝ) = _
  rw [idealNorm_principalIdeal L (isStable_principalIdeal_variable_and_mem_monomials L Fm C Y v hv).2 w.2.1]
  simp

theorem logNorm_pullbackRationalIdeal {S T : Finset Variable} (h : S ⊆ T) (a : StableRationalIdeal (Y.A S)) (w : NormalizedTube (Y.A T)) :
    logNorm (pullbackRationalIdeal Fm Y h a) w = logNorm a (restrictPoint Fm Y h w) := by
  show Real.log ((Y.A T).idealNorm (pullbackIdeal (Y.i h) (Y.A S).space a.1.1) w.1) / _ = Real.log ((Y.A S).idealNorm a.1.1 _) / _
  rw [idealNorm_pullbackIdeal_eq_restrictPoint Fm Y h a.1.1 (isAdmissibleIdeal_stableRationalIdeal a).1 w]
  rfl

theorem logNorm_variableRationalIdeal_eq_restrictPoint {S T : Finset Variable} (h : S ⊆ T) (v : Variable) (hv : v ∈ S) (w : NormalizedTube (Y.A T)) :
    logNorm (variableRationalIdeal L Fm C Y v (h hv)) w = logNorm (variableRationalIdeal L Fm C Y v hv) (restrictPoint Fm Y h w) := by
  rw [logNorm_variableRationalIdeal L Fm C, logNorm_variableRationalIdeal L Fm C, ← Y.i_μ h v hv, (isRestriction_restrictPoint Fm Y h w).2]

theorem dominatedLocus_one_subset_variable {S : Finset Variable} (s : StableIdeal (Y.A S)) (v : Variable) (hv : v ∈ S) :
    dominatedLocus s (rationalIdealOne C) ⊆ dominatedLocus s (variableRationalIdeal L Fm C Y v hv) := by
  intro w hw
  have gd := isLogRegularAtCenter_of_mem_dominatedLocus_one L C hw
  obtain ⟨R, c, -⟩ := id gd
  obtain ⟨R₀, X⟩ := exists_hasUniqueCenter L.localResolutionHypotheses w.2.1
  refine C.cn.pr_see (Y.A S).pp (isAdmissibleIdeal_stableIdeal s) (isStable_principalIdeal_variable_and_mem_monomials L Fm C Y v hv).1.1 w.2.1 gd ⟨R, c, Y.μ v hv, ?_⟩
  rw [HasUniqueCenter.pullback_eq_span X c.2 (X.le_of_isCenterInBlowup c)]
  show ((span R (spanIn R₀ {Y.μ v hv}) : Submodule R _) : Set _) = spanIn R {Y.μ v hv}
  unfold spanIn
  rw [span_span_of_le (X.le_of_isCenterInBlowup c)]

theorem preimage_dominatedLocus_subset_pullback {S T : Finset Variable} (h : S ⊆ T) (s : StableIdeal (Y.A S)) (J : StableRationalIdeal (Y.A S)) :
    restrictPoint Fm Y h ⁻¹' dominatedLocus s J ⊆ dominatedLocus (pullbackStableIdeal Fm Y h s) (pullbackRationalIdeal Fm Y h J) := fun u hu =>
  (C.see.up _ _ _ _ _ _ (Y.cube h) s.1 J.1.1 (isAdmissibleIdeal_stableIdeal s) (isAdmissibleIdeal_stableRationalIdeal J) u.1 u.2.1 (restrictPoint Fm Y h u).1
    (isRestriction_restrictPoint Fm Y h u) (isLogRegularAtCenter_of_mem_dominatedLocus L C hu)).2 hu

theorem continuous_logNorm {S : Finset Variable} (J : StableRationalIdeal (Y.A S)) : Continuous (logNorm J) :=
  ((continuous_idealNorm J.1.1 (isCoherentIdeal_and_isCosupportedIn_of_isAdmissibleIdeal (isAdmissibleIdeal_stableRationalIdeal J))).log fun u => (idealNorm_pos L (isAdmissibleIdeal_stableRationalIdeal J) u.2.1).ne').div_const _

omit L Fm C in
noncomputable def toPointwiseCalculus (L : CommutativeAlgebraHypotheses k) (Fm : FamilyProperties k) (C : OrderCalculus k) (Y : CubeSystem k) : CubeVariables.PointwiseTower.{u} where
  L S := NormalizedTube (Y.A S)
  top _ := inferInstance
  cpt _ := compactSpace_normalizedTube L
  t2 _ := hausdorffSpace_normalizedTube L
  pr h := restrictPoint Fm Y h
  pr_cont h := continuous_restrictPoint Fm Y h
  pr_refl h z := restrictPoint_refl Fm Y h z
  pr_pr h h' z := restrictPoint_restrictPoint Fm Y h h' z
  LogFunctionIndex S := StableRationalIdeal (Y.A S)
  lg := logNorm
  lg_cont J := continuous_logNorm L Fm C Y J
  lg_nonpos := logNorm_nonpos L C
  one _ := rationalIdealOne C
  pi _ := rationalIdealBoundary C
  mul := rationalIdealMul C
  sup := rationalIdealSup C
  pow := rationalIdealPow C
  mu v hv := variableRationalIdeal L Fm C Y v hv
  pull h := pullbackRationalIdeal Fm Y h
  lg_one _ := logNorm_rationalIdealOne L C
  lg_pi _ := logNorm_rationalIdealBoundary L C
  lg_mul := logNorm_rationalIdealMul L C
  lg_sup := logNorm_rationalIdealSup L C
  lg_pow := logNorm_rationalIdealPow L C
  lg_pull h a w := logNorm_pullbackRationalIdeal L Fm C Y h a w
  lg_mu h v hv w := logNorm_variableRationalIdeal_eq_restrictPoint L Fm C Y h v hv w
  Mod S := StableIdeal (Y.A S)
  mod_ne _ := ⟨stableIdealOne C⟩
  idl := toRationalIdeal
  PS := dominatedLocus
  ps_sub := dominatedLocus_subset_one L C
  ps_idl := dominatedLocus_one_subset_toRationalIdeal L C
  ps_pi := dominatedLocus_one_subset_boundary L C
  ps_mu s v hv := dominatedLocus_one_subset_variable L Fm C Y s v hv
  ps_trans := dominatedLocus_trans L C
  ps_mul := dominatedLocus_rationalIdealMul L C
  ps_sup := inter_dominatedLocus_subset_sup L C
  ps_pow := dominatedLocus_rationalIdealPow L C
  ps_loc := mem_dominatedLocus_of_logNorm_eq L C
  up h := pullbackStableIdeal Fm Y h
  idl_up _ _ := rfl
  ps_up h s J := preimage_dominatedLocus_subset_pullback L Fm C Y h s J
  Princ _ _ _ _ := False
  Ext _ _ _ _ _ := False
  Rho t W z := (Y.A _).HasBallRadius t.1 W.1 z.1

end Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending.TubeGluing

end PullbackRationalIdeal
