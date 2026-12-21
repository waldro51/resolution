module

public import Desingularization.LogResolution.PurelyInseparableApproximation.GenericPointRetraction
public import Desingularization.CompleteValuedFields.UltrametricSeminorm

@[expose] public section

section OrthogonalBasisBoundedSeries

open MvPowerSeries

universe u v
namespace Desingularization.LogResolution.DeckTransformations.IntegralRestrictedSeries
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]
variable {V : Type v} [AddCommGroup V] [Module P V]

def spanInitialSegment {d : ℕ} (e : Fin d → V) (i : Fin d) : Submodule P V := Submodule.span P (e '' {j | j < i})

lemma spanInitialSegment_castSucc {d : ℕ} (e : Fin (d + 1) → V) (j : Fin d) :
    spanInitialSegment (P := P) e j.castSucc = spanInitialSegment (P := P) (fun i : Fin d => e i.castSucc) j := by
  unfold spanInitialSegment; congr 1
  ext y; constructor
  · rintro ⟨i, hi, rfl⟩
    refine ⟨⟨i, ?_⟩, ?_, ?_⟩
    · have : (i : ℕ) < j := hi; omega
    · show (⟨i, _⟩ : Fin d) < j; exact hi
    · rfl
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i.castSucc, Fin.castSucc_lt_castSucc_iff.2 hi, rfl⟩

lemma spanInitialSegment_last {d : ℕ} (e : Fin (d + 1) → V) :
    spanInitialSegment (P := P) e (Fin.last d) = Submodule.span P (Set.range fun i : Fin d => e i.castSucc) := by
  unfold spanInitialSegment; congr 1
  ext y; constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i, Fin.lt_last_iff_ne_last.1 hi |> fun h => Fin.val_lt_last h⟩, by simp⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i.castSucc, Fin.castSucc_lt_last i, rfl⟩

theorem exists_orthogonal_basis_of_sphericallyComplete (hP : Desingularization.AbsorbingWords.SphericallyComplete P) {ν : V → ℝ} (h : Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.IsUltrametricSeminorm (P := P) ν) :
    ∀ (d : ℕ) (e : Fin d → V), ∃ f : Fin d → V,
      Submodule.span P (Set.range f) = Submodule.span P (Set.range e) ∧
      (∀ i, f i - e i ∈ spanInitialSegment (P := P) e i) ∧
      (∀ i, spanInitialSegment (P := P) f i = spanInitialSegment (P := P) e i) ∧
      ∀ (c : Fin d → P) (i : Fin d), ‖c i‖ * ν (f i) ≤ ν (∑ j, c j • f j) := by
  intro d
  induction d with
  | zero => intro e; exact ⟨e, rfl, fun i => i.elim0, fun i => i.elim0, fun _ i => i.elim0⟩
  | succ d ih =>
    intro e
    obtain ⟨f', hf'span, hf'fl, hf'Fl, hf'⟩ := ih (fun i => e i.castSucc)
    set W := Submodule.span P (Set.range (fun i : Fin d => e i.castSucc))
    obtain ⟨s₀, hs₀, hmin⟩ := Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.exists_mem_forall_le_of_isSphericallyCompleteOn h W (Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.isSphericallyCompleteOn_span hP h d _) (e (Fin.last d))
    set g := e (Fin.last d) - s₀
    have hmin' : ∀ s ∈ W, ν g ≤ ν (g - s) := fun s hs => by
      have := hmin (s₀ + s) (W.add_mem hs₀ hs)
      simpa [g, sub_sub] using this
    refine ⟨Fin.snoc f' g, ?_, ?_, ?_, ?_⟩
    · ext y
      rw [Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.mem_span_range_iff_exists_add_smul_last, Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.mem_span_range_iff_exists_add_smul_last]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rw [hf'span]
      constructor
      · rintro ⟨w, hw, a, rfl⟩
        exact ⟨w - a • s₀, W.sub_mem hw (W.smul_mem _ hs₀), a, by simp only [g, smul_sub]; abel⟩
      · rintro ⟨w, hw, a, rfl⟩
        exact ⟨w + a • s₀, W.add_mem hw (W.smul_mem _ hs₀), a, by simp only [g, smul_sub]; abel⟩
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [Fin.snoc_last, spanInitialSegment_last]
        have : g - e (Fin.last d) = -s₀ := by simp only [g]; abel
        rw [this]; exact W.neg_mem hs₀
      · rw [Fin.snoc_castSucc, spanInitialSegment_castSucc]; exact hf'fl j
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [spanInitialSegment_last, spanInitialSegment_last]; simp only [Fin.snoc_castSucc]; exact hf'span
      · rw [spanInitialSegment_castSucc, spanInitialSegment_castSucc]; simp only [Fin.snoc_castSucc]; exact hf'Fl j
    · intro c i
      have hsum : ∑ j, c j • (Fin.snoc f' g : Fin (d + 1) → V) j =
          (∑ j : Fin d, c j.castSucc • f' j) + c (Fin.last d) • g := by
        rw [Fin.sum_univ_castSucc]; simp
      have hW : (∑ j : Fin d, c j.castSucc • f' j) ∈ W := by
        rw [← hf'span]
        exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      rw [hsum, Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.apply_add_smul_eq_max_of_forall_le h W g hmin' _ hW]
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp
      · simp only [Fin.snoc_castSucc]
        exact (hf' (fun j => c j.castSucc) i).trans (le_max_left _ _)

end

section
variable {σ : Type} {E : Type u} [NormedField E] [IsUltrametricDist E]

def boundedSeries (σ : Type) (E : Type u) [NormedField E] [IsUltrametricDist E] :
    Submodule E (MvPowerSeries σ E) where
  carrier := {f | HasBoundedCoeffs f}
  add_mem' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_add
  zero_mem' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_zero
  smul_mem' a _ hf := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul a hf

lemma isUltrametricSeminorm_supNorm_boundedSeries : Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.IsUltrametricSeminorm (P := E) (fun f : boundedSeries σ E => Desingularization.NonarchimedeanAnalysis.supNorm (f : MvPowerSeries σ E)) where
  add x y := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_add_le x.2 y.2
  smul a x := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_smul a x.2

end

end Desingularization.LogResolution.DeckTransformations.IntegralRestrictedSeries

end OrthogonalBasisBoundedSeries

section FiniteCombinationAction

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.IntegralRestrictedSeries
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction

section
variable {m : ℕ} {L Q : Type u} [CommRing L] [NormedField Q] [IsUltrametricDist Q]
  (ex : L →+* MvPowerSeries (Fin m) Q)

def IsNormPreservingGradedTrivial (g : Q ≃+* Q) : Prop :=
  (∀ a : Q, a ≠ 0 → ‖g a - a‖ < ‖a‖) ∧ ∀ (r : ℕ) (c : Fin r → Q) (h : Fin r → L),
    Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, g (c s) • ex (h s)) = Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • ex (h s))

def IsFiniteCombination (f : MvPowerSeries (Fin m) Q) : Prop :=
  ∃ (r : ℕ) (c : Fin r → Q) (h : Fin r → L), f = ∑ s, c s • ex (h s)

noncomputable def actOnCombination (g : Q ≃+* Q) (f : MvPowerSeries (Fin m) Q) : MvPowerSeries (Fin m) Q := by
  classical
  exact if hf : ∃ p : (Σ r : ℕ, (Fin r → Q) × (Fin r → L)), f = ∑ s, p.2.1 s • ex (p.2.2 s) then
    ∑ s, g (hf.choose.2.1 s) • ex (hf.choose.2.2 s) else f

variable {ex} (hr : ∀ h, Desingularization.NonarchimedeanAnalysis.IsRestricted (ex h))
include hr

lemma isRestricted_sum_smul {r : ℕ} (c : Fin r → Q) (h : Fin r → L) : Desingularization.NonarchimedeanAnalysis.IsRestricted (∑ s, c s • ex (h s)) :=
  isRestricted_sum _ _ fun s _ => isRestricted_smul _ (hr _)

lemma hasBoundedCoeffs_sum_smul {r : ℕ} (c : Fin r → Q) (h : Fin r → L) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ s, c s • ex (h s)) :=
  hasBoundedCoeffs_of_isRestricted (isRestricted_sum_smul hr c h)

lemma IsFiniteCombination.isRestricted {f : MvPowerSeries (Fin m) Q} (hf : IsFiniteCombination ex f) : Desingularization.NonarchimedeanAnalysis.IsRestricted f := by
  obtain ⟨r, c, h, rfl⟩ := hf
  exact isRestricted_sum_smul hr c h

lemma actOnCombination_sum_smul {g : Q ≃+* Q} (hg : IsNormPreservingGradedTrivial ex g) {f : MvPowerSeries (Fin m) Q} {r : ℕ} {c : Fin r → Q}
    {h : Fin r → L} (hf : f = ∑ s, c s • ex (h s)) : actOnCombination ex g f = ∑ s, g (c s) • ex (h s) := by
  classical
  have hex : ∃ p : (Σ r : ℕ, (Fin r → Q) × (Fin r → L)), f = ∑ s, p.2.1 s • ex (p.2.2 s) :=
    ⟨⟨r, c, h⟩, hf⟩
  rw [actOnCombination, dif_pos hex]
  set p := hex.choose
  have hp : f = ∑ s, p.2.1 s • ex (p.2.2 s) := hex.choose_spec
  set c'' : Fin (p.1 + r) → Q := Fin.append p.2.1 (-c)
  set h'' : Fin (p.1 + r) → L := Fin.append p.2.2 h
  have h0 : ∑ s, c'' s • ex (h'' s) = 0 := by
    rw [Fin.sum_univ_add]; simp only [c'', h'', Fin.append_left, Fin.append_right, Pi.neg_apply,
      neg_smul, Finset.sum_neg_distrib]
    rw [← hp, ← hf]; simp
  have h1 := hg.2 _ c'' h''
  rw [h0, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_zero] at h1
  have h2 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_supNorm_eq_zero (hasBoundedCoeffs_sum_smul hr _ _) h1
  rw [Fin.sum_univ_add] at h2
  simp only [c'', h'', Fin.append_left, Fin.append_right, Pi.neg_apply, map_neg, neg_smul,
    Finset.sum_neg_distrib] at h2
  exact sub_eq_zero.1 (by rw [sub_eq_add_neg]; exact h2)

lemma actOnCombination_generator {g : Q ≃+* Q} (hg : IsNormPreservingGradedTrivial ex g) (h : L) : actOnCombination ex g (ex h) = ex h := by
  have := actOnCombination_sum_smul hr hg (f := ex h) (r := 1) (c := fun _ => 1) (h := fun _ => h) (by simp)
  simpa using this

lemma IsFiniteCombination.add {f f' : MvPowerSeries (Fin m) Q} (hf : IsFiniteCombination ex f) (hf' : IsFiniteCombination ex f') : IsFiniteCombination ex (f + f') := by
  obtain ⟨r, c, h, rfl⟩ := hf
  obtain ⟨r', c', h', rfl⟩ := hf'
  refine ⟨r + r', Fin.append c c', Fin.append h h', ?_⟩
  rw [Fin.sum_univ_add]; simp

lemma IsFiniteCombination.smul (a : Q) {f : MvPowerSeries (Fin m) Q} (hf : IsFiniteCombination ex f) : IsFiniteCombination ex (a • f) := by
  obtain ⟨r, c, h, rfl⟩ := hf
  exact ⟨r, fun s => a * c s, h, by rw [Finset.smul_sum]; simp [smul_smul]⟩

lemma isFiniteCombination_generator (h : L) : IsFiniteCombination ex (ex h) := ⟨1, fun _ => 1, fun _ => h, by simp⟩

lemma sum_smul_mul_sum_smul {r r' : ℕ} (c : Fin r → Q) (h : Fin r → L) (c' : Fin r' → Q) (h' : Fin r' → L) :
    (∑ s, c s • ex (h s)) * (∑ t, c' t • ex (h' t)) =
      ∑ k : Fin (r * r'), (c (finProdFinEquiv.symm k).1 * c' (finProdFinEquiv.symm k).2) •
        ex (h (finProdFinEquiv.symm k).1 * h' (finProdFinEquiv.symm k).2) := by
  rw [Equiv.sum_comp finProdFinEquiv.symm (fun p => (c p.1 * c' p.2) • ex (h p.1 * h' p.2)),
    Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  rw [map_mul, smul_mul_smul_comm]

lemma IsFiniteCombination.mul {f f' : MvPowerSeries (Fin m) Q} (hf : IsFiniteCombination ex f) (hf' : IsFiniteCombination ex f') : IsFiniteCombination ex (f * f') := by
  obtain ⟨r, c, h, rfl⟩ := hf
  obtain ⟨r', c', h', rfl⟩ := hf'
  exact ⟨_, _, _, sum_smul_mul_sum_smul hr c h c' h'⟩

variable {g : Q ≃+* Q} (hg : IsNormPreservingGradedTrivial ex g)
include hg

lemma actOnCombination_add {f f' : MvPowerSeries (Fin m) Q} (hf : IsFiniteCombination ex f) (hf' : IsFiniteCombination ex f') :
    actOnCombination ex g (f + f') = actOnCombination ex g f + actOnCombination ex g f' := by
  obtain ⟨r, c, h, rfl⟩ := hf
  obtain ⟨r', c', h', rfl⟩ := hf'
  rw [actOnCombination_sum_smul hr hg rfl, actOnCombination_sum_smul hr hg rfl,
    actOnCombination_sum_smul hr hg (c := Fin.append c c') (h := Fin.append h h') (by rw [Fin.sum_univ_add]; simp)]
  rw [Fin.sum_univ_add]; simp

lemma actOnCombination_smul (a : Q) {f : MvPowerSeries (Fin m) Q} (hf : IsFiniteCombination ex f) :
    actOnCombination ex g (a • f) = g a • actOnCombination ex g f := by
  obtain ⟨r, c, h, rfl⟩ := hf
  rw [actOnCombination_sum_smul hr hg rfl, actOnCombination_sum_smul hr hg (c := fun s => a * c s) (h := h)
    (by rw [Finset.smul_sum]; simp [smul_smul])]
  rw [Finset.smul_sum]; simp [smul_smul]

lemma actOnCombination_sub {f f' : MvPowerSeries (Fin m) Q} (hf : IsFiniteCombination ex f) (hf' : IsFiniteCombination ex f') :
    actOnCombination ex g (f - f') = actOnCombination ex g f - actOnCombination ex g f' := by
  have h1 := actOnCombination_add hr hg hf (hf'.smul hr (-1))
  rw [actOnCombination_smul hr hg _ hf'] at h1
  simpa [sub_eq_add_neg] using h1

lemma actOnCombination_mul {f f' : MvPowerSeries (Fin m) Q} (hf : IsFiniteCombination ex f) (hf' : IsFiniteCombination ex f') :
    actOnCombination ex g (f * f') = actOnCombination ex g f * actOnCombination ex g f' := by
  obtain ⟨r, c, h, rfl⟩ := hf
  obtain ⟨r', c', h', rfl⟩ := hf'
  rw [actOnCombination_sum_smul hr hg rfl, actOnCombination_sum_smul hr hg rfl, actOnCombination_sum_smul hr hg (sum_smul_mul_sum_smul hr c h c' h'), sum_smul_mul_sum_smul hr]
  simp [map_mul]

lemma supNorm_actOnCombination {f : MvPowerSeries (Fin m) Q} (hf : IsFiniteCombination ex f) : Desingularization.NonarchimedeanAnalysis.supNorm (actOnCombination ex g f) = Desingularization.NonarchimedeanAnalysis.supNorm f := by
  obtain ⟨r, c, h, rfl⟩ := hf
  rw [actOnCombination_sum_smul hr hg rfl]
  exact hg.2 r c h

lemma IsFiniteCombination.actOnCombination {f : MvPowerSeries (Fin m) Q} (hf : IsFiniteCombination ex f) : IsFiniteCombination ex (Desingularization.LogResolution.DeckTransformations.IntegralRestrictedSeries.actOnCombination ex g f) := by
  obtain ⟨r, c, h, rfl⟩ := hf
  exact ⟨r, fun s => g (c s), h, actOnCombination_sum_smul hr hg rfl⟩

lemma actOnCombination_one : actOnCombination ex g 1 = 1 := by
  have := actOnCombination_generator hr hg 1
  rwa [map_one] at this

end

section
variable {m : ℕ} {L Q : Type u} [CommRing L] [NormedField Q] [IsUltrametricDist Q]
  {ex : L →+* MvPowerSeries (Fin m) Q}

lemma norm_apply_eq_norm {g : Q ≃+* Q} (hg : IsNormPreservingGradedTrivial ex g) (a : Q) : ‖g a‖ = ‖a‖ := by
  by_cases ha : a = 0
  · simp [ha]
  · have h1 := hg.1 a ha
    have h2 : ‖g a‖ ≤ ‖a‖ := by
      have := IsUltrametricDist.norm_add_le_max (g a - a) a
      rw [sub_add_cancel] at this
      exact this.trans (max_le h1.le le_rfl)
    have h3 : ‖a‖ ≤ ‖g a‖ := by
      have := IsUltrametricDist.norm_add_le_max (a - g a) (g a)
      rw [sub_add_cancel, norm_sub_rev] at this
      rcases le_max_iff.1 this with h | h
      · exact absurd h (not_le.2 h1)
      · exact h
    exact le_antisymm h2 h3

lemma IsNormPreservingGradedTrivial.symm {g : Q ≃+* Q} (hg : IsNormPreservingGradedTrivial ex g) : IsNormPreservingGradedTrivial ex g.symm := by
  refine ⟨fun a ha => ?_, fun r c h => ?_⟩
  · have h1 : g.symm a - a = g.symm (a - g a) := by simp [map_sub]
    rw [h1]
    have hgs : ∀ b, ‖g.symm b‖ = ‖b‖ := fun b => by
      have := norm_apply_eq_norm hg (g.symm b)
      rw [RingEquiv.apply_symm_apply] at this
      exact this.symm
    rw [hgs, norm_sub_rev]
    exact hg.1 a ha
  · have := hg.2 r (fun s => g.symm (c s)) h
    simp only [RingEquiv.apply_symm_apply] at this
    exact this.symm

end

end Desingularization.LogResolution.DeckTransformations.IntegralRestrictedSeries

end FiniteCombinationAction

section InducedReductionMap

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.IntegralRestrictedSeries
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction

section
variable {m : ℕ} {L Q : Type u} [CommRing L] [NormedField Q] [IsUltrametricDist Q]
  {ex : L →+* MvPowerSeries (Fin m) Q} (hr : ∀ h, Desingularization.NonarchimedeanAnalysis.IsRestricted (ex h))
  (hX : ∀ l, IsFiniteCombination ex (X l : MvPowerSeries (Fin m) Q))

abbrev ResidueMvPolynomial (m : ℕ) (Q : Type u) [NormedField Q] [IsUltrametricDist Q] := MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField Q)

include hr in
lemma IsFiniteCombination.sub {f f' : MvPowerSeries (Fin m) Q} (hf : IsFiniteCombination ex f) (hf' : IsFiniteCombination ex f') : IsFiniteCombination ex (f - f') := by
  have := hf.add hr (hf'.smul hr (-1)); simpa [sub_eq_add_neg] using this

include hr in
lemma isFiniteCombination_one : IsFiniteCombination ex (1 : MvPowerSeries (Fin m) Q) := by
  have := isFiniteCombination_generator hr 1; rwa [map_one] at this

include hr in
lemma isFiniteCombination_C (c : Q) : IsFiniteCombination ex (C c : MvPowerSeries (Fin m) Q) := by
  have := (isFiniteCombination_one hr).smul hr c
  rwa [smul_eq_C_mul, mul_one] at this

include hr hX in
lemma exists_isFiniteCombination_reduction_eq (x : ResidueMvPolynomial m Q) : ∃ f, IsFiniteCombination ex f ∧ f ∈ integralRestrictedSeries (Fin m) Q ∧ reduction f = x := by
  induction x using MvPolynomial.induction_on with
  | C a =>
    obtain ⟨c, hc, rfl⟩ := exists_residueOrZero_eq a
    exact ⟨C c, isFiniteCombination_C hr c, C_mem_integralRestrictedSeries hc, reduction_C hc⟩
  | add p q hp hq =>
    obtain ⟨f, hf, hfI, rfl⟩ := hp; obtain ⟨f', hf', hf'I, rfl⟩ := hq
    exact ⟨f + f', hf.add hr hf', (integralRestrictedSeries _ Q).add_mem hfI hf'I, reduction_add hfI hf'I⟩
  | mul_X p l hp =>
    obtain ⟨f, hf, hfI, rfl⟩ := hp
    exact ⟨f * X l, hf.mul hr (hX l), (integralRestrictedSeries _ Q).mul_mem hfI (X_mem_integralRestrictedSeries l), by rw [reduction_mul hfI (X_mem_integralRestrictedSeries l), reduction_X]⟩

noncomputable def chosenLift (x : ResidueMvPolynomial m Q) : MvPowerSeries (Fin m) Q := (exists_isFiniteCombination_reduction_eq hr hX x).choose
lemma chosenLift_spec (x : ResidueMvPolynomial m Q) : IsFiniteCombination ex (chosenLift hr hX x) ∧ chosenLift hr hX x ∈ integralRestrictedSeries (Fin m) Q ∧ reduction (chosenLift hr hX x) = x :=
  (exists_isFiniteCombination_reduction_eq hr hX x).choose_spec

noncomputable def inducedReductionMap (g : Q ≃+* Q) (x : ResidueMvPolynomial m Q) : ResidueMvPolynomial m Q := reduction (actOnCombination ex g (chosenLift hr hX x))

variable {g : Q ≃+* Q} (hg : IsNormPreservingGradedTrivial ex g)
include hr hg

lemma actOnCombination_mem_integralRestrictedSeries {f : MvPowerSeries (Fin m) Q} (hf : IsFiniteCombination ex f) (hfI : f ∈ integralRestrictedSeries (Fin m) Q) :
    actOnCombination ex g f ∈ integralRestrictedSeries (Fin m) Q :=
  mem_integralRestrictedSeries_of_supNorm_le_one ((hf.actOnCombination hr hg).isRestricted hr) (by rw [supNorm_actOnCombination hr hg hf]; exact supNorm_le_one_of_mem hfI)

lemma inducedReductionMap_reduction {f : MvPowerSeries (Fin m) Q} (hf : IsFiniteCombination ex f) (hfI : f ∈ integralRestrictedSeries (Fin m) Q) :
    inducedReductionMap hr hX g (reduction f) = reduction (actOnCombination ex g f) := by
  obtain ⟨h1, h2, h3⟩ := chosenLift_spec hr hX (reduction f)
  unfold inducedReductionMap
  apply reduction_congr_of_supNorm_sub_lt_one (actOnCombination_mem_integralRestrictedSeries hr hg h1 h2) (actOnCombination_mem_integralRestrictedSeries hr hg hf hfI)
  rw [← actOnCombination_sub hr hg h1 hf, supNorm_actOnCombination hr hg (h1.sub hr hf)]
  exact (reduction_eq_zero_iff ((integralRestrictedSeries _ Q).sub_mem h2 hfI)).1 (by rw [reduction_sub h2 hfI, h3, sub_self])

noncomputable def inducedReductionRingHom : ResidueMvPolynomial m Q →+* ResidueMvPolynomial m Q where
  toFun := inducedReductionMap hr hX g
  map_one' := by
    rw [← reduction_one, inducedReductionMap_reduction hr hX hg (isFiniteCombination_one hr) ((integralRestrictedSeries _ Q).one_mem), actOnCombination_one hr hg, reduction_one]
  map_mul' x y := by
    obtain ⟨h1, h2, h3⟩ := chosenLift_spec hr hX x; obtain ⟨h1', h2', h3'⟩ := chosenLift_spec hr hX y
    conv_lhs => rw [← h3, ← h3', ← reduction_mul h2 h2']
    rw [inducedReductionMap_reduction hr hX hg (h1.mul hr h1') ((integralRestrictedSeries _ Q).mul_mem h2 h2'), actOnCombination_mul hr hg h1 h1',
      reduction_mul (actOnCombination_mem_integralRestrictedSeries hr hg h1 h2) (actOnCombination_mem_integralRestrictedSeries hr hg h1' h2')]
    rfl
  map_zero' := by
    rw [← reduction_zero, inducedReductionMap_reduction hr hX hg (by simpa using isFiniteCombination_C hr (0 : Q)) ((integralRestrictedSeries _ Q).zero_mem)]
    have : actOnCombination ex g 0 = 0 := by
      have := actOnCombination_smul hr hg 0 (isFiniteCombination_one hr); simpa using this
    rw [this, reduction_zero]
  map_add' x y := by
    obtain ⟨h1, h2, h3⟩ := chosenLift_spec hr hX x; obtain ⟨h1', h2', h3'⟩ := chosenLift_spec hr hX y
    conv_lhs => rw [← h3, ← h3', ← reduction_add h2 h2']
    rw [inducedReductionMap_reduction hr hX hg (h1.add hr h1') ((integralRestrictedSeries _ Q).add_mem h2 h2'), actOnCombination_add hr hg h1 h1',
      reduction_add (actOnCombination_mem_integralRestrictedSeries hr hg h1 h2) (actOnCombination_mem_integralRestrictedSeries hr hg h1' h2')]
    rfl

lemma inducedReductionMap_C (a : Desingularization.NonarchimedeanAnalysis.NormResidueField Q) : inducedReductionMap hr hX g (MvPolynomial.C a) = MvPolynomial.C a := by
  obtain ⟨c, hc, rfl⟩ := exists_residueOrZero_eq a
  have : actOnCombination ex g (C c) = C (g c) := by
    have := actOnCombination_smul hr hg c (isFiniteCombination_one hr); simpa [smul_eq_C_mul, actOnCombination_one hr hg] using this
  have hgc : ‖g c‖ ≤ 1 := by rw [norm_apply_eq_norm hg]; exact hc
  have h0 : MvPolynomial.C (residueOrZero c) = reduction (C c : MvPowerSeries (Fin m) Q) := (reduction_C hc).symm
  rw [h0, inducedReductionMap_reduction hr hX hg (isFiniteCombination_C hr c) (C_mem_integralRestrictedSeries hc), this, reduction_C hgc, reduction_C hc]
  congr 1
  by_cases h0 : c = 0
  · simp [h0]
  · exact residueOrZero_eq_of_norm_sub_lt_one hgc hc ((hg.1 c h0).trans_le hc)

noncomputable def inducedReductionAlgHom : ResidueMvPolynomial m Q →ₐ[Desingularization.NonarchimedeanAnalysis.NormResidueField Q] ResidueMvPolynomial m Q :=
  { inducedReductionRingHom hr hX hg with commutes' := fun a => inducedReductionMap_C hr hX hg a }

lemma inducedReductionAlgHom_apply (x : ResidueMvPolynomial m Q) : inducedReductionAlgHom hr hX hg x = inducedReductionMap hr hX g x := rfl

lemma inducedReductionMap_symm_inducedReductionMap (x : ResidueMvPolynomial m Q) : inducedReductionMap hr hX g.symm (inducedReductionMap hr hX g x) = x := by
  obtain ⟨h1, h2, h3⟩ := chosenLift_spec hr hX x
  conv_lhs => rw [← h3]
  rw [inducedReductionMap_reduction hr hX hg h1 h2, inducedReductionMap_reduction hr hX hg.symm (h1.actOnCombination hr hg) (actOnCombination_mem_integralRestrictedSeries hr hg h1 h2)]
  obtain ⟨r, c, h, hf⟩ := h1
  rw [actOnCombination_sum_smul hr hg hf, actOnCombination_sum_smul hr hg.symm rfl]
  simp only [RingEquiv.symm_apply_apply]
  rw [← hf, h3]

noncomputable def inducedReductionAlgEquiv : ResidueMvPolynomial m Q ≃ₐ[Desingularization.NonarchimedeanAnalysis.NormResidueField Q] ResidueMvPolynomial m Q :=
  AlgEquiv.ofAlgHom (inducedReductionAlgHom hr hX hg) (inducedReductionAlgHom hr hX hg.symm)
    (AlgHom.ext fun x => by
      simp only [AlgHom.comp_apply, inducedReductionAlgHom_apply, AlgHom.id_apply]
      have := inducedReductionMap_symm_inducedReductionMap hr hX hg.symm x
      simpa only [RingEquiv.symm_symm] using this)
    (AlgHom.ext fun x => by
      simp only [AlgHom.comp_apply, inducedReductionAlgHom_apply, AlgHom.id_apply]
      exact inducedReductionMap_symm_inducedReductionMap hr hX hg x)

lemma inducedReductionAlgEquiv_apply (x : ResidueMvPolynomial m Q) : inducedReductionAlgEquiv hr hX hg x = inducedReductionMap hr hX g x := rfl
end

section
variable {m : ℕ} {L Q : Type u} [CommRing L] [NormedField Q] [IsUltrametricDist Q]
  {ex : L →+* MvPowerSeries (Fin m) Q} (hr : ∀ h, Desingularization.NonarchimedeanAnalysis.IsRestricted (ex h))
  (hX : ∀ l, IsFiniteCombination ex (X l : MvPowerSeries (Fin m) Q))
  {M : ℕ} (hfam : Fin M → L) (B : Matrix (Fin M) (Fin M) Q)

noncomputable def frameSeries (a : Fin M) : MvPowerSeries (Fin m) Q := ∑ l, B a l • ex (hfam l)

lemma isFiniteCombination_frameSeries (a : Fin M) : IsFiniteCombination ex (frameSeries (ex := ex) hfam B a) := ⟨M, B a, hfam, rfl⟩

include hr in
theorem inducedReductionAlgEquiv_mem_adjoin_frameSeries {g : Q ≃+* Q} (hg : IsNormPreservingGradedTrivial ex g) (hxr : ∀ a, frameSeries (ex := ex) hfam B a ∈ integralRestrictedSeries (Fin m) Q)
    (U : Matrix (Fin M) (Fin M) Q) (hU : ∀ a b, ‖U a b‖ ≤ 1)
    (hgB : ∀ a l, g (B a l) = ∑ b, U a b * B b l) :
    ∀ y ∈ Algebra.adjoin (Desingularization.NonarchimedeanAnalysis.NormResidueField Q) (Set.range fun a => reduction (frameSeries (ex := ex) hfam B a)),
      inducedReductionAlgEquiv hr hX hg y ∈ Algebra.adjoin (Desingularization.NonarchimedeanAnalysis.NormResidueField Q) (Set.range fun a => reduction (frameSeries (ex := ex) hfam B a)) := by
  set S := Set.range fun a => reduction (frameSeries (ex := ex) hfam B a)
  have hgen : ∀ a, inducedReductionAlgEquiv hr hX hg (reduction (frameSeries (ex := ex) hfam B a)) ∈ Algebra.adjoin (Desingularization.NonarchimedeanAnalysis.NormResidueField Q) S := by
    intro a
    rw [inducedReductionAlgEquiv_apply, inducedReductionMap_reduction hr hX hg (isFiniteCombination_frameSeries hfam B a) (hxr a),
      actOnCombination_sum_smul hr hg (f := frameSeries (ex := ex) hfam B a) (c := B a) (h := hfam) rfl]
    have : ∑ l, g (B a l) • ex (hfam l) = ∑ b, U a b • frameSeries (ex := ex) hfam B b := by
      simp only [hgB, frameSeries, Finset.smul_sum, Finset.sum_smul, smul_smul]
      rw [Finset.sum_comm]
    rw [this, reduction_sum _ _ fun b _ => smul_mem_integralRestrictedSeries (hU a b) (hxr b)]
    refine Subalgebra.sum_mem _ fun b _ => ?_
    rw [reduction_smul (hU a b) (hxr b)]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin ⟨b, rfl⟩)
  intro y hy
  have h1 : Algebra.adjoin (Desingularization.NonarchimedeanAnalysis.NormResidueField Q) S ≤ (Algebra.adjoin (Desingularization.NonarchimedeanAnalysis.NormResidueField Q) S).comap (inducedReductionAlgEquiv hr hX hg : ResidueMvPolynomial m Q →ₐ[Desingularization.NonarchimedeanAnalysis.NormResidueField Q] ResidueMvPolynomial m Q) := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨a, rfl⟩
    exact hgen a
  exact h1 hy

end

section
variable {m : ℕ} {L Q : Type u} [CommRing L] [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q]
  {ex : L →+* MvPowerSeries (Fin m) Q} (hr : ∀ h, Desingularization.NonarchimedeanAnalysis.IsRestricted (ex h))
  (hX : ∀ l, IsFiniteCombination ex (X l : MvPowerSeries (Fin m) Q))

include hr in
lemma evalTsum_sum_smul {z : Fin m → Q} (hz : ∀ l, ‖z l‖ ≤ 1) {r : ℕ} (c : Fin r → Q) (h : Fin r → L) :
    Desingularization.NonarchimedeanAnalysis.evalTsum z (∑ s, c s • ex (h s)) = ∑ s, c s * Desingularization.NonarchimedeanAnalysis.evalTsum z (ex (h s)) := by
  classical
  have : ∀ T : Finset (Fin r), Desingularization.NonarchimedeanAnalysis.evalTsum z (∑ s ∈ T, c s • ex (h s)) = ∑ s ∈ T, c s * Desingularization.NonarchimedeanAnalysis.evalTsum z (ex (h s)) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero]
    | insert a T ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.evalTsum_add hz (isRestricted_smul _ (hr _)) (isRestricted_sum _ _ fun s _ => isRestricted_smul _ (hr _)),
        evalTsum_smul hz, ih]
  exact this Finset.univ

include hr in
theorem eval_residue_eq_eval_zero_of_inducedReductionMap_eq {g : Q ≃+* Q} (hg : IsNormPreservingGradedTrivial ex g) (x : ResidueMvPolynomial m Q) (hx : inducedReductionMap hr hX g x = x)
    {z : Fin m → Q} (hz : ∀ l, ‖z l‖ ≤ 1)
    (hgz : ∀ h, g (constantCoeff (ex h)) = Desingularization.NonarchimedeanAnalysis.evalTsum z (ex h)) :
    MvPolynomial.eval (fun l => residueOrZero (z l)) x = MvPolynomial.eval 0 x := by
  obtain ⟨h1, h2, h3⟩ := chosenLift_spec hr hX x
  set f := chosenLift hr hX x
  have hx' : inducedReductionMap hr hX g.symm x = x := by
    have := inducedReductionMap_symm_inducedReductionMap hr hX hg x; rw [hx] at this; exact this
  have hm : reduction (actOnCombination ex g.symm f) = reduction f := by
    rw [← inducedReductionMap_reduction hr hX hg.symm h1 h2, h3, hx']
  have hmI := actOnCombination_mem_integralRestrictedSeries hr hg.symm h1 h2
  have hsd : Desingularization.NonarchimedeanAnalysis.supNorm (actOnCombination ex g.symm f - f) < 1 :=
    (reduction_eq_zero_iff ((integralRestrictedSeries _ Q).sub_mem hmI h2)).1 (by rw [reduction_sub hmI h2, hm, sub_self])
  have hcc : ‖constantCoeff (actOnCombination ex g.symm f) - constantCoeff f‖ < 1 := by
    have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hasBoundedCoeffs_of_isRestricted ((integralRestrictedSeries _ Q).sub_mem hmI h2).2) 0
    rw [coeff_zero_eq_constantCoeff_apply, map_sub] at this
    exact this.trans_lt hsd
  obtain ⟨r, c, h, hf⟩ := h1
  have hev : Desingularization.NonarchimedeanAnalysis.evalTsum z f = g (constantCoeff (actOnCombination ex g.symm f)) := by
    rw [actOnCombination_sum_smul hr hg.symm hf, hf, evalTsum_sum_smul hr hz, map_sum, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [smul_eq_C_mul, map_mul, constantCoeff_C, RingEquiv.apply_symm_apply, hgz]
  have hle1 : ‖constantCoeff (actOnCombination ex g.symm f)‖ ≤ 1 := by
    have := hmI.1 0; rwa [coeff_zero_eq_constantCoeff_apply] at this
  have hle2 : ‖constantCoeff f‖ ≤ 1 := by
    have := h2.1 0; rwa [coeff_zero_eq_constantCoeff_apply] at this
  have hg1 : ‖g (constantCoeff (actOnCombination ex g.symm f)) - constantCoeff (actOnCombination ex g.symm f)‖ < 1 := by
    by_cases h0 : constantCoeff (actOnCombination ex g.symm f) = 0
    · rw [h0, map_zero, sub_zero, norm_zero]; exact one_pos
    · exact (hg.1 _ h0).trans_le hle1
  have hdist : ‖Desingularization.NonarchimedeanAnalysis.evalTsum z f - constantCoeff f‖ < 1 := by
    rw [hev]
    have := IsUltrametricDist.norm_add_le_max
      (g (constantCoeff (actOnCombination ex g.symm f)) - constantCoeff (actOnCombination ex g.symm f))
      (constantCoeff (actOnCombination ex g.symm f) - constantCoeff f)
    rw [sub_add_sub_cancel] at this
    exact this.trans_lt (max_lt hg1 hcc)
  obtain ⟨hev1, hev2⟩ := residueOrZero_evalTsum h2 hz
  rw [← h3, ← hev2, residueOrZero_eq_of_norm_sub_lt_one hev1 hle2 hdist, MvPolynomial.eval_zero,
    MvPolynomial.constantCoeff_eq, coeff_reduction h2.2, coeff_zero_eq_constantCoeff_apply]

end

end Desingularization.LogResolution.DeckTransformations.IntegralRestrictedSeries

end InducedReductionMap

section NormalizedFlagBasis

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.IntegralRestrictedSeries
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm

section
variable {K : Type u} [Field K] {ι' : Type} [Fintype ι'] {V : Type u} [AddCommGroup V] [Module K V]

lemma exists_sum_smul_eq_of_mem_span_image (v : ι' → V) (S : Set ι') {f : V} (hf : f ∈ Submodule.span K (v '' S)) :
    ∃ c : ι' → K, (∀ j ∉ S, c j = 0) ∧ f = ∑ j, c j • v j := by
  classical
  obtain ⟨l, hl, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination K).1 hf
  refine ⟨l, fun j hj => ?_, ?_⟩
  · by_contra h
    exact hj (hl (Finsupp.mem_support_iff.2 h))
  · rw [Finsupp.linearCombination_apply]
    exact Finsupp.sum_fintype _ _ (by intro i; simp)

lemma sum_smul_mem_span_image (v : ι' → V) (S : Set ι') (c : ι' → K) (hc : ∀ j ∉ S, c j = 0) :
    ∑ j, c j • v j ∈ Submodule.span K (v '' S) := by
  refine Submodule.sum_mem _ fun j _ => ?_
  by_cases hj : j ∈ S
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)
  · rw [hc j hj, zero_smul]
    exact Submodule.zero_mem _

end

section
variable {m : ℕ} {Q : Type u} [NormedField Q] [IsUltrametricDist Q]

theorem exists_orthogonal_flag_basis_of_hasBoundedCoeffs (hsph : Desingularization.AbsorbingWords.SphericallyComplete Q) {M : ℕ} (e : Fin M → MvPowerSeries (Fin m) Q)
    (he : ∀ a, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (e a)) :
    ∃ F : Fin M → MvPowerSeries (Fin m) Q,
      Submodule.span Q (Set.range F) = Submodule.span Q (Set.range e) ∧
      (∀ i, F i - e i ∈ Submodule.span Q (e '' {j | j < i})) ∧
      (∀ i, Submodule.span Q (F '' {j | j < i}) = Submodule.span Q (e '' {j | j < i})) ∧
      (∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (F i)) ∧
      ∀ (c : Fin M → Q) (i : Fin M), ‖c i‖ * Desingularization.NonarchimedeanAnalysis.supNorm (F i) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ j, c j • F j) := by
  set W := boundedSeries (Fin m) Q
  let e' : Fin M → W := fun a => ⟨e a, he a⟩
  obtain ⟨f, h1, h2, h3, h4⟩ := exists_orthogonal_basis_of_sphericallyComplete hsph (isUltrametricSeminorm_supNorm_boundedSeries (σ := Fin m) (E := Q)) M e'
  have himg : ∀ (g : Fin M → W) (S : Set (Fin M)),
      Submodule.span Q ((fun a => (g a : MvPowerSeries (Fin m) Q)) '' S) =
        (Submodule.span Q (g '' S)).map W.subtype := by
    intro g S
    rw [Submodule.map_span, Set.image_image]; rfl
  have hrng : ∀ (g : Fin M → W), Submodule.span Q (Set.range fun a => (g a : MvPowerSeries (Fin m) Q)) =
      (Submodule.span Q (Set.range g)).map W.subtype := by
    intro g; rw [Submodule.map_span, ← Set.range_comp]; rfl
  refine ⟨fun a => f a, ?_, fun i => ?_, fun i => ?_, fun i => (f i).2, fun c i => ?_⟩
  · have := hrng f; rw [h1] at this; rw [this, ← hrng e']
  · have := h2 i
    have h' : ((f i - e' i : W) : MvPowerSeries (Fin m) Q) ∈ (Submodule.span Q (e' '' {j | j < i})).map W.subtype :=
      ⟨_, this, rfl⟩
    rw [← himg e'] at h'; exact h'
  · rw [himg f, himg e']; unfold spanInitialSegment at h3; rw [h3 i]
  · have := h4 c i
    simpa [Submodule.coe_sum, Submodule.coe_smul] using this

end

section
variable {m : ℕ} {L Q : Type u} [CommRing L] [NormedField Q] [IsUltrametricDist Q]
  {ex : L →+* MvPowerSeries (Fin m) Q} (hr : ∀ h, Desingularization.NonarchimedeanAnalysis.IsRestricted (ex h))
  {M : ℕ} (hfam : Fin M → L)
  (hsph : Desingularization.AbsorbingWords.SphericallyComplete Q) (honto : ∀ r : ℝ, 0 ≤ r → ∃ x : Q, ‖x‖ = r)

structure NormalizedFlagBasis (ex : L →+* MvPowerSeries (Fin m) Q) (hfam : Fin M → L) where
  F : Fin M → MvPowerSeries (Fin m) Q
  lam : Fin M → Q
  span_eq : Submodule.span Q (Set.range F) = Submodule.span Q (Set.range fun a => ex (hfam a))
  flag : ∀ i, F i - ex (hfam i) ∈ Submodule.span Q ((fun a => ex (hfam a)) '' {j | j < i})
  fl_eq : ∀ i, Submodule.span Q (F '' {j | j < i}) = Submodule.span Q ((fun a => ex (hfam a)) '' {j | j < i})
  bdd : ∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (F i)
  orth : ∀ (c : Fin M → Q) (i : Fin M), ‖c i‖ * Desingularization.NonarchimedeanAnalysis.supNorm (F i) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ j, c j • F j)
  lam_norm : ∀ i, ‖lam i‖ = (Desingularization.NonarchimedeanAnalysis.supNorm (F i))⁻¹

include hsph honto hr in
theorem nonempty_normalizedFlagBasis : Nonempty (NormalizedFlagBasis ex hfam) := by
  obtain ⟨F, h1, h2, h3, h4, h5⟩ := exists_orthogonal_flag_basis_of_hasBoundedCoeffs hsph (fun a => ex (hfam a))
    (fun a => hasBoundedCoeffs_of_isRestricted (hr _))
  have hl : ∀ i, ∃ x : Q, ‖x‖ = (Desingularization.NonarchimedeanAnalysis.supNorm (F i))⁻¹ := fun i => honto _ (inv_nonneg.2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _))
  choose lam hlam using hl
  exact ⟨⟨F, lam, h1, h2, h3, h4, h5, hlam⟩⟩

variable {hfam} (Fb : NormalizedFlagBasis ex hfam)

noncomputable def NormalizedFlagBasis.normalizedElem (i : Fin M) : MvPowerSeries (Fin m) Q := Fb.lam i • Fb.F i

noncomputable def NormalizedFlagBasis.reducedMember (i : Fin M) : ResidueMvPolynomial m Q := reduction (Fb.normalizedElem i)

include hr in
lemma isFiniteCombination_and_isRestricted_of_mem_span {f : MvPowerSeries (Fin m) Q}
    (hf : f ∈ Submodule.span Q (Set.range fun a => ex (hfam a))) : IsFiniteCombination ex f ∧ Desingularization.NonarchimedeanAnalysis.IsRestricted f := by
  have : f ∈ Submodule.span Q ((fun a => ex (hfam a)) '' Set.univ) := by rwa [Set.image_univ]
  obtain ⟨c, -, rfl⟩ := exists_sum_smul_eq_of_mem_span_image _ _ this
  exact ⟨⟨M, c, hfam, rfl⟩, isRestricted_sum_smul hr c hfam⟩

include hr in
lemma NormalizedFlagBasis.elem_isFiniteCombination_and_isRestricted (i : Fin M) : IsFiniteCombination ex (Fb.F i) ∧ Desingularization.NonarchimedeanAnalysis.IsRestricted (Fb.F i) :=
  isFiniteCombination_and_isRestricted_of_mem_span hr (by rw [← Fb.span_eq]; exact Submodule.subset_span ⟨i, rfl⟩)

include hr in
lemma NormalizedFlagBasis.normalized_isFiniteCombination_and_mem (i : Fin M) : IsFiniteCombination ex (Fb.normalizedElem i) ∧ Fb.normalizedElem i ∈ integralRestrictedSeries (Fin m) Q := by
  refine ⟨(Fb.elem_isFiniteCombination_and_isRestricted hr i).1.smul hr _, mem_integralRestrictedSeries_of_supNorm_le_one (isRestricted_smul _ (Fb.elem_isFiniteCombination_and_isRestricted hr i).2) ?_⟩
  rw [NormalizedFlagBasis.normalizedElem, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_smul _ (Fb.bdd i), Fb.lam_norm]
  by_cases h0 : Desingularization.NonarchimedeanAnalysis.supNorm (Fb.F i) = 0
  · rw [h0]; simp
  · rw [inv_mul_cancel₀ h0]

include hr in
lemma NormalizedFlagBasis.supNorm_normalized_eq_one {i : Fin M} (h0 : Fb.F i ≠ 0) : Desingularization.NonarchimedeanAnalysis.supNorm (Fb.normalizedElem i) = 1 := by
  rw [NormalizedFlagBasis.normalizedElem, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_smul _ (Fb.bdd i), Fb.lam_norm, inv_mul_cancel₀ ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_pos (Fb.bdd i) h0).ne')]

include hr in
theorem NormalizedFlagBasis.reduction_mem_span_reducedMember (S : Set (Fin M)) {f : MvPowerSeries (Fin m) Q}
    (hf : f ∈ Submodule.span Q (Fb.F '' S)) (h1 : Desingularization.NonarchimedeanAnalysis.supNorm f ≤ 1) :
    reduction f ∈ Submodule.span (Desingularization.NonarchimedeanAnalysis.NormResidueField Q) (Fb.reducedMember '' S) := by
  obtain ⟨c, hc, rfl⟩ := exists_sum_smul_eq_of_mem_span_image Fb.F S hf
  have hterm : ∀ j, c j • Fb.F j ∈ integralRestrictedSeries (Fin m) Q ∧
      reduction (c j • Fb.F j) ∈ Submodule.span (Desingularization.NonarchimedeanAnalysis.NormResidueField Q) (Fb.reducedMember '' S) := by
    intro j
    by_cases hF : Fb.F j = 0
    · rw [hF, smul_zero, reduction_zero]; exact ⟨(integralRestrictedSeries _ Q).zero_mem, Submodule.zero_mem _⟩
    have hpos := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_pos (Fb.bdd j) hF
    have hlam : Fb.lam j ≠ 0 := by
      intro h; have := Fb.lam_norm j; rw [h, norm_zero] at this
      exact (inv_pos.2 hpos).ne' this.symm
    have he : c j • Fb.F j = (c j * (Fb.lam j)⁻¹) • Fb.normalizedElem j := by
      rw [NormalizedFlagBasis.normalizedElem, smul_smul, mul_assoc, inv_mul_cancel₀ hlam, mul_one]
    have hn : ‖c j * (Fb.lam j)⁻¹‖ ≤ 1 := by
      rw [norm_mul, norm_inv, Fb.lam_norm, inv_inv]; exact (Fb.orth c j).trans h1
    rw [he]
    refine ⟨smul_mem_integralRestrictedSeries hn (Fb.normalized_isFiniteCombination_and_mem hr j).2, ?_⟩
    rw [reduction_smul hn (Fb.normalized_isFiniteCombination_and_mem hr j).2, MvPolynomial.C_mul']
    by_cases hj : j ∈ S
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)
    · rw [hc j hj, zero_mul, residueOrZero_zero, zero_smul]; exact Submodule.zero_mem _
  rw [reduction_sum _ _ fun j _ => (hterm j).1]
  exact Submodule.sum_mem _ fun j _ => (hterm j).2

include hr in
theorem NormalizedFlagBasis.adjoin_reducedMember_eq_top (hXs : ∀ l, (X l : MvPowerSeries (Fin m) Q) ∈
      Submodule.span Q (Set.range fun a => ex (hfam a))) :
    Algebra.adjoin (Desingularization.NonarchimedeanAnalysis.NormResidueField Q) (Set.range Fb.reducedMember) = ⊤ := by
  rw [eq_top_iff, ← MvPolynomial.adjoin_range_X, Algebra.adjoin_le_iff]
  rintro _ ⟨l, rfl⟩
  have h1 : (X l : MvPowerSeries (Fin m) Q) ∈ Submodule.span Q (Fb.F '' Set.univ) := by
    rw [Set.image_univ, Fb.span_eq]; exact hXs l
  have h2 := Fb.reduction_mem_span_reducedMember hr Set.univ h1 (by rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_X])
  rw [reduction_X, Set.image_univ] at h2
  exact Algebra.span_le_adjoin (Desingularization.NonarchimedeanAnalysis.NormResidueField Q) _ h2

end

end Desingularization.LogResolution.DeckTransformations.IntegralRestrictedSeries

end NormalizedFlagBasis
