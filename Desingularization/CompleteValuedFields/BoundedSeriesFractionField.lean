module

public import Desingularization.CompleteValuedFields.UnitBallConvex
public import Mathlib.Analysis.Normed.Field.Instances
public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.RingTheory.Valuation.ExtendToLocalization

@[expose] public section

section PolydiscSeriesIntersection

open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.NonarchimedeanAnalysis.BoundedSeriesField

theorem iInter_polydiscSeries_nonempty_of_antitone (j : ℕ) (P : Type u) [NormedField P] [IsUltrametricDist P]
    (hsph : Desingularization.AbsorbingWords.SphericallyComplete P) (S : ℕ → Set (Polydisc.PolydiscSeries j P))
    (hS : ∀ n, (S n).Nonempty ∧ S (n + 1) ⊆ S n) (hint : ∀ n, ∀ f ∈ S n, Polydisc.HasIntegralCoeffs f)
    (hcvx : ∀ n, ∀ f ∈ S n, ∀ g ∈ S n, ∀ h ∈ S n, ∀ c : P, ‖c‖ ≤ 1 → f + c • (g - h) ∈ S n)
    (hcl : ∀ n (f : Polydisc.PolydiscSeries j P), (∀ T : Finset (Fin j →₀ ℕ), ∃ g ∈ S n, ∀ I ∈ T,
      coeff I g = coeff I f) → f ∈ S n) : (⋂ n, S n).Nonempty := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat (Fin j →₀ ℕ)
  let Sc : ℕ → (ℕ → P) → ℕ → Set (Polydisc.PolydiscSeries j P) := fun N c n =>
    {f | f ∈ S n ∧ ∀ i < N, coeff (e i) f = c i}
  have step : ∀ N (c : ℕ → P), (∀ n, (Sc N c n).Nonempty) →
      ∃ x : P, ∀ n, ∃ f ∈ Sc N c n, coeff (e N) f = x := by
    intro N c hgood
    let Y : ℕ → Set P := fun n => (fun f => coeff (e N) f) '' Sc N c n
    obtain ⟨x, hx⟩ := iInter_nonempty_of_antitone_isUnitBallConvex hsph Y (fun n => (hgood n).image _)
      (fun n => Set.image_mono fun f hf => ⟨(hS n).2 hf.1, hf.2⟩)
      (fun n => by
        rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩ _ ⟨h, hh, rfl⟩ c' hc'
        refine ⟨f + c' • (g - h), ⟨hcvx n f hf.1 g hg.1 h hh.1 c' hc', fun i hi => ?_⟩, ?_⟩
        · simp only [map_add, coeff_smul, map_sub, hf.2 i hi, hg.2 i hi, hh.2 i hi, sub_self,
            mul_zero, add_zero]
        · simp only [map_add, coeff_smul, map_sub])
      (fun n => by rintro _ ⟨f, hf, rfl⟩; exact hint n f hf.1 _)
    exact ⟨x, fun n => Set.mem_iInter.1 hx n⟩
  choose! nxt hnxt using step
  let cs : ℕ → ℕ → P := fun N => Nat.rec (fun _ => (0 : P))
    (fun N c => Function.update c N (nxt N c)) N
  have cs_succ : ∀ N, cs (N + 1) = Function.update (cs N) N (nxt N (cs N)) := fun N => rfl
  have cs_agree : ∀ N i, i < N → ∀ M, N ≤ M → cs M i = cs N i := by
    intro N i hi M hM
    induction M, hM using Nat.le_induction with
    | base => rfl
    | succ M hStartLe ih => rw [cs_succ, Function.update_of_ne (by omega), ih]
  have good : ∀ N n, (Sc N (cs N) n).Nonempty := by
    intro N
    induction N with
    | zero =>
      intro n
      obtain ⟨f, hf⟩ := (hS n).1
      exact ⟨f, hf, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
    | succ N ih =>
      intro n
      obtain ⟨f, hf, hfx⟩ := hnxt N (cs N) ih n
      refine ⟨f, hf.1, fun i hi => ?_⟩
      rw [cs_succ]
      rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with h | rfl
      · rw [Function.update_of_ne h.ne, hf.2 i h]
      · rw [Function.update_self, hfx]
  let cf : ℕ → P := fun i => cs (i + 1) i
  have hcf : ∀ N i, i < N → cf i = cs N i :=
    fun N i hi => (cs_agree (i + 1) i (by omega) N hi).symm
  have goodf : ∀ N n, ∃ f ∈ S n, ∀ i < N, coeff (e i) f = cf i := fun N n => by
    obtain ⟨f, hf, hf2⟩ := good N n
    exact ⟨f, hf, fun i hi => by rw [hf2 i hi, hcf N i hi]⟩
  let F : Polydisc.PolydiscSeries j P := fun I => cf (Function.surjInv he I)
  have hF : ∀ I, coeff I F = cf (Function.surjInv he I) := fun I => rfl
  refine ⟨F, Set.mem_iInter.2 fun n => hcl n F fun T => ?_⟩
  obtain ⟨g, hg, hg2⟩ := goodf (T.sup (Function.surjInv he) + 1) n
  refine ⟨g, hg, fun I hI => ?_⟩
  have hle : Function.surjInv he I ≤ T.sup (Function.surjInv he) := Finset.le_sup hI
  have := hg2 (Function.surjInv he I) (by omega)
  rw [Function.surjInv_eq he] at this
  rw [this, hF]

end Desingularization.NonarchimedeanAnalysis.BoundedSeriesField

end PolydiscSeriesIntersection

open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.NonarchimedeanAnalysis.BoundedSeriesField
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable (j : ℕ) (P : Type u) [NormedField P] [IsUltrametricDist P]

instance instNoZeroDivisorsBoundedSeries : NoZeroDivisors (boundedSeries (Fin j) P) where
  eq_zero_or_eq_zero_of_mul_eq_zero {f g} h := by
    have := congrArg (fun x : boundedSeries (Fin j) P => supNorm (x : Polydisc.PolydiscSeries j P)) h
    simp only [Subalgebra.coe_mul, ZeroMemClass.coe_zero, supNorm_zero] at this
    rw [supNorm_mul f.2 g.2] at this
    rcases mul_eq_zero.1 this with h1 | h1
    · exact Or.inl (Subtype.ext (eq_zero_of_supNorm_eq_zero f.2 h1))
    · exact Or.inr (Subtype.ext (eq_zero_of_supNorm_eq_zero g.2 h1))

instance instIsDomainBoundedSeries : IsDomain (boundedSeries (Fin j) P) := NoZeroDivisors.to_isDomain _

noncomputable def supNormNonneg (f : boundedSeries (Fin j) P) : ℝ≥0 := ⟨supNorm (f : Polydisc.PolydiscSeries j P), supNorm_nonneg _⟩

lemma coe_supNormNonneg (f : boundedSeries (Fin j) P) : (supNormNonneg j P f : ℝ) = supNorm (f : Polydisc.PolydiscSeries j P) := rfl

noncomputable def supNormValuation : Valuation (boundedSeries (Fin j) P) ℝ≥0 where
  toFun := supNormNonneg j P
  map_zero' := NNReal.eq (by rw [coe_supNormNonneg]; simp [supNorm_zero])
  map_one' := NNReal.eq (by rw [coe_supNormNonneg]; simp [supNorm_one])
  map_mul' f g := NNReal.eq (by
    rw [NNReal.coe_mul, coe_supNormNonneg, coe_supNormNonneg, coe_supNormNonneg, Subalgebra.coe_mul]; exact supNorm_mul f.2 g.2)
  map_add_le_max' f g := by
    show supNormNonneg j P (f + g) ≤ max (supNormNonneg j P f) (supNormNonneg j P g)
    rw [← NNReal.coe_le_coe, NNReal.coe_max, coe_supNormNonneg, coe_supNormNonneg, coe_supNormNonneg]
    exact supNorm_add_le f.2 g.2

lemma supNormValuation_apply (f : boundedSeries (Fin j) P) : (supNormValuation j P f : ℝ) = supNorm (f : Polydisc.PolydiscSeries j P) := rfl

lemma nonZeroDivisors_le_supNormValuation_supp_primeCompl : nonZeroDivisors (boundedSeries (Fin j) P) ≤ (supNormValuation j P).supp.primeCompl := by
  intro f hf
  rw [Ideal.mem_primeCompl_iff, Valuation.mem_supp_iff]
  intro h0
  have hf0 : f ≠ 0 := nonZeroDivisors.ne_zero hf
  apply hf0
  apply Subtype.ext
  apply eq_zero_of_supNorm_eq_zero f.2
  have := congrArg (fun x : ℝ≥0 => (x : ℝ)) h0
  simpa [supNormValuation_apply] using this

abbrev BoundedSeriesFractionField := FractionRing (boundedSeries (Fin j) P)

noncomputable def fractionFieldValuation : Valuation (BoundedSeriesFractionField j P) ℝ≥0 :=
  (supNormValuation j P).extendToLocalization (nonZeroDivisors_le_supNormValuation_supp_primeCompl j P) (BoundedSeriesFractionField j P)

lemma fractionFieldValuation_algebraMap (f : boundedSeries (Fin j) P) :
    fractionFieldValuation j P (algebraMap (boundedSeries (Fin j) P) (BoundedSeriesFractionField j P) f) = supNormValuation j P f :=
  Valuation.extendToLocalization_apply_map_apply _ _ _ _

noncomputable def fractionFieldAbs : AbsoluteValue (BoundedSeriesFractionField j P) ℝ where
  toFun x := (fractionFieldValuation j P x : ℝ)
  map_mul' x y := by simp [map_mul]
  nonneg' x := NNReal.coe_nonneg _
  eq_zero' x := by simp
  add_le' x y := by
    have := (fractionFieldValuation j P).map_add x y
    rw [← NNReal.coe_le_coe, NNReal.coe_max] at this
    exact this.trans (max_le_add_of_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _))

noncomputable instance instNormedFieldBoundedSeriesFractionField : NormedField (BoundedSeriesFractionField j P) := (fractionFieldAbs j P).toNormedField

lemma norm_eq_fractionFieldValuation (x : BoundedSeriesFractionField j P) : ‖x‖ = (fractionFieldValuation j P x : ℝ) := rfl

instance instIsUltrametricDistBoundedSeriesFractionField : IsUltrametricDist (BoundedSeriesFractionField j P) :=
  IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm fun x y => by
    rw [norm_eq_fractionFieldValuation, norm_eq_fractionFieldValuation, norm_eq_fractionFieldValuation, ← NNReal.coe_max, NNReal.coe_le_coe]
    exact (fractionFieldValuation j P).map_add x y

abbrev CompletedBoundedSeriesField := UniformSpace.Completion (BoundedSeriesFractionField j P)

instance instIsUltrametricDistCompletedBoundedSeriesField : IsUltrametricDist (CompletedBoundedSeriesField j P) :=
  IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm fun x y => by
    induction x, y using UniformSpace.Completion.induction_on₂ with
    | hp => exact isClosed_le (by fun_prop) (by fun_prop)
    | ih a b =>
      rw [← UniformSpace.Completion.coe_add, UniformSpace.Completion.norm_coe,
        UniformSpace.Completion.norm_coe, UniformSpace.Completion.norm_coe]
      exact IsUltrametricDist.norm_add_le_max a b

noncomputable def boundedSeriesToCompletion : boundedSeries (Fin j) P →+* CompletedBoundedSeriesField j P :=
  (UniformSpace.Completion.coeRingHom).comp (algebraMap (boundedSeries (Fin j) P) (BoundedSeriesFractionField j P))

lemma boundedSeriesToCompletion_apply (f : boundedSeries (Fin j) P) :
    boundedSeriesToCompletion j P f = ((algebraMap (boundedSeries (Fin j) P) (BoundedSeriesFractionField j P) f : BoundedSeriesFractionField j P) : CompletedBoundedSeriesField j P) := rfl

lemma norm_boundedSeriesToCompletion (f : boundedSeries (Fin j) P) : ‖boundedSeriesToCompletion j P f‖ = supNorm (f : Polydisc.PolydiscSeries j P) := by
  rw [boundedSeriesToCompletion_apply, UniformSpace.Completion.norm_coe, norm_eq_fractionFieldValuation, fractionFieldValuation_algebraMap, supNormValuation_apply]

lemma exists_norm_sub_div_boundedSeriesToCompletion_lt (x : CompletedBoundedSeriesField j P) (ε : ℝ) (hε : 0 < ε) :
    ∃ a b : boundedSeries (Fin j) P, ‖x - boundedSeriesToCompletion j P a / boundedSeriesToCompletion j P b‖ < ε := by
  obtain ⟨y, hy⟩ := (Metric.denseRange_iff.1 (UniformSpace.Completion.denseRange_coe
    (α := BoundedSeriesFractionField j P))) x ε hε
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := boundedSeries (Fin j) P) y
  refine ⟨a, b, ?_⟩
  have e : ((algebraMap (boundedSeries (Fin j) P) (BoundedSeriesFractionField j P) a / algebraMap (boundedSeries (Fin j) P) (BoundedSeriesFractionField j P) b :
      BoundedSeriesFractionField j P) : CompletedBoundedSeriesField j P) = boundedSeriesToCompletion j P a / boundedSeriesToCompletion j P b :=
    map_div₀ (UniformSpace.Completion.coeRingHom (α := BoundedSeriesFractionField j P)) _ _
  rw [← e, ← dist_eq_norm]
  exact hy

end

end Desingularization.NonarchimedeanAnalysis.BoundedSeriesField
