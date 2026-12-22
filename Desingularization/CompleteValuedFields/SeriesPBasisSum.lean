module

public import Desingularization.CompleteValuedFields.SupNormEvalTsum
public import Mathlib.Analysis.Normed.Field.Instances
public import Mathlib.Analysis.Normed.Module.Completion
public import Mathlib.Data.Finsupp.Encodable
public import Mathlib.RingTheory.Valuation.ExtendToLocalization
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.RingTheory.MvPolynomial.Expand

@[expose] public section

section UnitBallConvex

open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.NonarchimedeanAnalysis.BoundedSeriesField

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma norm_sub_le_max (a b : P) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (by rw [norm_neg])

def IsUnitBallConvex (Y : Set P) : Prop := ∀ y ∈ Y, ∀ y' ∈ Y, ∀ y'' ∈ Y, ∀ c : P, ‖c‖ ≤ 1 → y + c * (y' - y'') ∈ Y

variable {Y : Set P} {y₀ : P}

noncomputable def radiusAround (Y : Set P) (y₀ : P) : ℝ := ⨆ y : Y, ‖(y : P) - y₀‖

lemma norm_sub_le_radiusAround (hb : ∀ y ∈ Y, ‖y - y₀‖ ≤ 1) {y : P} (hy : y ∈ Y) : ‖y - y₀‖ ≤ radiusAround Y y₀ :=
  le_ciSup (f := fun y : Y => ‖(y : P) - y₀‖) ⟨1, by rintro _ ⟨z, rfl⟩; exact hb z z.2⟩ ⟨y, hy⟩

lemma mem_of_norm_sub_lt_radiusAround (hY : IsUnitBallConvex Y) (hy₀ : y₀ ∈ Y) {z : P} (hz : ‖z - y₀‖ < radiusAround Y y₀) : z ∈ Y := by
  have hne : Nonempty Y := ⟨⟨y₀, hy₀⟩⟩
  obtain ⟨⟨y, hy⟩, hlt⟩ := exists_lt_of_lt_ciSup (f := fun y : Y => ‖(y : P) - y₀‖) hz
  have hd : y - y₀ ≠ 0 := fun h => by
    simp only at hlt
    rw [h, norm_zero] at hlt
    exact absurd hlt (not_lt.2 (norm_nonneg _))
  have := hY y₀ hy₀ y hy y₀ hy₀ ((z - y₀) / (y - y₀)) (by
    rw [norm_div]; exact (div_le_one (norm_pos_iff.2 hd)).2 hlt.le)
  rwa [div_mul_cancel₀ _ hd, add_sub_cancel] at this

lemma mem_of_norm_sub_le_radiusAround (hY : IsUnitBallConvex Y) (hy₀ : y₀ ∈ Y) {y₁ : P} (hy₁ : y₁ ∈ Y)
    (h₁ : ‖y₁ - y₀‖ = radiusAround Y y₀) {z : P} (hz : ‖z - y₀‖ ≤ radiusAround Y y₀) : z ∈ Y := by
  by_cases hd : y₁ - y₀ = 0
  · rw [hd, norm_zero] at h₁
    rw [← h₁] at hz
    have : z = y₀ := sub_eq_zero.1 (norm_le_zero_iff.1 hz)
    rw [this]; exact hy₀
  · have := hY y₀ hy₀ y₁ hy₁ y₀ hy₀ ((z - y₀) / (y₁ - y₀)) (by
      rw [norm_div, h₁]
      rcases (radiusAround_nonneg hz).lt_or_eq with h | h
      · exact (div_le_one h).2 hz
      · rw [← h]; simp)
    rwa [div_mul_cancel₀ _ hd, add_sub_cancel] at this
where radiusAround_nonneg {z : P} (hz : ‖z - y₀‖ ≤ radiusAround Y y₀) : 0 ≤ radiusAround Y y₀ := (norm_nonneg _).trans hz

theorem iInter_nonempty_of_antitone_isUnitBallConvex (hsph : Desingularization.AbsorbingWords.SphericallyComplete P) (Y : ℕ → Set P) (hne : ∀ n, (Y n).Nonempty)
    (hdec : ∀ n, Y (n + 1) ⊆ Y n) (hcvx : ∀ n, IsUnitBallConvex (Y n)) (hb : ∀ n, ∀ y ∈ Y n, ‖y‖ ≤ 1) :
    (⋂ n, Y n).Nonempty := by
  have hanti : ∀ n m, n ≤ m → Y m ⊆ Y n := fun n m h => by
    induction h with
    | refl => exact le_rfl
    | step _ ih => exact (hdec _).trans ih
  choose y hy using hne
  set r : ℕ → ℝ := fun n => radiusAround (Y n) (y n) with hr
  have hb' : ∀ n, ∀ z ∈ Y n, ‖z - y n‖ ≤ 1 := fun n z hz =>
    (norm_sub_le_max z (y n)).trans (max_le (hb n z hz) (hb n _ (hy n)))
  have hle : ∀ n, ∀ z ∈ Y n, ‖z - y n‖ ≤ r n := fun n z hz => norm_sub_le_radiusAround (hb' n) hz
  have hmono : ∀ n m, n ≤ m → r m ≤ r n := fun n m h => by
    have : Nonempty (Y m) := ⟨⟨y m, hy m⟩⟩
    apply ciSup_le
    rintro ⟨z, hz⟩
    have e : z - y m = (z - y n) - (y m - y n) := by ring
    rw [e]
    exact (norm_sub_le_max _ _).trans
      (max_le (hle n z (hanti n m h hz)) (hle n _ (hanti n m h (hy m))))
  by_cases hB : ∀ n, (∃ y₁ ∈ Y n, ‖y₁ - y n‖ = r n) ∨ ∃ m, n ≤ m ∧ r m < r n
  · obtain ⟨z, hz⟩ := hsph (Set.range fun n => (y n, r n)) (Set.range_nonempty _) (by
      rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩
      refine ⟨y (max n m), ?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_eq_norm]
        exact hle n _ (hanti n _ (le_max_left n m) (hy _))
      · rw [Metric.mem_closedBall, dist_eq_norm]
        exact hle m _ (hanti m _ (le_max_right n m) (hy _)))
    have hzb : ∀ n, ‖z - y n‖ ≤ r n := fun n => by
      have := Set.mem_iInter₂.1 hz _ ⟨n, rfl⟩
      rwa [Metric.mem_closedBall, dist_eq_norm] at this
    refine ⟨z, Set.mem_iInter.2 fun n => ?_⟩
    rcases hB n with ⟨y₁, hy₁, h₁⟩ | ⟨m, hnm, hlt⟩
    · exact mem_of_norm_sub_le_radiusAround (hcvx n) (hy n) hy₁ h₁ (hzb n)
    · by_cases hatt : ‖y m - y n‖ = r n
      · exact mem_of_norm_sub_le_radiusAround (hcvx n) (hy n) (hanti n m hnm (hy m)) hatt (hzb n)
      · apply mem_of_norm_sub_lt_radiusAround (hcvx n) (hy n)
        have e : z - y n = (z - y m) + (y m - y n) := by ring
        rw [e]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ((hzb m).trans_lt hlt)
          (lt_of_le_of_ne (hle n _ (hanti n m hnm (hy m))) hatt))
  · push Not at hB
    obtain ⟨n, hnatt, hnst⟩ := hB
    refine ⟨y n, Set.mem_iInter.2 fun m => ?_⟩
    rcases le_total m n with h | h
    · exact hanti m n h (hy n)
    · have hrm : r m = r n := le_antisymm (hmono n m h) (hnst m h)
      apply mem_of_norm_sub_lt_radiusAround (hcvx m) (hy m)
      rw [← norm_neg, neg_sub]
      change ‖y m - y n‖ < r m
      rw [hrm]
      exact lt_of_le_of_ne (hle n _ (hanti n m h (hy m))) (hnatt _ (hanti n m h (hy m)))

end

end Desingularization.NonarchimedeanAnalysis.BoundedSeriesField

end UnitBallConvex

section BoundedSeriesFractionField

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

end BoundedSeriesFractionField

section CoeffPowExpand

open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.NonarchimedeanAnalysis.BoundedSeriesField
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] {p : ℕ} [Fact p.Prime] [CharP P p]

lemma mvPolynomial_coeff_expand_of_not_dvd (t : MvPolynomial (Fin j) P) (K : Fin j →₀ ℕ)
    (hK : ∀ L : Fin j →₀ ℕ, K ≠ p • L) : (MvPolynomial.expand p t).coeff K = 0 := by
  classical
  induction t using MvPolynomial.induction_on' with
  | monomial d r =>
    rw [MvPolynomial.expand_monomial, MvPolynomial.coeff_monomial, if_neg (Ne.symm (hK d))]
  | add a b ha hb => rw [map_add, MvPolynomial.coeff_add, ha, hb, add_zero]

lemma mvPolynomial_coeff_pow_smul (t : MvPolynomial (Fin j) P) (L : Fin j →₀ ℕ) :
    (t ^ p).coeff (p • L) = t.coeff L ^ p := by
  have : ExpChar P p := ExpChar.prime (Fact.out)
  rw [← MvPolynomial.map_frobenius_expand p, MvPolynomial.coeff_map,
    MvPolynomial.coeff_expand_smul p (Fact.out : p.Prime).ne_zero, frobenius_def]

lemma mvPolynomial_coeff_pow_of_not_dvd (t : MvPolynomial (Fin j) P) (K : Fin j →₀ ℕ)
    (hK : ∀ L : Fin j →₀ ℕ, K ≠ p • L) : (t ^ p).coeff K = 0 := by
  have : ExpChar P p := ExpChar.prime (Fact.out)
  rw [← MvPolynomial.map_frobenius_expand p, MvPolynomial.coeff_map,
    mvPolynomial_coeff_expand_of_not_dvd t K hK, map_zero]

lemma coeff_pow_truncBox (g : Polydisc.PolydiscSeries j P) (K : Fin j →₀ ℕ) (N : ℕ) (hN : K.degree ≤ N) :
    coeff K (g ^ p) = coeff K (((truncBox N g : MvPolynomial (Fin j) P) : Polydisc.PolydiscSeries j P) ^ p) := by
  have hp := (Fact.out : p.Prime)
  have : CharP (Polydisc.PolydiscSeries j P) p := charP_of_injective_algebraMap (fun a b h => by
    have := congrArg constantCoeff h
    rwa [algebraMap_mvPowerSeries_eq_C, algebraMap_mvPowerSeries_eq_C, constantCoeff_C, constantCoeff_C] at this) p
  have : g = ((truncBox N g : MvPolynomial (Fin j) P) : Polydisc.PolydiscSeries j P) + (g - truncBox N g) := by ring
  conv_lhs => rw [this]
  rw [add_pow_char, map_add]
  have hs : HasOrderAtLeast (N + 1) ((g - truncBox N g : Polydisc.PolydiscSeries j P) ^ p) :=
    fun J hJ => (hasOrderAtLeast_sub_truncBox N g).pow p J (by nlinarith [hp.one_lt])
  rw [hs K (by omega), add_zero]

lemma coeff_pow_smul (g : Polydisc.PolydiscSeries j P) (L : Fin j →₀ ℕ) :
    coeff (p • L) (g ^ p) = coeff L g ^ p := by
  rw [coeff_pow_truncBox g (p • L) (p • L).degree le_rfl, ← MvPolynomial.coe_pow,
    MvPolynomial.coeff_coe, mvPolynomial_coeff_pow_smul, ← MvPolynomial.coeff_coe (truncBox _ g), coeff_truncBox,
    if_pos]
  apply le_boxExponent_of_degree_le
  rw [map_nsmul, smul_eq_mul]
  exact Nat.le_mul_of_pos_left _ (Fact.out : p.Prime).pos

lemma coeff_pow_of_not_dvd (g : Polydisc.PolydiscSeries j P) (K : Fin j →₀ ℕ) (hK : ∀ L : Fin j →₀ ℕ, K ≠ p • L) :
    coeff K (g ^ p) = 0 := by
  rw [coeff_pow_truncBox g K K.degree le_rfl, ← MvPolynomial.coe_pow, MvPolynomial.coeff_coe,
    mvPolynomial_coeff_pow_of_not_dvd _ K hK]

end

end Desingularization.NonarchimedeanAnalysis.BoundedSeriesField

end CoeffPowExpand

section SeriesPBasisSum

open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.NonarchimedeanAnalysis.BoundedSeriesField
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] {p : ℕ} [Fact p.Prime]
  [CharP P p]

noncomputable def exponentFinsupp (I : Fin j → Fin p) : Fin j →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun m => (I m : ℕ)

lemma exponentFinsupp_apply (I : Fin j → Fin p) (m : Fin j) : exponentFinsupp I m = I m := by
  simp [exponentFinsupp]

lemma exponentFinsupp_eq_sum (I : Fin j → Fin p) : exponentFinsupp I = ∑ m, Finsupp.single m (I m : ℕ) := by
  ext m
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single m (fun b _ hb => by
    rw [Finsupp.single_apply, if_neg hb]) (by simp), Finsupp.single_eq_same, exponentFinsupp_apply]

noncomputable def monomialX (I : Fin j → Fin p) : Polydisc.PolydiscSeries j P := ∏ m, X m ^ (I m : ℕ)

lemma monomialX_eq (I : Fin j → Fin p) : (monomialX I : Polydisc.PolydiscSeries j P) = monomial (exponentFinsupp I) 1 := by
  rw [monomialX]
  simp_rw [X_pow_eq]
  rw [prod_monomial, Finset.prod_const_one, ← exponentFinsupp_eq_sum]

noncomputable def seriesPBasisSum (a : (Fin j → Fin p) → Polydisc.PolydiscSeries j P) : Polydisc.PolydiscSeries j P := ∑ I, monomialX I * a I ^ p

lemma exponentFinsupp_sub_ne_smul_of_ne {I J : Fin j → Fin p} (h : I ≠ J) (L L' : Fin j →₀ ℕ)
    (hle : exponentFinsupp I ≤ exponentFinsupp J + p • L) : exponentFinsupp J + p • L - exponentFinsupp I ≠ p • L' := by
  intro heq
  obtain ⟨m, hm⟩ := Function.ne_iff.1 h
  have h1 := congrArg (fun K : Fin j →₀ ℕ => K m) heq
  have h2 : exponentFinsupp I m ≤ exponentFinsupp J m + p * L m := by
    have := hle m; simpa using this
  simp only [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.coe_add, Pi.add_apply, Finsupp.smul_apply,
    smul_eq_mul] at h1
  rw [exponentFinsupp_apply, exponentFinsupp_apply] at h1 h2
  have h3 : (J m : ℕ) + p * L m = I m + p * L' m := by omega
  have h4 := congrArg (· % p) h3
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (J m).isLt,
    Nat.mod_eq_of_lt (I m).isLt] at h4
  exact hm (Fin.ext h4.symm)

lemma coeff_seriesPBasisSum (a : (Fin j → Fin p) → Polydisc.PolydiscSeries j P) (J : Fin j → Fin p) (L : Fin j →₀ ℕ) :
    coeff (exponentFinsupp J + p • L) (seriesPBasisSum a) = coeff L (a J) ^ p := by
  rw [seriesPBasisSum, map_sum, Finset.sum_eq_single J]
  · rw [monomialX_eq, coeff_monomial_mul, if_pos le_self_add, one_mul, add_tsub_cancel_left,
      coeff_pow_smul]
  · intro I _ hNe
    rw [monomialX_eq, coeff_monomial_mul]
    split_ifs with hle
    · rw [one_mul]; exact coeff_pow_of_not_dvd _ _ (exponentFinsupp_sub_ne_smul_of_ne hNe L · hle)
    · rfl
  · intro h; exact absurd (Finset.mem_univ J) h

lemma exists_eq_exponentFinsupp_add_smul (K : Fin j →₀ ℕ) : ∃ (J : Fin j → Fin p) (L : Fin j →₀ ℕ), K = exponentFinsupp J + p • L := by
  have hp := (Fact.out : p.Prime).pos
  refine ⟨fun m => ⟨K m % p, Nat.mod_lt _ hp⟩, Finsupp.equivFunOnFinite.symm fun m => K m / p, ?_⟩
  ext m
  simp [exponentFinsupp_apply, Nat.mod_add_div]

lemma hasBoundedCoeffs_seriesPBasisSum {a : (Fin j → Fin p) → Polydisc.PolydiscSeries j P} (ha : ∀ I, HasBoundedCoeffs (a I)) : HasBoundedCoeffs (seriesPBasisSum a) :=
  hasBoundedCoeffs_sum _ _ fun I _ => hasBoundedCoeffs_mul (by rw [monomialX_eq]; exact ⟨1, fun K => by
    rw [coeff_monomial]; split_ifs <;> simp⟩) (hasBoundedCoeffs_pow (ha I) p)

theorem supNorm_pow_le_seriesPBasisSum {a : (Fin j → Fin p) → Polydisc.PolydiscSeries j P} (ha : ∀ I, HasBoundedCoeffs (a I))
    (J : Fin j → Fin p) : supNorm (a J) ^ p ≤ supNorm (seriesPBasisSum a) := by
  rw [← supNorm_pow (ha J)]
  refine supNorm_le (supNorm_nonneg _) fun K => ?_
  by_cases hK : ∃ L, K = p • L
  · obtain ⟨L, rfl⟩ := hK
    rw [coeff_pow_smul, ← coeff_seriesPBasisSum a J L]
    exact norm_coeff_le_supNorm (hasBoundedCoeffs_seriesPBasisSum ha) _
  · push Not at hK
    rw [coeff_pow_of_not_dvd _ _ hK, norm_zero]; exact supNorm_nonneg _

theorem exists_eq_seriesPBasisSum [IsAlgClosed P] {f : Polydisc.PolydiscSeries j P} (hf : HasBoundedCoeffs f) :
    ∃ a : (Fin j → Fin p) → Polydisc.PolydiscSeries j P, (∀ I, HasBoundedCoeffs (a I)) ∧ f = seriesPBasisSum a := by
  have hp := (Fact.out : p.Prime)
  choose rt hrt using fun c : P => IsAlgClosed.exists_pow_nat_eq c hp.pos
  let a : (Fin j → Fin p) → Polydisc.PolydiscSeries j P := fun I L => rt (coeff (exponentFinsupp I + p • L) f)
  have hbd : ∀ I, HasBoundedCoeffs (a I) := fun I => ⟨max 1 (supNorm f), fun L => by
    show ‖rt _‖ ≤ _
    by_contra hlt
    push Not at hlt
    have h1 : 1 < ‖rt (coeff (exponentFinsupp I + p • L) f)‖ := (le_max_left _ _).trans_lt hlt
    have h2 : ‖rt (coeff (exponentFinsupp I + p • L) f)‖ ≤ ‖rt (coeff (exponentFinsupp I + p • L) f)‖ ^ p :=
      le_self_pow₀ h1.le hp.ne_zero
    rw [← norm_pow, hrt] at h2
    exact absurd ((h2.trans (norm_coeff_le_supNorm hf _)).trans (le_max_right 1 _)) (not_le.2 hlt)⟩
  refine ⟨a, hbd, ?_⟩
  ext K
  obtain ⟨J, L, rfl⟩ := exists_eq_exponentFinsupp_add_smul (p := p) K
  rw [coeff_seriesPBasisSum]
  exact (hrt _).symm

end

end Desingularization.NonarchimedeanAnalysis.BoundedSeriesField

end SeriesPBasisSum
