module

public import Desingularization.LogResolution.AdditivePolynomials.DeckFiniteness
public import Desingularization.LogResolution.AdditivePolynomials.UltrametricSetting
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

section LinearApproximation

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame

theorem sub_mul_add_eq_mul_div_sub {K : Type*} [Field K] (a b x t : K) (hb : b ≠ 0) :
    a - (b * x + t) = b * ((a - t) / b - x) := by
  field_simp; ring

theorem div_sub_div_sub_sum_mul_eq {K : Type*} [Field K] {m : ℕ} (a1 b1 a2 b2 : K) (f1 f2 c : Fin m → K) :
    (a1 / b1 - a2 / b2) - ∑ k, (f1 k / b1 - f2 k / b2) * c k
      = (a1 - ∑ k, f1 k * c k) / b1 - (a2 - ∑ k, f2 k * c k) / b2 := by
  simp only [sub_mul, Finset.sum_sub_distrib, sub_div, Finset.sum_div, div_mul_eq_mul_div]
  ring

theorem closedBall_inter_closedBall_nonempty {K : Type*} [NormedField K] (x1 x2 : K) (r1 r2 : ℝ) (h1 : 0 ≤ r1) (h2 : 0 ≤ r2)
    (h : ‖x1 - x2‖ ≤ max r1 r2) :
    (Metric.closedBall x1 r1 ∩ Metric.closedBall x2 r2).Nonempty := by
  rcases le_total r1 r2 with hr | hr
  · refine ⟨x1, Metric.mem_closedBall_self h1, ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm]; exact h.trans (max_eq_right hr).le
  · refine ⟨x2, ?_, Metric.mem_closedBall_self h2⟩
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]; exact h.trans (max_eq_left hr).le

theorem exists_linear_approx_of_exists_map {P Q : Type u} [NormedField P] [NormedField Q] [IsUltrametricDist P]
    [IsUltrametricDist Q] (hsph : Desingularization.AbsorbingWords.SphericallyComplete P) (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) (m : ℕ) :
    ∀ {ι : Type u} (α : ι → P) (β : ι → Fin m → P) (ρ : ι → ℝ),
      (∃ c : Fin m → Q, ∀ s, ‖i (α s) - ∑ k, i (β s k) * c k‖ ≤ ρ s) →
      ∃ c : Fin m → P, ∀ s, ‖α s - ∑ k, β s k * c k‖ ≤ ρ s := by
  induction m with
  | zero =>
    intro ι α β ρ ⟨c, hc⟩
    refine ⟨fun k => k.elim0, fun s => ?_⟩
    have := hc s
    simpa [hi] using this
  | succ m ih =>
    intro ι α β ρ ⟨c, hc⟩
    have hρ : ∀ s, 0 ≤ ρ s := fun s => (norm_nonneg _).trans (hc s)
    have hQ : ∀ s (hs : β s 0 ≠ 0), ‖(i (α s) - ∑ k : Fin m, i (β s k.succ) * c k.succ) / i (β s 0)
        - c 0‖ ≤ ρ s / ‖β s 0‖ := by
      intro s hs
      have his : i (β s 0) ≠ 0 := (map_ne_zero i).2 hs
      have h := hc s
      rw [Fin.sum_univ_succ, sub_mul_add_eq_mul_div_sub _ _ _ _ his, norm_mul, hi] at h
      rw [le_div_iff₀ (norm_pos_iff.2 hs), mul_comm]; exact h
    let Z := {s : ι // β s 0 = 0}
    let N := {s : ι // β s 0 ≠ 0}
    let α' : Z ⊕ (N × N) → P := Sum.elim (fun s => α s.1)
      (fun p => α p.1.1 / β p.1.1 0 - α p.2.1 / β p.2.1 0)
    let β' : Z ⊕ (N × N) → Fin m → P := Sum.elim (fun s k => β s.1 k.succ)
      (fun p k => β p.1.1 k.succ / β p.1.1 0 - β p.2.1 k.succ / β p.2.1 0)
    let ρ' : Z ⊕ (N × N) → ℝ := Sum.elim (fun s => ρ s.1)
      (fun p => max (ρ p.1.1 / ‖β p.1.1 0‖) (ρ p.2.1 / ‖β p.2.1 0‖))
    obtain ⟨c', hc'⟩ := ih α' β' ρ' ⟨fun k => c k.succ, by
      rintro (s | ⟨s, w⟩)
      · have h := hc s.1
        rw [Fin.sum_univ_succ, s.2, map_zero, zero_mul, zero_add] at h
        exact h
      · show ‖i (α s.1 / β s.1 0 - α w.1 / β w.1 0) - ∑ k : Fin m,
            i (β s.1 k.succ / β s.1 0 - β w.1 k.succ / β w.1 0) * c k.succ‖ ≤ _
        simp only [map_sub, map_div₀]
        rw [div_sub_div_sub_sum_mul_eq (f1 := fun k => i (β s.1 k.succ)) (f2 := fun k => i (β w.1 k.succ))
          (c := fun k => c k.succ)]
        rw [← dist_eq_norm]
        refine (IsUltrametricDist.dist_triangle_max _ (c 0) _).trans (max_le_max ?_ ?_)
        · rw [dist_eq_norm]; exact hQ s.1 s.2
        · rw [dist_eq_norm, norm_sub_rev]; exact hQ w.1 w.2⟩
    let cen : N → P := fun s => (α s.1 - ∑ k : Fin m, β s.1 k.succ * c' k) / β s.1 0
    have hcen : ∀ s w : N, ‖cen s - cen w‖ ≤ max (ρ s.1 / ‖β s.1 0‖) (ρ w.1 / ‖β w.1 0‖) := by
      intro s w
      have h := hc' (Sum.inr (s, w))
      simp only [α', β', ρ', Sum.elim_inr] at h
      rw [div_sub_div_sub_sum_mul_eq (f1 := fun k => β s.1 k.succ) (f2 := fun k => β w.1 k.succ)] at h
      exact h
    obtain ⟨c0, hc0⟩ : ∃ c0 : P, ∀ s : N, ‖c0 - cen s‖ ≤ ρ s.1 / ‖β s.1 0‖ := by
      by_cases hne : Nonempty N
      · obtain ⟨x, hx⟩ := hsph (Set.range fun s : N => (cen s, ρ s.1 / ‖β s.1 0‖))
          (Set.range_nonempty _) (by
            rintro _ ⟨s, rfl⟩ _ ⟨w, rfl⟩
            exact closedBall_inter_closedBall_nonempty _ _ _ _ (div_nonneg (hρ _) (norm_nonneg _))
              (div_nonneg (hρ _) (norm_nonneg _)) (hcen s w))
        refine ⟨x, fun s => ?_⟩
        have := Set.mem_iInter₂.1 hx _ ⟨s, rfl⟩
        rw [Metric.mem_closedBall, dist_eq_norm] at this
        exact this
      · exact ⟨0, fun s => (hne ⟨s⟩).elim⟩
    refine ⟨Fin.cons c0 c', fun s => ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    by_cases hs : β s 0 = 0
    · have h := hc' (Sum.inl ⟨s, hs⟩)
      simp only [α', β', ρ', Sum.elim_inl] at h
      rw [hs, zero_mul, zero_add]; exact h
    · rw [sub_mul_add_eq_mul_div_sub _ _ _ _ hs, norm_mul, norm_sub_rev]
      have h := hc0 ⟨s, hs⟩
      rw [le_div_iff₀ (norm_pos_iff.2 hs), mul_comm] at h
      exact h

end Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame

end LinearApproximation

section ModelCast

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {k K P Q : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] [CompleteSpace P] [NormedField Q] [Algebra k Q] [IsUltrametricDist Q]
  [CompleteSpace Q] {p n j : ℕ} {ι : K →ₐ[k] P} {ι' : K →ₐ[k] Q} {t : Fin n → K}
  {S : TangentModelData p ι t j} {S' : TangentModelData p ι' t j} {hj : j ≤ n}
  {i : P →+* Q} (hi : ∀ x, ‖i x‖ = ‖x‖) (hM : S'.M = S.M)
  (hΦ : ∀ (h : S.M) (h' : S'.M), (h' : K) = h → S'.Φ h' = map i (S.Φ h))

def castModel (hM : S'.M = S.M) (h : S.M) : S'.M := ⟨h.1, by rw [hM]; exact h.2⟩

def castModelSymm (hM : S'.M = S.M) (h : S'.M) : S.M := ⟨h.1, by rw [← hM]; exact h.2⟩

omit [CompleteSpace P] [CompleteSpace Q] [IsUltrametricDist P] [IsUltrametricDist Q] in
lemma castModel_castModelSymm (h : S'.M) : castModel hM (castModelSymm hM h) = h := Subtype.ext rfl

omit [CompleteSpace P] [CompleteSpace Q] [IsUltrametricDist P] [IsUltrametricDist Q] in
lemma baseToAll_map (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : baseToAll hj (map i f) = map i (baseToAll hj f) := by
  ext I; rw [coeff_baseToAll, coeff_map, coeff_map, coeff_baseToAll]; split_ifs <;> simp

omit [CompleteSpace P] [CompleteSpace Q] [IsUltrametricDist P] [IsUltrametricDist Q] in
lemma fiberCoeff_map (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) : fiberCoeff hj (map i F) I = map i (fiberCoeff hj F I) := by
  ext J; rw [coeff_fiberCoeff, coeff_map, coeff_map, coeff_fiberCoeff]

include hΦ in
omit [CompleteSpace P] [CompleteSpace Q] [IsUltrametricDist P] [IsUltrametricDist Q] in
lemma baseMap_eq_map (m : Fin j) : baseMap S' hj m = map i (baseMap S hj m) := by
  unfold baseMap; rw [hΦ ⟨t (Fin.castLE hj m), S.base_mem ⟨Fin.castLE hj m, m.2⟩⟩ _ rfl, fiberCoeff_map]

include hΦ in
omit [CompleteSpace P] [CompleteSpace Q] [IsUltrametricDist P] [IsUltrametricDist Q] in
lemma liftCombination_map {r : ℕ} (c : Fin r → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (h : Fin r → S.M) :
    liftCombination S' hj (fun l => map i (c l)) (fun l => castModel hM (h l)) = map i (liftCombination S hj c h) := by
  unfold liftCombination; rw [map_sum]
  exact Finset.sum_congr rfl fun l _ => by rw [map_mul, baseToAll_map, hΦ (h l) _ rfl]

include hi in
lemma fiberAt_map {x : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) :
    restrictToFiberAt hj (fun m => i (x m)) (map i F) = map i (restrictToFiberAt hj x F) := by
  ext I
  rw [coeff_fiberAt, coeff_map, coeff_fiberAt, fiberCoeff_map, evalTsum_map i hi hx (hasBoundedCoeffs_fiberCoeff hj hF I)]

include hi hΦ in
lemma blockNorm_map {x : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) {r : ℕ} (c : Fin r → P) (h : Fin r → S.M) :
    blockNorm S' hj (fun m => i (x m)) (fun s => i (c s)) (fun s => castModel hM (h s)) = blockNorm S hj x c h := by
  unfold blockNorm
  have e : (∑ s, i (c s) • restrictToFiberAt hj (fun m => i (x m)) (S'.Φ (castModel hM (h s)))) =
      map i (∑ s, c s • restrictToFiberAt hj x (S.Φ (h s))) := by
    rw [map_sum]; refine Finset.sum_congr rfl fun s _ => ?_
    rw [hΦ (h s) _ rfl, fiberAt_map hi hx (hasBoundedCoeffs_seriesMap S _)]
    ext I; simp [coeff_map]
  rw [e, supNorm_map i hi]

include hi hM hΦ in
lemma sameBlock_of_sameBlock_map {x y : Fin j → P}
    (h : SameBlock S' hj (fun m => i (x m)) (fun m => i (y m))) : SameBlock S hj x y := by
  obtain ⟨⟨hx', hy', hp⟩, hb⟩ := h
  have hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x := fun m => by have := hx' m; rwa [hi] at this
  have hy : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y := fun m => by have := hy' m; rwa [hi] at this
  refine ⟨⟨hx, hy, fun m => ?_⟩, fun r c h => ?_⟩
  · have := hp m
    rw [baseMap_eq_map hΦ, evalTsum_map i hi hx (hasBoundedCoeffs_baseMap m), evalTsum_map i hi hy (hasBoundedCoeffs_baseMap m)] at this
    exact i.injective this
  · rw [← blockNorm_map hi hM hΦ hx c h, ← blockNorm_map hi hM hΦ hy c h]; exact hb r _ _

end
end Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame

end ModelCast

section BlockNormSupNorm

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] [CompleteSpace P] {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K}
  {S : TangentModelData p ι t j} {hj : j ≤ n}

lemma blockNorm_eq_supNorm_sum_smul_fiberAt {x : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) {r r' : ℕ} {A : Matrix (Fin r') (Fin r) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)}
    (hA : ∀ a l, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (A a l)) (c : Fin r' → P) (h : Fin r → S.M) :
    blockNorm S hj x (fun l => ∑ a, c a * Desingularization.NonarchimedeanAnalysis.evalTsum x (A a l)) h =
      Desingularization.NonarchimedeanAnalysis.supNorm (∑ a, c a • restrictToFiberAt hj x (liftCombination S hj (A a) h)) := by
  have e : (fun l => ∑ a, c a * Desingularization.NonarchimedeanAnalysis.evalTsum x (A a l)) = fun l => Desingularization.NonarchimedeanAnalysis.evalTsum x (tupleOfFrameCoords (fun a => C (c a)) A l) := by
    funext l
    rw [show tupleOfFrameCoords (fun a => C (c a)) A l = ∑ a, C (c a) * A a l from rfl, evalTsum_sum hx _ _ fun a => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (hA a l)]
    exact Finset.sum_congr rfl fun a _ => by rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul hx (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (hA a l), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C]
  rw [e, blockNorm_evalTsum_eq_supNorm_fiberAt hx (hasBoundedCoeffs_tupleOfFrameCoords (fun a => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) hA)]
  congr 1
  have e2 := liftCombination_sum_mul (S := S) (hj := hj) (fun a => C (c a)) (fun a l => A a l) h
  rw [show tupleOfFrameCoords (fun a => C (c a)) A = fun l => ∑ a, C (c a) * A a l from rfl]
  refine (congrArg (restrictToFiberAt hj x) e2).trans ?_
  rw [fiberAt_sum_baseToAll_mul hj hx _ _ (fun a => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) fun a => hasBoundedCoeffs_liftCombination (fun l => hA a l) h]
  simp only [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C]

lemma norm_evalTsum_sub_constantCoeff_le {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hg : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g) {x : Fin j → P} {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1)
    (hx : ∀ m, ‖x m‖ ≤ ρ) : ‖Desingularization.NonarchimedeanAnalysis.evalTsum x g - constantCoeff g‖ ≤ ρ := by
  have hxD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x := fun m => (hx m).trans_lt h1
  rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C x (constantCoeff g), ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hxD hg.hasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _)]
  apply Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le h0
  intro I
  by_cases hI : I = 0
  · subst hI; simpa using h0
  · rw [norm_mul]
    have hdeg : 1 ≤ I.degree := by
      rw [Nat.one_le_iff_ne_zero]; intro hd; exact hI ((Finsupp.degree_eq_zero_iff I).1 hd)
    have hcI : ‖coeff I (g - C (constantCoeff g))‖ ≤ 1 := by
      rw [map_sub, coeff_C, if_neg hI, sub_zero]; exact hg I
    calc ‖coeff I (g - C (constantCoeff g))‖ * ‖Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval x I‖ ≤ 1 * ρ ^ I.degree :=
          mul_le_mul hcI (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_monomialEval_le_pow_degree h0 hx I) (norm_nonneg _) zero_le_one
      _ ≤ ρ := by rw [one_mul]; exact pow_le_of_le_one h0 h1.le (by omega)

variable (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) [Infinite (IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P))]
include honto

omit [Algebra k P] in
lemma supNorm_le_of_forall_norm_evalTsum_le {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) {C' : ℝ} (hC : ∀ x, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x → ‖Desingularization.NonarchimedeanAnalysis.evalTsum x g‖ ≤ C') :
    Desingularization.NonarchimedeanAnalysis.supNorm g ≤ C' := by
  by_contra hlt; push_neg at hlt
  obtain ⟨x, hx, hgt⟩ := exists_supNorm_sub_lt_norm_evalTsum honto hg (ε := Desingularization.NonarchimedeanAnalysis.supNorm g - C') (by linarith)
  have := hC x hx; linarith

lemma hasIntegralCoeffs_fiberCoeff_liftCombination {r r' : ℕ} {h : Fin r → S.M} {A : Matrix (Fin r') (Fin r) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)}
    {B : Matrix (Fin r) (Fin r') (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)} (hF : IsPointwiseOrthonormalFrame S hj h A B) (a : Fin r') (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (fiberCoeff hj (liftCombination S hj (A a) h) I) := by
  have hb := hasBoundedCoeffs_fiberCoeff hj (hasBoundedCoeffs_liftCombination (hj := hj) (fun l => hF.bA a l) h) I
  have hle : Desingularization.NonarchimedeanAnalysis.supNorm (fiberCoeff hj (liftCombination S hj (A a) h) I) ≤ 1 := by
    apply supNorm_le_of_forall_norm_evalTsum_le honto hb
    intro x hx
    have h1 : ‖Desingularization.NonarchimedeanAnalysis.evalTsum x (fiberCoeff hj (liftCombination S hj (A a) h) I)‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (restrictToFiberAt hj x (liftCombination S hj (A a) h)) := by
      rw [← coeff_fiberAt]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hasBoundedCoeffs_fiberAt hj hx (hasBoundedCoeffs_liftCombination (fun l => hF.bA a l) h)) _
    have h2 := (hF.on x hx (fun b => if b = a then 1 else 0) 1 zero_le_one).2 fun b => by
      split_ifs <;> simp
    rw [blockNorm_eq_supNorm_sum_smul_fiberAt hx hF.bA] at h2
    have e : (∑ b, (if b = a then (1 : P) else 0) • restrictToFiberAt hj x (liftCombination S hj (A b) h)) =
        restrictToFiberAt hj x (liftCombination S hj (A a) h) := by
      simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [e] at h2; linarith
  exact fun J => (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hb J).trans hle

end
end Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame

end BlockNormSupNorm

section FiberSumNormBound

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {k K P Q : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] [CompleteSpace P] [NormedField Q] [Algebra k Q] [IsUltrametricDist Q]
  [CompleteSpace Q] {p n j : ℕ} {ι : K →ₐ[k] P} {ι' : K →ₐ[k] Q} {t : Fin n → K}
  {S : TangentModelData p ι t j} {S' : TangentModelData p ι' t j} {hj : j ≤ n}
  {i : P →+* Q} (hi : ∀ x, ‖i x‖ = ‖x‖) (hM : S'.M = S.M)
  (hΦ : ∀ (h : S.M) (h' : S'.M), (h' : K) = h → S'.Φ h' = map i (S.Φ h))
  (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) [Infinite (IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P))]
  (hsph : Desingularization.AbsorbingWords.SphericallyComplete P)
include hi honto hsph

lemma supNorm_sum_smul_fiberAt_le {r r' : ℕ} {h : Fin r → S.M} {A : Matrix (Fin r') (Fin r) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)}
    {B : Matrix (Fin r) (Fin r') (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)} (hF : IsPointwiseOrthonormalFrame S hj h A B) {x : Fin j → Q} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x)
    (c : Fin r' → Q) {ρ : ℝ} (hρ : 0 ≤ ρ) (hc : ∀ a, ‖c a‖ ≤ ρ) :
    Desingularization.NonarchimedeanAnalysis.supNorm (∑ a, c a • restrictToFiberAt hj x (map i (liftCombination S hj (A a) h))) ≤ ρ := by
  apply Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le hρ
  intro I
  rw [map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hρ fun a _ => ?_
  rw [coeff_smul, coeff_fiberAt, fiberCoeff_map, norm_mul]
  have hg := hasIntegralCoeffs_fiberCoeff_liftCombination honto hF a I
  have h1 : ‖Desingularization.NonarchimedeanAnalysis.evalTsum x (map i (fiberCoeff hj (liftCombination S hj (A a) h) I))‖ ≤ 1 :=
    (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_supNorm (fun m => (hx m).le) _ (hasBoundedCoeffs_map i hi hg.hasBoundedCoeffs)).trans
      ((supNorm_map i hi _).trans_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one hg))
  calc ‖c a‖ * _ ≤ ρ * 1 := mul_le_mul (hc a) h1 (norm_nonneg _) hρ
    _ = ρ := mul_one ρ

lemma norm_le_supNorm_sum_smul_fiberAt {r r' : ℕ} {h : Fin r → S.M} {A : Matrix (Fin r') (Fin r) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)}
    {B : Matrix (Fin r) (Fin r') (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)} (hF : IsPointwiseOrthonormalFrame S hj h A B) {x : Fin j → Q} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x)
    (c : Fin r' → Q) (a0 : Fin r') :
    ‖c a0‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ a, c a • restrictToFiberAt hj x (map i (liftCombination S hj (A a) h))) := by
  classical
  set E : Fin r' → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P := fun a => liftCombination S hj (A a) h with hE
  have hEb : ∀ a, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (E a) := fun a => hasBoundedCoeffs_liftCombination (fun l => hF.bA a l) h
  set Fx := ∑ a, c a • restrictToFiberAt hj x (map i (E a)) with hFx
  have hFxb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs Fx := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun a _ =>
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ (hasBoundedCoeffs_fiberAt hj hx (hasBoundedCoeffs_map i hi (hEb a)))
  set bnd := Desingularization.NonarchimedeanAnalysis.supNorm Fx with hbnd
  by_contra hlt; push_neg at hlt
  haveI : Nonempty (Fin r') := ⟨a0⟩
  obtain ⟨a1, ha1⟩ := Finite.exists_max fun a => ‖c a‖
  have hM0 : bnd < ‖c a1‖ := hlt.trans_le (ha1 a0)
  have hbnd0 : 0 ≤ bnd := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _
  have hc1 : c a1 ≠ 0 := by intro h0; rw [h0, norm_zero] at hM0; linarith
  set d : Fin r' → Q := fun a => c a / c a1 with hd
  have hd1 : ∀ a, ‖d a‖ ≤ 1 := fun a => by
    rw [hd]; simp only; rw [norm_div, div_le_one (norm_pos_iff.2 hc1)]; exact ha1 a
  have hda1 : d a1 = 1 := by rw [hd]; simp only; exact div_self hc1
  set g : Fin r' → (Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun a I => fiberCoeff hj (E a) I with hg
  have hgI : ∀ a I, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (g a I) := fun a I => hasIntegralCoeffs_fiberCoeff_liftCombination honto hF a I
  have hcoef : ∀ I, coeff I Fx = ∑ a, c a * Desingularization.NonarchimedeanAnalysis.evalTsum x (map i (g a I)) := fun I => by
    rw [hFx, map_sum]; exact Finset.sum_congr rfl fun a _ => by rw [coeff_smul, coeff_fiberAt, fiberCoeff_map]
  obtain ⟨ρx, hρ0, hρ1, hρx⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le hx
  set s := max (bnd / ‖c a1‖) ρx with hs
  have hs1 : s < 1 := max_lt ((div_lt_one (norm_pos_iff.2 hc1)).2 hM0) hρ1
  have hs0 : 0 ≤ s := le_max_of_le_right hρ0
  set e : Fin r' → (Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) → P := fun a I => constantCoeff (g a I) with he
  have hQ : ∀ I, ‖∑ a, i (e a I) * d a‖ ≤ s := by
    intro I
    have h1 : ‖∑ a, d a * Desingularization.NonarchimedeanAnalysis.evalTsum x (map i (g a I))‖ ≤ bnd / ‖c a1‖ := by
      have e1 : ∑ a, d a * Desingularization.NonarchimedeanAnalysis.evalTsum x (map i (g a I)) = (∑ a, c a * Desingularization.NonarchimedeanAnalysis.evalTsum x (map i (g a I))) / c a1 := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun a _ => by rw [hd]; ring
      rw [e1, ← hcoef, norm_div]
      exact div_le_div_of_nonneg_right (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hFxb I) (norm_nonneg _)
    have h2 : ‖∑ a, d a * (Desingularization.NonarchimedeanAnalysis.evalTsum x (map i (g a I)) - i (e a I))‖ ≤ ρx := by
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hρ0 fun a _ => ?_
      rw [norm_mul]
      have := norm_evalTsum_sub_constantCoeff_le (hasIntegralCoeffs_map i hi (hgI a I)) hρ0 hρ1 hρx
      rw [constantCoeff_map] at this
      calc ‖d a‖ * _ ≤ 1 * ρx := mul_le_mul (hd1 a) this (norm_nonneg _) zero_le_one
        _ = ρx := one_mul ρx
    have e2 : ∑ a, i (e a I) * d a =
        ∑ a, d a * Desingularization.NonarchimedeanAnalysis.evalTsum x (map i (g a I)) - ∑ a, d a * (Desingularization.NonarchimedeanAnalysis.evalTsum x (map i (g a I)) - i (e a I)) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun a _ => by ring
    rw [e2, sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
    rw [norm_neg]; exact max_le_max h1 h2
  let ιx := ULift.{u} ((Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) ⊕ (Fin r' ⊕ Unit))
  let α : ιx → P := fun u => match u.down with
    | Sum.inl _ => 0 | Sum.inr (Sum.inl _) => 0 | Sum.inr (Sum.inr _) => 1
  let β : ιx → Fin r' → P := fun u => match u.down with
    | Sum.inl I => fun a => e a I
    | Sum.inr (Sum.inl a) => fun b => if b = a then 1 else 0
    | Sum.inr (Sum.inr _) => fun b => if b = a1 then 1 else 0
  let ρ : ιx → ℝ := fun u => match u.down with
    | Sum.inl _ => s | Sum.inr (Sum.inl _) => 1 | Sum.inr (Sum.inr _) => 0
  obtain ⟨lam, hlam⟩ := exists_linear_approx_of_exists_map hsph i hi r' α β ρ ⟨d, fun u => by
    rcases u with ⟨I | a | ⟨⟩⟩
    · simp only [α, β, ρ, map_zero, zero_sub, norm_neg]; exact hQ I
    · simp only [α, β, ρ, map_zero, zero_sub, norm_neg, apply_ite i, map_one, ite_mul, one_mul,
        zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
      exact hd1 a
    · simp only [α, β, ρ, map_one, apply_ite i, map_zero, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, hda1, sub_self, norm_zero, le_refl]⟩
  have hl1 : lam a1 = 1 := by
    have := hlam ⟨Sum.inr (Sum.inr ())⟩
    simp only [α, β, ρ, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
    have h0 := norm_le_zero_iff.1 this
    exact (sub_eq_zero.1 h0).symm
  have hlI : ∀ I, ‖∑ a, e a I * lam a‖ ≤ s := fun I => by
    have := hlam ⟨Sum.inl I⟩
    simpa only [α, β, ρ, zero_sub, norm_neg] using this
  have h0D : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (0 : Fin j → P) := fun m => by simp
  have hblk : blockNorm S hj 0 (fun l => ∑ a, lam a * Desingularization.NonarchimedeanAnalysis.evalTsum 0 (A a l)) h ≤ s := by
    rw [blockNorm_eq_supNorm_sum_smul_fiberAt h0D hF.bA]
    apply Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le hs0
    intro I
    rw [map_sum]
    have e3 : ∑ a, coeff I (lam a • restrictToFiberAt hj 0 (liftCombination S hj (A a) h)) = ∑ a, e a I * lam a :=
      Finset.sum_congr rfl fun a _ => by rw [coeff_smul, coeff_fiberAt, evalTsum_zero_eq_constantCoeff]; ring
    rw [e3]; exact hlI I
  have := (hF.on 0 h0D lam s hs0).1 hblk a1
  rw [hl1, norm_one] at this; linarith

end
end Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame

end FiberSumNormBound

section OrthonormalFrameMap

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {k K P Q : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] [CompleteSpace P] [NormedField Q] [Algebra k Q] [IsUltrametricDist Q]
  [CompleteSpace Q] {p n j : ℕ} {ι : K →ₐ[k] P} {ι' : K →ₐ[k] Q} {t : Fin n → K}
  {S : TangentModelData p ι t j} {S' : TangentModelData p ι' t j} {hj : j ≤ n}
  {i : P →+* Q} (hi : ∀ x, ‖i x‖ = ‖x‖) (hM : S'.M = S.M)
  (hΦ : ∀ (h : S.M) (h' : S'.M), (h' : K) = h → S'.Φ h' = map i (S.Φ h))
  (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) [Infinite (IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P))]
  (hsph : Desingularization.AbsorbingWords.SphericallyComplete P)

include hi hΦ honto hsph in
theorem isPointwiseOrthonormalFrame_map {r r' : ℕ} {h : Fin r → S.M} {A : Matrix (Fin r') (Fin r) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)}
    {B : Matrix (Fin r) (Fin r') (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)} (hF : IsPointwiseOrthonormalFrame S hj h A B) :
    IsPointwiseOrthonormalFrame S' hj (fun l => castModel hM (h l)) (fun a l => map i (A a l)) (fun l a => map i (B l a)) := by
  refine ⟨fun a l => hasBoundedCoeffs_map i hi (hF.bA a l), fun l a => hasBoundedCoeffs_map i hi (hF.bB l a), fun l => ?_,
    fun x hx c ρ hρ => ?_⟩
  · rw [hΦ (h l) _ rfl, hF.id l, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_mul, baseToAll_map, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun l' _ => ?_
    rw [map_mul, baseToAll_map, hΦ (h l') _ rfl]
  · rw [blockNorm_eq_supNorm_sum_smul_fiberAt hx (fun a l => hasBoundedCoeffs_map i hi (hF.bA a l))]
    have e : ∀ a, liftCombination S' hj (fun l => map i (A a l)) (fun l => castModel hM (h l)) = map i (liftCombination S hj (A a) h) :=
      fun a => liftCombination_map hM hΦ (A a) h
    simp only [e]
    exact ⟨fun hle a => (norm_le_supNorm_sum_smul_fiberAt hi honto hsph hF hx c a).trans hle, supNorm_sum_smul_fiberAt_le hi honto hsph hF hx c hρ⟩

omit [CompleteSpace Q] [IsUltrametricDist Q] [Algebra k Q] in
include honto in
lemma supNorm_sum_comp_mul_le_one {r r' : ℕ} {h : Fin r → S.M} {A : Matrix (Fin r') (Fin r) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)}
    {B : Matrix (Fin r) (Fin r') (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)} (hF : IsPointwiseOrthonormalFrame S hj h A B) {δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hδ : IsDeckTransformation S hj δ) (a b : Fin r') : Desingularization.NonarchimedeanAnalysis.supNorm (∑ l, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (A a l) * B l b) ≤ 1 := by
  set T : Fin r' → Fin r' → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun a b => ∑ l, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (A a l) * B l b with hTdef
  have hT : ∀ a b, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (T a b) := fun a b =>
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun l _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hasBoundedCoeffs_comp hδ.1 (hF.bA a l)) (hF.bB l b)
  have h1 := supNorm_le_tensorNorm_tupleOfFrameCoords honto hF (g := T a) (fun b => hT a b) b
  have h2 : tensorNorm S hj (tupleOfFrameCoords (T a) A) h = tensorNorm S hj (fun l => Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (A a l)) h := by
    rw [tensorNorm_eq_supNorm_liftCombination, tensorNorm_eq_supNorm_liftCombination, ← liftCombination_eq_tupleOfFrameCoords hF]
  have h3 := hδ.2.2 r (A a) h (fun l => hF.bA a l)
  have h4 : tensorNorm S hj (A a) h ≤ 1 := by
    have e : A a = tupleOfFrameCoords (fun b => if b = a then 1 else 0) A := by
      funext l; simp [tupleOfFrameCoords]
    rw [e]
    refine tensorNorm_tupleOfFrameCoords_le honto hF (fun b => ?_) zero_le_one fun b => ?_
    · split_ifs
      · exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_one
      · exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_zero
    · split_ifs
      · rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_one]
      · rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_zero]; exact zero_le_one
  rw [h2, h3] at h1; linarith

omit [CompleteSpace Q] [IsUltrametricDist Q] [Algebra k Q] in
lemma liftCombination_single_sub_sum_mul_eq_zero {r r' : ℕ} {h : Fin r → S.M} {A : Matrix (Fin r') (Fin r) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)}
    {B : Matrix (Fin r) (Fin r') (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)} (hid : ∀ l, S.Φ (h l) = ∑ a, baseToAll hj (B l a) * ∑ l', baseToAll hj (A a l') * S.Φ (h l'))
    (k0 : Fin r) :
    liftCombination S hj (fun l => (if k0 = l then 1 else 0) - ∑ a, B k0 a * A a l) h = 0 := by
  rw [liftCombination_sub, sub_eq_zero]
  have e1 : liftCombination S hj (fun l => if k0 = l then (1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) else 0) h = S.Φ (h k0) := by
    unfold liftCombination; simp [apply_ite (baseToAll hj), baseToAll_one, baseToAll_zero]
  have e2 := liftCombination_sum_mul (S := S) (hj := hj) (fun a => B k0 a) (fun a l => A a l) h
  rw [e1, e2, hid k0]; rfl

lemma supNorm_sum_le {σ : Type} {ι : Type*} (s : Finset ι) {F : ι → MvPowerSeries σ Q} (hF : ∀ a, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (F a))
    {C' : ℝ} (hC : 0 ≤ C') (h : ∀ a, Desingularization.NonarchimedeanAnalysis.supNorm (F a) ≤ C') : Desingularization.NonarchimedeanAnalysis.supNorm (∑ a ∈ s, F a) ≤ C' := by
  apply Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le hC; intro I; rw [map_sum]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun a _ =>
    (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hF a) I).trans (h a)

end
end Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame

end OrthonormalFrameMap

section TensorNormComp

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {k K P Q : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] [CompleteSpace P] [NormedField Q] [Algebra k Q] [IsUltrametricDist Q]
  [CompleteSpace Q] {p n j : ℕ} {ι : K →ₐ[k] P} {ι' : K →ₐ[k] Q} {t : Fin n → K}
  {S : TangentModelData p ι t j} {S' : TangentModelData p ι' t j} {hj : j ≤ n}
  {i : P →+* Q} (hi : ∀ x, ‖i x‖ = ‖x‖) (hM : S'.M = S.M)
  (hΦ : ∀ (h : S.M) (h' : S'.M), (h' : K) = h → S'.Φ h' = map i (S.Φ h))
  (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) [Infinite (IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P))]
  (hsph : Desingularization.AbsorbingWords.SphericallyComplete P)
  (hontoQ : ∀ r : ℝ, 0 ≤ r → ∃ a : Q, ‖a‖ = r) [Infinite (IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers Q))]
include hi hΦ honto hsph hontoQ

lemma tensorNorm_comp_map_le (hA : HasAnalyticFrames S hj) {δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hδ : IsDeckTransformation S hj δ) {r : ℕ}
    (f : Fin r → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) (hf : ∀ l, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f l)) (h : Fin r → S.M) :
    tensorNorm S' hj (fun l => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => map i (δ m)) (f l)) (fun l => castModel hM (h l)) ≤
      tensorNorm S' hj f (fun l => castModel hM (h l)) := by
  obtain ⟨r', A, B, hF⟩ := exists_isPointwiseOrthonormalFrame hA h
  have hF' := isPointwiseOrthonormalFrame_map hi hM hΦ honto hsph hF
  set D : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q := fun m => map i (δ m) with hD
  have hDA : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism D := isPolydiscAutomorphism_map i hi hδ.1
  set h' : Fin r → S'.M := fun l => castModel hM (h l) with hh'
  set A' : Matrix (Fin r') (Fin r) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) := fun a l => map i (A a l) with hA'
  set B' : Matrix (Fin r) (Fin r') (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) := fun l a => map i (B l a) with hB'
  have hA'b : ∀ a l, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (A' a l) := fun a l => hasBoundedCoeffs_map i hi (hF.bA a l)
  set γ : Fin r' → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q := fun a => ∑ l, f l * B' l a with hγ
  have hγb : ∀ a, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (γ a) := fun a =>
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun l _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hf l) (hasBoundedCoeffs_map i hi (hF.bB l a))
  set T : Fin r' → Fin r' → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun a b => ∑ l, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (A a l) * B l b with hT
  have hTb : ∀ a b, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (T a b) := fun a b =>
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun l _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hasBoundedCoeffs_comp hδ.1 (hF.bA a l)) (hF.bB l b)
  set G : Fin r' → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q := fun b => ∑ a, Desingularization.NonarchimedeanAnalysis.Polydisc.comp D (γ a) * map i (T a b) with hG
  have hGb : ∀ b, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (G b) := fun b =>
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun a _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hasBoundedCoeffs_comp hDA (hγb a)) (hasBoundedCoeffs_map i hi (hTb a b))
  set R : Fin r → Fin r → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun k0 l => (if k0 = l then 1 else 0) - ∑ a, B k0 a * A a l with hR
  have hRb : ∀ k0 l, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (R k0 l) := fun k0 l => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (by split_ifs; exacts [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_one,
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_zero]) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun a _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hF.bB k0 a) (hF.bA a l))
  have hRz : ∀ k0, liftCombination S' hj (fun l => Desingularization.NonarchimedeanAnalysis.Polydisc.comp D (map i (R k0 l))) h' = 0 := by
    intro k0
    have e1 : (fun l => Desingularization.NonarchimedeanAnalysis.Polydisc.comp D (map i (R k0 l))) = fun l => map i (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (R k0 l)) :=
      funext fun l => comp_map i hi hδ.1 (hRb k0 l)
    rw [e1, hh', liftCombination_map hM hΦ]
    have e2 := liftCombination_comp_congr hδ (f := R k0) (g := fun _ => 0) (hRb k0) (fun _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_zero)
      (h := h) (by rw [liftCombination_single_sub_sum_mul_eq_zero hF.id k0]; unfold liftCombination; simp [baseToAll_zero])
    rw [e2]; unfold liftCombination; simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_zero, baseToAll_zero]
  have hsplit : ∀ l, f l - tupleOfFrameCoords γ A' l = ∑ k0, f k0 * map i (R k0 l) := by
    intro l
    simp only [tupleOfFrameCoords, hγ, hR, map_sub, map_sum, map_mul, apply_ite (map i), map_one, map_zero, mul_sub,
      Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Finset.sum_mul, Finset.mul_sum, hA', hB', mul_assoc]
    rw [Finset.sum_comm]
  have step1 : liftCombination S' hj (fun l => Desingularization.NonarchimedeanAnalysis.Polydisc.comp D (f l)) h' = liftCombination S' hj (fun l => Desingularization.NonarchimedeanAnalysis.Polydisc.comp D (tupleOfFrameCoords γ A' l)) h' := by
    rw [← sub_eq_zero, ← liftCombination_sub]
    have e : (fun l => Desingularization.NonarchimedeanAnalysis.Polydisc.comp D (f l) - Desingularization.NonarchimedeanAnalysis.Polydisc.comp D (tupleOfFrameCoords γ A' l)) = fun l => ∑ k0, Desingularization.NonarchimedeanAnalysis.Polydisc.comp D (f k0) * Desingularization.NonarchimedeanAnalysis.Polydisc.comp D (map i (R k0 l)) := by
      funext l
      rw [← comp_sub_of_hasBoundedCoeffs hDA (hf l) (hasBoundedCoeffs_tupleOfFrameCoords hγb hA'b l), hsplit l,
        comp_sum_of_hasBoundedCoeffs hDA _ _ fun k0 => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hf k0) (hasBoundedCoeffs_map i hi (hRb k0 l))]
      exact Finset.sum_congr rfl fun k0 _ => comp_mul_of_hasBoundedCoeffs hDA (hf k0) (hasBoundedCoeffs_map i hi (hRb k0 l))
    rw [e]
    have e2 := liftCombination_sum_mul (S := S') (hj := hj) (fun k0 => Desingularization.NonarchimedeanAnalysis.Polydisc.comp D (f k0)) (fun k0 l => Desingularization.NonarchimedeanAnalysis.Polydisc.comp D (map i (R k0 l))) h'
    rw [e2]
    exact Finset.sum_eq_zero fun k0 _ => by rw [hRz k0, mul_zero]
  have step2 : liftCombination S' hj (fun l => Desingularization.NonarchimedeanAnalysis.Polydisc.comp D (tupleOfFrameCoords γ A' l)) h' = liftCombination S' hj (tupleOfFrameCoords G A') h' := by
    have e1 : (fun l => Desingularization.NonarchimedeanAnalysis.Polydisc.comp D (tupleOfFrameCoords γ A' l)) = fun l => ∑ a, Desingularization.NonarchimedeanAnalysis.Polydisc.comp D (γ a) * Desingularization.NonarchimedeanAnalysis.Polydisc.comp D (A' a l) := by
      funext l
      rw [show tupleOfFrameCoords γ A' l = ∑ a, γ a * A' a l from rfl,
        comp_sum_of_hasBoundedCoeffs hDA _ _ fun a => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hγb a) (hA'b a l)]
      exact Finset.sum_congr rfl fun a _ => comp_mul_of_hasBoundedCoeffs hDA (hγb a) (hA'b a l)
    have e3 : ∀ a, liftCombination S' hj (fun l => Desingularization.NonarchimedeanAnalysis.Polydisc.comp D (A' a l)) h' = liftCombination S' hj (tupleOfFrameCoords (fun b => map i (T a b)) A') h' := by
      intro a
      have e4 : (fun l => Desingularization.NonarchimedeanAnalysis.Polydisc.comp D (A' a l)) = fun l => map i (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (A a l)) :=
        funext fun l => comp_map i hi hδ.1 (hF.bA a l)
      have e5 : tupleOfFrameCoords (fun b => map i (T a b)) A' = fun l => map i (tupleOfFrameCoords (T a) A l) := by
        funext l; simp only [tupleOfFrameCoords, map_sum, map_mul, hA']
      rw [e4, e5, hh', liftCombination_map hM hΦ, liftCombination_map hM hΦ, ← liftCombination_eq_tupleOfFrameCoords hF]
    rw [e1]
    have e6 := liftCombination_sum_mul (S := S') (hj := hj) (fun a => Desingularization.NonarchimedeanAnalysis.Polydisc.comp D (γ a)) (fun a l => Desingularization.NonarchimedeanAnalysis.Polydisc.comp D (A' a l)) h'
    rw [e6]
    calc ∑ a, baseToAll hj (Desingularization.NonarchimedeanAnalysis.Polydisc.comp D (γ a)) * liftCombination S' hj (fun l => Desingularization.NonarchimedeanAnalysis.Polydisc.comp D (A' a l)) h'
        = ∑ a, baseToAll hj (Desingularization.NonarchimedeanAnalysis.Polydisc.comp D (γ a)) * liftCombination S' hj (tupleOfFrameCoords (fun b => map i (T a b)) A') h' :=
          Finset.sum_congr rfl fun a _ => by rw [e3 a]
      _ = liftCombination S' hj (fun l => ∑ a, Desingularization.NonarchimedeanAnalysis.Polydisc.comp D (γ a) * tupleOfFrameCoords (fun b => map i (T a b)) A' l) h' := (liftCombination_sum_mul _ _ h').symm
      _ = liftCombination S' hj (tupleOfFrameCoords G A') h' := by rw [sum_mul_tupleOfFrameCoords]
  have hwf : tensorNorm S' hj f h' = tensorNorm S' hj (tupleOfFrameCoords γ A') h' := by rw [tensorNorm_eq_supNorm_liftCombination, tensorNorm_eq_supNorm_liftCombination, ← liftCombination_eq_tupleOfFrameCoords hF' f]
  rw [tensorNorm_eq_supNorm_liftCombination, step1, step2, ← tensorNorm_eq_supNorm_liftCombination]
  refine tensorNorm_tupleOfFrameCoords_le hontoQ hF' hGb (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) fun b => ?_
  refine supNorm_sum_le _ (fun a => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hasBoundedCoeffs_comp hDA (hγb a)) (hasBoundedCoeffs_map i hi (hTb a b)))
    (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) fun a => ?_
  calc Desingularization.NonarchimedeanAnalysis.supNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.comp D (γ a) * map i (T a b)) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.comp D (γ a)) * Desingularization.NonarchimedeanAnalysis.supNorm (map i (T a b)) :=
        Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_mul_le (hasBoundedCoeffs_comp hDA (hγb a)) (hasBoundedCoeffs_map i hi (hTb a b))
    _ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (γ a) * 1 := by
        rw [supNorm_map i hi]
        exact mul_le_mul (supNorm_comp_le hDA (hγb a)) (supNorm_sum_comp_mul_le_one honto hF hδ a b) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)
          (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)
    _ = Desingularization.NonarchimedeanAnalysis.supNorm (γ a) := mul_one _
    _ ≤ tensorNorm S' hj f h' := by rw [hwf]; exact supNorm_le_tensorNorm_tupleOfFrameCoords hontoQ hF' hγb a

end
end Desingularization.LogResolution.AnalyticFrames.PointwiseOrthonormalFrame

end TensorNormComp
