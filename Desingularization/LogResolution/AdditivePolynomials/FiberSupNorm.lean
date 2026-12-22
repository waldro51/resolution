module

public import Desingularization.LogResolution.AdditivePolynomials.FiberRestrictionOfBaseSeries
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Desingularization.LogResolution.AdditivePolynomials.PerfectSubfieldLift

@[expose] public section

section ExtendByZero

section OrthonormalFrame

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.RootComponentDecomposition
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F] {V : Type u} [NormedField V]
  [IsUltrametricDist V] [Algebra F V]

lemma isUltrametricSeminorm_norm (hF : ∀ a : F, ‖algebraMap F V a‖ = ‖a‖) : Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.IsUltrametricSeminorm (P := F) (fun x : V => ‖x‖) where
  add x y := IsUltrametricDist.norm_add_le_max x y
  smul a x := by rw [Algebra.smul_def, norm_mul, hF]

lemma norm_smul_of_norm_algebraMap (hF : ∀ a : F, ‖algebraMap F V a‖ = ‖a‖) (a : F) (x : V) : ‖a • x‖ = ‖a‖ * ‖x‖ :=
  (isUltrametricSeminorm_norm hF).smul a x

theorem exists_orthonormal_frame (hF : ∀ a : F, ‖algebraMap F V a‖ = ‖a‖) (hsph : Desingularization.AbsorbingWords.SphericallyComplete F)
    (honto : ∀ r : ℝ, 0 ≤ r → ∃ c : F, ‖c‖ = r) {r : ℕ} (e : Fin r → V) :
    ∃ (d : ℕ) (σ : Fin d → Fin r) (A : Matrix (Fin d) (Fin d) F) (B : Matrix (Fin r) (Fin d) F),
      (∀ (y : Fin d → F) (a : Fin d), ‖y a‖ ≤ ‖∑ b, y b • ∑ l, A b l • e (σ l)‖) ∧
      (∀ a, ‖∑ l, A a l • e (σ l)‖ = 1) ∧
      ∀ l, e l = ∑ a, B l a • ∑ l', A a l' • e (σ l') := by
  classical
  obtain ⟨κ, aκ, hinj, hspan, hli⟩ := exists_linearIndependent' F e
  haveI : Finite κ := Finite.of_injective aκ hinj
  letI := Fintype.ofFinite κ
  set d := Fintype.card κ
  let eκ : Fin d ≃ κ := (Fintype.equivFin κ).symm
  let σ : Fin d → Fin r := aκ ∘ eκ
  have hli' : LinearIndependent F (e ∘ σ) := hli.comp eκ eκ.injective
  have hspan' : Submodule.span F (Set.range (e ∘ σ)) = Submodule.span F (Set.range e) := by
    rw [← hspan]; congr 1
    exact (eκ.surjective.range_comp (e ∘ aκ))
  obtain ⟨f, hfspan, hforth⟩ := Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.exists_orthogonal_spanning_family hsph (isUltrametricSeminorm_norm hF) d (e ∘ σ)
  have hfli : LinearIndependent F f := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, hfspan, finrank_span_eq_card hli']
  have hf0 : ∀ a, f a ≠ 0 := fun a => hfli.ne_zero a
  choose lam hlam using fun a => honto (‖f a‖⁻¹) (inv_nonneg.2 (norm_nonneg _))
  have hlam0 : ∀ a, lam a ≠ 0 := fun a h => by
    have := hlam a; rw [h, norm_zero] at this
    exact inv_ne_zero (norm_ne_zero_iff.2 (hf0 a)) this.symm
  have hmemA : ∀ a, ∃ c : Fin d → F, ∑ i, c i • (e ∘ σ) i = f a := fun a =>
    (Submodule.mem_span_range_iff_exists_fun F).1 (hfspan ▸ Submodule.subset_span ⟨a, rfl⟩)
  choose A' hA' using hmemA
  have hmemB : ∀ l, ∃ c : Fin d → F, ∑ i, c i • f i = e l := fun l =>
    (Submodule.mem_span_range_iff_exists_fun F).1
      (by rw [hfspan, hspan']; exact Submodule.subset_span ⟨l, rfl⟩)
  choose B' hB' using hmemB
  have hx : ∀ a, ∑ l, (lam a * A' a l) • e (σ l) = lam a • f a := by
    intro a; rw [← hA' a, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_smul]; rfl
  refine ⟨d, σ, Matrix.of fun a l => lam a * A' a l, Matrix.of fun l a => B' l a * (lam a)⁻¹, ?_, ?_, ?_⟩
  · intro y a
    simp only [Matrix.of_apply, hx, smul_smul]
    have := hforth (fun b => y b * lam b) a
    rw [norm_mul, hlam a] at this
    rwa [mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hf0 a)), mul_one] at this
  · intro a
    simp only [Matrix.of_apply, hx]
    rw [norm_smul_of_norm_algebraMap hF, hlam a, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hf0 a))]
  · intro l
    simp only [Matrix.of_apply, hx, smul_smul]
    rw [← hB' l]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_assoc, inv_mul_cancel₀ (hlam0 a), mul_one]

end
end Desingularization.LogResolution.AnalyticFrames.RootComponentDecomposition

namespace Desingularization.LogResolution.AnalyticFrames.RootComponentDecomposition
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {σ : Type} {P Q : Type u} [NormedField P] [IsUltrametricDist P] [NormedField Q]
  [IsUltrametricDist Q]

theorem norm_le_supNorm_sum_smul_map_of_isometry (ι : P →+* Q) (hι : ∀ x, ‖ι x‖ = ‖x‖) (hsph : Desingularization.AbsorbingWords.SphericallyComplete P) {d : ℕ}
    (Z : Fin d → MvPowerSeries σ P) (hZ : ∀ b I, ‖coeff I (Z b)‖ ≤ 1)
    (hlow : ∀ (y : Fin d → P) a, ‖y a‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ b, y b • Z b)) (c : Fin d → Q) (a : Fin d) :
    ‖c a‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ b, c b • map ι (Z b)) := by
  classical
  letI : Algebra P Q := ι.toAlgebra
  have hF : ∀ x : P, ‖algebraMap P Q x‖ = ‖x‖ := hι
  obtain ⟨f, hfspan, hforth⟩ := Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.exists_orthogonal_spanning_family hsph (isUltrametricSeminorm_norm hF) d c
  have hmem : ∀ b, ∃ lam : Fin d → P, ∑ i, lam i • f i = c b := fun b =>
    (Submodule.mem_span_range_iff_exists_fun P).1 (hfspan ▸ Submodule.subset_span ⟨b, rfl⟩)
  choose lam hlam using hmem
  set T := ∑ b, c b • map ι (Z b) with hT
  have hcoef : ∀ I, coeff I T = ∑ i, (∑ b, lam b i * coeff I (Z b)) • f i := by
    intro I
    simp only [hT, map_sum, MvPowerSeries.coeff_smul, coeff_map, smul_eq_mul]
    simp_rw [← hlam, Algebra.smul_def, Finset.sum_mul, map_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul]
    show (algebraMap P Q) (lam b i) * f i * (algebraMap P Q) ((coeff I) (Z b)) = _
    ring
  have hTb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs T := by
    refine ⟨∑ b, ‖c b‖, fun I => ?_⟩
    simp only [hT, map_sum, MvPowerSeries.coeff_smul, coeff_map, smul_eq_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    rw [norm_mul, hι]
    exact mul_le_of_le_one_right (norm_nonneg _) (hZ b I)
  have hT0 : 0 ≤ Desingularization.NonarchimedeanAnalysis.supNorm T := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg T
  have hkey : ∀ i, ‖f i‖ * Desingularization.NonarchimedeanAnalysis.supNorm (∑ b, lam b i • Z b) ≤ Desingularization.NonarchimedeanAnalysis.supNorm T := by
    intro i
    rcases (norm_nonneg (f i)).lt_or_eq with hfi | hfi
    · rw [← le_div_iff₀' hfi]
      refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (div_nonneg hT0 hfi.le) fun I => ?_
      rw [le_div_iff₀' hfi]
      have h1 := hforth (fun i => ∑ b, lam b i * coeff I (Z b)) i
      rw [← hcoef] at h1
      have h2 : coeff I (∑ b, lam b i • Z b) = ∑ b, lam b i * coeff I (Z b) := by
        simp [map_sum, MvPowerSeries.coeff_smul]
      rw [h2, mul_comm]
      exact h1.trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hTb I)
    · rw [← hfi, zero_mul]; exact hT0
  rw [← hlam a]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hT0 fun i _ => ?_
  rw [norm_smul_of_norm_algebraMap hF, mul_comm]
  calc ‖f i‖ * ‖lam a i‖ ≤ ‖f i‖ * Desingularization.NonarchimedeanAnalysis.supNorm (∑ b, lam b i • Z b) :=
        mul_le_mul_of_nonneg_left (hlow (fun b => lam b i) a) (norm_nonneg _)
    _ ≤ Desingularization.NonarchimedeanAnalysis.supNorm T := hkey i

end
end Desingularization.LogResolution.AnalyticFrames.RootComponentDecomposition

end OrthonormalFrame

section ExtendByZero

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.RootComponentDecomposition
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {n j : ℕ} (hj : j ≤ n) {Q : Type u} [NormedField Q]

def extendByZero (a₀ : Fin j → Q) : Fin n → Q := fun i => if h : (i : ℕ) < j then a₀ ⟨i, h⟩ else 0

lemma extendByZero_castLE (a₀ : Fin j → Q) (m : Fin j) : extendByZero a₀ (Fin.castLE hj m) = a₀ m := by
  simp [extendByZero, m.2]

lemma norm_extendByZero_lt_one {a₀ : Fin j → Q} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a₀) (i : Fin n) : ‖extendByZero a₀ i‖ < 1 := by
  unfold extendByZero
  split_ifs
  · exact ha _
  · simp

lemma evalTsum_extendByZero_of_varsSubset {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Q} (hF : Desingularization.NonarchimedeanAnalysis.VarsSubset {m : Fin n | (m : ℕ) < j} F) (a₀ : Fin j → Q) :
    Desingularization.NonarchimedeanAnalysis.evalTsum (extendByZero a₀) F = Desingularization.NonarchimedeanAnalysis.evalTsum a₀ (fiberCoeff hj F 0) := by
  classical
  unfold Desingularization.NonarchimedeanAnalysis.evalTsum
  have hinj : Function.Injective (Finsupp.mapDomain (Fin.castLE hj) : (Fin j →₀ ℕ) → (Fin n →₀ ℕ)) :=
    Finsupp.mapDomain_injective (Fin.castLE_injective hj)
  rw [← hinj.tsum_eq]
  · refine tsum_congr fun d => ?_
    congr 1
    · show coeff _ F = coeff (Finsupp.mapDomain (Fin.castLE hj) d + Finsupp.mapDomain Subtype.val 0) F
      rw [Finsupp.mapDomain_zero, add_zero]
    · rw [Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
      simp only [extendByZero_castLE hj]
  · intro I hI
    have hc : coeff I F ≠ 0 := left_ne_zero_of_mul hI
    obtain ⟨d, hd⟩ := exists_mapDomain_castLE_eq_of_support_lt hj (fun m hm => hF I hc m hm)
    exact ⟨d, hd⟩

variable [IsUltrametricDist Q] [CompleteSpace Q]

lemma norm_evalTsum_sub_constantCoeff_le {σ : Type} [LinearOrder σ] [Finite σ] {a : σ → Q} {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (ha : ∀ m, ‖a m‖ ≤ ρ) {F : MvPowerSeries σ Q} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) :
    ‖Desingularization.NonarchimedeanAnalysis.evalTsum a F - constantCoeff F‖ ≤ ρ * Desingularization.NonarchimedeanAnalysis.supNorm F := by
  classical
  have ha' : ∀ m, ‖a m‖ < 1 := fun m => (ha m).trans_lt hρ1
  rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C a (constantCoeff F), ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub ha' hF (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _),
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (mul_nonneg hρ0 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)) fun I => ?_
  by_cases hI : I = 0
  · subst hI
    simpa using mul_nonneg hρ0 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg F)
  · rw [map_sub, coeff_C, if_neg hI, sub_zero, norm_mul]
    have hdeg : 1 ≤ I.degree := by
      rw [Nat.one_le_iff_ne_zero]
      intro h0
      exact hI ((Finsupp.degree_eq_zero_iff I).1 h0)
    calc ‖coeff I F‖ * ‖Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a I‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm F * ρ ^ I.degree :=
          mul_le_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hF I) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_monomialEval_le_pow_degree hρ0 ha I) (norm_nonneg _)
            (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)
      _ ≤ Desingularization.NonarchimedeanAnalysis.supNorm F * ρ := mul_le_mul_of_nonneg_left (pow_le_of_le_one hρ0 hρ1.le
          (by omega)) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)
      _ = ρ * Desingularization.NonarchimedeanAnalysis.supNorm F := mul_comm _ _

end
end Desingularization.LogResolution.AnalyticFrames.RootComponentDecomposition

end ExtendByZero

end ExtendByZero

section IsometricTaylorEvaluation

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.RootComponentDecomposition
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

lemma norm_eq_of_norm_sub_lt {Q : Type u} [NormedField Q] [IsUltrametricDist Q] {x y : Q}
    (h : ‖y - x‖ < ‖x‖) : ‖y‖ = ‖x‖ := by
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_gt h)
  rw [add_sub_cancel, max_eq_left h.le] at this
  exact this

theorem exists_isometry_evalTsum_taylorCompleted {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hSmallEmbeddingExtends : Desingularization.AbsorbingWords.SmallEmbeddingExtendsToRingEquiv.{u}) {K P : Type u} [Field K] [Algebra k K] [NormedField P]
    [IsUltrametricDist P] [Algebra k P] {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ} {hj : j ≤ n}
    {κ : QuotientKind} (Y : DescentLevel p η t j hj κ) (E : BigIsometricExtension k P) (a₀ : Fin j → E.Q) (ha₀ : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a₀) :
    ∃ g : E.Q ≃ₐ[k] E.Q, (∀ x, ‖g x‖ = ‖x‖) ∧
      ∀ x : Y.KKj, g (E.i x) = Desingularization.NonarchimedeanAnalysis.evalTsum (extendByZero a₀) (map (E.i : P →+* E.Q) (Y.tayj x)) := by
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : IsAlgClosed E.Q := E.big.ac
  have : CompleteSpace E.Q := Desingularization.AbsorbingWords.HahnSeriesApproximation.completeSpace_of_sphericallyComplete E.big.sph
  set a : Fin n → E.Q := extendByZero a₀ with ha_def
  have ha : ∀ m, ‖a m‖ < 1 := norm_extendByZero_lt_one ha₀
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le ha
  have hB : ∀ x : Y.KKj, ∀ I, ‖coeff I (map (E.i : P →+* E.Q) (Y.tayj x))‖ ≤ ‖x‖ := fun x I => by
    rw [coeff_map]; exact (E.iso _).trans_le (Y.tayj_le x I)
  have hBd : ∀ x : Y.KKj, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map (E.i : P →+* E.Q) (Y.tayj x)) := fun x => ⟨_, hB x⟩
  let σL : Y.KKj →+* E.Q :=
    { toFun := fun x => Desingularization.NonarchimedeanAnalysis.evalTsum a (map (E.i : P →+* E.Q) (Y.tayj x))
      map_one' := by simp only [map_one]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_one a
      map_mul' := fun x y => by
        simp only [map_mul]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul ha (hBd x) (hBd y)
      map_zero' := by simp only [map_zero]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero a
      map_add' := fun x y => by
        simp only [map_add]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add ha (hBd x) (hBd y) }
  have hσL : ∀ x, σL x = Desingularization.NonarchimedeanAnalysis.evalTsum a (map (E.i : P →+* E.Q) (Y.tayj x)) := fun x => rfl
  let ιK : Y.KKj →+* E.Q := (E.i : P →+* E.Q).comp Y.KKj.subtype
  have hιK : ∀ x, ‖ιK x‖ = ‖x‖ := fun x => E.iso _
  let eL : Y.KKj ≃+* ιK.fieldRange :=
    RingEquiv.ofBijective ιK.rangeRestrictField ⟨ιK.rangeRestrictField.injective,
      fun y => by obtain ⟨x, hx⟩ := y.2; exact ⟨x, Subtype.ext hx⟩⟩
  have heL : ∀ x, ((eL x : ιK.fieldRange) : E.Q) = ιK x := fun x => rfl
  let σ : ιK.fieldRange →+* E.Q := σL.comp eL.symm.toRingHom
  have hσ : ∀ x : ιK.fieldRange, x ≠ 0 → ‖σ x - x‖ < ‖(x : E.Q)‖ := by
    intro x hx
    obtain ⟨z, rfl⟩ := eL.surjective x
    have hz : z ≠ 0 := fun h => hx (by rw [h, map_zero])
    have h1 : σ (eL z) = σL z := by simp [σ]
    rw [h1, heL, hσL, hιK]
    have hc : constantCoeff (map (E.i : P →+* E.Q) (Y.tayj z)) = ιK z := by
      rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, Y.tayj_c]; rfl
    rw [← hc]
    calc _ ≤ ρ * Desingularization.NonarchimedeanAnalysis.supNorm (map (E.i : P →+* E.Q) (Y.tayj z)) :=
          norm_evalTsum_sub_constantCoeff_le hρ0 hρ1 hρ (hBd z)
      _ ≤ ρ * ‖z‖ := mul_le_mul_of_nonneg_left (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (norm_nonneg _) (hB z)) hρ0
      _ < ‖z‖ := by
          have : 0 < ‖z‖ := norm_pos_iff.2 hz
          nlinarith
  obtain ⟨ρg, hρg1, hρg2⟩ := hSmallEmbeddingExtends E.Q E.big.sph ιK.fieldRange σ hσ
  have hval : ∀ x : Y.KKj, ρg (ιK x) = σL x := by
    intro x
    have := hρg2 (eL x)
    rw [heL] at this
    rw [this]; simp [σ]
  have hcomm : ∀ c : k, ρg (algebraMap k E.Q c) = algebraMap k E.Q c := by
    intro c
    have hmem : algebraMap k P c ∈ Y.KKj := by
      refine Y.Kj_le ?_
      rw [Y.Kj_eq]
      exact le_sup_left (a := Y.T.K') (Y.T.le₁ (Y.T.P₀_k c))
    set z₀ : Y.KKj := ⟨algebraMap k P c, hmem⟩
    have hz : algebraMap k E.Q c = ιK z₀ := (E.i.commutes c).symm
    rw [hz, hval, hσL]
    have hC : Y.tayj z₀ = C (constantCoeff (Y.tayj z₀)) := by
      refine map_eq_C_constantCoeff_of_forall_exists_pow_eq (p := p) Y.tayj fun N => ?_
      obtain ⟨y, hy, hyN⟩ := Desingularization.LogResolution.AnalyticFrames.LocalizationExtension.exists_pow_prime_pow_eq_of_mem (p := p) Y.T.P₀_perf N _ (Y.T.P₀_k c)
      have hyK : y ∈ Y.KKj := Y.Kj_le (by
        rw [Y.Kj_eq]; exact le_sup_left (a := Y.T.K') (Y.T.le₁ hy))
      exact ⟨⟨y, hyK⟩, Subtype.ext (by simp [hyN, z₀])⟩
    rw [hC, map_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C, Y.tayj_c]; rfl
  refine ⟨AlgEquiv.ofRingEquiv (f := ρg) hcomm, fun x => ?_, fun x => ?_⟩
  · show ‖ρg x‖ = ‖x‖
    by_cases hx : x = 0
    · rw [hx, map_zero]
    · exact norm_eq_of_norm_sub_lt (hρg1 x hx)
  · show ρg (ιK x) = _
    rw [hval]; rfl

end Desingularization.LogResolution.AnalyticFrames.RootComponentDecomposition

end IsometricTaylorEvaluation

section FiberSupNorm

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.RootComponentDecomposition
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {K P : Type u} [Field K] [Algebra k K]
  [NormedField P] [IsUltrametricDist P] [Algebra k P] {η : K →ₐ[k] P} {n : ℕ} {t : Fin n → K} {j : ℕ}
  {hj : j ≤ n} {κ : QuotientKind} (Y : DescentLevel p η t j hj κ)

lemma supNorm_eq_of_coeff_mapDomain_eq {σ τ : Type} (e : σ ≃ τ) {F : MvPowerSeries σ P} {G : MvPowerSeries τ P}
    (h : ∀ I, coeff I F = coeff (Finsupp.mapDomain e I) G) : Desingularization.NonarchimedeanAnalysis.supNorm F = Desingularization.NonarchimedeanAnalysis.supNorm G := by
  unfold Desingularization.NonarchimedeanAnalysis.supNorm
  calc (⨆ I, ‖coeff I F‖) = ⨆ I, ‖coeff ((Finsupp.domCongr e (M := ℕ)).toEquiv I) G‖ :=
        iSup_congr fun I => by
          rw [h, show (Finsupp.domCongr e (M := ℕ)).toEquiv I = Finsupp.mapDomain e I from by
            simp [Finsupp.equivMapDomain_eq_mapDomain]]
    _ = ⨆ J, ‖coeff J G‖ := Equiv.iSup_comp (g := fun J => ‖coeff J G‖) _

theorem norm_le_supNorm_sum_smul_restrictToFiber {d : ℕ} (h' : Fin d → Y.S.M) (A : Matrix (Fin d) (Fin d) Y.Kj)
    (horth : ∀ (y : Fin d → Y.Kj) a, ‖y a‖ ≤ ‖∑ b, (y b : P) * ∑ l, (A b l : P) * η (h' l)‖)
    (y : Fin d → P) (a : Fin d) :
    ‖y a‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ b, y b • ∑ l, (A b l : P) • restrictToFiber (j := j) (Y.S.Φ (h' l))) := by
  have : CompleteSpace P := Desingularization.AbsorbingWords.HahnSeriesApproximation.completeSpace_of_sphericallyComplete Y.T.big.sph
  have hc := Y.hull_matrix_compatible d h' A horth y a
  obtain ⟨e, Ψ, ⟨c, hcA, hc0, hcΨ⟩, hΨ⟩ := Y.Hj_over
  set G := ∑ b, y b • ∑ l, (A b l : P) • Y.Hj.ex (h' l) with hG
  have hGb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs G := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun b _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _
    fun l _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ (hasBoundedCoeffs_of_isRestricted (Y.Hj.restr _)))
  have hs : HasSubst c := hasSubst_of_constantCoeff_zero hc0
  have hsub : subst c G = ∑ b, y b • ∑ l, (A b l : P) • Ψ (h' l) := by
    rw [← substAlgHom_apply hs, hG, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smul, substAlgHom_apply, hcΨ]
  refine hc.trans ((supNorm_le_supNorm_subst_of_isPolydiscAutomorphism hcA hc0 hGb).trans (le_of_eq ?_))
  rw [hsub]
  apply supNorm_eq_of_coeff_mapDomain_eq e
  intro I
  simp only [map_sum, MvPowerSeries.coeff_smul, hΨ]

omit [IsUltrametricDist P] [Algebra k P] in
lemma coeff_restrictToFiber (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) (J : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) :
    coeff J (restrictToFiber (j := j) F) = coeff (Finsupp.mapDomain Subtype.val J) F := rfl

lemma norm_coeff_sum_smul_restrictToFiber_le (hT1 : ∀ (h : Y.S.M) (x : Y.KKj), (x : P) = η h → Y.tayj x = Y.S.Φ h)
    (hT2 : ∀ h : Y.S.M, η h ∈ Y.KKj)
    (hT3 : ∀ x : Y.KKj, (x : P) ∈ Y.Kj → Desingularization.NonarchimedeanAnalysis.VarsSubset {m : Fin n | (m : ℕ) < j} (Y.tayj x))
    {d : ℕ} (h' : Fin d → Y.S.M) (A : Fin d → Y.Kj) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) :
    ‖coeff I (∑ l, (A l : P) • restrictToFiber (j := j) (Y.S.Φ (h' l)))‖ ≤ ‖∑ l, (A l : P) * η (h' l)‖ := by
  let incl : Y.Kj →+* Y.KKj := Subfield.inclusion Y.Kj_le
  let yK : Fin d → Y.KKj := fun l => ⟨η (h' l), hT2 (h' l)⟩
  set x : Y.KKj := ∑ l, incl (A l) * yK l with hx
  have hxP : (x : P) = ∑ l, (A l : P) * η (h' l) := by
    rw [hx, AddSubmonoidClass.coe_finsetSum]; rfl
  have hfib : restrictToFiber (j := j) (Y.tayj x) = ∑ l, (A l : P) • restrictToFiber (j := j) (Y.S.Φ (h' l)) := by
    rw [hx, map_sum]
    simp only [map_mul]
    rw [show (∑ l, Y.tayj (incl (A l)) * Y.tayj (yK l)) = ∑ l, Y.tayj (incl (A l)) * Y.S.Φ (h' l) from
      Finset.sum_congr rfl fun l _ => by rw [hT1 (h' l) (yK l) rfl]]
    ext J
    rw [coeff_restrictToFiber]
    simp only [map_sum, MvPowerSeries.coeff_smul]
    refine Finset.sum_congr rfl fun l _ => ?_
    have := congrArg (coeff (R := P) J) (restrictToFiber_mul_of_varsSubset (j := j) (hT3 (incl (A l)) (A l).2) (Y.S.Φ (h' l)))
    rw [MvPowerSeries.coeff_smul, Y.tayj_c] at this
    exact this
  rw [← hfib, ← hxP]
  exact Y.tayj_le x _

end
end Desingularization.LogResolution.AnalyticFrames.RootComponentDecomposition

end FiberSupNorm
