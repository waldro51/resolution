import Desingularization.LogResolution.ContractionFlows.OverconvergenceCriteria
import Desingularization.CompleteValuedFields.EvalTsum

section EvalTsumTailBound

open MvPowerSeries Filter
open scoped Topology

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.UltrafilterEvaluation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

theorem completeSpace_of_sphericallyComplete {F : Type*} [PseudoMetricSpace F] (h : Desingularization.AbsorbingWords.SphericallyComplete F) :
    CompleteSpace F := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  choose M hM using fun n : ℕ => Metric.cauchySeq_iff'.1 hu (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨z, hz⟩ := h (Set.range fun n : ℕ => (u (M n), 1 / ((n : ℝ) + 1))) (Set.range_nonempty _) (by
    rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩
    exact ⟨u (max (M n) (M m)), (hM n _ (le_max_left _ _)).le, (hM m _ (le_max_right _ _)).le⟩)
  refine ⟨z, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
  refine ⟨M n, fun m hm => ?_⟩
  have h1 := hM n m hm
  have h2 : dist z (u (M n)) ≤ 1 / ((n : ℝ) + 1) := Set.mem_iInter₂.1 hz _ ⟨n, rfl⟩
  have := dist_triangle_right (u m) z (u (M n))
  linarith

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

lemma norm_tsum_sub_sum_le {ι : Type*} {t : ι → P} (hs : Summable t) (F : Finset ι) {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ i ∉ F, ‖t i‖ ≤ B) : ‖∑' i, t i - ∑ i ∈ F, t i‖ ≤ B := by
  rw [← hs.sum_add_tsum_compl (s := F), add_sub_cancel_left]
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le hB fun i => h i.1 fun hi => i.2 (Finset.mem_coe.2 hi)

noncomputable def degreeLeFinset (j N : ℕ) : Finset (Fin j →₀ ℕ) := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.finite_setOf_degree_le (σ := Fin j) N).toFinset

lemma mem_degreeLeFinset {j N : ℕ} {I : Fin j →₀ ℕ} : I ∈ degreeLeFinset j N ↔ I.degree ≤ N := by simp [degreeLeFinset]

lemma norm_evalTsum_sub_sum_le {j : ℕ} {a : Fin j → P} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (ha : ∀ m, ‖a m‖ ≤ ρ) {f : MvPowerSeries (Fin j) P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (N : ℕ) :
    ‖Desingularization.NonarchimedeanAnalysis.evalTsum a f - ∑ I ∈ degreeLeFinset j N, coeff I f * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval a I‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm f * ρ ^ (N + 1) := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]
  apply norm_tsum_sub_sum_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_monomialEval (fun m => (ha m).trans_lt hρ1) hf) _
    (mul_nonneg (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) (pow_nonneg hρ0 _))
  intro I hI
  have hd : N + 1 ≤ I.degree := by rw [mem_degreeLeFinset] at hI; omega
  exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_mul_monomialEval_le hρ0 ha hf I).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ0 hρ1.le hd) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _))

end

section
variable {P Q : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q] {R : Subring (ℕ → P)}

def evalSeq (R : Subring (ℕ → P)) (n : ℕ) : R →+* P := (Pi.evalRingHom (fun _ : ℕ => P) n).comp R.subtype

lemma evalSeq_apply (n : ℕ) (x : R) : evalSeq R n x = (x : ℕ → P) n := rfl

lemma evalTsum_map_eq_apply_of_tendsto (Ψ : R →+* Q) (U : Ultrafilter ℕ) (ι : P →+* Q)
    (hlim : ∀ x : R, Tendsto (fun n => ‖(x : ℕ → P) n‖) U (𝓝 ‖Ψ x‖))
    (hconst : ∀ (c : P) (h : (fun _ : ℕ => c) ∈ R), Ψ ⟨fun _ => c, h⟩ = ι c)
    (hC : ∀ c : P, (fun _ : ℕ => c) ∈ R)
    {j : ℕ} {f : MvPowerSeries (Fin j) P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (a : ℕ → Fin j → P) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) (ha : ∀ n m, ‖a n m‖ ≤ ρ) (aS : ∀ m, (fun n => a n m) ∈ R)
    (xS : (fun n => Desingularization.NonarchimedeanAnalysis.evalTsum (a n) f) ∈ R) :
    Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => Ψ ⟨_, aS m⟩) (map ι f) = Ψ ⟨_, xS⟩ := by
  have ha₀ : ∀ m, ‖Ψ ⟨_, aS m⟩‖ ≤ ρ := fun m =>
    le_of_tendsto (hlim _) (Eventually.of_forall fun n => ha n m)
  have hιn : ∀ c : P, ‖ι c‖ = ‖c‖ := fun c => by
    rw [← hconst c (hC c)]; exact tendsto_nhds_unique (hlim _) tendsto_const_nhds
  have hbf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map ι f) := ⟨Desingularization.NonarchimedeanAnalysis.supNorm f, fun I => by rw [coeff_map, hιn]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf I⟩
  have hsup : Desingularization.NonarchimedeanAnalysis.supNorm (map ι f) ≤ Desingularization.NonarchimedeanAnalysis.supNorm f :=
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) fun I => by rw [coeff_map, hιn]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf I
  let s : ℕ → R := fun N => ∑ I ∈ degreeLeFinset j N, ⟨_, hC (coeff I f)⟩ * I.prod fun m e => (⟨_, aS m⟩ : R) ^ e
  have hΨs : ∀ N, Ψ (s N) = ∑ I ∈ degreeLeFinset j N, coeff I (map ι f) * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (fun m => Ψ ⟨_, aS m⟩) I :=
    fun N => by simp only [s, map_sum, map_mul, Finsupp.prod, map_prod, map_pow, hconst, coeff_map, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval]
  have hev : ∀ N n, evalSeq R n (s N) = ∑ I ∈ degreeLeFinset j N, coeff I f * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (a n) I := fun N n => by
    simp only [s, map_sum, map_mul, Finsupp.prod, map_prod, map_pow, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval]; rfl
  have hb : ∀ N, ‖Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => Ψ ⟨_, aS m⟩) (map ι f) - Ψ ⟨_, xS⟩‖ ≤
      2 * Desingularization.NonarchimedeanAnalysis.supNorm f * ρ ^ (N + 1) := fun N => by
    have h1 : ‖Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => Ψ ⟨_, aS m⟩) (map ι f) - Ψ (s N)‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm f * ρ ^ (N + 1) := by
      rw [hΨs]; exact (norm_evalTsum_sub_sum_le hρ0 hρ1 ha₀ hbf N).trans
        (mul_le_mul_of_nonneg_right hsup (pow_nonneg hρ0 _))
    have h2 : ‖Ψ (s N) - Ψ ⟨_, xS⟩‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm f * ρ ^ (N + 1) := by
      rw [norm_sub_rev, ← map_sub]
      refine le_of_tendsto (hlim _) (Eventually.of_forall fun n => ?_)
      change ‖evalSeq R n (⟨_, xS⟩ - s N)‖ ≤ _
      rw [map_sub, hev]
      exact norm_evalTsum_sub_sum_le hρ0 hρ1 (ha n) hf N
    linarith [norm_sub_le_norm_sub_add_norm_sub (Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => Ψ ⟨_, aS m⟩) (map ι f)) (Ψ (s N))
      (Ψ ⟨_, xS⟩)]
  have hT : Tendsto (fun N : ℕ => 2 * Desingularization.NonarchimedeanAnalysis.supNorm f * ρ ^ (N + 1)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).comp
      (tendsto_add_atTop_nat 1)).const_mul (2 * Desingularization.NonarchimedeanAnalysis.supNorm f)
  have h0 := ge_of_tendsto' hT hb
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)

end

end Desingularization.LogResolution.ArtinSchreierFlows.UltrafilterEvaluation

end EvalTsumTailBound

section UltrafilterLimit

open MvPowerSeries Filter
open scoped Topology

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.UltrafilterEvaluation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

theorem exists_ringHom_tendsto_norm_ultrafilter {k P : Type u} [Field k] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    (hBig : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (hC : Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames.RescaledUltralimitExists.{u}) (hB : Desingularization.LogResolution.FiberSystems.ExistsBigIsometricExtension k) (U : Ultrafilter ℕ) :
    ∃ (E : Desingularization.LogResolution.DeckTransformations.BigIsometricExtension k P) (R : Subring (ℕ → P)) (Ψ : R →+* E.Q),
      (∀ x : ℕ → P, (∃ B : ℝ, ∀ n, ‖x n‖ ≤ B) → x ∈ R) ∧
      (∀ x : R, Tendsto (fun n => ‖(x : ℕ → P) n‖) U (𝓝 ‖Ψ x‖)) ∧
      (∀ (c : P) (h : (fun _ : ℕ => c) ∈ R), Ψ ⟨fun _ => c, h⟩ = E.i c) := by
  obtain ⟨K, _, _, R, π, -, hmem, hlim⟩ := hC (fun _ : ℕ => P) (fun _ => 1) U (fun _ => one_pos)
  have hmem' : ∀ x : ℕ → P, (∃ B : ℝ, ∀ n, ‖x n‖ ≤ B) → x ∈ R := fun x ⟨B, hB⟩ =>
    (hmem x).2 ⟨B, fun n => (hB n).trans (by rw [mul_one]; linarith [Real.add_one_le_exp B])⟩
  have hlim' : ∀ x : R, Tendsto (fun n => ‖(x : ℕ → P) n‖) U (𝓝 ‖π x‖) := fun x => by
    simpa using hlim x
  have hc : ∀ c : P, (fun _ : ℕ => c) ∈ R := fun c => hmem' _ ⟨‖c‖, fun _ => le_rfl⟩
  let d : P →+* R := RingHom.codRestrict (Pi.constRingHom ℕ P) R hc
  have hdn : ∀ c, ‖π (d c)‖ = ‖c‖ := fun c =>
    tendsto_nhds_unique (hlim' (d c)) tendsto_const_nhds
  let _ : Algebra k K := ((π.comp d).comp (algebraMap k P)).toAlgebra
  obtain ⟨Q, _, _, _, i, hQ, hiso, -⟩ := hB K (fun c hc0 => by
    rw [RingHom.algebraMap_toAlgebra]; simp only [RingHom.comp_apply]; rw [hdn]
    exact hBig.triv c hc0) 0
  let ι : P →ₐ[k] Q :=
    { toRingHom := i.toRingHom.comp (π.comp d), commutes' := fun c => i.commutes c }
  refine ⟨{ Q := Q, big := hQ, i := ι, iso := fun x => (hiso _).trans (hdn x) }, R,
    i.toRingHom.comp π, hmem', fun x => ?_, fun c h => rfl⟩
  show Tendsto _ _ (𝓝 ‖i (π x)‖)
  rw [hiso]; exact hlim' x

lemma tendsto_norm_sub_nhds_one {P : Type u} [NormedField P] [IsUltrametricDist P] (b : ℕ → P)
    (hb1 : ∀ n, ‖b n‖ < 1) (hbr : ∀ n : ℕ, 1 - 1 / ((n : ℝ) + 1) < ‖b n‖) (c : P) (hc : ‖c‖ ≤ 1) :
    Tendsto (fun n => ‖b n - c‖) atTop (𝓝 1) := by
  have hr : Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
  have hup : ∀ n, ‖b n - c‖ ≤ 1 := fun n => by
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (by rw [norm_neg]; exact max_le (hb1 n).le hc)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hr tendsto_const_nhds ?_
    (Eventually.of_forall hup)
  rcases hc.lt_or_eq with hlt | heq
  · filter_upwards [hr.eventually (lt_mem_nhds hlt)] with n hn
    have h := IsUltrametricDist.norm_add_le_max (b n - c) c
    rw [sub_add_cancel] at h
    rcases le_max_iff.1 h with h' | h'
    · linarith [hbr n]
    · linarith [hbr n]
  · refine Eventually.of_forall fun n => ?_
    have h := IsUltrametricDist.norm_add_le_max (c - b n) (b n)
    rw [sub_add_cancel, norm_sub_rev] at h
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    rcases le_max_iff.1 h with h' | h'
    · linarith
    · linarith [hb1 n]

end Desingularization.LogResolution.ArtinSchreierFlows.UltrafilterEvaluation

end UltrafilterLimit

section RescaledUltralimit

open MvPowerSeries Filter
open scoped Topology

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

theorem lineParamBoundedOfNotOverconvergent_of_rescaledUltralimitExists {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hR : OverconvergentOfGaussPointFiber k) (hC : Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames.RescaledUltralimitExists.{u}) (hB : Desingularization.LogResolution.FiberSystems.ExistsBigIsometricExtension k) : LineParamBoundedOfNotOverconvergent k := by
  intro P _ _ _ j β i lam φ hBig hlam hbdd hjac hinj hflow hno ρ hρ
  by_contra hcon
  push Not at hcon
  choose b a hb1 ha hev hbr using fun n : ℕ =>
    hcon (1 - 1 / ((n : ℝ) + 1)) (by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith)
  apply hno
  have : CompleteSpace P := UltrafilterEvaluation.completeSpace_of_sphericallyComplete hBig.sph
  obtain ⟨E, R, Ψ, hmem, hlim, hconst⟩ := UltrafilterEvaluation.exists_ringHom_tendsto_norm_ultrafilter hBig hC hB (Filter.hyperfilter ℕ)
  have : CompleteSpace E.Q := UltrafilterEvaluation.completeSpace_of_sphericallyComplete E.big.sph
  have hρ'0 : 0 ≤ max ρ 0 := le_max_right _ _
  have hρ'1 : max ρ 0 < 1 := max_lt hρ one_pos
  have ha' : ∀ n m, ‖a n m‖ ≤ max ρ 0 := fun n m => (ha n m).trans (le_max_left _ _)
  have hC' : ∀ c : P, (fun _ : ℕ => c) ∈ R := fun c => hmem _ ⟨‖c‖, fun _ => le_rfl⟩
  have bS : (fun n => b n) ∈ R := hmem _ ⟨1, fun n => (hb1 n).le⟩
  have aS : ∀ m, (fun n => a n m) ∈ R := fun m => hmem _ ⟨1, fun n => (ha' n m).trans hρ'1.le⟩
  have hU : (↑(Filter.hyperfilter ℕ) : Filter ℕ) ≤ atTop :=
    Filter.hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le
  refine hR P j β i lam φ hBig hlam hbdd hjac hinj hflow E (Ψ ⟨_, bS⟩) (fun m => Ψ ⟨_, aS m⟩)
    ?_ ?_ ?_
  · intro c hc
    rw [← hconst c (hC' c), ← map_sub]
    exact tendsto_nhds_unique (hlim _) ((UltrafilterEvaluation.tendsto_norm_sub_nhds_one b hb1 hbr c hc).mono_left hU)
  · intro m
    exact lt_of_le_of_lt (le_of_tendsto (hlim _) (Eventually.of_forall fun n => ha' n m)) hρ'1
  · intro m
    have xS : (fun n => Desingularization.NonarchimedeanAnalysis.evalTsum (a n) (β m)) ∈ R := hmem _ ⟨Desingularization.NonarchimedeanAnalysis.supNorm (β m), fun n =>
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_supNorm (fun m' => (ha' n m').trans hρ'1.le) _ (hbdd m)⟩
    rw [UltrafilterEvaluation.evalTsum_map_eq_apply_of_tendsto Ψ _ (E.i : P →+* E.Q) hlim hconst hC' (hbdd m) a hρ'0 hρ'1 ha' aS xS]
    have hx : (⟨_, xS⟩ : R) = ⟨_, hC' (constantCoeff (β m))⟩ +
        if m = i then ⟨_, hC' lam⟩ * ⟨_, bS⟩ else 0 := by
      apply Subtype.ext
      funext n
      show Desingularization.NonarchimedeanAnalysis.evalTsum (a n) (β m) = _
      rw [hev n m]
      split_ifs <;> rfl
    rw [hx]
    split_ifs
    · rw [map_add, map_mul, hconst, hconst]
    · rw [map_add, map_zero, hconst]

end Desingularization.LogResolution.ArtinSchreierFlows

end RescaledUltralimit
