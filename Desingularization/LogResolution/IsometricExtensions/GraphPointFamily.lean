module

public import Desingularization.LogResolution.IsometricExtensions.GaussPointLimit

@[expose] public section

section LimitOfSeriesEvaluation

open scoped Topology
open Filter MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.UltralimitOfGraphPoints

variable {ι : Type u} {H : ι → Type u} [∀ a, NormedField (H a)] [∀ a, IsUltrametricDist (H a)]
  [∀ a, CompleteSpace (H a)] {U : Ultrafilter ι} (D : Ultralimit H U) {j : ℕ}

lemma exists_finset_mul_pow_degree_le {C r : ℝ} (hC : 0 ≤ C) (hr0 : 0 ≤ r) (hr : r < 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ F : Finset (Fin j →₀ ℕ), ∀ I ∉ F, C * r ^ I.degree ≤ ε := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε (by linarith : (0:ℝ) < C + 1)) hr
  refine ⟨(Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.finite_setOf_degree_le (σ := Fin j) N).toFinset, fun I hI => ?_⟩
  simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq, not_le] at hI
  have h1 : r ^ I.degree ≤ r ^ N := pow_le_pow_of_le_one hr0 hr.le hI.le
  have h2 : (C + 1) * r ^ N < ε := by rwa [lt_div_iff₀' (by linarith)] at hN
  nlinarith [pow_nonneg hr0 I.degree, pow_nonneg hr0 N]

variable {E : Type u} [NormedField E]

lemma norm_evalTsum_map_le {K : Type u} [NormedField K] [IsUltrametricDist K] (g : E →+* K)
    (hg : ∀ x, ‖g x‖ = ‖x‖) (f : MvPowerSeries (Fin j) E) (e : Fin j → K) {B C r : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hr0 : 0 ≤ r) (hr : r ≤ 1)
    (he : ∀ m, ‖e m‖ ≤ B) (hf : ∀ I, ‖coeff I f‖ * B ^ I.degree ≤ C * r ^ I.degree) :
    ‖Desingularization.NonarchimedeanAnalysis.evalTsum e (map g f)‖ ≤ C :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le hC fun I => by
    rw [coeff_map, norm_mul, hg]
    calc ‖coeff I f‖ * ‖Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval e I‖ ≤ ‖coeff I f‖ * B ^ I.degree :=
          mul_le_mul_of_nonneg_left (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_monomialEval_le_pow_degree hB he I) (norm_nonneg _)
      _ ≤ C * r ^ I.degree := hf I
      _ ≤ C * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hr0 hr) hC
      _ = C := mul_one C

theorem Ultralimit.limitMap_mkBounded_evalTsum (g : ∀ a, E →+* H a) (hg : ∀ a x, ‖g a x‖ = ‖x‖) (f : MvPowerSeries (Fin j) E)
    (e : ∀ a, Fin j → H a) {B C r : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hr0 : 0 ≤ r) (hr : r < 1)
    (he : ∀ a m, ‖e a m‖ ≤ B) (hf : ∀ I, ‖coeff I f‖ * B ^ I.degree ≤ C * r ^ I.degree)
    (hb : ∃ K : ℝ, ∀ a, ‖Desingularization.NonarchimedeanAnalysis.evalTsum (e a) (map (g a) f)‖ ≤ K) :
    D.φ (D.mkBounded (fun a => Desingularization.NonarchimedeanAnalysis.evalTsum (e a) (map (g a) f)) hb) =
      Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => D.φ (D.boundedVector e B he m)) (map (D.φ.comp (D.piRingHom g fun a x => (hg a x).le)) f) := by
  have hterm : ∀ a I, ‖coeff I (map (g a) f) * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (e a) I‖ ≤ C * r ^ I.degree := fun a I => by
    rw [coeff_map, norm_mul, hg]
    exact (mul_le_mul_of_nonneg_left (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_monomialEval_le_pow_degree hB (he a) I) (norm_nonneg _)).trans (hf I)
  set t : (Fin j →₀ ℕ) → D.R := fun I => D.piRingHom g (fun a x => (hg a x).le) (coeff I f) * monomialEval (D.boundedVector e B he) I
  have ht : ∀ I a, ((t I : D.R) : ∀ a, H a) a = coeff I (map (g a) f) * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (e a) I := fun I a => by
    simp only [t, Subring.coe_mul, Pi.mul_apply, Ultralimit.monomialEval_apply, Ultralimit.piRingHom_apply, coeff_map]; rfl
  have hs := D.hasSum_limitMap t (D.mkBounded _ hb) (fun a => by
      simp only [ht, Ultralimit.coe_mkBounded]
      exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_of_norm_le_geometric hr0 hr (hterm a)).hasSum)
    (fun ε hε => by
      obtain ⟨F, hF⟩ := exists_finset_mul_pow_degree_le (j := j) hC hr0 hr ε hε
      exact ⟨F, fun I hI a => by rw [ht]; exact (hterm a I).trans (hF I hI)⟩)
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, ← hs.tsum_eq]
  refine tsum_congr fun I => ?_
  simp only [t, map_mul, Ultralimit.limitMap_monomialEval, coeff_map, RingHom.comp_apply]

end Desingularization.LogResolution.FiberSystems.UltralimitOfGraphPoints

end LimitOfSeriesEvaluation

section GraphPointLimit

open scoped Topology
open Filter MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.UltralimitOfGraphPoints

variable {ι : Type u} {H : ι → Type u} [∀ a, NormedField (H a)] [∀ a, IsUltrametricDist (H a)]
  [∀ a, CompleteSpace (H a)] {U : Ultrafilter ι} (D : Ultralimit H U) {j p : ℕ} {P : Type u} [NormedField P]
  {G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P} {β : Fin j → G.O} {Kh : Subfield G.E} {γ : ℝ} (L : TowerLevel p G β Kh γ)

lemma norm_coeff_taylor_sub_C_le (a : G.E) (I : Fin j →₀ ℕ) : ‖coeff I (G.taylor a - C a)‖ ≤ ‖a‖ := by
  rw [map_sub, coeff_C]
  split_ifs with h
  · subst h
    rw [coeff_zero_eq_constantCoeff_apply, G.constantCoeff_taylor, sub_self, norm_zero]
    exact norm_nonneg _
  · rw [sub_zero]
    exact G.norm_coeff_taylor_le a I

lemma norm_coeff_inverseSeries_mul_pow_le {l : ℝ} (hγ : 0 < γ) (hl0 : 0 ≤ l) (m : Fin j) (I : Fin j →₀ ℕ) :
    ‖coeff I (L.s m)‖ * l ^ I.degree ≤ γ * (l / γ ^ 2) ^ I.degree := by
  have h := L.s_le m I
  have hl : l ^ I.degree = (l / γ ^ 2) ^ I.degree * γ ^ (2 * I.degree) := by
    rw [pow_mul, ← mul_pow, div_mul_cancel₀ _ (by positivity)]
  rw [hl, ← mul_assoc, mul_comm (‖coeff I (L.s m)‖), mul_assoc]
  rw [mul_comm γ]
  exact mul_le_mul_of_nonneg_left h (pow_nonneg (by positivity) _)

theorem Ultralimit.isGraphPoint_limit {l : ℝ} (hγ : 0 < γ) (hl0 : 0 ≤ l) (hlγ : l < γ ^ 2)
    (ιf : ∀ a, G.E →+* H a) (hι : ∀ a x, ‖ιf a x‖ = ‖x‖)
    (xf : ∀ a, Fin j → H a) (hx : ∀ a m, ‖xf a m‖ ≤ l)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) (ef : ∀ a, Fin j → H a) (he : ∀ a m, ‖ef a m‖ ≤ ρ)
    (Tf : ∀ a, G.E →+* H a) (hT : ∀ a x, ‖Tf a x‖ = ‖x‖)
    (hpt : ∀ a, L.IsGraphPoint (ιf a) (xf a) (ef a) (Tf a)) :
    L.IsGraphPoint (D.φ.comp (D.piRingHom ιf fun a x => (hι a x).le)) (fun m => D.φ (D.boundedVector xf l hx m))
      (fun m => D.φ (D.boundedVector ef ρ he m)) (D.φ.comp (D.piRingHom Tf fun a x => (hT a x).le)) := by
  have hr0 : 0 ≤ l / γ ^ 2 := by positivity
  have hr1 : l / γ ^ 2 < 1 := (div_lt_one (by positivity)).2 hlγ
  have hισ : ∀ a x, ‖((ιf a).comp L.σ) x‖ = ‖x‖ := fun a x => by
    rw [RingHom.comp_apply, hι]; exact L.sig.1 x
  refine ⟨fun m => lt_of_le_of_lt (D.norm_limitMap_le_of_eventually (Eventually.of_forall fun a => he a m)) hρ,
    fun m => ?_, fun x => ?_⟩
  · set f := G.taylor (G.ψ (L.w m)) - C (G.ψ (L.w m))
    have hf : ∀ I, ‖coeff I f‖ * ρ ^ I.degree ≤ ‖G.ψ (L.w m)‖ * ρ ^ I.degree := fun I =>
      mul_le_mul_of_nonneg_right (norm_coeff_taylor_sub_C_le _ I) (pow_nonneg hρ0 _)
    have hbL : ∃ K : ℝ, ∀ a, ‖Desingularization.NonarchimedeanAnalysis.evalTsum (ef a) (map (ιf a) f)‖ ≤ K :=
      ⟨_, fun a => norm_evalTsum_map_le _ (hι a) f (ef a) hρ0 (norm_nonneg _) hρ0 hρ.le (he a) hf⟩
    have hs : ∀ I, ‖coeff I (L.s m)‖ * l ^ I.degree ≤ γ * (l / γ ^ 2) ^ I.degree :=
      norm_coeff_inverseSeries_mul_pow_le L hγ hl0 m
    have hbR : ∃ K : ℝ, ∀ a, ‖Desingularization.NonarchimedeanAnalysis.evalTsum (xf a) (map ((ιf a).comp L.σ) (L.s m))‖ ≤ K :=
      ⟨_, fun a => norm_evalTsum_map_le _ (hισ a) _ (xf a) hl0 hγ.le hr0 hr1.le (hx a) hs⟩
    have hL := D.limitMap_mkBounded_evalTsum ιf hι f ef hρ0 (norm_nonneg _) hρ0 hρ he hf hbL
    have hR := D.limitMap_mkBounded_evalTsum (fun a => (ιf a).comp L.σ) hισ (L.s m) xf hl0 hγ.le hr0 hr1 hx hs hbR
    calc _ = D.φ (D.mkBounded _ hbL) := hL.symm
      _ = D.φ (D.mkBounded _ hbR) := congrArg D.φ (Subtype.ext (funext fun a => (hpt a).2.1 m))
      _ = _ := hR
  · have hf : ∀ I, ‖coeff I (G.taylor x)‖ * ρ ^ I.degree ≤ ‖x‖ * ρ ^ I.degree := fun I =>
      mul_le_mul_of_nonneg_right (G.norm_coeff_taylor_le x I) (pow_nonneg hρ0 _)
    have hb : ∃ K : ℝ, ∀ a, ‖Desingularization.NonarchimedeanAnalysis.evalTsum (ef a) (map (ιf a) (G.taylor x))‖ ≤ K :=
      ⟨_, fun a => norm_evalTsum_map_le _ (hι a) _ (ef a) hρ0 (norm_nonneg _) hρ0 hρ.le (he a) hf⟩
    have h := D.limitMap_mkBounded_evalTsum ιf hι (G.taylor x) ef hρ0 (norm_nonneg _) hρ0 hρ he hf hb
    rw [← h]
    exact congrArg D.φ (Subtype.ext (funext fun a => (hpt a).2.2 x))

end Desingularization.LogResolution.FiberSystems.UltralimitOfGraphPoints

end GraphPointLimit

section MatrixDistanceLimit

open scoped Topology
open Filter Polynomial Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.LogResolution.FiberSystems.UltralimitOfGraphPoints

lemma inv_map_eq_map_inv {K L : Type*} [Field K] [Field L] {n : ℕ} (f : K →+* L) (M : Matrix (Fin n) (Fin n) K) :
    (M.map f)⁻¹ = (M⁻¹).map f := by
  rw [Matrix.inv_def, Matrix.inv_def]
  have h1 : M.map f = f.mapMatrix M := rfl
  rw [h1, ← RingHom.map_adjugate, ← RingHom.map_det]
  ext a b
  simp [Matrix.smul_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Ring.inverse_eq_inv, map_inv₀]

lemma map_mul_inv_map_apply {K L : Type*} [Field K] [Field L] {n : ℕ} (M : Matrix (Fin n) (Fin n) K) (T₁ T₂ : K →+* L)
    (a b : Fin n) : (M.map T₂ * (M.map T₁)⁻¹) a b = ∑ c, T₂ (M a c) * T₁ (M⁻¹ c b) := by
  rw [inv_map_eq_map_inv, Matrix.mul_apply]; rfl

variable {ι : Type u} {H : ι → Type u} [∀ a, NormedField (H a)] {U : Ultrafilter ι} (D : Ultralimit H U)
  {j p : ℕ} {P : Type u} [NormedField P] {G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P}

lemma Ultralimit.exists_boundedFamilies_mul_inv_entry {n : ℕ} (M : Matrix (Fin n) (Fin n) G.E) (T₁ T₂ : ∀ a, G.E →+* H a)
    (h₁ : ∀ a x, ‖T₁ a x‖ ≤ ‖x‖) (h₂ : ∀ a x, ‖T₂ a x‖ ≤ ‖x‖) (a b : Fin n) :
    ∃ y : D.R, (∀ α, (y : ∀ α, H α) α = (M.map (T₂ α) * (M.map (T₁ α))⁻¹) a b) ∧
      D.φ y = (M.map (D.φ.comp (D.piRingHom T₂ h₂)) * (M.map (D.φ.comp (D.piRingHom T₁ h₁)))⁻¹) a b := by
  refine ⟨∑ c, D.piRingHom T₂ h₂ (M a c) * D.piRingHom T₁ h₁ (M⁻¹ c b), fun α => ?_, ?_⟩
  · rw [map_mul_inv_map_apply, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]; rfl
  · rw [map_mul_inv_map_apply, map_sum]; simp only [map_mul, RingHom.comp_apply]

lemma Ultralimit.matrixDistanceLE_limit_of_eventually {n : ℕ} (M : Matrix (Fin n) (Fin n) G.E) (T₁ T₂ : ∀ a, G.E →+* H a)
    (h₁ : ∀ a x, ‖T₁ a x‖ ≤ ‖x‖) (h₂ : ∀ a x, ‖T₂ a x‖ ≤ ‖x‖) {c : ℝ}
    (h : ∀ᶠ α in (U : Filter ι), Desingularization.NonarchimedeanAnalysis.Polydisc.MatrixDistanceLE G M (T₁ α) (T₂ α) c) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.MatrixDistanceLE G M (D.φ.comp (D.piRingHom T₁ h₁)) (D.φ.comp (D.piRingHom T₂ h₂)) c := by
  obtain ⟨α₀, hα₀⟩ := h.exists
  refine ⟨hα₀.1, fun a b => ⟨?_, ?_⟩⟩
  · obtain ⟨y, hy, hφ⟩ := D.exists_boundedFamilies_mul_inv_entry M T₁ T₂ h₁ h₂ a b
    rw [← hφ]; exact D.norm_limitMap_le_of_eventually (h.mono fun α hα => by rw [hy]; exact (hα.2 a b).1)
  · obtain ⟨y, hy, hφ⟩ := D.exists_boundedFamilies_mul_inv_entry M T₂ T₁ h₂ h₁ a b
    rw [← hφ]; exact D.norm_limitMap_le_of_eventually (h.mono fun α hα => by rw [hy]; exact (hα.2 a b).2)

lemma Ultralimit.eventually_matrixDistanceLE_of_lt {n : ℕ} (M : Matrix (Fin n) (Fin n) G.E) (T₁ T₂ : ∀ a, G.E →+* H a)
    (h₁ : ∀ a x, ‖T₁ a x‖ ≤ ‖x‖) (h₂ : ∀ a x, ‖T₂ a x‖ ≤ ‖x‖) {c₁ c₂ : ℝ}
    (h : Desingularization.NonarchimedeanAnalysis.Polydisc.MatrixDistanceLE G M (D.φ.comp (D.piRingHom T₁ h₁)) (D.φ.comp (D.piRingHom T₂ h₂)) c₁) (hc : c₁ < c₂) :
    ∀ᶠ α in (U : Filter ι), Desingularization.NonarchimedeanAnalysis.Polydisc.MatrixDistanceLE G M (T₁ α) (T₂ α) c₂ := by
  have h1 : ∀ a b, ∀ᶠ α in (U : Filter ι), ‖(M.map (T₂ α) * (M.map (T₁ α))⁻¹) a b‖ ≤ c₂ ∧
      ‖(M.map (T₁ α) * (M.map (T₂ α))⁻¹) a b‖ ≤ c₂ := fun a b => by
    obtain ⟨y, hy, hφ⟩ := D.exists_boundedFamilies_mul_inv_entry M T₁ T₂ h₁ h₂ a b
    obtain ⟨y', hy', hφ'⟩ := D.exists_boundedFamilies_mul_inv_entry M T₂ T₁ h₂ h₁ a b
    have e1 := D.eventually_norm_lt_of_norm_limitMap_lt (x := y) (c := c₂) (by rw [hφ]; exact lt_of_le_of_lt (h.2 a b).1 hc)
    have e2 := D.eventually_norm_lt_of_norm_limitMap_lt (x := y') (c := c₂) (by rw [hφ']; exact lt_of_le_of_lt (h.2 a b).2 hc)
    filter_upwards [e1, e2] with α k1 k2
    rw [hy] at k1; rw [hy'] at k2; exact ⟨k1.le, k2.le⟩
  have h2 : ∀ᶠ α in (U : Filter ι), ∀ a b, ‖(M.map (T₂ α) * (M.map (T₁ α))⁻¹) a b‖ ≤ c₂ ∧
      ‖(M.map (T₁ α) * (M.map (T₂ α))⁻¹) a b‖ ≤ c₂ :=
    Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun b => h1 a b
  filter_upwards [h2] with α hα
  exact ⟨h.1.trans hc.le, hα⟩

end Desingularization.LogResolution.FiberSystems.UltralimitOfGraphPoints

end MatrixDistanceLimit

section DistanceLimit

namespace Desingularization.LogResolution.FiberSystems.UltralimitOfGraphPoints

variable {j : ℕ}

lemma norm_apply_le_of_norm_le {E : Type*} [NormedField E] {e : Fin j → E} {ρ : ℝ} (h : ‖e‖ ≤ ρ) (m : Fin j) :
    ‖e m‖ ≤ ρ :=
  le_trans (norm_le_pi_norm e m) h

end Desingularization.LogResolution.FiberSystems.UltralimitOfGraphPoints

end DistanceLimit

section GraphPointFamily

namespace Desingularization.LogResolution.FiberSystems.UltralimitOfGraphPoints

lemma exists_injective_fin_of_le_encard {X : Type*} (s : Set X) (N : ℕ) (h : (N : ℕ∞) ≤ s.encard) :
    ∃ g : Fin N → X, Function.Injective g ∧ ∀ i, g i ∈ s := by
  obtain ⟨t, hts, htc⟩ := Set.exists_subset_encard_eq h
  have hfin : t.Finite := Set.finite_of_encard_eq_coe htc
  have hn : Nat.card t = N := by
    rw [Nat.card_coe_set_eq]
    have := hfin.cast_ncard_eq
    rw [htc] at this
    exact_mod_cast this
  have := hfin.to_subtype
  let eqv := (Finite.equivFin t).trans (finCongr hn)
  exact ⟨fun i => (eqv.symm i).1, Subtype.val_injective.comp eqv.symm.injective,
    fun i => hts (eqv.symm i).2⟩

end Desingularization.LogResolution.FiberSystems.UltralimitOfGraphPoints

end GraphPointFamily
