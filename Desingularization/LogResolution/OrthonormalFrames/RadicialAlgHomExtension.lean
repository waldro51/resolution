module

public import Desingularization.LogResolution.OrthonormalFrames.SeriesEmbeddingCompletion

@[expose] public section

section RadicialBasisFieldRange

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.DeckTransformations.VerticalExpansion
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {p n j : ℕ} {P : Type u} [NormedField P] (hj : j ≤ n) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (Gn : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p n P)
  {N H H2 Q : Type u} [NormedField N] [NormedField H] [NormedField H2] [NormedField Q]
  (f' : G.E →+* H) (hf' : ∀ x, ‖f' x‖ = ‖x‖)
  (O2 : Subring (MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) H)) (hO2 : ∀ f, f ∈ O2 ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (ζ : O2 →+* H2)
  (χ : H2 →+* Q) (f : G.E →+* N) (σ' : N →+* H) (σ : G.E →+* G.E) (hcomm : f'.comp σ = σ'.comp f)
  {d : ℕ} (bas : Fin d → G.O)

lemma fieldRange_eq_sup_closure (hspanH : ∀ x : H, ∃ c : Fin d → N, x = ∑ i, σ' (c i) * f' (G.ψ (bas i))) :
    (χ.comp (constCompletion O2 hO2 ζ)).fieldRange = (χ.comp ((constCompletion O2 hO2 ζ).comp σ')).fieldRange ⊔
      Subfield.closure {x | ∃ (F : Gn.O) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) = baseToAll hj g ∧
        x = χ (seriesEmbeddingCompletion hj G Gn f' hf' O2 hO2 ζ F)} := by
  apply le_antisymm
  · rintro x ⟨h, rfl⟩
    obtain ⟨c, hc⟩ := hspanH h
    rw [RingHom.comp_apply, hc, map_sum, map_sum]
    refine Subfield.sum_mem _ fun i _ => ?_
    rw [map_mul, map_mul]
    refine Subfield.mul_mem _ (le_sup_left (b := Subfield.closure _) (⟨c i, rfl⟩ :
      χ (constCompletion O2 hO2 ζ (σ' (c i))) ∈ (χ.comp ((constCompletion O2 hO2 ζ).comp σ')).fieldRange)) (le_sup_right
        (a := (χ.comp ((constCompletion O2 hO2 ζ).comp σ')).fieldRange) (Subfield.subset_closure ?_))
    have hB := (G.O_eq _).1 (bas i).2
    refine ⟨⟨baseToAll hj (bas i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), (Gn.O_eq _).2 (Desingularization.LogResolution.AnalyticFrames.BlockHomogeneity.hasBoundedCoeffs_baseToAll hj hB)⟩, bas i, rfl, ?_⟩
    rw [seriesEmbeddingCompletion_of_eq_baseToAll hj G Gn f' hf' O2 hO2 ζ _ (bas i) rfl]
  · refine sup_le ?_ ((Subfield.closure_le).2 ?_)
    · rintro x ⟨y, rfl⟩
      exact ⟨σ' y, rfl⟩
    · rintro x ⟨F, g, hF, rfl⟩
      have hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g := hasBoundedCoeffs_of_baseToAll hj (hF ▸ (Gn.O_eq _).1 F.2)
      rw [seriesEmbeddingCompletion_of_eq_baseToAll hj G Gn f' hf' O2 hO2 ζ F ⟨g, (G.O_eq _).2 hg⟩ hF]
      exact ⟨_, rfl⟩

include hcomm hf' in
lemma exists_orthonormal_radicial_basis_fieldRange (hχ : ∀ x, ‖χ x‖ = ‖x‖)
    (hζ : ∀ f : O2, ‖ζ f‖ = Desingularization.NonarchimedeanAnalysis.supNorm (f : MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) H)) (hσ'i : ∀ x, ‖σ' x‖ = ‖x‖) (e : ℕ)
    (hradG : ∀ i, ∃ g : G.O, ‖G.ψ (bas i) ^ p ^ e - σ (G.ψ g)‖ < 1) (hbas1 : ∀ i, ‖G.ψ (bas i)‖ ≤ 1)
    (hspanH : ∀ x : H, ∃ c : Fin d → N, x = ∑ i, σ' (c i) * f' (G.ψ (bas i)))
    (horthH : ∀ (c : Fin d → N) i, ‖c i‖ ≤ ‖∑ i', σ' (c i') * f' (G.ψ (bas i'))‖) :
    ∃ (d e : ℕ) (b : Fin d → Q), (∀ i, b i ∈ (χ.comp (constCompletion O2 hO2 ζ)).fieldRange ∧ ‖b i‖ ≤ 1 ∧
      ∃ c ∈ (χ.comp ((constCompletion O2 hO2 ζ).comp σ')).fieldRange, ‖b i ^ p ^ e - c‖ < 1) ∧
    (∀ x ∈ (χ.comp (constCompletion O2 hO2 ζ)).fieldRange, ∃ c : Fin d → Q,
      (∀ i, c i ∈ (χ.comp ((constCompletion O2 hO2 ζ).comp σ')).fieldRange) ∧ x = ∑ i, c i * b i) ∧
    ∀ c : Fin d → Q, (∀ i, c i ∈ (χ.comp ((constCompletion O2 hO2 ζ).comp σ')).fieldRange) →
      ∀ i, ‖c i‖ ≤ ‖∑ i', c i' * b i'‖ := by
  have hk : ∀ y, ‖χ (constCompletion O2 hO2 ζ y)‖ = ‖y‖ := fun y => by rw [hχ, norm_constCompletion O2 hO2 ζ hζ]
  refine ⟨d, e, fun i => χ (constCompletion O2 hO2 ζ (f' (G.ψ (bas i)))), fun i => ⟨⟨_, rfl⟩, ?_, ?_⟩, ?_, ?_⟩
  · rw [hk, hf']
    exact hbas1 i
  · obtain ⟨g, hg⟩ := hradG i
    refine ⟨χ (constCompletion O2 hO2 ζ (σ' (f (G.ψ g)))), ⟨_, rfl⟩, ?_⟩
    have : σ' (f (G.ψ g)) = f' (σ (G.ψ g)) := by
      rw [← RingHom.comp_apply σ' f, ← hcomm, RingHom.comp_apply]
    rw [this, ← map_pow, ← map_pow, ← map_sub, ← map_pow, ← map_sub, hk, ← map_sub, hf']
    exact hg
  · rintro x ⟨h, rfl⟩
    obtain ⟨c, hc⟩ := hspanH h
    refine ⟨fun i => χ (constCompletion O2 hO2 ζ (σ' (c i))), fun i => ⟨_, rfl⟩, ?_⟩
    rw [RingHom.comp_apply, hc, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_mul]
  · intro c hc i
    choose y hy using hc
    have e1 : ∑ i', c i' * χ (constCompletion O2 hO2 ζ (f' (G.ψ (bas i')))) =
        χ (constCompletion O2 hO2 ζ (∑ i', σ' (y i') * f' (G.ψ (bas i')))) := by
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← hy l, map_mul, map_mul]
      rfl
    rw [e1, hk, ← hy i]
    show ‖χ (constCompletion O2 hO2 ζ (σ' (y i)))‖ ≤ _
    rw [hk, hσ'i]
    exact horthH y i

end

end Desingularization.LogResolution.DeckTransformations.VerticalExpansion

end RadicialBasisFieldRange

section BoundedSeriesMap

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.DeckTransformations.VerticalExpansion
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

lemma hasBoundedCoeffs_map_of_isometry {σ : Type} {A B : Type*} [NormedField A] [NormedField B] (φ : A →+* B)
    (hφ : ∀ x, ‖φ x‖ = ‖x‖) {g : MvPowerSeries σ A} (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map φ g) := by
  obtain ⟨C', hC⟩ := hg
  exact ⟨C', fun I => by rw [coeff_map, hφ]; exact hC I⟩

lemma supNorm_map_of_isometry {σ : Type} {A B : Type*} [NormedField A] [NormedField B] (φ : A →+* B)
    (hφ : ∀ x, ‖φ x‖ = ‖x‖) (g : MvPowerSeries σ A) : Desingularization.NonarchimedeanAnalysis.supNorm (map φ g) = Desingularization.NonarchimedeanAnalysis.supNorm g := by
  unfold Desingularization.NonarchimedeanAnalysis.supNorm; simp_rw [coeff_map, hφ]

section
variable {p n j : ℕ} {P : Type u} [NormedField P] (hj : j ≤ n) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (Gn : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p n P)
  {H H2 Q : Type u} [NormedField H] [NormedField H2] [NormedField Q]
  (f' : G.E →+* H) (hf' : ∀ x, ‖f' x‖ = ‖x‖)
  (O2 : Subring (MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) H)) (hO2 : ∀ f, f ∈ O2 ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (ζ : O2 →+* H2)
  (χ : H2 →+* Q) (hχ : ∀ x, ‖χ x‖ = ‖x‖) (hζ : ∀ f : O2, ‖ζ f‖ = Desingularization.NonarchimedeanAnalysis.supNorm (f : MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) H))

noncomputable def constRangeEquiv : H ≃+* (χ.comp (constCompletion O2 hO2 ζ)).fieldRange :=
  (χ.comp (constCompletion O2 hO2 ζ)).rangeRestrictFieldEquiv

include hχ hζ in
lemma norm_constRangeEquiv (y : H) : ‖constRangeEquiv O2 hO2 ζ χ y‖ = ‖y‖ := by
  show ‖χ (constCompletion O2 hO2 ζ y)‖ = _; rw [hχ, norm_constCompletion O2 hO2 ζ hζ]

include hχ hζ in
lemma norm_constRangeEquiv_symm (x : (χ.comp (constCompletion O2 hO2 ζ)).fieldRange) : ‖(constRangeEquiv O2 hO2 ζ χ).symm x‖ = ‖x‖ := by
  conv_rhs => rw [← (constRangeEquiv O2 hO2 ζ χ).apply_symm_apply x]
  rw [norm_constRangeEquiv O2 hO2 ζ χ hχ hζ]

noncomputable def boundedSeriesMap (F : {g : MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) (χ.comp (constCompletion O2 hO2 ζ)).fieldRange // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g}) :
    χ.fieldRange :=
  ⟨χ (ζ ⟨map (constRangeEquiv O2 hO2 ζ χ).symm.toRingHom F.1,
    (hO2 _).2 (hasBoundedCoeffs_map_of_isometry _ (norm_constRangeEquiv_symm O2 hO2 ζ χ hχ hζ) F.2)⟩), ⟨_, rfl⟩⟩

lemma coe_boundedSeriesMap (F : {g : MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) (χ.comp (constCompletion O2 hO2 ζ)).fieldRange // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g}) :
    ((boundedSeriesMap O2 hO2 ζ χ hχ hζ F : χ.fieldRange) : Q) = χ (ζ ⟨map (constRangeEquiv O2 hO2 ζ χ).symm.toRingHom F.1,
      (hO2 _).2 (hasBoundedCoeffs_map_of_isometry _ (norm_constRangeEquiv_symm O2 hO2 ζ χ hχ hζ) F.2)⟩) := rfl

lemma boundedSeriesMap_of_eq_add (F F' F'' : {g : MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) (χ.comp (constCompletion O2 hO2 ζ)).fieldRange // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g})
    (h : F''.1 = F.1 + F'.1) :
    boundedSeriesMap O2 hO2 ζ χ hχ hζ F'' = boundedSeriesMap O2 hO2 ζ χ hχ hζ F + boundedSeriesMap O2 hO2 ζ χ hχ hζ F' := by
  apply Subtype.ext
  show χ (ζ _) = χ (ζ _) + χ (ζ _)
  rw [← map_add χ, ← map_add ζ]
  congr 2
  apply Subtype.ext
  show map _ F''.1 = map _ F.1 + map _ F'.1
  rw [h, map_add]

lemma boundedSeriesMap_of_eq_mul (F F' F'' : {g : MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) (χ.comp (constCompletion O2 hO2 ζ)).fieldRange // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g})
    (h : F''.1 = F.1 * F'.1) :
    boundedSeriesMap O2 hO2 ζ χ hχ hζ F'' = boundedSeriesMap O2 hO2 ζ χ hχ hζ F * boundedSeriesMap O2 hO2 ζ χ hχ hζ F' := by
  apply Subtype.ext
  show χ (ζ _) = χ (ζ _) * χ (ζ _)
  rw [← map_mul χ, ← map_mul ζ]
  congr 2
  apply Subtype.ext
  show map _ F''.1 = map _ F.1 * map _ F'.1
  rw [h, map_mul]

lemma norm_boundedSeriesMap (F : {g : MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) (χ.comp (constCompletion O2 hO2 ζ)).fieldRange // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g}) :
    ‖boundedSeriesMap O2 hO2 ζ χ hχ hζ F‖ = Desingularization.NonarchimedeanAnalysis.supNorm F.1 := by
  show ‖χ (ζ _)‖ = _
  rw [hχ, hζ]
  exact supNorm_map_of_isometry _ (norm_constRangeEquiv_symm O2 hO2 ζ χ hχ hζ) F.1

lemma boundedSeriesMap_of_eq_C (c : (χ.comp (constCompletion O2 hO2 ζ)).fieldRange)
    (F : {g : MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) (χ.comp (constCompletion O2 hO2 ζ)).fieldRange // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g}) (h : F.1 = C c) :
    ((boundedSeriesMap O2 hO2 ζ χ hχ hζ F : χ.fieldRange) : Q) = c := by
  rw [coe_boundedSeriesMap]
  have : (⟨map (constRangeEquiv O2 hO2 ζ χ).symm.toRingHom F.1,
      (hO2 _).2 (hasBoundedCoeffs_map_of_isometry _ (norm_constRangeEquiv_symm O2 hO2 ζ χ hχ hζ) F.2)⟩ : O2) =
      constBounded O2 hO2 ((constRangeEquiv O2 hO2 ζ χ).symm c) := by
    apply Subtype.ext
    rw [coe_constBounded]; show map _ F.1 = _; rw [h, map_C]; rfl
  rw [this]
  show (χ.comp (constCompletion O2 hO2 ζ)) ((constRangeEquiv O2 hO2 ζ χ).symm c) = c
  exact RingHom.rangeRestrictFieldEquiv_apply_symm_apply _ c

lemma boundedSeriesMap_of_coeff_eq (g : Gn.O) (F : {g : MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) (χ.comp (constCompletion O2 hO2 ζ)).fieldRange // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g})
    (h : ∀ I (a : Gn.O), (a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) = baseToAll hj (fiberCoeff hj (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) I) →
      ((coeff I F.1 : (χ.comp (constCompletion O2 hO2 ζ)).fieldRange) : Q) = χ (seriesEmbeddingCompletion hj G Gn f' hf' O2 hO2 ζ a)) :
    ((boundedSeriesMap O2 hO2 ζ χ hχ hζ F : χ.fieldRange) : Q) = χ (seriesEmbeddingCompletion hj G Gn f' hf' O2 hO2 ζ g) := by
  have hcf : ∀ I, (constRangeEquiv O2 hO2 ζ χ).symm (coeff I F.1) = f' (G.ψ (fiberCoeffInBoundedSubalgebra hj G Gn g I)) := by
    intro I
    have hb := (G.O_eq _).1 (fiberCoeffInBoundedSubalgebra hj G Gn g I).2
    have h1 := h I ⟨baseToAll hj (fiberCoeff hj (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) I), (Gn.O_eq _).2 (Desingularization.LogResolution.AnalyticFrames.BlockHomogeneity.hasBoundedCoeffs_baseToAll hj hb)⟩ rfl
    rw [seriesEmbeddingCompletion_of_eq_baseToAll hj G Gn f' hf' O2 hO2 ζ _ (fiberCoeffInBoundedSubalgebra hj G Gn g I) rfl] at h1
    have h2 : coeff I F.1 = constRangeEquiv O2 hO2 ζ χ (f' (G.ψ (fiberCoeffInBoundedSubalgebra hj G Gn g I))) := Subtype.ext h1
    rw [h2, RingEquiv.symm_apply_apply]
  rw [coe_boundedSeriesMap]
  simp only [seriesEmbeddingCompletion, RingHom.comp_apply]
  congr 2
  apply Subtype.ext
  rw [coe_verticalExpansionHom]
  refine MvPowerSeries.ext fun I => ?_
  show coeff I (map _ F.1) = _
  rw [coeff_map, coeff_verticalExpansion]
  exact hcf I

lemma exists_norm_sub_boundedSeriesMap_div_lt [IsUltrametricDist Q]
    (hdense : ∀ (x : H2) (e : ℝ), 0 < e → ∃ a b : O2, ‖x - ζ a / ζ b‖ < e)
    (x : χ.fieldRange) (e : ℝ) (he : 0 < e) :
    ∃ F F', ‖x - boundedSeriesMap O2 hO2 ζ χ hχ hζ F / boundedSeriesMap O2 hO2 ζ χ hχ hζ F'‖ < e := by
  obtain ⟨y, hy⟩ := x.2
  obtain ⟨a, b, hab⟩ := hdense y e he
  let lift : O2 → {g : MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) (χ.comp (constCompletion O2 hO2 ζ)).fieldRange // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g} :=
    fun a => ⟨map (constRangeEquiv O2 hO2 ζ χ).toRingHom a.1,
      hasBoundedCoeffs_map_of_isometry _ (norm_constRangeEquiv O2 hO2 ζ χ hχ hζ) ((hO2 _).1 a.2)⟩
  have hl : ∀ a : O2, ((boundedSeriesMap O2 hO2 ζ χ hχ hζ (lift a) : χ.fieldRange) : Q) = χ (ζ a) := by
    intro a
    rw [coe_boundedSeriesMap]
    congr 2
    apply Subtype.ext
    refine MvPowerSeries.ext fun I => ?_
    show coeff I (map _ (map _ a.1)) = _
    rw [coeff_map, coeff_map]
    exact (constRangeEquiv O2 hO2 ζ χ).symm_apply_apply _
  refine ⟨lift a, lift b, ?_⟩
  show ‖(x : Q) - ((boundedSeriesMap O2 hO2 ζ χ hχ hζ (lift a) : χ.fieldRange) : Q) /
    ((boundedSeriesMap O2 hO2 ζ χ hχ hζ (lift b) : χ.fieldRange) : Q)‖ < e
  rw [hl, hl, ← hy, ← map_div₀, ← map_sub, hχ]
  exact hab

end

end Desingularization.LogResolution.DeckTransformations.VerticalExpansion

end BoundedSeriesMap

section RadicialAlgHomExtension

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.DeckTransformations.VerticalExpansion
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

def finSumVerticalEquiv {n j : ℕ} (hj : j ≤ n) : Fin n ≃ Fin j ⊕ Desingularization.NonarchimedeanAnalysis.FrameIndex n j where
  toFun i := if h : (i : ℕ) < j then Sum.inl ⟨i, h⟩ else Sum.inr ⟨i, by omega⟩
  invFun := Sum.elim (Fin.castLE hj) Subtype.val
  left_inv i := by
    by_cases h : (i : ℕ) < j
    · simp only [dif_pos h, Sum.elim_inl]; exact Fin.ext rfl
    · simp only [dif_neg h, Sum.elim_inr]
  right_inv s := by
    rcases s with m | v
    · dsimp only [Sum.elim_inl]
      split_ifs with h
      · rfl
      · exact absurd (by simp [m.2]) h
    · dsimp only [Sum.elim_inr]
      split_ifs with h
      · exact absurd h (by have := v.2; omega)
      · rfl

lemma finSumVerticalEquiv_of_lt {n j : ℕ} (hj : j ≤ n) (i : Fin n) (h : (i : ℕ) < j) : finSumVerticalEquiv hj i = Sum.inl ⟨i, h⟩ := by
  simp [finSumVerticalEquiv, h]

lemma finSumVerticalEquiv_of_not_lt {n j : ℕ} (hj : j ≤ n) (i : Fin n) (h : ¬ (i : ℕ) < j) : finSumVerticalEquiv hj i = Sum.inr ⟨i, by omega⟩ := by
  simp [finSumVerticalEquiv, h]

section
variable {p n j : ℕ} {P : Type u} [NormedField P] (hj : j ≤ n) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (Gn : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p n P)
  {H H2 Q : Type u} [NormedField H] [NormedField H2] [NormedField Q]
  (f' : G.E →+* H) (hf' : ∀ x, ‖f' x‖ = ‖x‖)
  (O2 : Subring (MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) H)) (hO2 : ∀ f, f ∈ O2 ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (ζ : O2 →+* H2)
  (χ : H2 →+* Q) (hχ : ∀ x, ‖χ x‖ = ‖x‖)

include hχ in
lemma isOrthonormalPBasis_coordinate_image (z : Desingularization.NonarchimedeanAnalysis.FrameIndex n j → O2) (hz : ∀ m, (z m : MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) H) = X m)
    (hopb2 : ∀ c : Fin j → O2, (∀ i, (c i : MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) H) = C (f' (G.ψ (G.u i)))) →
      Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (Sum.elim (fun i => ζ (c i)) fun m => ζ (z m))) :
    Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun i : Fin n =>
      (⟨χ (seriesEmbeddingCompletion hj G Gn f' hf' O2 hO2 ζ (Gn.u i)), ⟨_, rfl⟩⟩ : χ.fieldRange)) := by
  have h1 := hopb2 (fun i => constBounded O2 hO2 (f' (G.ψ (G.u i)))) (fun i => rfl)
  have h2 := isOrthonormalPBasis_map_ringEquiv χ.rangeRestrictFieldEquiv (norm_rangeRestrictFieldEquiv χ hχ) h1
  have h3 := isOrthonormalPBasis_comp_equiv (finSumVerticalEquiv hj) h2
  have key : (fun i : Fin n => (⟨χ (seriesEmbeddingCompletion hj G Gn f' hf' O2 hO2 ζ (Gn.u i)), ⟨_, rfl⟩⟩ : χ.fieldRange)) =
      (fun s => χ.rangeRestrictFieldEquiv
        (Sum.elim (fun i => ζ (constBounded O2 hO2 (f' (G.ψ (G.u i))))) (fun m => ζ (z m)) s)) ∘ finSumVerticalEquiv hj := by
    funext i
    apply Subtype.ext
    rw [Function.comp_apply, coe_rangeRestrictFieldEquiv_apply]
    by_cases h : (i : ℕ) < j
    · rw [finSumVerticalEquiv_of_lt hj i h, Sum.elim_inl]
      have hu : ((Gn.u i : Gn.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) = baseToAll hj ((G.u ⟨i, h⟩ : G.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
        rw [Gn.u_eq, G.u_eq, baseToAll_X]; rfl
      rw [seriesEmbeddingCompletion_of_eq_baseToAll hj G Gn f' hf' O2 hO2 ζ _ _ hu]; rfl
    · rw [finSumVerticalEquiv_of_not_lt hj i h, Sum.elim_inr]
      simp only [seriesEmbeddingCompletion, RingHom.comp_apply]
      congr 2
      apply Subtype.ext
      rw [coe_verticalExpansionHom, hz, verticalExpansion_eq_X_of_eq_X hj G Gn f' (Gn.u i) ⟨i, by omega⟩ (Gn.u_eq i)]
  rw [key]; exact h3

include hχ in
lemma isClosed_fieldRange [CompleteSpace H2] : IsClosed (χ.fieldRange : Set Q) := by
  rw [RingHom.coe_fieldRange]
  exact (AddMonoidHomClass.isometry_of_norm χ hχ).isClosedEmbedding.isClosed_range

end

lemma cardLtResidueField_fieldRange_sup {k K Q H2 : Type u} [Field k] [Field K] [Algebra k K] [NormedField Q]
    [IsUltrametricDist Q] [Algebra k Q] [NormedField H2] (χ : H2 →+* Q) (η : K →ₐ[k] Q)
    (hc : max (Cardinal.mk H2 + Cardinal.mk K) Cardinal.aleph0 < Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField Q)) :
    DeckTransformations.CardLtResidueField ((χ.fieldRange ⊔ η.fieldRange.toSubfield : Subfield Q) : Set Q) := by
  have hle : (χ.fieldRange ⊔ η.fieldRange.toSubfield : Subfield Q) ≤
      Subfield.closure (Set.range χ ∪ Set.range η) := by
    refine sup_le ?_ ?_
    · rintro x ⟨y, rfl⟩; exact Subfield.subset_closure (Or.inl ⟨y, rfl⟩)
    · rintro x ⟨y, rfl⟩; exact Subfield.subset_closure (Or.inr ⟨y, rfl⟩)
  refine ⟨lt_of_le_of_lt ?_ hc, lt_of_le_of_lt (le_max_right _ _) hc⟩
  calc Cardinal.mk ((χ.fieldRange ⊔ η.fieldRange.toSubfield : Subfield Q) : Set Q)
      ≤ Cardinal.mk (Subfield.closure (Set.range χ ∪ Set.range η) : Set Q) :=
        Cardinal.mk_le_mk_of_subset hle
    _ ≤ max (Cardinal.mk (Set.range χ ∪ Set.range η : Set Q)) Cardinal.aleph0 :=
        Subfield.cardinalMk_closure_le_max _
    _ ≤ max (Cardinal.mk H2 + Cardinal.mk K) Cardinal.aleph0 := by
        refine max_le_max ((Cardinal.mk_union_le _ _).trans (add_le_add ?_ ?_)) le_rfl
        · exact Cardinal.mk_range_le
        · exact Cardinal.mk_range_le

lemma exists_algHom_extension_of_radicial {k K Q : Type*} [Field k] [Field K] [Field Q] [Algebra k K] [Algebra k Q] {p : ℕ}
    [Fact p.Prime] [CharP K p] [CharP Q p] [PerfectRing Q p] (M : IntermediateField k K) (a : ℕ)
    (hM : ∀ g : K, g ^ p ^ a ∈ M) (φ : M →+* Q) (hk : ∀ c : k, φ (algebraMap k M c) = algebraMap k Q c) :
    ∃ η : K →ₐ[k] Q, ∀ h : M, η h = φ h := by
  let F := iterateFrobeniusEquiv Q p a
  have hF : ∀ x : Q, F.symm (x ^ p ^ a) = x := fun x => by
    rw [← iterateFrobenius_def, ← iterateFrobeniusEquiv_apply]; exact F.symm_apply_apply x
  let η : K →+* Q :=
    { toFun := fun g => F.symm (φ ⟨g ^ p ^ a, hM g⟩)
      map_one' := by
        have : (⟨(1 : K) ^ p ^ a, hM 1⟩ : M) = 1 := Subtype.ext (by simp)
        simp only [this, map_one]
      map_mul' := fun x y => by
        have : (⟨(x * y) ^ p ^ a, hM _⟩ : M) = ⟨x ^ p ^ a, hM x⟩ * ⟨y ^ p ^ a, hM y⟩ :=
          Subtype.ext (by simp [mul_pow])
        simp only [this, map_mul]
      map_zero' := by
        have : (⟨(0 : K) ^ p ^ a, hM 0⟩ : M) = 0 :=
          Subtype.ext (by simp [zero_pow (pow_ne_zero a (Fact.out : p.Prime).ne_zero)])
        simp only [this, map_zero]
      map_add' := fun x y => by
        have : (⟨(x + y) ^ p ^ a, hM _⟩ : M) = ⟨x ^ p ^ a, hM x⟩ + ⟨y ^ p ^ a, hM y⟩ :=
          Subtype.ext (by simp [add_pow_char_pow])
        simp only [this, map_add] }
  have hext : ∀ h : M, η h = φ h := by
    intro h
    have : (⟨(h : K) ^ p ^ a, hM _⟩ : M) = h ^ p ^ a := Subtype.ext (by simp)
    show F.symm (φ ⟨(h : K) ^ p ^ a, hM _⟩) = φ h
    rw [this, map_pow, hF]
  refine ⟨{ η with commutes' := fun c => ?_ }, hext⟩
  show η (algebraMap k K c) = algebraMap k Q c
  have := hext (algebraMap k M c)
  rw [hk] at this
  exact this

end Desingularization.LogResolution.DeckTransformations.VerticalExpansion

end RadicialAlgHomExtension
