module

public import Desingularization.LogResolution.OrthonormalFrames.SeriesEmbeddingCompletion
public import Desingularization.LogResolution.UniformizationStates.OrthonormalDenseBasis
public import Desingularization.LogResolution.OrthonormalPBasis.TaylorFrameApproximation

@[expose] public section

section RadicialAlgHomExtension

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

end RadicialAlgHomExtension

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.DeckTransformations
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations.VerticalExpansion

theorem fieldDataExists {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hGaussFieldExists : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussFieldExists k p) (hSig : FiberSystems.ExistsTowerFieldMap k p) (hTL : FiberSystems.TowerProperties.{u} p) (hMI : AlgClosedValuedFields.ExistsMaximalImmediate.{u})
    (hPB : AdditivePolynomials.OrthonormalPBasisStability.{u} p) (hAPB : AmalgamationOrthonormalBasis.{u} p) (hBoundedSeriesField : CompletedBoundedSeriesFieldExists.{u} p) (hAm : Desingularization.NonarchimedeanAnalysis.AmalgamationProperty.{u})
    (hBE : FiberSystems.ExistsBigIsometricExtension k) : FieldDataExists k p := by
  intro K P _ _ _ _ _ v Gd ι n t s e' j hj S κ w β hv hFr hsj hBig hJ hCard hH3 hSt E₁
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have hMaxi : FiberSystems.IsMaximalValuedField P := ⟨hBig.ac, hBig.sph, hBig.onto⟩
  obtain ⟨G⟩ := hGaussFieldExists j P hBig
  obtain ⟨Gn⟩ := hGaussFieldExists n P hBig
  have : CharP G.E p := charP_of_injective_ringHom (G.ψ.comp (algebraMap P G.O)).injective p
  obtain ⟨hint, -, ⟨d, bas, hbasI, hspan, horth⟩, ⟨e, c₀, hc₀, hrad⟩⟩ := hSt.quot
  obtain ⟨r, htow⟩ := hSt.tow
  let wO : Fin j → G.O := fun m => ⟨w m, (G.O_eq _).2 ⟨1, (hint m).1⟩⟩
  have hsub : ∀ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g → Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst (fun m => (wO m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :=
    fun g hg => ((hTL j P hMaxi r w htow).2.1 g hg).1
  obtain ⟨-, σ, hσ, -⟩ := hSig j P G hBig r wO htow
  let basO : Fin d → G.O := fun i => ⟨bas i, (G.O_eq _).2 ⟨1, hbasI i⟩⟩
  have hb1 : ∀ i, ‖G.ψ (basO i)‖ ≤ 1 := fun i => by
    rw [G.iso]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one (hbasI i)
  obtain ⟨N, _, _, _, hNsph, hNimm⟩ := hMI G.E
  let f : G.E →+* N := algebraMap G.E N
  have hfi : ∀ x, ‖f x‖ = ‖x‖ := fun x => norm_algebraMap' N x
  obtain ⟨H, _, _, f', σ', hf'i, hσ'i, hcomm, hHsph, hopbH, hspanH, horthH⟩ :=
    hAPB G.E G.E N σ f d j (fun i => G.ψ (basO i)) (fun m => G.ψ (G.u m)) hσ.1 hfi hNsph hNimm hb1
      (fun x => inBasisSpan_of_spanning G wO σ hσ hsub basO hspan horth hb1 x)
      (fun c i => norm_coeff_le_norm_sum G wO σ hσ hsub basO horth hb1 c i) G.opb
  have : CharP H p := charP_of_injective_ringHom f'.injective p
  obtain ⟨H2, _, _, _, O2, ζ, z, hO2, hζ, hz, hdense, hopb2⟩ :=
    hBoundedSeriesField H (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) (Fin j) (fun i => f' (G.ψ (G.u i))) hopbH
  have hw0 : ∀ m, constantCoeff (wO m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0 := fun m => (hint m).2
  let ξ0' := seriesEmbeddingCompletion hj G Gn f' hf'i O2 hO2 ζ
  let g₁ : P →+* H2 := ξ0'.comp (algebraMap P Gn.O)
  have hg₁ : ∀ x, ‖g₁ x‖ = ‖x‖ := fun x => by
    show ‖seriesEmbeddingCompletion hj G Gn f' hf'i O2 hO2 ζ (algebraMap P Gn.O x)‖ = _
    rw [norm_seriesEmbeddingCompletion hj G Gn f' hf'i O2 hO2 ζ hζ, coe_algebraMap_boundedSubalgebra, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_C]
  obtain ⟨S', _, _, _, _, f₁, f₂, hf₁, hf₂, hcompat⟩ :=
    hAm P H2 E₁.Q g₁ E₁.i.toRingHom (fun x => ⟨hg₁ x, E₁.iso x⟩)
  letI : Algebra k S' := (f₂.comp (algebraMap k E₁.Q)).toAlgebra
  have htriv : ∀ c : k, c ≠ 0 → ‖algebraMap k S' c‖ = 1 := fun c hc => by
    rw [RingHom.algebraMap_toAlgebra, RingHom.comp_apply, hf₂, ← E₁.i.commutes, E₁.iso]
    exact hBig.triv c hc
  obtain ⟨Q, _, _, _, iQ, hQbig, hiQ, hcQ⟩ :=
    hBE S' htriv (max (Cardinal.mk H2 + Cardinal.mk K) Cardinal.aleph0)
  let f₂a : E₁.Q →ₐ[k] S' := { f₂ with commutes' := fun c => rfl }
  have hEi : ∀ x, ‖iQ (f₂ (E₁.i x))‖ = ‖x‖ := fun x => by rw [hiQ, hf₂, E₁.iso]
  let E : BigIsometricExtension k P := { Q := Q, big := hQbig, i := (iQ.comp f₂a).comp E₁.i, iso := hEi }
  refine ⟨E, iQ.comp f₂a, fun x => by show ‖iQ (f₂ x)‖ = _; rw [hiQ, hf₂], fun c => rfl, ?_⟩
  have : IsAlgClosed Q := hQbig.ac
  have : CharP Q p := charP_of_injective_algebraMap (algebraMap k Q).injective p
  let χ : H2 →+* Q := (iQ : S' →+* Q).comp f₁
  have hχ : ∀ x, ‖χ x‖ = ‖x‖ := fun x => by show ‖iQ (f₁ x)‖ = _; rw [hiQ, hf₁]
  have hξC : ∀ x : P, χ (ξ0' (algebraMap P Gn.O x)) = E.i x := fun x => by
    show iQ (f₁ (g₁ x)) = iQ (f₂ (E₁.i x))
    rw [← RingHom.comp_apply f₁ g₁, hcompat]; rfl
  let ΦO : S.M →+* Gn.O := RingHom.codRestrict S.Φ.toRingHom Gn.O
    (fun h => (Gn.O_eq _).2 ⟨_, fun I => S.vc.contr h I⟩)
  let φ : S.M →+* Q := χ.comp (ξ0'.comp ΦO)
  have hk : ∀ c : k, φ (algebraMap k S.M c) = algebraMap k Q c := fun c => by
    have h1 : ΦO (algebraMap k S.M c) = algebraMap P Gn.O (algebraMap k P c) := Subtype.ext (by
      show S.Φ (algebraMap k S.M c) = C (algebraMap k P c)
      rw [S.Φ.commutes, MvPowerSeries.algebraMap_apply])
    show χ (ξ0' (ΦO (algebraMap k S.M c))) = _
    rw [h1, hξC, E.i.commutes]
  obtain ⟨η, hη⟩ := exists_algHom_extension_of_radicial S.M S.a S.pow_mem φ hk
  let K'map : N →+* Q := χ.comp ((constCompletion O2 hO2 ζ).comp σ')
  have hK'i : ∀ y, ‖K'map y‖ = ‖y‖ := fun y => by
    show ‖χ (constCompletion O2 hO2 ζ (σ' y))‖ = _; rw [hχ, norm_constCompletion O2 hO2 ζ hζ, hσ'i]
  let κmap : H →+* Q := χ.comp (constCompletion O2 hO2 ζ)
  have hκi : ∀ y, ‖κmap y‖ = ‖y‖ := fun y => by
    show ‖χ (constCompletion O2 hO2 ζ y)‖ = _; rw [hχ, norm_constCompletion O2 hO2 ζ hζ]
  have hradG : ∀ i, ∃ g : G.O, ‖G.ψ (basO i) ^ p ^ e - σ (G.ψ g)‖ < 1 := by
    intro i
    obtain ⟨g, hgI, hg⟩ := hrad (bas i) (hbasI i)
    let g' : G.O := ⟨g, (G.O_eq _).2 ⟨1, hgI⟩⟩
    refine ⟨g', ?_⟩
    rw [apply_embedding_eq_embedding_substBounded G wO σ hσ hsub g', ← map_pow, ← map_sub, G.iso]
    refine lt_of_le_of_lt (le_of_eq_of_le ?_ hg) hc₀
    push_cast; rfl
  exact ⟨{
    η := η
    K' := K'map.fieldRange
    KK := χ.fieldRange ⊔ η.fieldRange.toSubfield
    le₁ := fun c => by
      rw [← hξC c]
      exact mem_fieldRange_of_eq_baseToAll_subst hj G Gn f' hf'i O2 hO2 ζ χ f σ' σ hcomm wO hσ hsub _ (algebraMap P G.O c)
        (by rw [coe_algebraMap_boundedSubalgebra, coe_algebraMap_boundedSubalgebra, subst_C, baseToAll_C])
    le₂ := by
      rintro x ⟨y, rfl⟩
      exact (le_sup_left : χ.fieldRange ≤ _) ⟨constCompletion O2 hO2 ζ (σ' y), rfl⟩
    sph := sphericallyComplete_fieldRange K'map hK'i hNsph
    small := cardLtResidueField_fieldRange_sup χ η hcQ
    u := fun i => K'map.rangeRestrictFieldEquiv (f (G.ψ (G.u i)))
    opb := isOrthonormalPBasis_map_ringEquiv K'map.rangeRestrictFieldEquiv (norm_rangeRestrictFieldEquiv K'map hK'i)
      (hPB.2.2.2 G.E N f (Fin j) (fun m => G.ψ (G.u m)) hfi G.opb hNsph hNimm)
    O := Gn.O
    O_eq := Gn.O_eq
    ξ := χ.comp ξ0'
    ξ_iso := fun F => by
      show ‖χ (ξ0' F)‖ = _; rw [hχ, norm_seriesEmbeddingCompletion hj G Gn f' hf'i O2 hO2 ζ hζ]
    ξ_C := hξC
    ξ_L := fun h F hF => by
      rw [hη h]
      show χ (ξ0' F) = χ (ξ0' (ΦO h))
      congr 2; exact Subtype.ext hF
    K'_O := fun F g hg hF => mem_fieldRange_of_eq_baseToAll_subst hj G Gn f' hf'i O2 hO2 ζ χ f σ' σ hcomm wO hσ hsub F
      ⟨g, (G.O_eq _).2 hg⟩ hF
    K'_imm := fun x hx hx0 => exists_baseToAll_norm_sub_div_lt hj G Gn f' hf'i O2 hO2 ζ χ f σ' σ hcomm wO hσ hsub hχ hζ hσ'i
      hfi hNimm x hx hx0
    u_eq := fun i F hF => by
      show K'map (f (G.ψ (G.u i))) = χ (ξ0' F)
      rw [seriesEmbeddingCompletion_of_eq_baseToAll_subst hj G Gn f' hf'i O2 hO2 ζ f σ' σ hcomm wO hσ hsub F (G.u i)
        (by rw [subst_coordinate G wO hw0 i]; exact hF)]
      rfl
    Kj := κmap.fieldRange
    KKj := χ.fieldRange
    Kj_eq := fieldRange_eq_sup_closure hj G Gn f' hf'i O2 hO2 ζ χ σ' basO hspanH
    Kj_sph := sphericallyComplete_fieldRange κmap hκi hHsph
    uj := fun i => κmap.rangeRestrictFieldEquiv (f' (G.ψ (G.u i)))
    uj_eq := fun i F hF => by
      show κmap (f' (G.ψ (G.u i))) = χ (ξ0' F)
      rw [seriesEmbeddingCompletion_of_eq_baseToAll hj G Gn f' hf'i O2 hO2 ζ F (G.u i) (by rw [hF, G.u_eq, baseToAll_X])]
      rfl
    opbj := isOrthonormalPBasis_map_ringEquiv κmap.rangeRestrictFieldEquiv (norm_rangeRestrictFieldEquiv κmap hκi) hopbH
    KKj_closed := isClosed_fieldRange χ hχ
    Kj_le := by rintro x ⟨y, rfl⟩; exact ⟨constCompletion O2 hO2 ζ y, rfl⟩
    O_le := fun F => ⟨ξ0' F, rfl⟩
    KK_eq := rfl
    εj := fun i => ⟨χ (ξ0' (Gn.u i)), ⟨_, rfl⟩⟩
    εj_eq := fun i F hF => by
      show χ (ξ0' (Gn.u i)) = χ (ξ0' F)
      rw [show Gn.u i = F from Subtype.ext ((Gn.u_eq i).trans hF.symm)]
    opbKj := isOrthonormalPBasis_coordinate_image hj G Gn f' hf'i O2 hO2 ζ χ hχ z hz hopb2
    ζ := boundedSeriesMap O2 hO2 ζ χ hχ hζ
    ζ_add := fun F F' F'' h => boundedSeriesMap_of_eq_add O2 hO2 ζ χ hχ hζ F F' F'' h
    ζ_mul := fun F F' F'' h => boundedSeriesMap_of_eq_mul O2 hO2 ζ χ hχ hζ F F' F'' h
    ζ_iso := norm_boundedSeriesMap O2 hO2 ζ χ hχ hζ
    ζ_C := boundedSeriesMap_of_eq_C O2 hO2 ζ χ hχ hζ
    ζ_O := fun g F h => boundedSeriesMap_of_coeff_eq hj G Gn f' hf'i O2 hO2 ζ χ hχ hζ g F h
    ζ_dense := exists_norm_sub_boundedSeriesMap_div_lt O2 hO2 ζ χ hχ hζ hdense
    rad := exists_orthonormal_radicial_basis_fieldRange G f' hf'i O2 hO2 ζ χ f σ' σ hcomm basO hχ hζ hσ'i e hradG hb1 hspanH horthH }⟩

end Desingularization.LogResolution.DeckTransformations
