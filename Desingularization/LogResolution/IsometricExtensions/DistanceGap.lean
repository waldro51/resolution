import Desingularization.LogResolution.IsometricExtensions.NormAlgHom

section MatrixDistance

open scoped NNReal Topology
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Filter

universe u
namespace Desingularization.LogResolution.FiberSystems.MatrixDistance

section
variable {H : Type u} [NormedField H]

lemma tsum_mem_of_isClosed {ι : Type*} (S : Subfield H) (hS : IsClosed (S : Set H)) {t : ι → H}
    (ht : ∀ i, t i ∈ S) : ∑' i, t i ∈ S := by
  classical
  by_cases hs : Summable t
  · exact hS.mem_of_tendsto hs.hasSum
      (Eventually.of_forall fun F => S.sum_mem fun i _ => ht i)
  · rw [tsum_eq_zero_of_not_summable hs]
    exact S.zero_mem

lemma evalTsum_mem_of_isClosed {j : ℕ} (S : Subfield H) (hS : IsClosed (S : Set H)) {x : Fin j → H}
    (hx : ∀ m, x m ∈ S) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j H} (hf : ∀ I, coeff I f ∈ S) : Desingularization.NonarchimedeanAnalysis.evalTsum x f ∈ S := by
  unfold Desingularization.NonarchimedeanAnalysis.evalTsum
  refine tsum_mem_of_isClosed S hS fun I => S.mul_mem (hf I) ?_
  unfold Finsupp.prod
  exact prod_mem fun m _ => S.pow_mem (hx m) _

end

section
variable {p j : ℕ} {P : Type u} [NormedField P] {G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P} {β : Fin j → G.O} {Kh : Subfield G.E}
  {γ : ℝ} (L : TowerLevel p G β Kh γ) {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H]

lemma apply_embedding_coordinate_of_isGraphPoint {ι : G.E →+* H} {x e : Fin j → H} {T : G.E →+* H} (hP : L.IsGraphPoint ι x e T) (m : Fin j) :
    T (G.ψ (G.u m)) = ι (G.ψ (G.u m)) + e m := by
  rw [hP.2.2, G.taylor_coordinate, map_add, map_C, map_X,
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hP.1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C,
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]

end

section
variable {p j : ℕ} {P : Type u} [NormedField P] {G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P} {H : Type u} [NormedField H]
  {m₀ : ℕ} {M : Matrix (Fin m₀) (Fin m₀) G.E}

lemma matrixDistanceLE_symm {T₁ T₂ : G.E →+* H} {c : ℝ} (h : Desingularization.NonarchimedeanAnalysis.Polydisc.MatrixDistanceLE G M T₁ T₂ c) : Desingularization.NonarchimedeanAnalysis.Polydisc.MatrixDistanceLE G M T₂ T₁ c :=
  ⟨h.1, fun a b => (h.2 a b).symm⟩

lemma matrixDistanceLE_mono {T₁ T₂ : G.E →+* H} {c c' : ℝ} (h : Desingularization.NonarchimedeanAnalysis.Polydisc.MatrixDistanceLE G M T₁ T₂ c) (hc : c ≤ c') :
    Desingularization.NonarchimedeanAnalysis.Polydisc.MatrixDistanceLE G M T₁ T₂ c' :=
  ⟨h.1.trans hc, fun a b => ⟨(h.2 a b).1.trans hc, (h.2 a b).2.trans hc⟩⟩

lemma matrixDistanceLE_trans [IsUltrametricDist H] {T₁ T₂ T₃ : G.E →+* H} {c c' : ℝ} (h₁ : Desingularization.NonarchimedeanAnalysis.Polydisc.MatrixDistanceLE G M T₁ T₂ c)
    (h₂ : Desingularization.NonarchimedeanAnalysis.Polydisc.MatrixDistanceLE G M T₂ T₃ c') (hdet : (M.map T₂).det ≠ 0) : Desingularization.NonarchimedeanAnalysis.Polydisc.MatrixDistanceLE G M T₁ T₃ (c * c') := by
  have hc : 0 ≤ c := zero_le_one.trans h₁.1
  have hc' : 0 ≤ c' := zero_le_one.trans h₂.1
  have hu : IsUnit (M.map T₂).det := isUnit_iff_ne_zero.mpr hdet
  refine ⟨one_le_mul_of_one_le_of_one_le h₁.1 h₂.1, fun a b => ⟨?_, ?_⟩⟩
  · have e : M.map T₃ * (M.map T₁)⁻¹
        = (M.map T₃ * (M.map T₂)⁻¹) * (M.map T₂ * (M.map T₁)⁻¹) := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (M.map T₂)⁻¹, Matrix.nonsing_inv_mul _ hu,
        Matrix.one_mul]
    rw [e, mul_comm c]
    exact norm_mul_apply_le_mul _ _ hc' hc (fun a b => (h₂.2 a b).1) (fun a b => (h₁.2 a b).1) a b
  · have e : M.map T₁ * (M.map T₃)⁻¹
        = (M.map T₁ * (M.map T₂)⁻¹) * (M.map T₂ * (M.map T₃)⁻¹) := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (M.map T₂)⁻¹, Matrix.nonsing_inv_mul _ hu,
        Matrix.one_mul]
    rw [e]
    exact norm_mul_apply_le_mul _ _ hc hc' (fun a b => (h₁.2 a b).2) (fun a b => (h₂.2 a b).2) a b

lemma det_map_ne_zero_of_isSeparableTriangularFrame {k : Type u} [Field k] [Algebra k P] {β : Fin j → G.O} {r : ℕ} {b : Fin r → G.E}
    (hF : Desingularization.NonarchimedeanAnalysis.Polydisc.IsSeparableTriangularFrame G β k M b) (T : G.E →+* H) : (M.map T).det ≠ 0 := by
  have hdet : (M.map T).det = T M.det := (RingHom.map_det T M).symm
  rw [hdet, map_ne_zero]
  have hlt : M.BlockTriangular OrderDual.toDual := fun a l hal => hF.1 a l hal
  rw [Matrix.det_of_lowerTriangular M hlt, Finset.prod_ne_zero_iff]
  intro a _
  obtain ⟨c, hc, hMc⟩ := hF.2.1 a
  rw [hMc]
  have hu : IsUnit (algebraMap P G.O c) := (IsUnit.mk0 c hc).map _
  exact (hu.map G.ψ).ne_zero

end

end Desingularization.LogResolution.FiberSystems.MatrixDistance

end MatrixDistance

section MatrixDistanceComp

open scoped NNReal Topology
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Filter

universe u
namespace Desingularization.LogResolution.FiberSystems.MatrixDistance

lemma isSeparable_of_le {H : Type u} [Field H] {K₁ K₂ : Subfield H} (h : K₁ ≤ K₂) {x : H}
    (hx : IsSeparable K₁ x) : IsSeparable K₂ x := by
  let f : K₁ →+* K₂ := Subfield.inclusion h
  have hp : ((minpoly K₁ x).map f).Separable :=
    Polynomial.Separable.map (show (minpoly K₁ x).Separable from hx)
  refine hp.of_dvd (minpoly.dvd K₂ x ?_)
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have hc : (algebraMap K₂ H).comp f = algebraMap K₁ H := RingHom.ext fun _ => rfl
  rw [hc, ← Polynomial.aeval_def]
  exact minpoly.aeval K₁ x

section
variable {p j : ℕ} {P : Type u} [NormedField P] {G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P} {H : Type u} [NormedField H]
  {m₀ : ℕ} {M : Matrix (Fin m₀) (Fin m₀) G.E}

lemma map_comp_mul_inv_map_comp {A : Type u} [Field A] (ψ : A →+* H) (S₁ S₂ : G.E →+* A) :
    M.map (ψ.comp S₂) * (M.map (ψ.comp S₁))⁻¹ = (M.map S₂ * (M.map S₁)⁻¹).map ψ := by
  have h : ∀ S : G.E →+* A, M.map (ψ.comp S) = (M.map S).map ψ := fun S => by
    rw [Matrix.map_map]; rfl
  rw [h, h, inv_matrix_map, Matrix.map_mul]

lemma matrixDistanceLE_comp_of_norm_eq {A : Type u} [Field A] (i φ : A →+* H) (hφ : ∀ a, ‖φ a‖ = ‖i a‖) (S₁ S₂ : G.E →+* A)
    {c : ℝ} (h : Desingularization.NonarchimedeanAnalysis.Polydisc.MatrixDistanceLE G M (i.comp S₁) (i.comp S₂) c) : Desingularization.NonarchimedeanAnalysis.Polydisc.MatrixDistanceLE G M (φ.comp S₁) (φ.comp S₂) c := by
  refine ⟨h.1, fun a b => ?_⟩
  have h1 := (h.2 a b).1
  have h2 := (h.2 a b).2
  rw [map_comp_mul_inv_map_comp] at h1 h2 ⊢
  rw [map_comp_mul_inv_map_comp]
  simp only [Matrix.map_apply] at h1 h2 ⊢
  rw [hφ, hφ]
  exact ⟨h1, h2⟩

end

end Desingularization.LogResolution.FiberSystems.MatrixDistance

end MatrixDistanceComp

section MatrixDistanceIsometry

open scoped NNReal Topology
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.LogResolution.FiberSystems.MatrixDistance

section
variable {p j : ℕ} {P : Type u} [NormedField P] {G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P} {H : Type u} [NormedField H]
  {m₀ : ℕ} {M : Matrix (Fin m₀) (Fin m₀) G.E}

lemma matrixDistanceLE_comp_isometry {A : Type u} [NormedField A] (i : A →+* H) (hi : ∀ a, ‖i a‖ = ‖a‖) (S₁ S₂ : G.E →+* A)
    {c : ℝ} (h : Desingularization.NonarchimedeanAnalysis.Polydisc.MatrixDistanceLE G M S₁ S₂ c) : Desingularization.NonarchimedeanAnalysis.Polydisc.MatrixDistanceLE G M (i.comp S₁) (i.comp S₂) c := by
  refine ⟨h.1, fun a b => ?_⟩
  rw [map_comp_mul_inv_map_comp, map_comp_mul_inv_map_comp]
  simp only [Matrix.map_apply, hi]
  exact h.2 a b

lemma matrixDistanceLE_of_comp_isometry {A : Type u} [NormedField A] (i : A →+* H) (hi : ∀ a, ‖i a‖ = ‖a‖) (S₁ S₂ : G.E →+* A)
    {c : ℝ} (h : Desingularization.NonarchimedeanAnalysis.Polydisc.MatrixDistanceLE G M (i.comp S₁) (i.comp S₂) c) : Desingularization.NonarchimedeanAnalysis.Polydisc.MatrixDistanceLE G M S₁ S₂ c := by
  refine ⟨h.1, fun a b => ?_⟩
  have h' := h.2 a b
  rw [map_comp_mul_inv_map_comp, map_comp_mul_inv_map_comp] at h'
  simp only [Matrix.map_apply, hi] at h'
  exact h'

end

lemma existsUnique_decomposition_subfield {H : Type u} [NormedField H] (Hf : Subfield H) {j q : ℕ} (u : Fin j → H)
    (hu : ∀ m, u m ∈ Hf) (B : ℝ)
    (h : ∀ y ∈ Hf, ∃! c : (Fin j → Fin q) → Hf,
      y = ∑ I, (∏ m, u m ^ (I m : ℕ)) * (c I : H) ^ q ∧ ∀ I, ‖c I‖ ^ q ≤ B * ‖y‖) (x : Hf) :
    ∃! z : (Fin j → Fin q) → Hf,
      x = ∑ I, (∏ m, (⟨u m, hu m⟩ : Hf) ^ (I m : ℕ)) * z I ^ q ∧ ∀ I, ‖z I‖ ^ q ≤ B * ‖x‖ := by
  have key : ∀ z : (Fin j → Fin q) → Hf, ((x : H) = ∑ I, (∏ m, u m ^ (I m : ℕ)) * (z I : H) ^ q) ↔
      x = ∑ I, (∏ m, (⟨u m, hu m⟩ : Hf) ^ (I m : ℕ)) * z I ^ q := fun z => by
    rw [Subtype.ext_iff]; push_cast; rfl
  exact (existsUnique_congr fun z => (key z).and Iff.rfl).mp (h x x.2)

end Desingularization.LogResolution.FiberSystems.MatrixDistance

end MatrixDistanceIsometry

section DistanceGap

open scoped NNReal Topology
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems.MatrixDistance

universe u
namespace Desingularization.LogResolution.FiberSystems

lemma distanceGap_constant_bounds {c C₀ t₀ : ℝ} (hc : 1 < c) (hC₀ : 0 < C₀) (ht₀ : 0 < t₀) (N : ℝ) (hN0 : 0 ≤ N) :
    let c₂ := min (Real.sqrt c) ((1 + Real.exp t₀) / 2)
    let δ := Real.log c₂ / (2 * C₀ * (N + 1))
    1 < c₂ ∧ c₂ < Real.exp t₀ ∧ c₂ * c₂ ≤ c ∧ c₂ ≤ c ∧ 0 < δ ∧ C₀ * (N * δ) < Real.log c₂ := by
  intro c₂ δ
  have hE1 : 1 < Real.exp t₀ := by simpa using Real.exp_lt_exp.mpr ht₀
  have hs : 1 < Real.sqrt c := by rw [Real.lt_sqrt zero_le_one]; simpa using hc
  have hc₂1 : 1 < c₂ := lt_min hs (by linarith)
  have hc₂t : c₂ < Real.exp t₀ := (min_le_right _ _).trans_lt (by linarith)
  have hc₂sq : c₂ * c₂ ≤ c := by
    have h1 : c₂ ≤ Real.sqrt c := min_le_left _ _
    calc c₂ * c₂ ≤ Real.sqrt c * Real.sqrt c := mul_self_le_mul_self (by linarith) h1
      _ = c := Real.mul_self_sqrt (by linarith)
  have hlog : 0 < Real.log c₂ := Real.log_pos hc₂1
  have hδ0 : 0 < δ := by positivity
  refine ⟨hc₂1, hc₂t, hc₂sq, by nlinarith, hδ0, ?_⟩
  have e : C₀ * (N * δ) = N * Real.log c₂ / (2 * (N + 1)) := by
    simp only [δ]; field_simp
  rw [e, div_lt_iff₀ (by positivity)]
  nlinarith

lemma norm_embedding_algebraMap {p j : ℕ} {P : Type u} [NormedField P] (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (c : P) :
    ‖G.ψ (algebraMap P G.O c)‖ = ‖c‖ := by
  rw [G.iso]
  have : ((algebraMap P G.O c : G.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = C c := rfl
  rw [this, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_C]

end Desingularization.LogResolution.FiberSystems

end DistanceGap
