module

public import Desingularization.LogResolution.PolydiscSubstitutions.DerivationAlong
public import Desingularization.LogResolution.ContractionFlows.GoodFiberSystems
public import Desingularization.LogResolution.SphericallyCompleteFields.ResidueFieldCardinality

@[expose] public section

section BaseCoordDerivative

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.BaseCoordinateDerivation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.FiberSystems.VirtualCoordinateFiberSystem

lemma sum_eq_sum_castLE_of_eq_zero {R : Type*} [AddCommMonoid R] {m n : ℕ} (h : m ≤ n) (f : Fin n → R)
    (hf : ∀ c : Fin n, m ≤ (c : ℕ) → f c = 0) : ∑ c, f c = ∑ a : Fin m, f (Fin.castLE h a) := by
  classical
  calc ∑ c, f c = ∑ c ∈ Finset.univ.map (Fin.castLEEmb h), f c := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun c _ hc => hf c ?_).symm
        by_contra hlt
        exact hc (Finset.mem_map.2 ⟨⟨c, by omega⟩, Finset.mem_univ _, Fin.ext (by simp)⟩)
    _ = ∑ a : Fin m, f (Fin.castLE h a) := Finset.sum_map _ _ _

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}

lemma castLE_mem_baseField (Y : DescentLevel p η t (j + 1) hj .flat) (a : Fin (j + 1)) : t (Fin.castLE hj a) ∈ Y.T.B₀ := by
  rw [Y.B₀_eq]
  exact IntermediateField.subset_adjoin _ _ ⟨Fin.castLE hj a, by simpa using a.2, rfl⟩

noncomputable def imageGenerators (Y : DescentLevel p η t (j + 1) hj .flat) (a : Fin (j + 1)) : Y.T.K' :=
  ⟨η (t (Fin.castLE hj a)), Y.T.B₀_le _ (castLE_mem_baseField Y a)⟩

noncomputable def baseCoordDeriv (Y : DescentLevel p η t (j + 1) hj .flat) (l : Fin (j + 1)) (x : Y.T.K') : P :=
  coeff (Finsupp.single l 1) (Y.tay' x)

lemma isDerivationAlong_baseCoordDeriv (Y : DescentLevel p η t (j + 1) hj .flat) (l : Fin (j + 1)) : IsDerivationAlong Y.T.K'.subtype (baseCoordDeriv Y l) := by
  refine ⟨fun x y => by simp [baseCoordDeriv], fun x y => ?_⟩
  rw [baseCoordDeriv, map_mul, coeff_single_one_mul, Y.tay'_c, Y.tay'_c]; rfl

lemma baseCoordDeriv_baseCoords (Y : DescentLevel p η t (j + 1) hj .flat) (l i : Fin (j + 1)) :
    baseCoordDeriv Y l (Y.T.u i) = if i = l then 1 else 0 := by
  rw [baseCoordDeriv, Y.tay'_u, map_add, coeff_C, if_neg (Finsupp.single_ne_zero.2 one_ne_zero), zero_add,
    coeff_X]
  by_cases h : i = l
  · subst h; simp
  · rw [if_neg h, if_neg]; intro e; exact h (Finsupp.single_left_injective one_ne_zero e).symm

lemma coeff_seriesEmbedding_eq_sum_baseCoordDeriv (Y : DescentLevel p η t (j + 1) hj .flat) (a : Fin (j + 1)) (b : Fin n) :
    coeff (Finsupp.single b 1) (Y.T.Φ (t (Fin.castLE hj a))) =
      ∑ i, baseCoordDeriv Y i (imageGenerators Y a) * coeff (Finsupp.single (Sum.inl b) 1) (Y.T.st i) := by
  have h1 : ∀ m : Fin n, HasOrderAtLeast 1 (X (Sum.inl m) : MvPowerSeries (Fin n ⊕ Fin 0) P) := fun m => hasOrderAtLeast_one_X _
  have h2 : ∀ i, HasOrderAtLeast 1 (Y.T.st i) := fun i => hasOrderAtLeast_one_iff.2 (by
    rw [Y.T.st_eq, map_sub, Y.T.constantCoeff_taylor, constantCoeff_C, sub_self])
  have e1 := coeff_single_one_subst h1 (Y.T.Φ (t (Fin.castLE hj a))) (Sum.inl b)
  rw [← Y.T.taylor_map_eq_subst] at e1
  have e2 := Y.tay'_eq (imageGenerators Y a)
  have e3 : Y.T.taylor ⟨η (t (Fin.castLE hj a)), Y.T.L_le _⟩ = Y.T.taylor ⟨(imageGenerators Y a : P), Y.T.le₂ (imageGenerators Y a).2⟩ := rfl
  rw [e3, e2, coeff_single_one_subst h2] at e1
  rw [Finset.sum_eq_single b] at e1
  · rw [coeff_X, if_pos rfl, mul_one] at e1
    rw [← e1]; rfl
  · intro c _ hc
    rw [coeff_X, if_neg, mul_zero]
    intro e; exact hc (Sum.inl_injective (Finsupp.single_left_injective one_ne_zero e)).symm
  · simp

theorem det_baseCoordDeriv_imageGenerators_ne_zero (hVC : VirtualCoordinatesIsFiberSystem k p) (hsep : IsSeparatingBasis k t) (Y : DescentLevel p η t (j + 1) hj .flat) :
    (Matrix.of fun a l => baseCoordDeriv Y l (imageGenerators Y a)).det ≠ 0 := by
  classical
  intro h0
  obtain ⟨y, hy, hyD⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  have het := ((hVC K P n η Y.T.Φ Y.T.vc (Desingularization.LogResolution.AdditivePolynomials.NormResidueFieldCardinal.cardLtResidueField_range Y)).1 t hsep).et
  apply het
  refine Matrix.exists_vecMul_eq_zero_iff.1 ⟨fun c => if h : (c : ℕ) < j + 1 then y ⟨c, h⟩ else 0, ?_, ?_⟩
  · intro e; apply hy; funext a
    have := congrFun e (Fin.castLE hj a)
    simp only [Pi.zero_apply, Fin.val_castLE, a.2, ↓reduceDIte, Fin.eta] at this
    exact this
  · funext b
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply]
    rw [sum_eq_sum_castLE_of_eq_zero hj _ (fun c hc => by rw [dif_neg (by omega), zero_mul])]
    simp only [Fin.val_castLE, Fin.is_lt, dif_pos, Fin.eta, coeff_seriesEmbedding_eq_sum_baseCoordDeriv, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    have := congrFun hyD i
    simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, Pi.zero_apply] at this
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul, this, zero_mul]
end
end Desingularization.LogResolution.ArtinSchreierFlows.BaseCoordinateDerivation

namespace Desingularization.LogResolution.ArtinSchreierFlows.BaseCoordinateDerivation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.FiberSystems.VirtualCoordinateFiberSystem

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}

noncomputable def derivMatrix (Y : DescentLevel p η t (j + 1) hj .flat) : Matrix (Fin (j + 1)) (Fin (j + 1)) Y.T.K' :=
  Matrix.of fun a i => expansionCoeff p Y.T.u (Classical.choose (Y.T.opb.1 (imageGenerators Y a))) i

lemma apply_imageGenerators_eq_sum_derivMatrix (Y : DescentLevel p η t (j + 1) hj .flat) {Q : Type*} [CommRing Q] [CharP Q p]
    (σ : Y.T.K' →+* Q) (D : Y.T.K' → Q) (hD : IsDerivationAlong σ D) (a : Fin (j + 1)) :
    D (imageGenerators Y a) = ∑ i, σ (derivMatrix Y a i) * D (Y.T.u i) :=
  hD.map_eq_sum_expansionCoeff p Y.T.u _ _ (Classical.choose_spec (Y.T.opb.1 (imageGenerators Y a)))

theorem det_derivMatrix_ne_zero [CharP k p] (hVC : VirtualCoordinatesIsFiberSystem k p) (hsep : IsSeparatingBasis k t) (Y : DescentLevel p η t (j + 1) hj .flat) :
    (derivMatrix Y).det ≠ 0 := by
  classical
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  intro h0
  apply det_baseCoordDeriv_imageGenerators_ne_zero hVC hsep Y
  have e : (Matrix.of fun a l => baseCoordDeriv Y l (imageGenerators Y a)) = (derivMatrix Y).map Y.T.K'.subtype := by
    ext a l
    rw [Matrix.of_apply, apply_imageGenerators_eq_sum_derivMatrix Y _ _ (isDerivationAlong_baseCoordDeriv Y l) a]
    simp only [baseCoordDeriv_baseCoords, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Matrix.map_apply]
  have := RingHom.map_det Y.T.K'.subtype (derivMatrix Y)
  rw [RingHom.mapMatrix_apply, h0, map_zero] at this
  rw [e, ← this]
end
end Desingularization.LogResolution.ArtinSchreierFlows.BaseCoordinateDerivation

end BaseCoordDerivative

section CoeffFieldEmbeddingSeries

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.BaseCoordinateDerivation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.FiberSystems.VirtualCoordinateFiberSystem Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

lemma constantCoeff_subst_of_constantCoeff_eq_zero {α γ : Type} {R : Type*} [CommRing R] [Finite α] {a : α → MvPowerSeries γ R}
    (ha : ∀ i, constantCoeff (a i) = 0) (f : MvPowerSeries α R) :
    constantCoeff (subst a f) = constantCoeff f := by
  have hs : HasSubst a := hasSubst_of_constantCoeff_zero ha
  have h0 : constantCoeff (subst a (f - C (constantCoeff f))) = 0 :=
    constantCoeff_subst_eq_zero hs ha (by simp)
  have e : subst a (f - C (constantCoeff f)) = subst a f - C (constantCoeff f) := by
    rw [← coe_substAlgHom hs, map_sub, coe_substAlgHom, subst_C]
  rw [e, map_sub, constantCoeff_C, sub_eq_zero] at h0
  exact h0

lemma hasBoundedCoeffs_of_norm_coeff_le {E : Type*} [NormedField E] (f : PowerSeries E) {B : ℝ}
    (h : ∀ n, ‖PowerSeries.coeff n f‖ ≤ B) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f := by
  refine ⟨B, fun I => ?_⟩
  have : I = Finsupp.single () (I ()) := Finsupp.ext fun u => by cases u; simp
  rw [this]; exact h _

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : DescentLevel p η t (j + 1) hj .flat} {W : LineFlow Y} (Z : FlowStartData W)

lemma embedding_ambientField_mem_imageAmbientField (x : Y.T.KK) : Z.E.i (x : P) ∈ Z.N₀ := by
  rw [Z.N₀_eq]; exact Subfield.mem_map.2 ⟨x, x.2, rfl⟩

lemma embedding_coeffField_mem_imageAmbientField (x : Y.T.K') : Z.E.i (x : P) ∈ Z.N₀ := embedding_ambientField_mem_imageAmbientField Z ⟨x, Y.T.le₂ x.2⟩

lemma imageAmbientField_le_ambientField : Z.N₀ ≤ Z.N := fun c hc => by
  have h1 := Z.Z.mem ⟨PowerSeries.C ⟨c, hc⟩, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _⟩
  rwa [Z.Z.cst ⟨c, hc⟩ _ rfl] at h1

noncomputable def kappaBoundedSeries (x : Y.T.K') : {f : PowerSeries Z.N₀ // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} :=
  ⟨PowerSeries.mk fun m => ⟨(-1) ^ m * Z.E.i ((PowerSeries.coeff m (W.ψ x) : Y.T.K') : P),
    Z.N₀.mul_mem (Z.N₀.pow_mem (Z.N₀.neg_mem Z.N₀.one_mem) _) (embedding_coeffField_mem_imageAmbientField Z _)⟩,
    hasBoundedCoeffs_of_norm_coeff_le _ (B := ‖x‖) fun m => by
      rw [PowerSeries.coeff_mk]
      show ‖(-1) ^ m * Z.E.i ((PowerSeries.coeff m (W.ψ x) : Y.T.K') : P)‖ ≤ ‖x‖
      rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Z.E.iso]
      exact W.le x m⟩

lemma coeffFieldEmbedding_eq_eval_kappaBoundedSeries (x : Y.T.K') : Z.κ x = Z.Z.ζ (kappaBoundedSeries Z x) :=
  Z.κ_eq x _ fun m => by simp [kappaBoundedSeries]

lemma coeffFieldEmbedding_mem_ambientField (x : Y.T.K') : Z.κ x ∈ Z.N := by rw [coeffFieldEmbedding_eq_eval_kappaBoundedSeries]; exact Z.Z.mem _

lemma coeffFieldEmbedding_eq_embedding_of_flowHom_eq_C (x : Y.T.K') (hx : W.ψ x = PowerSeries.C x) : Z.κ x = Z.E.i (x : P) := by
  rw [Z.κ_eq x ⟨PowerSeries.C ⟨Z.E.i (x : P), embedding_coeffField_mem_imageAmbientField Z x⟩, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _⟩]
  · exact Z.Z.cst ⟨Z.E.i (x : P), embedding_coeffField_mem_imageAmbientField Z x⟩ ⟨PowerSeries.C ⟨Z.E.i (x : P), embedding_coeffField_mem_imageAmbientField Z x⟩, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _⟩ rfl
  · intro m
    rw [hx, PowerSeries.coeff_C, PowerSeries.coeff_C]
    split_ifs with h
    · subst h; simp
    · simp
end
end Desingularization.LogResolution.ArtinSchreierFlows.BaseCoordinateDerivation

namespace Desingularization.LogResolution.ArtinSchreierFlows.BaseCoordinateDerivation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.FiberSystems.VirtualCoordinateFiberSystem Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : DescentLevel p η t (j + 1) hj .flat} {W : LineFlow Y} (Z : FlowStartData W)

lemma coeffFieldEmbedding_eq_sub_slope_mul_of_eq_lastCoord (x : Y.T.K') (hx : (x : P) = η (lastCoord t hj)) :
    Z.κ x = Z.E.i (x : P) - Z.E.i (W.lam : P) * (Z.b₀ : Z.E.Q) := by
  have hmv := W.mv x hx
  set a : Z.N₀ := ⟨Z.E.i (x : P), embedding_coeffField_mem_imageAmbientField Z x⟩ with ha
  set c : Z.N₀ := ⟨-Z.E.i (W.lam : P), Z.N₀.neg_mem (embedding_coeffField_mem_imageAmbientField Z _)⟩ with hc
  let fa : {f : PowerSeries Z.N₀ // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} := ⟨PowerSeries.C a, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _⟩
  let fc : {f : PowerSeries Z.N₀ // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} := ⟨PowerSeries.C c, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _⟩
  let fX : {f : PowerSeries Z.N₀ // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} := ⟨PowerSeries.X, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X ()⟩
  let fcX : {f : PowerSeries Z.N₀ // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} :=
    ⟨PowerSeries.C c * PowerSeries.X, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul fc.2 fX.2⟩
  let f : {f : PowerSeries Z.N₀ // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} :=
    ⟨PowerSeries.C a + PowerSeries.C c * PowerSeries.X, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_add fa.2 fcX.2⟩
  have e1 : Z.κ x = Z.Z.ζ f := by
    refine Z.κ_eq x f fun m => ?_
    rw [hmv]
    rcases m with _ | _ | m <;>
      simp [f, a, c, PowerSeries.coeff_C, PowerSeries.coeff_X, PowerSeries.coeff_C_mul]
  rw [e1, Z.Z.add fa fcX f rfl, Z.Z.mul fc fX fcX rfl, Z.Z.cst a fa rfl, Z.Z.cst c fc rfl,
    Z.b₀_eq fX rfl]
  simp only [a, c]; ring

lemma subst_taylor_eq_subst_map_seriesEmbedding {m : ℕ} (l : Fin n ⊕ Fin 1 → MvPowerSeries (Fin m) Z.E.Q)
    (hl : ∀ a, constantCoeff (l a) = 0) (h : K) (x : Z.N) (hx : (x : Z.E.Q) = Z.E.i (η h)) :
    subst l (Z.taylor x) = subst (fun b => l (Sum.inl b)) (map (Z.E.i : P →+* Z.E.Q) (Y.T.Φ h)) := by
  have hB : HasSubst (fun b : Fin n => (X (Sum.inl b) : MvPowerSeries (Fin n ⊕ Fin 0) P)) :=
    hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X _
  have hB' : HasSubst (fun b : Fin n => (X (Sum.inl b) : MvPowerSeries (Fin n ⊕ Fin 0) Z.E.Q)) :=
    hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X _
  have hC : HasSubst (fun b : Fin n => (X (Sum.inl b) : MvPowerSeries (Fin n ⊕ Fin 1) Z.E.Q)) :=
    hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X _
  have hA : HasSubst (Sum.elim (fun b : Fin n => (X (Sum.inl b) : MvPowerSeries (Fin n ⊕ Fin 1) Z.E.Q))
      Fin.elim0) :=
    hasSubst_of_constantCoeff_zero fun a => by
      cases a with
      | inl b => simp
      | inr b => exact b.elim0
  have hL : HasSubst l := hasSubst_of_constantCoeff_zero hl
  rw [Z.tay₀ ⟨η h, Y.T.L_le h⟩ x hx, Y.T.taylor_map_eq_subst h, map_subst hB]
  simp only [map_X]
  rw [subst_comp_subst_apply hB' hA]
  have e : (fun b : Fin n => subst (Sum.elim (fun b : Fin n =>
      (X (Sum.inl b) : MvPowerSeries (Fin n ⊕ Fin 1) Z.E.Q)) Fin.elim0)
      (X (Sum.inl b) : MvPowerSeries (Fin n ⊕ Fin 0) Z.E.Q)) = fun b => X (Sum.inl b) :=
    funext fun b => by rw [subst_X hA]; rfl
  rw [e, subst_comp_subst_apply hC hL]
  congr 1; funext b; rw [subst_X hL]
end
end Desingularization.LogResolution.ArtinSchreierFlows.BaseCoordinateDerivation

end CoeffFieldEmbeddingSeries
