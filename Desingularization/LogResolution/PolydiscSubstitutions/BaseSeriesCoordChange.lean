module

public import Desingularization.LogResolution.PolydiscSubstitutions.TaylorEmbeddedCoords

@[expose] public section

section FlowDisplacement

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.TaylorDifferenceCoordinates
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.ArtinSchreierFlows

noncomputable def substNoneNegInr (j : ℕ) (Q : Type u) [CommRing Q] : Option (Fin (j + 1)) → MvPowerSeries (Fin (j + 1) ⊕ Fin 1) Q :=
  fun o => o.elim (-X (Sum.inr 0)) fun l' => X (Sum.inl l')

lemma constantCoeff_substNoneNegInr (j : ℕ) (Q : Type u) [CommRing Q] (o : Option (Fin (j + 1))) : constantCoeff (substNoneNegInr j Q o) = 0 := by
  rcases o with _ | o <;> simp [substNoneNegInr]

noncomputable def substInrZero (j : ℕ) (Q : Type u) [CommRing Q] : Fin (j + 1) ⊕ Fin 1 → MvPowerSeries (Fin (j + 1)) Q :=
  Sum.elim (fun l => X l) fun _ => 0

lemma constantCoeff_substInrZero (j : ℕ) (Q : Type u) [CommRing Q] (s : Fin (j + 1) ⊕ Fin 1) : constantCoeff (substInrZero j Q s) = 0 := by
  rcases s with s | s <;> simp [substInrZero]

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : DescentLevel p η t (j + 1) hj .flat} {W : LineFlow Y} (Z : FlowStartData W)

noncomputable def flowSeriesSubst (l : Fin (j + 1)) : MvPowerSeries (Fin (j + 1) ⊕ Fin 1) Z.E.Q :=
  subst (substNoneNegInr j Z.E.Q) (map (Z.E.i : P →+* Z.E.Q) (W.φ l))

lemma constantCoeff_flowSeriesSubst (l : Fin (j + 1)) : constantCoeff (flowSeriesSubst Z l) = 0 := by
  rw [flowSeriesSubst, constantCoeff_subst_of_constantCoeff_eq_zero (constantCoeff_substNoneNegInr j Z.E.Q), constantCoeff_map, (W.flow.1 l).2, map_zero]

noncomputable def flowSeriesSumZero : Fin (j + 1) ⊕ Fin 1 → MvPowerSeries (Fin (j + 1) ⊕ Fin 1) Z.E.Q :=
  Sum.elim (flowSeriesSubst Z) fun _ => 0

lemma constantCoeff_flowSeriesSumZero (s : Fin (j + 1) ⊕ Fin 1) : constantCoeff (flowSeriesSumZero Z s) = 0 := by
  rcases s with s | s
  · exact constantCoeff_flowSeriesSubst Z s
  · simp [flowSeriesSumZero]

noncomputable def flowDisplacement (m : Fin (j + 1)) : Y.T.K' := if m = Fin.last j then W.lam else 0

lemma flowDisplacement_mem_perfectSubfield (m : Fin (j + 1)) : ((flowDisplacement (W := W) m : Y.T.K') : P) ∈ Y.T.P₀ := by
  unfold flowDisplacement; split_ifs
  · exact W.lam_mem.1
  · exact zero_mem _

variable {tt : Fin (j + 1) → Y.T.K'} (htt : ∀ m, (tt m : P) = η (t (Fin.castLE hj m)))
include htt

lemma flowHom_eq_C_add_C_mul_X (m : Fin (j + 1)) :
    W.ψ (tt m) = PowerSeries.C (tt m) + PowerSeries.C (flowDisplacement (W := W) m) * PowerSeries.X := by
  unfold flowDisplacement
  by_cases h : m = Fin.last j
  · subst h; rw [if_pos rfl]; exact W.mv _ (htt _)
  · rw [if_neg h, map_zero, zero_mul, add_zero]
    refine W.apply_eq_C_of_base _ _ ?_ (htt m)
    exact IntermediateField.subset_adjoin k _ ⟨Fin.castLE hj m, Fin.val_lt_last h, rfl⟩

omit htt in
lemma hasBoundedCoeffs_of_norm_coeff_le (f : PowerSeries Z.N₀) (c : ℝ) (h : ∀ m, ‖PowerSeries.coeff m f‖ ≤ c) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f :=
  ⟨c, fun I => by rw [← PowerSeries.coeff_def (s := I) rfl]; exact h _⟩

lemma coeffFieldEmbedding_eq_sub_flowDisplacement_mul (m : Fin (j + 1)) (x c : Y.T.K') (hx : x = tt m) (hc : c = flowDisplacement (W := W) m) :
    Z.κ x = Z.E.i (x : P) - Z.E.i (c : P) * (Z.b₀ : Z.E.Q) := by
  have hco : ∀ r, PowerSeries.coeff r (W.ψ x) = (if r = 0 then x else 0) + (if r = 1 then c else 0) := by
    intro r
    rw [hx, flowHom_eq_C_add_C_mul_X htt m, ← hc, map_add, PowerSeries.coeff_C, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
    split_ifs <;> simp
  let a : Z.N₀ := ⟨Z.E.i (x : P), embedding_mem_imageAmbientField Z x⟩
  let cN : Z.N₀ := ⟨Z.E.i (c : P), embedding_mem_imageAmbientField Z c⟩
  let g1 : {f : PowerSeries Z.N₀ // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} := ⟨PowerSeries.C a, hasBoundedCoeffs_C Z a⟩
  let gc : {f : PowerSeries Z.N₀ // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} := ⟨PowerSeries.C cN, hasBoundedCoeffs_C Z cN⟩
  let gX : {f : PowerSeries Z.N₀ // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} := ⟨PowerSeries.X, hasBoundedCoeffs_of_norm_coeff_le Z _ 1 fun r => by
    rw [PowerSeries.coeff_X]; split_ifs <;> simp⟩
  let g2 : {f : PowerSeries Z.N₀ // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} := ⟨PowerSeries.C cN * PowerSeries.X, hasBoundedCoeffs_of_norm_coeff_le Z _ ‖cN‖ fun r => by
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X, norm_mul]; split_ifs <;> simp⟩
  have h1 : Z.Z.ζ g1 = Z.Z.ζ (kappaBoundedSeries Z x) + Z.Z.ζ g2 := Z.Z.add (kappaBoundedSeries Z x) g2 g1 (by
    ext r
    simp only [g1, g2, kappaBoundedSeries, a, cN, PowerSeries.coeff_mk, map_add, PowerSeries.coeff_C,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X, hco]
    rcases r with _ | _ | r <;> simp)
  have h2 : Z.Z.ζ g2 = Z.Z.ζ gc * Z.Z.ζ gX := Z.Z.mul gc gX g2 rfl
  rw [Z.Z.cst a g1 rfl] at h1
  rw [Z.Z.cst cN gc rfl, Z.b₀_eq gX rfl] at h2
  rw [coeffFieldEmbedding_eq_eval_kappaBoundedSeries, eq_sub_iff_add_eq, ← h2, ← h1]

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : DescentLevel p η t (j + 1) hj .flat} {W : LineFlow Y} (Z : FlowStartData W) [CharP Z.E.Q p] [Fact p.Prime]
  (hT : ExistsUniqueTaylorMap.{u} p)

theorem subst_flowSeriesSumZero_normalFormSeries (m : Fin (j + 1)) :
    subst (flowSeriesSumZero Z) (subst (fun l => (X (Sum.inl l) : MvPowerSeries (Fin (j + 1) ⊕ Fin 1) Z.E.Q))
      (map (Z.E.i : P →+* Z.E.Q) (Y.β' m))) =
    subst (fun l => (X (Sum.inl l) : MvPowerSeries (Fin (j + 1) ⊕ Fin 1) Z.E.Q))
      (map (Z.E.i : P →+* Z.E.Q) (Y.β' m)) - C (Z.E.i (flowDisplacement (W := W) m : P)) * X (Sum.inr 0) := by
  have hI := hasSubst_X_inl Z
  have hρ : HasSubst (flowSeriesSumZero Z) := hasSubst_of_constantCoeff_eq_zero (constantCoeff_flowSeriesSumZero Z)
  have hG : HasSubst (substNoneNegInr j Z.E.Q) := hasSubst_of_constantCoeff_eq_zero (constantCoeff_substNoneNegInr j Z.E.Q)
  have hφ : HasSubst W.φ := hasSubst_of_constantCoeff_eq_zero fun l => (W.flow.1 l).2
  have hφi : HasSubst (fun o => map (Z.E.i : P →+* Z.E.Q) (W.φ o)) :=
    hasSubst_of_constantCoeff_eq_zero fun l => by rw [constantCoeff_map, (W.flow.1 l).2, map_zero]
  have hsome : HasSubst (fun l : Fin (j + 1) => (X (some l) : MvPowerSeries (Option (Fin (j + 1))) P)) :=
    hasSubst_of_constantCoeff_eq_zero fun l => constantCoeff_X _
  have hsomeQ : HasSubst (fun l : Fin (j + 1) => (X (some l) : MvPowerSeries (Option (Fin (j + 1))) Z.E.Q)) :=
    hasSubst_of_constantCoeff_eq_zero fun l => constantCoeff_X _
  rw [subst_comp_subst_apply hI hρ]
  have e1 : (fun l => subst (flowSeriesSumZero Z) ((X (Sum.inl l)) : MvPowerSeries (Fin (j + 1) ⊕ Fin 1) Z.E.Q)) =
      fun l => subst (substNoneNegInr j Z.E.Q) (map (Z.E.i : P →+* Z.E.Q) (W.φ l)) :=
    funext fun l => by rw [subst_X hρ]; rfl
  rw [e1, ← subst_comp_subst_apply hφi hG, ← map_subst hφ, W.flow.2.2 m, map_add, map_subst hsome]
  simp only [map_X]
  rw [subst_add hG, subst_comp_subst_apply hsomeQ hG]
  have e3 : (fun l => subst (substNoneNegInr j Z.E.Q) ((X (some l)) : MvPowerSeries (Option (Fin (j + 1))) Z.E.Q)) =
      fun l => (X (Sum.inl l) : MvPowerSeries (Fin (j + 1) ⊕ Fin 1) Z.E.Q) :=
    funext fun l => by rw [subst_X hG]; rfl
  rw [e3]
  by_cases h : m = Fin.last j
  · rw [if_pos h, map_mul, map_C, map_X, subst_mul hG, subst_C, subst_X hG]
    simp [flowDisplacement, h, substNoneNegInr]
    ring
  · simp [flowDisplacement, h]
    rw [← coe_substAlgHom hG, map_zero]

variable {tt : Fin (j + 1) → Y.T.K'} (htt : ∀ m, (tt m : P) = η (t (Fin.castLE hj m)))
  (htay : ∀ m, Y.tay' (tt m) = Y.β' m)
  (hdec : ∀ x : Y.T.K', ∃ c : (Fin (j + 1) → Fin p) → Y.T.K', x = ∑ I, evalMonomial tt I * c I ^ p)
include htt htay hdec

theorem taylorEmbeddedCoords_coeffFieldEmbedding_eq_subst (y : Y.T.K') : taylorEmbeddedCoords Z hT (coeffFieldEmbeddingToCoeffSubfield Z y) = subst (flowSeriesSumZero Z) (taylorEmbeddedCoords Z hT (coeffFieldEmbeddingToCoeffSubfield Z y)) := by
  have hρ : HasSubst (flowSeriesSumZero Z) := hasSubst_of_constantCoeff_eq_zero (constantCoeff_flowSeriesSumZero Z)
  have := ringHom_ext_of_pBasis (τ := Fin (j + 1) ⊕ Fin 1) p tt hdec ((taylorEmbeddedCoords Z hT).comp (coeffFieldEmbeddingToCoeffSubfield Z))
    ((substAlgHom hρ).toRingHom.comp ((taylorEmbeddedCoords Z hT).comp (coeffFieldEmbeddingToCoeffSubfield Z))) ?_ ?_
  · simpa only [RingHom.comp_apply, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, coe_substAlgHom] using congrArg (fun F => F y) this
  · intro m
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom]
    have hk : coeffFieldEmbeddingToCoeffSubfield Z (tt m) = embeddingToCoeffSubfield Z (tt m) - embeddingToCoeffSubfield Z (flowDisplacement (W := W) m) * Z.ue (Sum.inr 0) := by
      apply Subtype.ext
      rw [coe_coeffFieldEmbeddingToCoeffSubfield, coeffFieldEmbedding_eq_sub_flowDisplacement_mul Z htt m _ _ rfl rfl, ← Z.ue_eq.2 0]
      rfl
    have hb : taylorEmbeddedCoords Z hT (Z.ue (Sum.inr 0)) = C (Z.b₀ : Z.E.Q) + X (Sum.inr 0) := by
      rw [taylorEmbeddedCoords, taylorOfOrthonormalPBasis_basis, Z.ue_eq.2 0]
    rw [hk, map_sub, map_mul, taylorEmbeddedCoords_embeddingToCoeffSubfield_of_mem Z hT _ (flowDisplacement_mem_perfectSubfield m), hb, taylorEmbeddedCoords_embeddingToCoeffSubfield Z hT, htay, subst_sub hρ,
      subst_mul hρ, subst_C, subst_add hρ, subst_C, subst_X hρ, subst_flowSeriesSumZero_normalFormSeries]
    simp only [flowSeriesSumZero, Sum.elim_inr]
    ring
  · intro x
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom]
    rw [constantCoeff_subst_of_constantCoeff_eq_zero (constantCoeff_flowSeriesSumZero Z)]

end
end Desingularization.LogResolution.ArtinSchreierFlows.TaylorDifferenceCoordinates

end FlowDisplacement

section TaylorDifference

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.TaylorDifferenceCoordinates
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.ArtinSchreierFlows

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : DescentLevel p η t (j + 1) hj .flat} {W : LineFlow Y} (Z : FlowStartData W) [CharP Z.E.Q p] [hp : Fact p.Prime]
  (hT : ExistsUniqueTaylorMap.{u} p)

noncomputable def coeffTaylorDifference (l : Fin (j + 1)) : MvPowerSeries (Fin (j + 1) ⊕ Fin 1) Z.E.Q :=
  taylorEmbeddedCoords Z hT (Z.us (Sum.inl l)) - C (Z.κ (Y.T.u l))

noncomputable def taylorDifferenceAtZero (l : Fin (j + 1)) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (j + 1) Z.E.Q := subst (substInrZero j Z.E.Q) (coeffTaylorDifference Z hT l)

omit [CharP Z.E.Q p] in
lemma norm_baseCoords_le_one (l : Fin (j + 1)) : ‖(Y.T.u l : P)‖ ≤ 1 :=
  (Y.T.opb.2 (fun _ => 0) (fun _ => ⟨0, hp.out.pos⟩)).2 l

lemma constantCoeff_coeffTaylorDifference (l : Fin (j + 1)) : constantCoeff (coeffTaylorDifference Z hT l) = 0 := by
  rw [coeffTaylorDifference, map_sub, taylorEmbeddedCoords, constantCoeff_taylorOfOrthonormalPBasis, constantCoeff_C, Z.us_eq.1 l, sub_self]

lemma norm_coeff_coeffTaylorDifference_le_one (l : Fin (j + 1)) (I : Fin (j + 1) ⊕ Fin 1 →₀ ℕ) : ‖coeff I (coeffTaylorDifference Z hT l)‖ ≤ 1 := by
  have h := norm_coeff_taylorOfOrthonormalPBasis_sub_C_le hT Z.Kb Z.ue Z.opb_e (Z.us (Sum.inl l)) I
  rw [Z.us_eq.1 l, Z.κ_iso] at h
  exact h.trans (norm_baseCoords_le_one l)

section
variable {tt : Fin (j + 1) → Y.T.K'} (htt : ∀ m, (tt m : P) = η (t (Fin.castLE hj m)))
  (htay : ∀ m, Y.tay' (tt m) = Y.β' m)
  (hdec : ∀ x : Y.T.K', ∃ c : (Fin (j + 1) → Fin p) → Y.T.K', x = ∑ I, evalMonomial tt I * c I ^ p)
include htt htay hdec

theorem coeffTaylorDifference_eq_subst (l : Fin (j + 1)) : coeffTaylorDifference Z hT l = subst (flowSeriesSubst Z) (taylorDifferenceAtZero Z hT l) := by
  have hρ : HasSubst (flowSeriesSumZero Z) := hasSubst_of_constantCoeff_eq_zero (constantCoeff_flowSeriesSumZero Z)
  have hΦ : HasSubst (flowSeriesSubst Z) := hasSubst_of_constantCoeff_eq_zero (constantCoeff_flowSeriesSubst Z)
  rw [taylorDifferenceAtZero, subst_comp_subst_apply (hasSubst_of_constantCoeff_eq_zero (constantCoeff_substInrZero j Z.E.Q)) hΦ]
  have e : (fun s => subst (flowSeriesSubst Z) (substInrZero j Z.E.Q s)) = flowSeriesSumZero Z := by
    funext s
    rcases s with s | s
    · simp only [substInrZero, Sum.elim_inl, flowSeriesSumZero]; rw [subst_X hΦ]
    · simp only [substInrZero, Sum.elim_inr, flowSeriesSumZero]; rw [← coe_substAlgHom hΦ, map_zero]
  rw [e]
  have hk : coeffFieldEmbeddingToCoeffSubfield Z (Y.T.u l) = Z.us (Sum.inl l) := Subtype.ext (Z.us_eq.1 l).symm
  have h := taylorEmbeddedCoords_coeffFieldEmbedding_eq_subst Z hT htt htay hdec (Y.T.u l)
  rw [hk] at h
  rw [coeffTaylorDifference, subst_sub hρ, subst_C, ← h]

end

end
end Desingularization.LogResolution.ArtinSchreierFlows.TaylorDifferenceCoordinates

end TaylorDifference

section TaylorDifferenceSumVar

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.TaylorDifferenceCoordinates
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.ArtinSchreierFlows

lemma norm_coeff_X_le_one {σ : Type} {Q : Type u} [NormedField Q] (s : σ) (I : σ →₀ ℕ) :
    ‖coeff I (X s : MvPowerSeries σ Q)‖ ≤ 1 := by
  classical
  rw [coeff_X]
  split_ifs <;> simp

lemma coeffNormLeOne_substInrZero (j : ℕ) (Q : Type u) [NormedField Q] (s : Fin (j + 1) ⊕ Fin 1) : CoeffNormLeOne (substInrZero j Q s) := by
  intro I
  rcases s with s | s
  · exact norm_coeff_X_le_one s I
  · simp [substInrZero]

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : DescentLevel p η t (j + 1) hj .flat} {W : LineFlow Y} (Z : FlowStartData W) [CharP Z.E.Q p] [hp : Fact p.Prime]
  (hT : ExistsUniqueTaylorMap.{u} p)

noncomputable def embeddedTaylorDifference (l : Fin (j + 1)) : MvPowerSeries (Fin (j + 1) ⊕ Fin 1) Z.E.Q :=
  taylorCoeffCoords Z hT (Z.ue (Sum.inl l)) - C (Z.E.i (Y.T.u l : P))

noncomputable def coeffTaylorDifferenceSumVar : Fin (j + 1) ⊕ Fin 1 → MvPowerSeries (Fin (j + 1) ⊕ Fin 1) Z.E.Q :=
  Sum.elim (coeffTaylorDifference Z hT) fun _ => X (Sum.inr 0)

noncomputable def embeddedTaylorDifferenceSumVar : Fin (j + 1) ⊕ Fin 1 → MvPowerSeries (Fin (j + 1) ⊕ Fin 1) Z.E.Q :=
  Sum.elim (embeddedTaylorDifference Z hT) fun _ => X (Sum.inr 0)

lemma norm_coeff_embeddedTaylorDifference_le_one (l : Fin (j + 1)) (I : Fin (j + 1) ⊕ Fin 1 →₀ ℕ) : ‖coeff I (embeddedTaylorDifference Z hT l)‖ ≤ 1 := by
  have h := norm_coeff_taylorOfOrthonormalPBasis_sub_C_le hT Z.Kb Z.us Z.opb_s (Z.ue (Sum.inl l)) I
  rw [Z.ue_eq.1 l, Z.E.iso] at h
  exact h.trans (norm_baseCoords_le_one l)

lemma constantCoeff_coeffTaylorDifferenceSumVar (s : Fin (j + 1) ⊕ Fin 1) : constantCoeff (coeffTaylorDifferenceSumVar Z hT s) = 0 := by
  rcases s with s | s
  · exact constantCoeff_coeffTaylorDifference Z hT s
  · simp [coeffTaylorDifferenceSumVar]

lemma norm_coeff_coeffTaylorDifferenceSumVar_le_one (s : Fin (j + 1) ⊕ Fin 1) (I : Fin (j + 1) ⊕ Fin 1 →₀ ℕ) : ‖coeff I (coeffTaylorDifferenceSumVar Z hT s)‖ ≤ 1 := by
  rcases s with s | s
  · exact norm_coeff_coeffTaylorDifference_le_one Z hT s I
  · exact norm_coeff_X_le_one _ I

lemma norm_coeff_embeddedTaylorDifferenceSumVar_le_one (s : Fin (j + 1) ⊕ Fin 1) (I : Fin (j + 1) ⊕ Fin 1 →₀ ℕ) : ‖coeff I (embeddedTaylorDifferenceSumVar Z hT s)‖ ≤ 1 := by
  rcases s with s | s
  · exact norm_coeff_embeddedTaylorDifference_le_one Z hT s I
  · exact norm_coeff_X_le_one _ I

omit [CharP Z.E.Q p] hp in
lemma coeffBaseCoords_inr_zero : Z.us (Sum.inr 0) = Z.ue (Sum.inr 0) :=
  Subtype.ext ((Z.us_eq.2 0).trans (Z.ue_eq.2 0).symm)

theorem taylorEmbeddedCoords_eq_subst_taylorCoeffCoords (x : Z.Kb) : taylorEmbeddedCoords Z hT x = subst (coeffTaylorDifferenceSumVar Z hT) (taylorCoeffCoords Z hT x) := by
  have hA : HasSubst (coeffTaylorDifferenceSumVar Z hT) := hasSubst_of_constantCoeff_eq_zero (constantCoeff_coeffTaylorDifferenceSumVar Z hT)
  have := ringHom_ext_of_pBasis (τ := Fin (j + 1) ⊕ Fin 1) p Z.us Z.opb_s.1 (taylorEmbeddedCoords Z hT)
    ((substAlgHom hA).toRingHom.comp (taylorCoeffCoords Z hT)) ?_ ?_
  · simpa only [RingHom.comp_apply, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, coe_substAlgHom] using congrArg (fun F => F x) this
  · rintro (l | a)
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom]
      rw [taylorCoeffCoords, taylorOfOrthonormalPBasis_basis, subst_add hA, subst_C, subst_X hA]
      simp only [coeffTaylorDifferenceSumVar, Sum.elim_inl, coeffTaylorDifference]
      rw [Z.us_eq.1 l]
      ring
    · have ha : a = 0 := Subsingleton.elim _ _
      subst ha
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom]
      rw [taylorCoeffCoords, taylorOfOrthonormalPBasis_basis, subst_add hA, subst_C, subst_X hA, coeffBaseCoords_inr_zero, taylorEmbeddedCoords, taylorOfOrthonormalPBasis_basis]
      rfl
  · intro x
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, coe_substAlgHom]
    rw [constantCoeff_subst_of_constantCoeff_eq_zero (constantCoeff_coeffTaylorDifferenceSumVar Z hT), taylorEmbeddedCoords, taylorCoeffCoords, constantCoeff_taylorOfOrthonormalPBasis, constantCoeff_taylorOfOrthonormalPBasis]

theorem subst_coeffTaylorDifferenceSumVar_embedded_eq_X (w : Fin (j + 1) ⊕ Fin 1) : subst (coeffTaylorDifferenceSumVar Z hT) (embeddedTaylorDifferenceSumVar Z hT w) = X w := by
  have hA : HasSubst (coeffTaylorDifferenceSumVar Z hT) := hasSubst_of_constantCoeff_eq_zero (constantCoeff_coeffTaylorDifferenceSumVar Z hT)
  rcases w with l | a
  · have h := taylorEmbeddedCoords_eq_subst_taylorCoeffCoords Z hT (Z.ue (Sum.inl l))
    have h2 : taylorCoeffCoords Z hT (Z.ue (Sum.inl l)) = C (Z.E.i (Y.T.u l : P)) + embeddedTaylorDifference Z hT l := by
      rw [embeddedTaylorDifference]
      ring
    rw [h2, subst_add hA, subst_C, taylorEmbeddedCoords, taylorOfOrthonormalPBasis_basis, Z.ue_eq.1 l] at h
    simp only [embeddedTaylorDifferenceSumVar, Sum.elim_inl]
    exact (add_left_cancel h).symm
  · have ha : a = 0 := Subsingleton.elim _ _
    subst ha
    simp only [embeddedTaylorDifferenceSumVar, Sum.elim_inr]
    rw [subst_X hA]
    rfl

theorem norm_jacobianAtOrigin_coeffTaylorDifferenceSumVar : ‖jacobianAtOrigin (coeffTaylorDifferenceSumVar Z hT)‖ = 1 := by
  have h := TranslationComposition.jacobianAtOrigin_subst (constantCoeff_coeffTaylorDifferenceSumVar Z hT) (embeddedTaylorDifferenceSumVar Z hT)
  have e : (fun a => subst (coeffTaylorDifferenceSumVar Z hT) (embeddedTaylorDifferenceSumVar Z hT a)) = fun a => X a := funext (subst_coeffTaylorDifferenceSumVar_embedded_eq_X Z hT)
  rw [e, jacobianAtOrigin_X] at h
  have h1 : ‖jacobianAtOrigin (coeffTaylorDifferenceSumVar Z hT)‖ ≤ 1 := by
    unfold jacobianAtOrigin
    exact Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.norm_det_le_one _ fun a b => norm_coeff_coeffTaylorDifferenceSumVar_le_one Z hT a _
  have h2 : ‖jacobianAtOrigin (embeddedTaylorDifferenceSumVar Z hT)‖ ≤ 1 := by
    unfold jacobianAtOrigin
    exact Desingularization.NonarchimedeanAnalysis.SmoothCommonZeros.norm_det_le_one _ fun a b => norm_coeff_embeddedTaylorDifferenceSumVar_le_one Z hT a _
  have h3 : 1 = ‖jacobianAtOrigin (embeddedTaylorDifferenceSumVar Z hT)‖ * ‖jacobianAtOrigin (coeffTaylorDifferenceSumVar Z hT)‖ := by rw [← norm_mul, ← h, norm_one]
  nlinarith [norm_nonneg (jacobianAtOrigin (coeffTaylorDifferenceSumVar Z hT)), norm_nonneg (jacobianAtOrigin (embeddedTaylorDifferenceSumVar Z hT))]

lemma coeff_single_one_taylorDifferenceAtZero (a b : Fin (j + 1)) :
    coeff (Finsupp.single b 1) (taylorDifferenceAtZero Z hT a) = coeff (Finsupp.single (Sum.inl b) 1) (coeffTaylorDifference Z hT a) := by
  rw [taylorDifferenceAtZero, coeff_single_one_subst (constantCoeff_substInrZero j Z.E.Q), Fintype.sum_sum_type]
  simp [substInrZero, coeff_X, Finsupp.single_left_inj (one_ne_zero (α := ℕ))]

theorem isAutFixingOrigin_taylorDifferenceAtZero : FiberSystems.IsAutFixingOrigin (taylorDifferenceAtZero Z hT) := by
  refine ⟨⟨fun m => ⟨fun I => ?_, ?_⟩, ?_⟩, fun m => ?_⟩
  · exact RestrictTaylor.norm_coeff_subst_le (coeffNormLeOne_substInrZero j Z.E.Q) (constantCoeff_substInrZero j Z.E.Q) (norm_coeff_coeffTaylorDifference_le_one Z hT m) I
  · rw [taylorDifferenceAtZero, constantCoeff_subst_of_constantCoeff_eq_zero (constantCoeff_substInrZero j Z.E.Q), constantCoeff_coeffTaylorDifference]
    simp
  · rw [TranslationComposition.constantCoeff_jacobian]
    have hF : ∀ b, coeffTaylorDifferenceSumVar Z hT (Sum.inr b) = X (Sum.inr b) := fun b => by
      have hb : b = 0 := Subsingleton.elim _ _
      subst hb
      rfl
    have e : jacobianAtOrigin (taylorDifferenceAtZero Z hT) = jacobianAtOrigin (coeffTaylorDifferenceSumVar Z hT) := by
      rw [jacobianAtOrigin_eq_det_of_apply_inr _ hF]
      unfold jacobianAtOrigin
      congr 1
      ext a b
      simp only [Matrix.of_apply, coeff_single_one_taylorDifferenceAtZero, coeffTaylorDifferenceSumVar, Sum.elim_inl]
    rw [e, norm_jacobianAtOrigin_coeffTaylorDifferenceSumVar]
  · rw [taylorDifferenceAtZero, constantCoeff_subst_of_constantCoeff_eq_zero (constantCoeff_substInrZero j Z.E.Q), constantCoeff_coeffTaylorDifference]

end
end Desingularization.LogResolution.ArtinSchreierFlows.TaylorDifferenceCoordinates

end TaylorDifferenceSumVar

section BaseSeriesCoordChange

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.ArtinSchreierFlows.TaylorDifferenceCoordinates

theorem existsBaseSeriesCoordChange {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hT : ExistsUniqueTaylorMap.{u} p) (hPB : ExistsNormalFormPBasis k p) : ExistsBaseSeriesCoordChange k p := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hv hF hs Y hs1 he1 hk1 W Z
  obtain ⟨tt, htt, htay, hdec⟩ := hPB K P v G η n t s e' j hj hv hF hs Y hs1 he1 hk1
  have : CharP Z.E.Q p := charP_of_injective_algebraMap (algebraMap k Z.E.Q).injective p
  refine ⟨taylorDifferenceAtZero Z hT, isAutFixingOrigin_taylorDifferenceAtZero Z hT, fun m x hx => ?_⟩
  have hA : HasSubst (baseSeriesSumVar Z) := hasSubst_of_constantCoeff_eq_zero (constantCoeff_baseSeriesSumVar Z)
  have hΦ : HasSubst (flowSeriesSubst Z) := hasSubst_of_constantCoeff_eq_zero (constantCoeff_flowSeriesSubst Z)
  have hG : HasSubst (substNoneNegInr j Z.E.Q) := hasSubst_of_constantCoeff_eq_zero (constantCoeff_substNoneNegInr j Z.E.Q)
  have hxe : x = Subfield.inclusion Z.Kb_le (Z.us (Sum.inl m)) :=
    Subtype.ext (hx.trans (Z.us_eq.1 m).symm)
  have hte : taylorEmbeddedCoords Z hT (Z.us (Sum.inl m)) = C (Z.κ (Y.T.u m)) + coeffTaylorDifference Z hT m := by
    rw [coeffTaylorDifference]; ring
  have hval : ((Subfield.inclusion Z.Kb_le (Z.us (Sum.inl m)) : Z.N) : Z.E.Q) = Z.κ (Y.T.u m) :=
    Z.us_eq.1 m
  rw [hxe, taylor_inclusion_coeffSubfield Z hT, hte, subst_add hA, subst_C, coeffTaylorDifference_eq_subst Z hT htt htay hdec m,
    subst_comp_subst_apply hΦ hA, hval, add_sub_cancel_left]
  congr 1
  funext l
  rw [flowSeriesSubst, subst_comp_subst_apply hG hA]
  congr 1
  funext o
  rcases o with _ | o
  · simp only [substNoneNegInr, Option.elim]
    rw [← coe_substAlgHom hA, map_neg, coe_substAlgHom, subst_X hA]
    rfl
  · simp only [substNoneNegInr, Option.elim]
    rw [subst_X hA]
    rfl

end Desingularization.LogResolution.ArtinSchreierFlows

end BaseSeriesCoordChange
