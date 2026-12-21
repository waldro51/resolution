module

public import Desingularization.LogResolution.ContractionFlows.EmbeddingToClosedSubring
public import Desingularization.ReductionOrder.CurryPowerSeries
public import Desingularization.LogResolution.ContractionFlows.ScaledLineSubstitution

@[expose] public section

section ArcCoordinates

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ArcSubstitution
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.ArtinSchreierFlows Desingularization.NilpotentDerivations Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.ArtinSchreierFlows.LineSubstitution

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : DescentLevel p η t (j + 1) hj .flat} {W : LineFlow Y} {Z : FlowStartData W}
  {T : UltrametricSetting p (Z.E.i.comp η) n 1 (j + 1)} (hT : Z.IsCompatibleSetting T)
  (ψ : closedSubring T →+* PowerSeries Z.E.Q) (τ : Fin n → PowerSeries Z.E.Q)

include hT in
lemma mem_ambientField_of_mem_closedSubring_extension {y : Z.E.Q} (hy : y ∈ closedSubring T) : y ∈ Z.N := by
  rw [← hT.KK]
  exact mem_ambientField_of_mem_closedSubring T hy

def distinguishedElement : closedSubring T := ⟨Z.b₀, variableImage_mem_closedSubring hT⟩

noncomputable def displacement : PowerSeries Z.E.Q := ψ (distinguishedElement hT) - PowerSeries.C (Z.b₀ : Z.E.Q)

noncomputable def arcCoords : Fin n ⊕ Fin 1 → PowerSeries Z.E.Q := Sum.elim τ fun _ => displacement hT ψ

variable {ψ τ}

lemma constantCoeffsZero_arcCoords (hψ0 : ∀ y, PowerSeries.constantCoeff (ψ y) = y)
    (hτ : ∀ m, PowerSeries.constantCoeff (τ m) = 0) : ConstantCoeffsZero (arcCoords hT ψ τ) := by
  rintro (m | a)
  · exact hτ m
  · show PowerSeries.constantCoeff (displacement hT ψ) = 0
    rw [displacement, map_sub, hψ0, PowerSeries.constantCoeff_C]
    simp [distinguishedElement]

include hT in
lemma embedding_slope_mem_closedSubring : Z.E.i (W.lam : P) ∈ closedSubring T := by
  obtain ⟨y, hy, e⟩ := exists_pow_char_pow_eq_embedding_slope hT 0
  rw [← e]
  simpa using hy

variable (hψ0 : ∀ y, PowerSeries.constantCoeff (ψ y) = y)
  (hτ : ∀ m, PowerSeries.constantCoeff (τ m) = 0)
include hψ0 hτ

lemma constantCoeff_subst_arcCoords_taylor (y : Z.N) :
    PowerSeries.constantCoeff (subst (arcCoords hT ψ τ) (Z.taylor y) : PowerSeries Z.E.Q) = y := by
  show constantCoeff (subst (arcCoords hT ψ τ) (Z.taylor y)) = _
  rw [Desingularization.LogResolution.ArtinSchreierFlows.ScaledLine.constantCoeff_subst_of_constantCoeff_eq_zero (constantCoeffsZero_arcCoords hT hψ0 hτ), Z.constantCoeff_taylor]

lemma subst_arcCoords_taylor_eq_subst_seriesEmbedding (h : K) (hy : (Z.E.i.comp η) h ∈ Z.N) :
    (subst (arcCoords hT ψ τ) (Z.taylor ⟨_, hy⟩) : PowerSeries Z.E.Q) = subst τ (T.Φ h) := by
  have hZ := constantCoeffsZero_arcCoords hT hψ0 hτ
  rw [← hT.taylor_eq ⟨_, T.L_le h⟩ ⟨_, hy⟩ rfl, T.taylor_map_eq_subst h,
    subst_comp_subst_apply (hasSubst_of_constantCoeff_zero fun m => constantCoeff_X _) hZ.hasSubst]
  congr 1
  funext m
  rw [subst_X hZ.hasSubst]
  rfl

lemma subst_arcCoords_taylor_variableImage : (subst (arcCoords hT ψ τ) (Z.taylor Z.b₀) : PowerSeries Z.E.Q) = ψ (distinguishedElement hT) := by
  have hZ := constantCoeffsZero_arcCoords hT hψ0 hτ
  have e : Z.b₀ = Z.ε (.inr 0) := (Z.ε_eq.2 0).symm
  rw [e, Z.taylor_ambientCoords, ← coe_substAlgHom hZ.hasSubst, map_add, coe_substAlgHom, subst_C,
    subst_X hZ.hasSubst, ← e]
  show PowerSeries.C (Z.b₀ : Z.E.Q) + displacement hT ψ = _
  rw [displacement]
  ring

noncomputable def substTaylorHom : Z.N →+* PowerSeries Z.E.Q :=
  (MvPowerSeries.substAlgHom (constantCoeffsZero_arcCoords hT hψ0 hτ).hasSubst).toRingHom.comp Z.taylor

lemma substTaylorHom_apply (y : Z.N) : substTaylorHom hT hψ0 hτ y = subst (arcCoords hT ψ τ) (Z.taylor y) := by
  simp [substTaylorHom, coe_substAlgHom]

include hT in
lemma apply_slope_eq_C [CharP Z.E.Q p] [Fact p.Prime] :
    ψ ⟨_, embedding_slope_mem_closedSubring hT⟩ = PowerSeries.C (Z.E.i (W.lam : P)) :=
  eq_C_of_forall_exists_pow_char_pow_eq p ψ (closedSubring T).subtype hψ0 (⟨_, embedding_slope_mem_closedSubring hT⟩ : closedSubring T) fun M => by
    obtain ⟨y, hy, e⟩ := exists_pow_char_pow_eq_embedding_slope hT M
    exact ⟨⟨y, hy⟩, Subtype.ext (by simpa using e)⟩

lemma substTaylorHom_slope [CharP Z.E.Q p] [Fact p.Prime] :
    substTaylorHom hT hψ0 hτ ⟨_, mem_ambientField_of_mem_closedSubring_extension hT (embedding_slope_mem_closedSubring hT)⟩ = PowerSeries.C (Z.E.i (W.lam : P)) :=
  eq_C_of_forall_exists_pow_char_pow_eq p (substTaylorHom hT hψ0 hτ) Z.N.subtype
    (fun y => by rw [substTaylorHom_apply]; exact constantCoeff_subst_arcCoords_taylor hT hψ0 hτ y)
    (⟨_, mem_ambientField_of_mem_closedSubring_extension hT (embedding_slope_mem_closedSubring hT)⟩ : Z.N) fun M => by
    obtain ⟨y, hy, e⟩ := exists_pow_char_pow_eq_embedding_slope hT M
    exact ⟨⟨y, mem_ambientField_of_mem_closedSubring_extension hT hy⟩, Subtype.ext (by simpa using e)⟩

end

end Desingularization.LogResolution.ArtinSchreierFlows.ArcSubstitution

end ArcCoordinates

section CoeffFieldToClosedSubring

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ArcSubstitution
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.ArtinSchreierFlows Desingularization.NilpotentDerivations Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.ArtinSchreierFlows.LineSubstitution

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : DescentLevel p η t (j + 1) hj .flat} {W : LineFlow Y} {Z : FlowStartData W}
  {T : UltrametricSetting p (Z.E.i.comp η) n 1 (j + 1)} (hT : Z.IsCompatibleSetting T)
  {ψ : closedSubring T →+* PowerSeries Z.E.Q} {τ : Fin n → PowerSeries Z.E.Q}
  (hψ0 : ∀ y, PowerSeries.constantCoeff (ψ y) = y)
  (hτ : ∀ m, PowerSeries.constantCoeff (τ m) = 0)

def coeffFieldToClosedSubring : Y.T.K' →+* closedSubring T := Z.κ.codRestrict (closedSubring T) (coeffFieldEmbedding_mem_closedSubring hT)

def coeffFieldToSubring : Y.T.K' →+* Z.N :=
  Z.κ.codRestrict Z.N.toSubring (fun x => mem_ambientField_of_mem_closedSubring_extension hT (coeffFieldEmbedding_mem_closedSubring hT x))

include hψ0 hτ

theorem apply_coeffFieldToClosedSubring_eq_substTaylorHom [Fact p.Prime] [CharP Z.E.Q p] (hrep : ∀ h, ψ (embeddingToClosedSubring T h) = subst τ (T.Φ h))
    (tt : Fin (j + 1) → Y.T.K') (htt : ∀ m, (tt m : P) = η (t (Fin.castLE hj m)))
    (hdec : ∀ x : Y.T.K', ∃ c : (Fin (j + 1) → Fin p) → Y.T.K', x = ∑ I, evalMonomial tt I * c I ^ p) :
    ∀ x, ψ (coeffFieldToClosedSubring hT x) = substTaylorHom hT hψ0 hτ (coeffFieldToSubring hT x) := by
  have hdec' : ∀ x : Y.T.K', ∃ c : (Fin (j + 1) → Fin p) → Y.T.K',
      x = ∑ I, (∏ m, tt m ^ (I m : ℕ)) * c I ^ p := fun x => by simpa [evalMonomial] using hdec x
  have hu : ∀ m, (ψ.comp (coeffFieldToClosedSubring hT)) (tt m) = ((substTaylorHom hT hψ0 hτ).comp (coeffFieldToSubring hT)) (tt m) := by
    intro m
    by_cases hm : m = Fin.last j
    · subst hm
      have htl : tt (Fin.last j) = ⟨η (lastCoord t hj), eta_lastCoord_mem_coeffField (Y := Y)⟩ := Subtype.ext (htt _)
      have hA : coeffFieldToClosedSubring hT (tt (Fin.last j)) =
          embeddingToClosedSubring T (lastCoord t hj) - ⟨_, embedding_slope_mem_closedSubring hT⟩ * distinguishedElement hT := by
        apply Subtype.ext
        simp only [coeffFieldToClosedSubring, RingHom.codRestrict_apply, htl, coeffFieldEmbedding_lastCoord]
        simp [distinguishedElement]
      have hN : coeffFieldToSubring hT (tt (Fin.last j)) =
          ⟨_, mem_ambientField_of_mem_closedSubring_extension hT (eta_mem_closedSubring T (lastCoord t hj))⟩ -
            ⟨_, mem_ambientField_of_mem_closedSubring_extension hT (embedding_slope_mem_closedSubring hT)⟩ * Z.b₀ := by
        apply Subtype.ext
        simp only [coeffFieldToSubring, RingHom.codRestrict_apply, htl, coeffFieldEmbedding_lastCoord]
        simp
      simp only [RingHom.comp_apply]
      rw [hA, hN, map_sub, map_mul, map_sub, map_mul, apply_slope_eq_C hT hψ0 hτ, substTaylorHom_slope hT hψ0 hτ, hrep,
        substTaylorHom_apply, subst_arcCoords_taylor_eq_subst_seriesEmbedding hT hψ0 hτ, substTaylorHom_apply, subst_arcCoords_taylor_variableImage hT hψ0 hτ]
    · have hmj : (m : ℕ) < j := lt_of_le_of_ne (Nat.lt_succ_iff.1 m.2) (fun h => hm (Fin.ext h))
      have hmem : t (Fin.castLE hj m) ∈ baseSubfield k t j :=
        IntermediateField.subset_adjoin k _ ⟨Fin.castLE hj m, by simpa using hmj, rfl⟩
      have hk := coeffFieldEmbedding_eq_embedding_of_mem_baseSubfield Z (tt m) _ hmem (htt m)
      have hA : coeffFieldToClosedSubring hT (tt m) = embeddingToClosedSubring T (t (Fin.castLE hj m)) := by
        apply Subtype.ext
        simp only [coeffFieldToClosedSubring, RingHom.codRestrict_apply, hk, htt, coe_embeddingToClosedSubring, AlgHom.comp_apply]
      have hN : coeffFieldToSubring hT (tt m) = ⟨_, mem_ambientField_of_mem_closedSubring_extension hT (eta_mem_closedSubring T (t (Fin.castLE hj m)))⟩ := by
        apply Subtype.ext
        simp only [coeffFieldToSubring, RingHom.codRestrict_apply, hk, htt]
        simp
      simp only [RingHom.comp_apply]
      rw [hA, hN, hrep, substTaylorHom_apply, subst_arcCoords_taylor_eq_subst_seriesEmbedding hT hψ0 hτ]
  have hc : ∀ x, constantCoeff ((ψ.comp (coeffFieldToClosedSubring hT)) x) =
      constantCoeff (((substTaylorHom hT hψ0 hτ).comp (coeffFieldToSubring hT)) x) := by
    intro x
    simp only [RingHom.comp_apply]
    rw [show constantCoeff (ψ (coeffFieldToClosedSubring hT x)) = PowerSeries.constantCoeff (ψ (coeffFieldToClosedSubring hT x)) from rfl, hψ0,
      show constantCoeff (substTaylorHom hT hψ0 hτ (coeffFieldToSubring hT x)) =
        PowerSeries.constantCoeff (substTaylorHom hT hψ0 hτ (coeffFieldToSubring hT x)) from rfl, substTaylorHom_apply, constantCoeff_subst_arcCoords_taylor hT hψ0 hτ]
    rfl
  have key := Desingularization.NilpotentDerivations.TaylorFlow.ringHom_ext_of_pBasis (τ := Unit) (R := Z.E.Q) p tt hdec' _ _ hu hc
  intro x
  exact RingHom.congr_fun key x

lemma norm_coeff_substTaylorHom_le (hl1 : ∀ s, CoeffNormLeOne (arcCoords hT ψ τ s)) (w : Z.N) (m : ℕ) :
    ‖PowerSeries.coeff m (substTaylorHom hT hψ0 hτ w)‖ ≤ ‖(w : Z.E.Q)‖ := by
  rw [substTaylorHom_apply]
  have hg := weightedCoeffBounded_subst zero_lt_one zero_le_one (norm_nonneg _) (constantCoeffsZero_arcCoords hT hψ0 hτ)
    (weightedCoeffBounded_one_of_coeffNormLeOne hl1) (G := Z.taylor w) (fun I => by rw [one_pow, mul_one]; exact Z.norm_coeff_taylor_le w I)
  simpa using hg m

theorem apply_eq_substTaylorHom_of_mem_closedSubring [Fact p.Prime] [CharP Z.E.Q p] (hrep : ∀ h, ψ (embeddingToClosedSubring T h) = subst τ (T.Φ h))
    (tt : Fin (j + 1) → Y.T.K') (htt : ∀ m, (tt m : P) = η (t (Fin.castLE hj m)))
    (hdec : ∀ x : Y.T.K', ∃ c : (Fin (j + 1) → Fin p) → Y.T.K', x = ∑ I, evalMonomial tt I * c I ^ p)
    (hψle : ∀ y m, ‖PowerSeries.coeff m (ψ y)‖ ≤ ‖(y : Z.E.Q)‖) (hl1 : ∀ s, CoeffNormLeOne (arcCoords hT ψ τ s))
    (y : closedSubring T) : ψ y = substTaylorHom hT hψ0 hτ ⟨y, mem_ambientField_of_mem_closedSubring_extension hT y.2⟩ := by
  set S := Subring.closure ((T.K' : Set Z.E.Q) ∪ Set.range (Z.E.i.comp η)) with hS
  have hle : S ≤ closedSubring T := Subring.le_topologicalClosure _
  have key : ∀ z (hz : z ∈ S), ψ ⟨z, hle hz⟩ = substTaylorHom hT hψ0 hτ ⟨z, mem_ambientField_of_mem_closedSubring_extension hT (hle hz)⟩ := by
    intro z hz
    induction hz using Subring.closure_induction with
    | mem x hx =>
      rcases hx with hx | ⟨h, rfl⟩
      · rw [hT.K'] at hx
        obtain ⟨x', rfl⟩ := hx
        exact apply_coeffFieldToClosedSubring_eq_substTaylorHom hT hψ0 hτ hrep tt htt hdec x'
      · exact (hrep h).trans (by rw [substTaylorHom_apply, subst_arcCoords_taylor_eq_subst_seriesEmbedding hT hψ0 hτ])
    | zero => exact (map_zero ψ).trans (map_zero _).symm
    | one => exact (map_one ψ).trans (map_one _).symm
    | add x y hx hy ihx ihy =>
      show ψ (⟨x, hle hx⟩ + ⟨y, hle hy⟩) =
        substTaylorHom hT hψ0 hτ (⟨x, mem_ambientField_of_mem_closedSubring_extension hT (hle hx)⟩ + ⟨y, mem_ambientField_of_mem_closedSubring_extension hT (hle hy)⟩)
      rw [map_add, map_add, ihx, ihy]
    | neg x hx ihx =>
      show ψ (-⟨x, hle hx⟩) = substTaylorHom hT hψ0 hτ (-⟨x, mem_ambientField_of_mem_closedSubring_extension hT (hle hx)⟩)
      rw [map_neg, map_neg, ihx]
    | mul x y hx hy ihx ihy =>
      show ψ (⟨x, hle hx⟩ * ⟨y, hle hy⟩) =
        substTaylorHom hT hψ0 hτ (⟨x, mem_ambientField_of_mem_closedSubring_extension hT (hle hx)⟩ * ⟨y, mem_ambientField_of_mem_closedSubring_extension hT (hle hy)⟩)
      rw [map_mul, map_mul, ihx, ihy]
  ext m
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hy : (y : Z.E.Q) ∈ closure (S : Set Z.E.Q) := y.2
  obtain ⟨b, hb, hdist⟩ := Metric.mem_closure_iff.1 hy ε hε
  have hb' := key b hb
  set yb : closedSubring T := y - ⟨b, hle hb⟩ with hyb
  have e1 : ψ y = ψ yb + ψ ⟨b, hle hb⟩ := by rw [← map_add, hyb, sub_add_cancel]
  have e2 : substTaylorHom hT hψ0 hτ ⟨y, mem_ambientField_of_mem_closedSubring_extension hT y.2⟩ =
      substTaylorHom hT hψ0 hτ ⟨yb, mem_ambientField_of_mem_closedSubring_extension hT yb.2⟩ + substTaylorHom hT hψ0 hτ ⟨b, mem_ambientField_of_mem_closedSubring_extension hT (hle hb)⟩ := by
    rw [← map_add]; congr 1; apply Subtype.ext; simp [hyb]
  rw [e1, e2, hb', map_add, map_add, add_sub_add_right_eq_sub, zero_add]
  have hn : ‖(yb : Z.E.Q)‖ ≤ ε := by
    rw [hyb]; simpa [dist_eq_norm] using hdist.le
  exact (norm_sub_le_max _ _).trans (max_le ((hψle yb m).trans hn)
    ((norm_coeff_substTaylorHom_le hT hψ0 hτ hl1 _ m).trans hn))

end

end Desingularization.LogResolution.ArtinSchreierFlows.ArcSubstitution

end CoeffFieldToClosedSubring
