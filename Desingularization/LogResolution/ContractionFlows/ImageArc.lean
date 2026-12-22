module

public import Desingularization.LogResolution.ContractionFlows.EvalAtPoint
public import Desingularization.LogResolution.ContractionFlows.SmallResidueFieldRange
public import Desingularization.ReductionOrder.CurryPowerSeries
public import Desingularization.LogResolution.ContractionFlows.ScaledLineSubstitution
public import Desingularization.LogResolution.ContractionFlows.ConstantCoeffDominanceMap

@[expose] public section

section CoeffFieldEmbedding

section ClosedSubring

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ArcSubstitution
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.DeckTransformations

section
variable {A : Type*} [CommRing A] {Q : Type*} [CommRing Q] (p : ℕ) [hp : Fact p.Prime] [CharP Q p]

lemma eq_C_of_forall_exists_pow_char_pow_eq (ψ : A →+* PowerSeries Q) (ι : A →+* Q)
    (h0 : ∀ y, PowerSeries.constantCoeff (ψ y) = ι y) (x : A) (hx : ∀ M : ℕ, ∃ y : A, y ^ p ^ M = x) :
    ψ x = PowerSeries.C (ι x) := by
  have : CharP (PowerSeries Q) p := charP_of_injective_ringHom PowerSeries.C_injective p
  ext d
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, h0, PowerSeries.coeff_zero_C]
  · obtain ⟨y, rfl⟩ := hx d
    have hX : PowerSeries.X ∣ ψ y - PowerSeries.C (ι y) := by
      rw [PowerSeries.X_dvd_iff, map_sub, h0, PowerSeries.constantCoeff_C, sub_self]
    obtain ⟨g, hg⟩ := hX
    have hψ : ψ y = PowerSeries.C (ι y) + PowerSeries.X * g := by rw [← hg]; ring
    rw [map_pow, hψ, add_pow_char_pow, mul_pow, ← map_pow, PowerSeries.coeff_C,
      if_neg hd.ne', map_add, PowerSeries.coeff_C, if_neg hd.ne', zero_add,
      PowerSeries.coeff_X_pow_mul', if_neg (not_le.2 (Nat.lt_pow_self hp.out.one_lt))]

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j : ℕ}

def closedSubring (T : UltrametricSetting p η n n' j) : Subring P :=
  (Subring.closure ((T.K' : Set P) ∪ Set.range η)).topologicalClosure

variable (T : UltrametricSetting p η n n' j)

lemma mem_closedSubring_of_mem_coeffField {x : P} (hx : x ∈ T.K') : x ∈ closedSubring T :=
  Subring.le_topologicalClosure _ (Subring.subset_closure (Or.inl hx))

lemma eta_mem_closedSubring (h : K) : η h ∈ closedSubring T :=
  Subring.le_topologicalClosure _ (Subring.subset_closure (Or.inr ⟨h, rfl⟩))

lemma mem_ambientField_of_mem_closedSubring {x : P} (hx : x ∈ closedSubring T) : x ∈ T.KK := by
  have h1 : Subring.closure ((T.K' : Set P) ∪ Set.range η) ≤ T.KK.toSubring := by
    rw [Subring.closure_le]
    rintro y (hy | ⟨h, rfl⟩)
    · exact T.le₂ hy
    · exact T.L_le h
  have h2 := Subring.topologicalClosure_minimal _ h1 T.closed
  exact h2 hx

end

end Desingularization.LogResolution.ArtinSchreierFlows.ArcSubstitution

end ClosedSubring

section CoeffFieldEmbedding

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ArcSubstitution
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.ArtinSchreierFlows

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : DescentLevel p η t (j + 1) hj .flat} {W : LineFlow Y} (Z : FlowStartData W)

lemma embedding_mem_imageAmbientField (x : Y.T.K') : Z.E.i (x : P) ∈ Z.N₀ := by
  rw [Z.N₀_eq]; exact ⟨x, Y.T.le₂ x.2, rfl⟩

lemma coeffFieldEmbedding_of_flowHom_eq_C_add_C_mul_X (x c : Y.T.K')
    (hψ : W.ψ x = PowerSeries.C x + PowerSeries.C c * PowerSeries.X) :
    Z.κ x = Z.E.i (x : P) - Z.E.i (c : P) * (Z.b₀ : Z.E.Q) := by
  set a' : Z.N₀ := ⟨_, embedding_mem_imageAmbientField Z x⟩
  set c' : Z.N₀ := ⟨_, embedding_mem_imageAmbientField Z c⟩
  have hbC : ∀ z : Z.N₀, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (PowerSeries.C z : PowerSeries Z.N₀) := fun z => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C z
  have hbX : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (PowerSeries.X : PowerSeries Z.N₀) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X ()
  let fa : {f : PowerSeries Z.N₀ // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} := ⟨PowerSeries.C a', hbC a'⟩
  let fc : {f : PowerSeries Z.N₀ // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} := ⟨PowerSeries.C (-c'), hbC (-c')⟩
  let fX : {f : PowerSeries Z.N₀ // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} := ⟨PowerSeries.X, hbX⟩
  let fcX : {f : PowerSeries Z.N₀ // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} := ⟨PowerSeries.C (-c') * PowerSeries.X,
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hbC _) hbX⟩
  let f : {f : PowerSeries Z.N₀ // Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f} :=
    ⟨PowerSeries.C a' + PowerSeries.C (-c') * PowerSeries.X,
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_add (hbC _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hbC _) hbX)⟩
  have hκ : Z.κ x = Z.Z.ζ f := by
    refine Z.κ_eq x f fun m => ?_
    rw [hψ]
    rcases m with _ | _ | m
    · simp [f, a']
    · simp [f, c']
    · simp [f]
  rw [hκ, Z.Z.add fa fcX f rfl, Z.Z.mul fc fX fcX rfl, Z.Z.cst a' fa rfl, Z.Z.cst (-c') fc rfl,
    Z.b₀_eq fX rfl]
  simp [a', c', sub_eq_add_neg]

lemma coeffFieldEmbedding_eq_embedding_of_flowHom_eq_C (x : Y.T.K') (hψ : W.ψ x = PowerSeries.C x) : Z.κ x = Z.E.i (x : P) := by
  have := coeffFieldEmbedding_of_flowHom_eq_C_add_C_mul_X Z x 0 (by rw [hψ, map_zero, zero_mul, add_zero])
  rw [this]; simp

lemma coeffFieldEmbedding_slope : Z.κ W.lam = Z.E.i (W.lam : P) := coeffFieldEmbedding_eq_embedding_of_flowHom_eq_C Z _ (W.apply_eq_C_of_mem_perfectSubfield _ W.lam_mem.1)

lemma eta_lastCoord_mem_coeffField : η (lastCoord t hj) ∈ Y.T.K' := by
  apply Y.T.B₀_le
  rw [Y.B₀_eq]
  exact IntermediateField.subset_adjoin k _ ⟨Fin.castLE hj (Fin.last j), by simp, rfl⟩

lemma coeffFieldEmbedding_lastCoord : Z.κ ⟨_, eta_lastCoord_mem_coeffField (Y := Y)⟩ =
    Z.E.i (η (lastCoord t hj)) - Z.E.i (W.lam : P) * (Z.b₀ : Z.E.Q) :=
  coeffFieldEmbedding_of_flowHom_eq_C_add_C_mul_X Z _ _ (W.mv _ rfl)

lemma coeffFieldEmbedding_eq_embedding_of_mem_baseSubfield (x : Y.T.K') (h : K) (hh : h ∈ baseSubfield k t j) (hx : (x : P) = η h) :
    Z.κ x = Z.E.i (x : P) := coeffFieldEmbedding_eq_embedding_of_flowHom_eq_C Z x (W.apply_eq_C_of_base x h hh hx)

lemma forall_exists_pow_char_pow_eq_of_pow_char {F : Type*} [CommRing F] {S : Set F} (hperf : ∀ x ∈ S, ∃ y ∈ S, y ^ p = x) :
    ∀ (M : ℕ), ∀ x ∈ S, ∃ y ∈ S, y ^ p ^ M = x := by
  intro M
  induction M with
  | zero => intro x hx; exact ⟨x, hx, by simp⟩
  | succ M ih =>
    intro x hx
    obtain ⟨y, hy, rfl⟩ := ih x hx
    obtain ⟨z, hz, rfl⟩ := hperf y hy
    exact ⟨z, hz, by rw [← pow_mul, pow_succ']⟩

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : DescentLevel p η t (j + 1) hj .flat} {W : LineFlow Y} {Z : FlowStartData W}
  {T : UltrametricSetting p (Z.E.i.comp η) n 1 (j + 1)} (hT : Z.IsCompatibleSetting T)
include hT

lemma coeffFieldEmbedding_mem_coeffField (x : Y.T.K') : Z.κ x ∈ T.K' := by rw [hT.K']; exact ⟨x, rfl⟩

lemma coeffFieldEmbedding_mem_closedSubring (x : Y.T.K') : Z.κ x ∈ closedSubring T := mem_closedSubring_of_mem_coeffField T (coeffFieldEmbedding_mem_coeffField hT x)

lemma variableImage_mem_closedSubring : (Z.b₀ : Z.E.Q) ∈ closedSubring T := by
  have hlam : (W.lam : P) ≠ 0 := fun h => W.lam_mem.2 (Subtype.ext h)
  have hilam : Z.E.i (W.lam : P) ≠ 0 := fun h => hlam (by
    have := Z.E.iso (W.lam : P); rw [h, norm_zero] at this; exact norm_eq_zero.1 this.symm)
  have e : (Z.b₀ : Z.E.Q) =
      ((Z.E.i.comp η) (lastCoord t hj) - Z.κ ⟨_, eta_lastCoord_mem_coeffField (Y := Y)⟩) * (Z.κ W.lam)⁻¹ := by
    rw [coeffFieldEmbedding_lastCoord, coeffFieldEmbedding_slope]; simp only [AlgHom.comp_apply]; field_simp; ring
  rw [e]
  refine (closedSubring T).mul_mem ((closedSubring T).sub_mem (eta_mem_closedSubring T _) (coeffFieldEmbedding_mem_closedSubring hT _)) ?_
  rw [← map_inv₀]; exact coeffFieldEmbedding_mem_closedSubring hT _

lemma exists_pow_char_pow_eq_embedding_slope (M : ℕ) : ∃ y ∈ closedSubring T, y ^ p ^ M = Z.E.i (W.lam : P) := by
  obtain ⟨y, hy, hyx⟩ := forall_exists_pow_char_pow_eq_of_pow_char (p := p) (S := (Y.T.P₀ : Set P)) Y.T.P₀_perf M _ W.lam_mem.1
  refine ⟨Z.E.i y, ?_, by rw [← map_pow, hyx]⟩
  have := coeffFieldEmbedding_eq_embedding_of_flowHom_eq_C Z ⟨y, Y.T.le₁ hy⟩ (W.apply_eq_C_of_mem_perfectSubfield _ hy)
  rw [← this]; exact coeffFieldEmbedding_mem_closedSubring hT _

end

end Desingularization.LogResolution.ArtinSchreierFlows.ArcSubstitution

end CoeffFieldEmbedding

end CoeffFieldEmbedding

section EmbeddingToClosedSubring

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.ArcSubstitution
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.ArtinSchreierFlows Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.ArtinSchreierFlows.LineSubstitution

section
variable {k K Q : Type u} [Field k] [Field K] [Algebra k K] [NormedField Q] [IsUltrametricDist Q]
  [Algebra k Q] {p n n' j : ℕ} {η : K →ₐ[k] Q} (T : UltrametricSetting p η n n' j)
  (ψ : closedSubring T →+* PowerSeries Q) (hψ0 : ∀ y, PowerSeries.constantCoeff (ψ y) = y)

def embeddingToClosedSubring : K →+* closedSubring T := η.toRingHom.codRestrict (closedSubring T) (eta_mem_closedSubring T)

@[simp] lemma coe_embeddingToClosedSubring (h : K) : (embeddingToClosedSubring T h : Q) = η h := rfl

include hψ0 in
lemma apply_embeddingToClosedSubring_algebraMap [Desingularization.PerfectBaseField k] [Fact p.Prime] [CharP k p] [CharP Q p] (c : k) :
    ψ (embeddingToClosedSubring T (algebraMap k K c)) = PowerSeries.C (algebraMap k Q c) := by
  have := eq_C_of_forall_exists_pow_char_pow_eq p ψ (closedSubring T).subtype hψ0 (embeddingToClosedSubring T (algebraMap k K c)) fun M =>
    ⟨embeddingToClosedSubring T (algebraMap k K ((iterateFrobeniusEquiv k p M).symm c)), by
      rw [← map_pow, ← map_pow, ← iterateFrobeniusEquiv_def, RingEquiv.apply_symm_apply]⟩
  rw [this]; simp

noncomputable def seriesAlgHom [Desingularization.PerfectBaseField k] [Fact p.Prime] [CharP k p] [CharP Q p] :
    K →ₐ[k] MvPowerSeries Unit Q where
  toRingHom := ψ.comp (embeddingToClosedSubring T)
  commutes' c := by
    show ψ (embeddingToClosedSubring T (algebraMap k K c)) = _
    rw [apply_embeddingToClosedSubring_algebraMap T ψ hψ0, MvPowerSeries.algebraMap_apply]; rfl

variable [Desingularization.PerfectBaseField k] [Fact p.Prime] [CharP k p] [CharP Q p]

lemma seriesAlgHom_apply (h : K) : seriesAlgHom T ψ hψ0 h = ψ (embeddingToClosedSubring T h) := rfl

include hψ0 in
lemma exists_subst_seriesEmbedding_eq (hψle : ∀ y m, ‖PowerSeries.coeff m (ψ y)‖ ≤ ‖(y : Q)‖) (hVC : VirtualCoordinatesIsFiberSystem k p)
    {t : Fin n → K} (ht : IsSeparatingBasis k t) :
    ∃ τ : Fin n → PowerSeries Q, (∀ m, CoeffNormLeOne (τ m) ∧ PowerSeries.constantCoeff (τ m) = 0) ∧
      ∀ h, ψ (embeddingToClosedSubring T h) = subst τ (T.Φ h) := by
  have hfib := (hVC K Q n η T.Φ T.vc (Desingularization.LogResolution.ArtinSchreierFlows.ResidueFieldCardBound.cardLtResidueField_range T)).1 t ht
  have hctr : IsContractingPolydisc ⊥ ((AlgHom.id k Q).comp η) (seriesAlgHom T ψ hψ0) := by
    refine ⟨fun h => ?_, fun h I => ?_, fun b hb => ?_⟩
    · rw [seriesAlgHom_apply]; exact hψ0 _
    · rw [seriesAlgHom_apply, coeff_unit_eq_powerSeries_coeff]; exact hψle _ _
    · obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.1 hb
      rw [AlgHom.commutes, AlgHom.comp_apply, AlgHom.commutes, AlgHom.id_apply,
        MvPowerSeries.algebraMap_apply]
  obtain ⟨τ, hτ, hrep⟩ := hfib.univ Q (AlgHom.id k Q) (fun x => rfl) Unit (seriesAlgHom T ψ hψ0) hctr
  refine ⟨τ, hτ, fun h => ?_⟩
  have e : map ((AlgHom.id k Q) : Q →+* Q) (T.Φ h) = T.Φ h := by ext I; simp [coeff_map]
  rw [← seriesAlgHom_apply T ψ hψ0, hrep h, e]

omit [Desingularization.PerfectBaseField k] [CharP k p] [CharP Q p] in
lemma norm_coeff_le_two_mul_div_one_add_of_repr {c₁ : ℝ} (hc1 : c₁ < 1) (hc10 : 0 ≤ c₁)
    (hψL : ∀ h m, 0 < m → ‖PowerSeries.coeff m (ψ (embeddingToClosedSubring T h))‖ ≤ c₁ * ‖η h‖)
    {τ : Fin n → PowerSeries Q} (hτ : ∀ m, CoeffNormLeOne (τ m) ∧ PowerSeries.constantCoeff (τ m) = 0)
    (hrep : ∀ h, ψ (embeddingToClosedSubring T h) = subst τ (T.Φ h)) (m : Fin n) (d : ℕ) :
    ‖PowerSeries.coeff d (τ m)‖ ≤ 2 * c₁ / (1 + c₁) := by
  classical
  have hpos : 0 < 1 + c₁ := by linarith
  have hR : 0 ≤ 2 * c₁ / (1 + c₁) := by positivity
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, (hτ m).2, norm_zero]; exact hR
  set c₀ : ℝ := 2 / (1 + c₁) with hc₀
  have hc₀1 : 1 < c₀ := by rw [hc₀, lt_div_iff₀ hpos]; linarith
  have hZ : ConstantCoeffsZero τ := fun s => (hτ s).2
  obtain ⟨r, h, a, hb, hc⟩ := T.vc.gen d m c₀ hc₀1
  set G : MvPowerSeries (Fin n) Q := (∑ s, a s • T.Φ (h s)) - X m with hG
  have hGl : ∀ I : Fin n →₀ ℕ, I.degree < p ^ d → coeff I G = 0 := fun I hI => by
    rw [hG, map_sub, hc I (fun m' => lt_of_le_of_lt (le_degree I m') hI), sub_self]
  have hod := coeffVanishBelow_subst_of_coeff_eq_zero hZ hGl
  have e : (subst τ G : PowerSeries Q) = (∑ s, a s • ψ (embeddingToClosedSubring T (h s))) - τ m := by
    rw [hG, ← coe_substAlgHom hZ.hasSubst, map_sub, map_sum]
    simp only [map_smul, coe_substAlgHom, subst_X hZ.hasSubst, hrep]
  have h0 := hod d (Nat.lt_pow_self (Fact.out : p.Prime).one_lt)
  rw [e, map_sub, sub_eq_zero, map_sum] at h0
  rw [← h0]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hR fun s _ => ?_
  rw [PowerSeries.coeff_smul, smul_eq_mul, norm_mul]
  calc ‖a s‖ * ‖PowerSeries.coeff d (ψ (embeddingToClosedSubring T (h s)))‖ ≤ ‖a s‖ * (c₁ * ‖η (h s)‖) :=
        mul_le_mul_of_nonneg_left (hψL _ _ hd) (norm_nonneg _)
    _ = c₁ * (‖a s‖ * ‖η (h s)‖) := by ring
    _ ≤ c₁ * c₀ := mul_le_mul_of_nonneg_left (hb s) hc10
    _ = 2 * c₁ / (1 + c₁) := by rw [hc₀]; ring

end

end Desingularization.LogResolution.ArtinSchreierFlows.ArcSubstitution

end EmbeddingToClosedSubring

section CoeffFieldToClosedSubring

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

end CoeffFieldToClosedSubring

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

noncomputable def endArc (l : Fin (j + 1)) : PowerSeries Z.E.Q :=
  subst (Sum.elim τ (Fin.elim0 : Fin 0 → PowerSeries Z.E.Q)) (map (Z.E.i : P →+* Z.E.Q) (Y.T.st l))

noncomputable def arcSubst (o : Option (Fin (j + 1))) : PowerSeries Z.E.Q :=
  o.elim (-displacement hT ψ) (endArc (Y := Y) (Z := Z) τ)

noncomputable def imageArc (l : Fin (j + 1)) : PowerSeries Z.E.Q :=
  subst (arcSubst hT ψ τ) (map (Z.E.i : P →+* Z.E.Q) (W.φ l))

lemma constantCoeff_baseSeries (l : Fin (j + 1)) : constantCoeff (Y.T.st l) = 0 := by
  rw [Y.T.st_eq, map_sub, Y.T.constantCoeff_taylor, constantCoeff_C, sub_self]

lemma coeffNormLeOne_baseSeries [Fact p.Prime] (l : Fin (j + 1)) : CoeffNormLeOne (Y.T.st l) := fun I => by
  rw [Y.T.st_eq, map_sub, coeff_C]
  have hu : ‖((Y.T.u l : Y.T.K') : P)‖ ≤ 1 := (Y.T.opb.2 0 (fun _ => ⟨0, (Fact.out : p.Prime).pos⟩)).2 l
  split_ifs with hI
  · subst hI; rw [coeff_zero_eq_constantCoeff_apply, Y.T.constantCoeff_taylor, sub_self, norm_zero]; exact zero_le_one
  · rw [sub_zero]; exact (Y.T.norm_coeff_taylor_le _ I).trans hu

variable {ψ τ} (hψ0 : ∀ y, PowerSeries.constantCoeff (ψ y) = y)
  (hτ : ∀ m, PowerSeries.constantCoeff (τ m) = 0)
include hψ0 hτ

lemma constantCoeffsZero_endArc : ConstantCoeffsZero (endArc (Y := Y) (Z := Z) τ) := fun l => by
  show constantCoeff (subst _ _) = 0
  rw [Desingularization.LogResolution.ArtinSchreierFlows.ScaledLine.constantCoeff_subst_of_constantCoeff_eq_zero (by rintro (m | m); exacts [hτ m, m.elim0]),
    constantCoeff_map, constantCoeff_baseSeries, map_zero]

lemma constantCoeffsZero_arcSubst : ConstantCoeffsZero (arcSubst hT ψ τ) := by
  rintro (_ | l)
  · show PowerSeries.constantCoeff (-displacement hT ψ) = 0
    rw [map_neg, neg_eq_zero]; exact (constantCoeffsZero_arcCoords hT hψ0 hτ) (.inr 0)
  · exact constantCoeffsZero_endArc hψ0 hτ l

omit hψ0 hτ in
noncomputable def startCoords (l : Fin (j + 1)) : MvPowerSeries (Fin n ⊕ Fin 1) Z.E.Q :=
  subst (fun o : Option (Fin (j + 1)) => o.elim
      (-(X (.inr 0) : MvPowerSeries (Fin n ⊕ Fin 1) Z.E.Q))
      fun l' => subst (Sum.elim (fun a => (X (.inl a) : MvPowerSeries (Fin n ⊕ Fin 1) Z.E.Q)) Fin.elim0)
        (map (Z.E.i : P →+* Z.E.Q) (Y.T.st l')))
    (map (Z.E.i : P →+* Z.E.Q) (W.φ l))

omit hψ0 hτ in
lemma constantCoeff_optionElim_baseSeries (o : Option (Fin (j + 1))) :
    constantCoeff ((fun o : Option (Fin (j + 1)) => o.elim
      (-(X (.inr 0) : MvPowerSeries (Fin n ⊕ Fin 1) Z.E.Q))
      fun l' => subst (Sum.elim (fun a => (X (.inl a) : MvPowerSeries (Fin n ⊕ Fin 1) Z.E.Q)) Fin.elim0)
        (map (Z.E.i : P →+* Z.E.Q) (Y.T.st l'))) o) = 0 := by
  rcases o with _ | l'
  · simp
  · show constantCoeff (subst _ _) = 0
    rw [Desingularization.LogResolution.ArtinSchreierFlows.ScaledLine.constantCoeff_subst_of_constantCoeff_eq_zero (by rintro (m | m); exacts [constantCoeff_X _, m.elim0]),
      constantCoeff_map, constantCoeff_baseSeries, map_zero]

lemma subst_arcCoords_startCoords (l : Fin (j + 1)) :
    (subst (arcCoords hT ψ τ) (startCoords (Y := Y) (W := W) (Z := Z) l) : PowerSeries Z.E.Q) = imageArc hT ψ τ l := by
  have hll := (constantCoeffsZero_arcCoords hT hψ0 hτ).hasSubst
  rw [startCoords, subst_comp_subst_apply (hasSubst_of_constantCoeff_zero constantCoeff_optionElim_baseSeries) hll, imageArc]
  congr 1
  funext o
  rcases o with _ | l'
  · show subst (arcCoords hT ψ τ) (-(X (.inr 0) : MvPowerSeries (Fin n ⊕ Fin 1) Z.E.Q)) = -displacement hT ψ
    rw [← coe_substAlgHom hll, map_neg, coe_substAlgHom, subst_X hll]; rfl
  · show subst (arcCoords hT ψ τ) (subst _ _) = endArc τ l'
    rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero
      (by rintro (m | m); exacts [constantCoeff_X _, m.elim0])) hll, endArc]
    congr 1
    funext a
    rcases a with m | m
    · simp only [Sum.elim_inl]; rw [subst_X hll]; rfl
    · exact m.elim0

lemma subst_imageArc_normalFormSeries (m : Fin (j + 1)) :
    (subst (imageArc hT ψ τ) (map (Z.E.i : P →+* Z.E.Q) (Y.β' m)) : PowerSeries Z.E.Q) =
      subst (endArc (Y := Y) (Z := Z) τ) (map (Z.E.i : P →+* Z.E.Q) (Y.β' m)) -
        if m = Fin.last j then PowerSeries.C (Z.E.i (W.lam : P)) * displacement hT ψ else 0 := by
  have hF := Desingularization.LogResolution.ArtinSchreierFlows.ScaledLine.isFlow_map (Z.E.i : P →+* Z.E.Q) Z.E.iso W.flow
  obtain ⟨h1, -, h3⟩ := hF
  have hφ : HasSubst (fun l => map (Z.E.i : P →+* Z.E.Q) (W.φ l)) :=
    hasSubst_of_constantCoeff_zero fun l => (h1 l).2
  have ho := (constantCoeffsZero_arcSubst hT hψ0 hτ).hasSubst
  have hXs : HasSubst (fun m' => (X (some m') : MvPowerSeries (Option (Fin (j + 1))) Z.E.Q)) :=
    hasSubst_of_constantCoeff_zero fun _ => constantCoeff_X _
  have e := congrArg (subst (arcSubst hT ψ τ)) (h3 m)
  rw [subst_comp_subst_apply hφ ho, ← coe_substAlgHom ho, map_add, coe_substAlgHom,
    subst_comp_subst_apply hXs ho] at e
  have e2 : (fun l => subst (arcSubst hT ψ τ) (X (some l) : MvPowerSeries (Option (Fin (j + 1))) Z.E.Q)) =
      endArc (Y := Y) (Z := Z) τ := funext fun l => by rw [subst_X ho]; rfl
  rw [e2] at e
  have e1 : (fun l => subst (arcSubst hT ψ τ) (map (Z.E.i : P →+* Z.E.Q) (W.φ l))) = imageArc hT ψ τ := rfl
  rw [e1] at e
  rw [e]
  split_ifs
  · rw [← coe_substAlgHom ho, map_mul, coe_substAlgHom, subst_C, subst_X ho]
    show _ + _ * (-displacement hT ψ) = _
    rw [mul_neg, ← sub_eq_add_neg]; rfl
  · rw [show subst (arcSubst hT ψ τ) (0 : MvPowerSeries (Option (Fin (j + 1))) Z.E.Q) = 0 by
      rw [← coe_substAlgHom ho, map_zero], add_zero, sub_zero]

omit hψ0 hτ in
lemma constantCoeff_startCoords : ∀ l, constantCoeff (startCoords (Y := Y) (W := W) (Z := Z) l) = 0 := fun l => by
  rw [startCoords, Desingularization.LogResolution.ArtinSchreierFlows.ScaledLine.constantCoeff_subst_of_constantCoeff_eq_zero constantCoeff_optionElim_baseSeries, constantCoeff_map,
    (W.flow.1 l).2, map_zero]

lemma apply_coeffFieldToClosedSubring_sub_C_eq_subst_imageArc {χ : Fin (j + 1) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (j + 1) Z.E.Q}
    (hst : ∀ (m : Fin (j + 1)) (x : Z.N), (x : Z.E.Q) = Z.κ (Y.T.u m) →
      Z.taylor x - C (x : Z.E.Q) = subst (startCoords (Y := Y) (W := W) (Z := Z)) (χ m))
    (m : Fin (j + 1)) (hR : ψ (coeffFieldToClosedSubring hT (Y.T.u m)) = substTaylorHom hT hψ0 hτ (coeffFieldToSubring hT (Y.T.u m))) :
    ψ (coeffFieldToClosedSubring hT (Y.T.u m)) - PowerSeries.C (Z.κ (Y.T.u m)) = subst (imageArc hT ψ τ) (χ m) := by
  have hll := (constantCoeffsZero_arcCoords hT hψ0 hτ).hasSubst
  have hx := hst m (coeffFieldToSubring hT (Y.T.u m)) rfl
  have htay : Z.taylor (coeffFieldToSubring hT (Y.T.u m)) = C (Z.κ (Y.T.u m)) + subst (startCoords (Y := Y) (W := W) (Z := Z)) (χ m) := by
    rw [← hx]; simp [coeffFieldToSubring]
  rw [hR, substTaylorHom_apply, htay, ← coe_substAlgHom hll, map_add, coe_substAlgHom, subst_C,
    subst_comp_subst_apply (hasSubst_of_constantCoeff_zero constantCoeff_startCoords) hll]
  have e : (fun l => subst (arcCoords hT ψ τ) (startCoords (Y := Y) (W := W) (Z := Z) l)) = imageArc hT ψ τ :=
    funext fun l => subst_arcCoords_startCoords hT hψ0 hτ l
  rw [e]; exact add_sub_cancel_left _ _

end

end Desingularization.LogResolution.ArtinSchreierFlows.ArcSubstitution
