module

public import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.CoordinateTranslation
public import Desingularization.LogResolution.ThickLocalUniformization.HenselFactorOfAction
public import Desingularization.LogResolution.ThickLocalUniformization.SharpClosurePBasis
public import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisTheorems
public import Mathlib.Algebra.MvPolynomial.Cardinal
public import Desingularization.LogResolution.ThickLocalUniformization.IsometricExtension

@[expose] public section

section TranslationFamilyExistence

section UniformPolynomialLimit

open IntermediateField Cardinal MvPolynomial
open scoped NNReal
universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.TranslationFamilies
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.AbsorbingWords Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness Desingularization.LogResolution.FFiniteRings.SharpClosureProperties

theorem exists_taylorDatum (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (hf : IsFrobeniusFinite p κ) :
    ∃ e, Nonempty (TaylorDatum κ p e) := by
  classical
  obtain ⟨e, s, hs⟩ := (PBasisProperties.hasUniquePDegreeOfFrobeniusFinite p κ hf).1
  obtain ⟨T, ⟨h1, h2⟩, -⟩ := PBasisProperties.existsUniqueTaylorMap p κ s hs
  refine ⟨e, ⟨⟨s, fun c => (hs c).exists, T, fun c => h2 c, fun b n => ?_⟩⟩⟩
  show MvPowerSeries.coeff n (T (s b)) = _
  rw [h1, map_add, MvPowerSeries.coeff_X, MvPowerSeries.algebraMap_apply, MvPowerSeries.coeff_C]
  by_cases h0 : n = 0
  · subst h0
    rw [if_pos rfl, if_pos rfl, if_neg (Finsupp.single_ne_zero.2 one_ne_zero).symm]; simp
  · rw [if_neg h0, if_neg h0, zero_add]

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K L : IntermediateField k Ω} {m : ℕ} {z : Fin m → Ω}
  (p : ℕ) [Fact p.Prime] [CharP Ω p] (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω))

def algHomOfRingHom (P : L →+* Ω) : L →ₐ[k] Ω :=
  { P with
    commutes' := fun c => by
      obtain ⟨c', h1, h2⟩ := (bot_le : (⊥ : Subfield Ω) ≤ (⊥ : Subfield k).map (algebraMap k Ω)) (hk c)
      obtain rfl := (algebraMap k Ω).injective h2
      exact (bot_le : (⊥ : Subfield k) ≤ (P.comp (algebraMap k L)).eqLocusField (algebraMap k Ω)) h1 }

abbrev algebraOfSubfieldLE (g : Subfield Ω) (L : IntermediateField k Ω) (h : ∀ c ∈ g, c ∈ L) : Algebra g L :=
  (Subfield.inclusion (show g ≤ L.toSubfield from h)).toAlgebra

include hk in
theorem adjoinTuple_of_isAffineModel {g : Subfield Ω} {A : Subalgebra k Ω} (hA : IsAffineModel g (normValuation Ω) K A) (hL : L = adjoinTuple K z) (h : ∀ c ∈ g, c ∈ L) :
    letI := algebraOfSubfieldLE g L h; Algebra.EssFiniteType g L := by
  classical
  letI := algebraOfSubfieldLE g L h
  obtain ⟨S, hS⟩ := Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions.exists_overGround_eq_adjoin_finset hk hA
  let T : Finset Ω := S ∪ Finset.univ.image z
  let D := IntermediateField.adjoin g (T : Set Ω)
  haveI : Algebra.EssFiniteType g D := IntermediateField.essFiniteType_iff.2 ⟨T, rfl⟩
  have hSK : ∀ x ∈ S, x ∈ K := fun x hx =>
    (show x ∈ Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions.overGround g K _ from hS ▸ IntermediateField.subset_adjoin g _ hx)
  have h1 : D ≤ Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions.overGround g L h := IntermediateField.adjoin_le_iff.2 fun x hx => by
    rcases Finset.mem_union.1 hx with hx | hx
    · exact le_of_eq_adjoinTuple hL (hSK x hx)
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx; exact mem_of_eq_adjoinTuple hL i
  have h2 : L ≤ D.toSubfield.toIntermediateField fun c => D.algebraMap_mem ⟨_, (bot_le : (⊥ : Subfield Ω) ≤ g) (hk c)⟩ := by
    rw [hL]
    refine sup_le (fun x hx => ?_) (IntermediateField.adjoin_le_iff.2 ?_)
    · have : x ∈ IntermediateField.adjoin g (S : Set Ω) := hS ▸ (show x ∈ Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions.overGround g K _ from hx)
      exact IntermediateField.adjoin.mono g _ _ (by simp [T]) this
    · rintro _ ⟨i, rfl⟩; exact IntermediateField.subset_adjoin g _ (by simp [T])
  let φ : D →ₐ[g] L :=
    { toFun := fun x => ⟨x, h1 x.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl, commutes' := fun _ => rfl }
  exact Algebra.EssFiniteType.of_surjective φ fun y => ⟨⟨y, h2 y.2⟩, rfl⟩

theorem mk_adjoinTuple_lt {c : Cardinal.{u}} (hc : ℵ₀ < c) (hK : #K < c) (hL : L = adjoinTuple K z) : #L < c := by
  choose F G _ e using exists_eq_aevalTuple_div hL
  have h1 : #L ≤ #(MvPolynomial (Fin m) K × MvPolynomial (Fin m) K) :=
    mk_le_of_injective (f := fun f => (F f, G f)) fun f f' h => by
      rw [e f, e f', show F f = F f' from (Prod.ext_iff.1 h).1, show G f = G f' from (Prod.ext_iff.1 h).2]
  have h2 : #(MvPolynomial (Fin m) K) < c := by
    refine (MvPolynomial.cardinalMk_le_max_lift (σ := Fin m) (R := K)).trans_lt ?_
    simp only [lift_uzero, max_lt_iff]
    exact ⟨⟨hK, by simpa using (natCast_lt_aleph0 (n := m)).trans hc⟩, hc⟩
  refine h1.trans_lt ?_
  rw [mk_prod, lift_id]
  exact mul_lt_of_lt hc.le h2 h2

variable (C : ValuationChart (normValuation Ω) K) (j : Fin C.c) (r : ℝ≥0) (hL : L = adjoinTuple K z) (i₀ : Fin m) [PerfectField k]
  [CompleteSpace Ω] (hR : IsSeparatingRadius C j r) {rz : Fin m → ℝ≥0} (h0 : rz i₀ = r) (hr : ∀ i, 0 < rz i)
  (hG : Desingularization.LogResolution.PushedBall.IsGaussTuple (normValuation Ω) K.val z rz) {c : Cardinal.{u}} (hB : IsCardinalSaturated k Ω c) (hK : #K < c) (σ : ℤ)

noncomputable def shiftActionRingHom (P : L →+* Ω) (s : Fin 1 → Ω) : L →+* Ω := shiftAction C j r hL i₀ (algHomOfRingHom hk P) (σ * s 0)

omit [PerfectField k] [CompleteSpace Ω] in
theorem preservesValuation_of_isIsometricPolydiscPoint {P : L →+* Ω} {s : Fin 1 → Ω} (g : IsIsometricPolydiscPoint (Desingularization.restrict (normValuation Ω) L) P s) :
    PreservesValuation (normValuation Ω) (algHomOfRingHom hk P) ∧ ‖(σ : Ω) * s 0‖ ≤ 1 :=
  ⟨fun f => NNReal.eq (g.1 f), by
    rw [norm_mul]; exact mul_le_one₀ (IsUltrametricDist.norm_intCast_le_one Ω σ) (norm_nonneg _) (g.2 0)⟩

include p hR h0 hr hG hB hK in
theorem isUniformPolynomialLimit_inclusion_and_gradedTrivial (f : K) : IsUniformPolynomialLimit (Desingularization.restrict (normValuation Ω) L) (shiftActionRingHom hk C j r hL i₀ σ) (inclusion (le_of_eq_adjoinTuple hL) f) ∧
    IsUniformlyGradedTrivial (Desingularization.restrict (normValuation Ω) L) (shiftActionRingHom hk C j r hL i₀ σ) (inclusion (le_of_eq_adjoinTuple hL) f) := by
  have hr1 : (r : ℝ) < 1 := hR.2.1
  have sp := fun P s (g : IsIsometricPolydiscPoint (Desingularization.restrict (normValuation Ω) L) P s) =>
    (isTranslateByCoord_shiftAction C j r hL i₀ p hk hR h0 hr hG (preservesValuation_of_isIsometricPolydiscPoint hk σ g).1 (preservesValuation_of_isIsometricPolydiscPoint hk σ g).2).1
  have onR : ∀ f : C.R, IsUniformPolynomialLimit (Desingularization.restrict (normValuation Ω) L) (shiftActionRingHom hk C j r hL i₀ σ) (inclusion (le_of_eq_adjoinTuple hL) (toField C f)) ∧
      IsUniformlyGradedTrivial (Desingularization.restrict (normValuation Ω) L) (shiftActionRingHom hk C j r hL i₀ σ) (inclusion (le_of_eq_adjoinTuple hL) (toField C f)) := fun f => by
    constructor
    · intro ε hε
      obtain ⟨N, hN⟩ := exists_pow_pow_lt p (NNReal.coe_nonneg r) hr1 hε
      obtain ⟨F, -, hF⟩ := exists_polynomial_approx_of_isCenterRingShift p hk C j N f
      let φ : C.R →+* L := (inclusion (le_of_eq_adjoinTuple hL) : K →+* L).comp (Subalgebra.inclusion (centerRing_le_toSubalgebra C) : C.R →+* K)
      refine ⟨F.eval₂ ((MvPolynomial.C : L →+* MvPolynomial (Fin 1) L).comp φ)
        (MvPolynomial.C (⟨z i₀, mem_of_eq_adjoinTuple hL i₀⟩ : L) * ((σ : MvPolynomial (Fin 1) L) * X 0)), fun P s g => ?_⟩
      have := (hF _ _ _ r hr1 (fun x => (norm_restrictToCenterRing_apply C (preservesValuation_comp_inclusion hL (preservesValuation_of_isIsometricPolydiscPoint hk σ g).1) x).trans_le (normValuation_le_iff.1 (C.valuation_le_one x.2)))
        (sp P s g).1).trans hN.le
      rw [← coe_eval₂Hom, Polynomial.hom_eval₂]
      have a1 : (eval₂Hom P s).comp (MvPolynomial.C.comp φ) = (restrictAdjoinToCenterRing C hL (algHomOfRingHom hk P) : C.R →+* Ω) :=
        RingHom.ext fun x => eval₂Hom_C _ _ _
      have a2 : eval₂Hom P s (MvPolynomial.C (⟨z i₀, mem_of_eq_adjoinTuple hL i₀⟩ : L) * ((σ : MvPolynomial (Fin 1) L) * X 0)) =
          algHomOfRingHom hk P ⟨z i₀, mem_of_eq_adjoinTuple hL i₀⟩ * (σ * s 0) := by
        rw [map_mul, map_mul, map_intCast, eval₂Hom_C, eval₂Hom_X']; rfl
      rw [a1, a2]; exact this
    · by_cases hf : (f : Ω) = 0
      · exact ⟨0, one_pos, fun P s _ => by rw [show toField C f = 0 from Subtype.ext hf]; simp⟩
      obtain ⟨b, hb⟩ := exists_isGaussOfRadius hB hK (s := r) hR.1
      obtain ⟨Q, ⟨⟨β, hβ, h1⟩, h2⟩, h3⟩ := hR.2.2.1 K.val b (fun _ => rfl) (NNReal.coe_le_coe.1 hb.1.le)
      have hsh : IsCenterRingShift C j (restrictToCenterRing C K.val) b r (restrictToCenterRing C Q) := by
        have := isCenterRingShift_norm_radius C j p hk (norm_restrictToCenterRing_val C) (hb.1.trans_lt hr1) hβ (Q := restrictToCenterRing C Q)
          ⟨fun f => h1 (toField C f) f.2, fun i => h2 i _ rfl⟩
        rwa [hb.1] at this
      have hf0 := norm_pos_iff.2 hf
      refine ⟨‖Q (toField C f) - f‖ / ‖(f : Ω)‖, (div_lt_one hf0).2 (h3 (toField C f) fun e => hf (congrArg Subtype.val e)),
        fun P s g => ?_⟩
      have := norm_sub_le_of_isCenterRingShift p hk C j hr1 (norm_restrictToCenterRing_val C) (norm_restrictToCenterRing_apply C (preservesValuation_comp_inclusion hL (preservesValuation_of_isIsometricPolydiscPoint hk σ g).1)) (isGaussOfRadius_restrictToCenterRing C hb)
        (norm_coord_mul_le r hL i₀ h0 hG (preservesValuation_of_isIsometricPolydiscPoint hk σ g).1 (preservesValuation_of_isIsometricPolydiscPoint hk σ g).2) hsh (sp P s g).1 f
      exact this.trans (le_of_eq (div_mul_cancel₀ _ hf0.ne').symm)
  obtain ⟨n, d, -, rfl⟩ := exists_eq_toField_div C f
  rw [map_div₀, div_eq_mul_inv]
  exact ⟨GaussBounds.isUniformPolynomialLimit_mul (onR n).1 (GaussBounds.isUniformPolynomialLimit_inv (onR d).1 (onR d).2) (onR n).2 (GaussBounds.isUniformlyGradedTrivial_inv (onR d).2),
    GaussBounds.isUniformlyGradedTrivial_mul (onR n).2 (GaussBounds.isUniformlyGradedTrivial_inv (onR d).2)⟩

include p hR h0 hr hG hB hK in
theorem isUniformPolynomialLimit_aevalTuple_and_gradedTrivial (F : MvPolynomial (Fin m) K) : IsUniformPolynomialLimit (Desingularization.restrict (normValuation Ω) L) (shiftActionRingHom hk C j r hL i₀ σ) (aevalTuple hL F) ∧
    IsUniformlyGradedTrivial (Desingularization.restrict (normValuation Ω) L) (shiftActionRingHom hk C j r hL i₀ σ) (aevalTuple hL F) := by
  classical
  have sp := fun P s (g : IsIsometricPolydiscPoint (Desingularization.restrict (normValuation Ω) L) P s) =>
    (isTranslateByCoord_shiftAction C j r hL i₀ p hk hR h0 hr hG (preservesValuation_of_isIsometricPolydiscPoint hk σ g).1 (preservesValuation_of_isIsometricPolydiscPoint hk σ g).2).1
  have aK := isUniformPolynomialLimit_inclusion_and_gradedTrivial p hk C j r hL i₀ hR h0 hr hG hB hK σ
  constructor
  · induction F using MvPolynomial.induction_on with
    | C x => simpa [aevalTuple] using (aK x).1
    | add F G hF hG =>
      intro ε hε
      obtain ⟨q, hq⟩ := hF ε hε
      obtain ⟨q', hq'⟩ := hG ε hε
      refine ⟨q + q', fun P s g => ?_⟩
      rw [map_add, map_add, eval₂_add, add_sub_add_comm]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hq P s g) (hq' P s g))
    | mul_X F i hF =>
      intro ε hε
      have hp : (0 : ℝ) < rz i := hr i
      obtain ⟨q, hq⟩ := hF (ε / rz i) (div_pos hε hp)
      refine ⟨q * MvPolynomial.C ⟨z i, mem_of_eq_adjoinTuple hL i⟩, fun P s g => ?_⟩
      have e1 : aevalTuple hL (X i) = ⟨z i, mem_of_eq_adjoinTuple hL i⟩ := by simp [aevalTuple]
      have e2 : shiftActionRingHom hk C j r hL i₀ σ P s ⟨z i, mem_of_eq_adjoinTuple hL i⟩ = P ⟨z i, mem_of_eq_adjoinTuple hL i⟩ := (sp P s g).2 i
      have e3 : ‖P ⟨z i, mem_of_eq_adjoinTuple hL i⟩‖ = rz i := (g.1 _).trans (congrArg NNReal.toReal (hG.1 i))
      rw [map_mul, map_mul, e1, e2, eval₂_mul, eval₂_C, ← sub_mul, norm_mul, e3, ← le_div_iff₀ hp]
      exact hq P s g
  · choose θ t0 t1 t2 using fun x => GaussBounds.exists_norm_act_sub_le_mul_of_isUniformlyGradedTrivial (aK x).2
    let Θ := F.support.fold max 0 fun d => θ (F.coeff d)
    have hΘ0 : 0 ≤ Θ := (Finset.le_fold_max _).2 (Or.inl le_rfl)
    refine ⟨Θ, (Finset.fold_max_lt _).2 ⟨one_pos, fun d _ => t1 _⟩, fun P s g => ?_⟩
    have e2 : (fun i => shiftAction C j r hL i₀ (algHomOfRingHom hk P) (σ * s 0) ⟨z i, mem_of_eq_adjoinTuple hL i⟩) =
        fun i => algHomOfRingHom hk P ⟨z i, mem_of_eq_adjoinTuple hL i⟩ := funext (sp P s g).2
    show ‖shiftAction C j r hL i₀ (algHomOfRingHom hk P) (σ * s 0) (aevalTuple hL F) - algHomOfRingHom hk P (aevalTuple hL F)‖ ≤ Θ * ‖(aevalTuple hL F : Ω)‖
    rw [map_aevalTuple, map_aevalTuple, e2, eval₂_sub_eval₂_eq_sum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun d hd => ?_
    have e3 : ∀ i, ‖algHomOfRingHom hk P ⟨z i, mem_of_eq_adjoinTuple hL i⟩‖ = rz i := fun i => (g.1 _).trans (congrArg NNReal.toReal (hG.1 i))
    rw [norm_mul, norm_prod, coe_aevalTuple]
    simp only [norm_pow, e3]
    have hp : (0 : ℝ) ≤ ∏ i, (rz i : ℝ) ^ d i := by positivity
    have h1 : θ (F.coeff d) ≤ Θ := (Finset.le_fold_max _).2 (Or.inr ⟨d, hd, le_rfl⟩)
    calc _ ≤ θ (F.coeff d) * ‖((F.coeff d : K) : Ω)‖ * ∏ i, (rz i : ℝ) ^ d i :=
          mul_le_mul_of_nonneg_right (t2 _ P s g) hp
      _ ≤ Θ * (‖((F.coeff d : K) : Ω)‖ * ∏ i, (rz i : ℝ) ^ d i) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left (norm_coeff_mul_prod_pow_le_norm_eval₂ hG F d) hΘ0

include p hR h0 hr hG hB hK in
theorem isUniformPolynomialLimit_and_isUniformlyGradedTrivial (f : L) : IsUniformPolynomialLimit (Desingularization.restrict (normValuation Ω) L) (shiftActionRingHom hk C j r hL i₀ σ) f ∧
    IsUniformlyGradedTrivial (Desingularization.restrict (normValuation Ω) L) (shiftActionRingHom hk C j r hL i₀ σ) f :=
  GaussBounds.isUniformPolynomialLimit_and_isUniformlyGradedTrivial_of_subring (aevalTuple hL).toRingHom.range
    (fun f => by obtain ⟨F, G, h, e⟩ := exists_eq_aevalTuple_div hL f; exact ⟨_, ⟨F, rfl⟩, _, ⟨G, rfl⟩, h, e⟩)
    (by rintro _ ⟨F, rfl⟩; exact (isUniformPolynomialLimit_aevalTuple_and_gradedTrivial p hk C j r hL i₀ hR h0 hr hG hB hK σ F).1)
    (by rintro _ ⟨F, rfl⟩; exact (isUniformPolynomialLimit_aevalTuple_and_gradedTrivial p hk C j r hL i₀ hR h0 hr hG hB hK σ F).2) f

end Desingularization.LogResolution.ThickLocalUniformization.TranslationFamilies

end UniformPolynomialLimit

section TranslationFamilyExistence

open IntermediateField Cardinal MvPolynomial
open scoped NNReal
universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.TranslationFamilies
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.AbsorbingWords Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness Desingularization.LogResolution.FFiniteRings.SharpClosureProperties

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  (p : ℕ) [Fact p.Prime] [CharP Ω p] (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) [PerfectField k] [CompleteSpace Ω]
include p hk

theorem existsTranslationFamily : ExistsTranslationFamily k Ω := by
  classical
  intro c hB g K hK C hCG j r hR m z rz i₀ h0 hr N a j₀ hGa L hL
  have hr1 : (r : ℝ) < 1 := hR.2.1
  have hG : Desingularization.LogResolution.PushedBall.IsGaussTuple (normValuation Ω) K.val z rz := by
    have := isGaussTuple_comp_injective hGa (Fin.castAdd N) (Fin.castAdd_injective _ _)
    rwa [show Fin.append z a ∘ Fin.castAdd N = z from funext fun i => Fin.append_left _ _ i,
      show Fin.append rz 1 ∘ Fin.castAdd N = rz from funext fun i => Fin.append_left _ _ i] at this
  have ha1 : ∀ i, ‖a i‖ = 1 := fun i => by
    have := hGa.1 (Fin.natAdd m i)
    rw [Fin.append_right, Fin.append_right] at this; exact congrArg NNReal.toReal this
  have hval : PreservesValuation (normValuation Ω) L.val := fun _ => rfl
  have spec := fun {P : L →ₐ[k] Ω} (hP : PreservesValuation (normValuation Ω) P) {s : Ω} (hs : ‖s‖ ≤ 1) => isTranslateByCoord_shiftAction C j r hL i₀ p hk hR h0 hr hG hP hs
  have uniq := fun {P Q Q' : L →ₐ[k] Ω} (hP : PreservesValuation (normValuation Ω) P) {s : Ω} (hs : ‖s‖ ≤ 1) (h : IsTranslateByCoord C j r hL i₀ P s Q)
    (h' : IsTranslateByCoord C j r hL i₀ P s Q') => isTranslateByCoord_unique C j r hL i₀ p hk hR h0 hG hP hs h h'
  have hneg : ∀ {s : Ω}, ‖s‖ ≤ 1 → ‖-s‖ ≤ 1 := fun h => by rwa [norm_neg]
  obtain ⟨B, hBa, hBR⟩ := hCG
  have hgR : ∀ x ∈ g, x ∈ C.R := fun x hx => by rw [← SetLike.mem_coe, hBR]; exact le_centerSubalgebra B (hBa.ground_subset x hx)
  have hgL : ∀ x ∈ g, x ∈ L := fun x hx => le_of_eq_adjoinTuple hL (C.mem_of_mem_centerRing (hgR x hx))
  have lkA : ∀ {P Q : L →ₐ[k] Ω} {s}, IsTranslateByCoord C j r hL i₀ P s Q → ∀ f : L, (f : Ω) ∈ g → ‖Q f - P f‖ ≤ r :=
    fun h f hf => h.1.1 ⟨f, hgR _ hf⟩
  have hb : ‖z i₀ * a j₀‖ ≤ r := norm_coord_mul_le r hL i₀ h0 hG hval (ha1 j₀).le
  obtain ⟨Q₀, ⟨⟨β, hβ, s1⟩, s2⟩, s3⟩ := hR.2.2.1 K.val (z i₀ * a j₀) (fun _ => rfl) (show ‖_‖₊ ≤ r from hb)
  have hL₂ : adjoinTuple K (Fin.append z a) = adjoinTuple K (Fin.append z a) := rfl
  obtain ⟨Q₂, e1, e2, e3⟩ := exists_extend_sameGraded hL₂ (fun i => by refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [hr]) hGa
    (adjoinTuple K (Fin.append z a)).val (fun _ => rfl) Q₀ s3
  obtain ⟨γ, hγ, hγQ⟩ := hB.ext _ (mk_adjoinTuple_lt hB.inf hK hL₂) Q₂ e3.norm_eq
  have γK : ∀ f : K, γ f = Q₀ f := fun f => (hγQ (inclusion (le_of_eq_adjoinTuple hL₂) f)).trans (congrArg (fun φ => φ f) e1)
  have γy : ∀ i, γ (Fin.append z a i) = Fin.append z a i := fun i => (hγQ ⟨_, mem_of_eq_adjoinTuple hL₂ i⟩).trans (e2 i)
  have γz : ∀ i, γ (z i) = z i := fun i => by simpa using γy (Fin.castAdd N i)
  have γa : ∀ i, γ (a i) = a i := fun i => by simpa using γy (Fin.natAdd m i)
  have I1 : IsTranslateByCoord C j r hL i₀ L.val (a j₀) ((γ : Ω →ₐ[k] Ω).comp L.val) := by
    have e : restrictAdjoinToCenterRing C hL ((γ : Ω →ₐ[k] Ω).comp L.val) = restrictToCenterRing C Q₀ := AlgHom.ext fun f => γK (toField C f)
    refine ⟨?_, fun i => γz i⟩
    rw [e]
    exact (isCenterRingShift_norm_radius C j p hk (norm_restrictToCenterRing_val C) (hb.trans_lt hr1) hβ (Q := restrictToCenterRing C Q₀)
      ⟨fun f => s1 (toField C f) f.2, fun i => s2 i _ rfl⟩).mono C j hb
  have E1 : (γ : Ω →ₐ[k] Ω).comp L.val = shiftAction C j r hL i₀ L.val (a j₀) := uniq hval (ha1 j₀).le I1 (spec hval (ha1 j₀).le).1
  have E2 : (γ.symm : Ω →ₐ[k] Ω).comp L.val = shiftAction C j r hL i₀ L.val (-a j₀) := by
    have h1 := (spec hval (hneg (ha1 j₀).le)).1.map C j r hL i₀ (γ : Ω →ₐ[k] Ω) hγ
    rw [show (γ : Ω →ₐ[k] Ω) (-a j₀) = -a j₀ by simp [γa]] at h1
    have h2 := I1.comp C j r hL i₀ h1
    rw [neg_add_cancel] at h2
    have h3 := uniq hval (by simp) h2 (isTranslateByCoord_zero C j r hL i₀ L.val)
    ext f
    have := congrArg (fun φ => γ.symm (φ f)) h3
    simpa using this.symm
  have hγs : ∀ x, ‖γ.symm x‖ = ‖x‖ := fun x => by rw [← hγ, AlgEquiv.apply_symm_apply]
  haveI : CharP g p := RingHom.charP g.subtype g.subtype_injective p
  have hF : IsFFinite g p := Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.frobenius_finite_of_isAffineModel hBa
  obtain ⟨e₀, ⟨t₀⟩⟩ := exists_taylorDatum p g hF
  have htr : ∀ x : g, x ≠ 0 → ‖(x : Ω)‖ = 1 := fun x hx => congrArg NNReal.toReal (Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions.valuation_algebraMap_eq_one_of_isAffineModel hBa x hx)
  letI := algebraOfSubfieldLE g L hgL
  haveI := adjoinTuple_of_isAffineModel hk hBa hL hgL
  haveI : CharP K p := (RingHom.charP_iff_charP K.val.toRingHom p).2 inferInstance
  have hGT : Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions.IsGaussTuple (normValuation Ω) K z := ⟨fun i e => by have := hG.1 i; rw [e, map_zero] at this; exact (hr i).ne this,
    fun F d => by simp only [hG.1]; exact hG.2 F d⟩
  have hpb := (Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions.isPBasis_append_and_isThick_iff_of_isGaussTuple p hGT hL (le_of_eq_adjoinTuple hL) (mem_of_eq_adjoinTuple hL) _ (Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.isPBasis_comp_equiv (Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.finIdxEquiv C) (Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.isPBasis_coordInField (p := p) C))).1
  let τ : ℤ → Fin (C.r + C.c + C.s + m) → MvPolynomial (Fin 1) L := fun σ => Fin.append
    (fun i => MvPolynomial.C (inclusion (le_of_eq_adjoinTuple hL) (Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.coordInField C (Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.finIdxEquiv C i))) +
      if Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.finIdxEquiv C i = Sum.inr (Sum.inl j) then MvPolynomial.C (⟨z i₀, mem_of_eq_adjoinTuple hL i₀⟩ : L) * ((σ : MvPolynomial (Fin 1) L) * X 0) else 0)
    fun i => MvPolynomial.C ⟨z i, mem_of_eq_adjoinTuple hL i⟩
  have hτ : ∀ σ P s, IsIsometricPolydiscPoint (Desingularization.restrict (normValuation Ω) L) P s → ∀ i, shiftActionRingHom hk C j r hL i₀ σ P s
      (Fin.append (fun i => inclusion (le_of_eq_adjoinTuple hL) ((Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.coordInField C ∘ Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.finIdxEquiv C) i)) (fun i => (⟨z i, mem_of_eq_adjoinTuple hL i⟩ : L)) i) =
      eval₂ P s (τ σ i) := fun σ P s gp' i => by
    have h := (spec (preservesValuation_of_isIsometricPolydiscPoint hk σ gp').1 (preservesValuation_of_isIsometricPolydiscPoint hk σ gp').2).1
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [τ, Fin.append_left]
      refine (h.1.2 (Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.finIdxEquiv C i)).trans ?_
      rw [← coe_eval₂Hom, map_add, eval₂Hom_C]
      split_ifs
      · rw [map_mul, map_mul, map_intCast, eval₂Hom_C, eval₂Hom_X']; rfl
      · rw [map_zero]; rfl
    · simp only [τ, Fin.append_right, eval₂_C]; exact h.2 i
  have hLc := mk_adjoinTuple_lt hB.inf hK hL
  have let1 : ∀ σ : ℤ, IsActionByPresentedFunction g L fun P s => shiftAction C j r hL i₀ P (σ * s 0) := fun σ _ hc f hf => by
    obtain ⟨s₀, hs₀⟩ := hB.gauss L hLc 1 (fun _ => 1) fun _ => one_pos
    have hz0 : ‖z i₀‖ = r := congrArg NNReal.toReal ((hG.1 i₀).trans h0)
    obtain ⟨c₀, h1, G, h2, h3⟩ := existsHenselFactorOfAction p e₀ g t₀ L (Desingularization.restrict (normValuation Ω) L) (fun x => Subtype.ext (hc x)) hF
      ⟨⟨z i₀, mem_of_eq_adjoinTuple hL i₀⟩, fun e => hGT.1 i₀ (congrArg Subtype.val e), normValuation_lt_iff.2 (hz0.trans_lt hr1)⟩ _ _ hpb Ω 1
      (shiftActionRingHom hk C j r hL i₀ σ) (τ σ) ⊤ (fun f => ⟨f, trivial, 1, trivial, one_ne_zero, by simp⟩)
      ⟨L.val, s₀, ⟨fun _ => rfl, fun i => (congrArg NNReal.toReal (hs₀.1 i)).le⟩, fun q d => by
        simpa using norm_coeff_mul_prod_pow_le_norm_eval₂ hs₀ q d⟩ (hτ σ)
      (fun P s gp' => ⟨r, hr1, fun x => lkA (spec (preservesValuation_of_isIsometricPolydiscPoint hk σ gp').1 (preservesValuation_of_isIsometricPolydiscPoint hk σ gp').2).1 _ x.2⟩)
      (fun f _ => (isUniformPolynomialLimit_and_isUniformlyGradedTrivial p hk C j r hL i₀ hR h0 hr hG hB hK σ f).1)
      (fun f _ => (isUniformPolynomialLimit_and_isUniformlyGradedTrivial p hk C j r hL i₀ hR h0 hr hG hB hK σ f).2) f hf
    exact ⟨c₀, h1, G, h2, fun P s hP hs => h3 P s ⟨fun f => congrArg NNReal.toReal (hP f), hs⟩⟩
  have hM : adjoinTuple L a = adjoinTuple L a := rfl
  have hgM : g ≤ (adjoinTuple L a).toSubfield := fun x hx => le_of_eq_adjoinTuple hM (hgL x hx)
  have evM : ∀ q : MvPolynomial (Fin 1) L, eval₂ (L.val : L →+* Ω) ![a j₀] q ∈ adjoinTuple L a := fun q => by
    induction q using MvPolynomial.induction_on with
    | C x => simpa using le_of_eq_adjoinTuple hM x.2
    | add F G hF hG => rw [eval₂_add]; exact add_mem hF hG
    | mul_X F i hF =>
      rw [eval₂_mul, eval₂_X]; exact mul_mem hF (by rw [Subsingleton.elim i 0]; exact mem_of_eq_adjoinTuple hM j₀)
  have gv : IsIsometricPolydiscPoint (Desingularization.restrict (normValuation Ω) L) (L.val : L →+* Ω) ![a j₀] := ⟨fun _ => rfl, fun i => by
    rw [Subsingleton.elim i 0]; exact (ha1 j₀).le⟩
  have step : ∀ (δ : Ω ≃ₐ[k] Ω) (σ : ℤ), (∀ x, ‖δ x‖ = ‖x‖) → (∀ i, δ (a i) = a i) →
      (δ : Ω →ₐ[k] Ω).comp L.val = shiftAction C j r hL i₀ L.val (σ * a j₀) →
      δ '' HenselianFunctions.sharpClosure g (adjoinTuple L a).toSubfield ⊆ HenselianFunctions.sharpClosure g (adjoinTuple L a).toSubfield := fun δ σ hδ hδa E => by
    have ER : ∀ f : L, shiftActionRingHom hk C j r hL i₀ σ (L.val : L →+* Ω) ![a j₀] f = δ f := fun f =>
      (congrArg (fun φ => φ f) E).symm
    have lk : ∀ x : g, ‖δ x - x‖ ≤ r := fun x => by
      rw [← ER ⟨x, hgL x x.2⟩]; exact lkA (spec (preservesValuation_of_isIsometricPolydiscPoint hk σ gv).1 (preservesValuation_of_isIsometricPolydiscPoint hk σ gv).2).1 ⟨x, hgL x x.2⟩ x.2
    have hZ := mapMemSharpClosureOfPBasis p e₀ Ω g (adjoinTuple L a).toSubfield t₀ L hgM htr hF _ _ hpb
      (shiftActionRingHom hk C j r hL i₀ σ (L.val : L →+* Ω) ![a j₀]) r hr1 (fun x => by rw [ER]; exact lk x)
      (fun x => Metric.mem_closure_iff.2 fun ε hε => by
        obtain ⟨q, hq⟩ := (isUniformPolynomialLimit_and_isUniformlyGradedTrivial p hk C j r hL i₀ hR h0 hr hG hB hK σ x).1 (ε / 2) (half_pos hε)
        exact ⟨_, evM q, by rw [dist_eq_norm]; exact (hq _ _ gv).trans_lt (half_lt_self hε)⟩)
      (fun i => by rw [hτ σ _ _ gv]; exact NondegenerateZeros.mem_sharpClosure_of_mem (evM _))
    have hZ' : ∀ x : L, δ x ∈ NondegenerateZeros.sharpClosureSubfield g (adjoinTuple L a).toSubfield := fun x => ER x ▸ hZ x
    refine NondegenerateZeros.image_sharpClosure_subset_of_isTwist htr t₀ (fun b => δ (t₀.s b) - t₀.s b) (fun b => ⟨sub_mem (hZ' ⟨t₀.s b, hgL _ (t₀.s b).2⟩)
      (show _ ∈ NondegenerateZeros.sharpClosureSubfield g _ from NondegenerateZeros.mem_sharpClosure_of_mem (hgM (t₀.s b).2)), (lk _).trans_lt hr1⟩) δ.toRingEquiv hδ
      ⟨fun b => by simp, r, hr1, lk⟩ fun x hx => ?_
    have poly : ∀ F, δ (aevalTuple hM F) ∈ NondegenerateZeros.sharpClosureSubfield g (adjoinTuple L a).toSubfield := fun F => by
      rw [coe_aevalTuple]
      induction F using MvPolynomial.induction_on with
      | C y => simpa using hZ' y
      | add F G hF hG => rw [eval₂_add, map_add]; exact add_mem hF hG
      | mul_X F i hF =>
        rw [eval₂_mul, eval₂_X, map_mul, hδa]; exact mul_mem hF (show _ ∈ NondegenerateZeros.sharpClosureSubfield g _ from NondegenerateZeros.mem_sharpClosure_of_mem (mem_of_eq_adjoinTuple hM i))
    obtain ⟨F, G, -, e⟩ := exists_eq_aevalTuple_div hM ⟨x, hx⟩
    have e' : x = aevalTuple hM F / aevalTuple hM G := by simpa using congrArg Subtype.val e
    show δ x ∈ NondegenerateZeros.sharpClosureSubfield g _
    rw [e', map_div₀]; exact div_mem (poly F) (poly G)
  have mv : ∀ (b : Bool) a' Q Q', PreservesValuation (normValuation Ω) Q → IsTransportByAutomorphism γ a b a' Q Q' → ‖a' j₀‖ ≤ 1 ∧
      Q' = shiftAction C j r hL i₀ Q (if b then a' j₀ else -a' j₀) := by
    rintro b a' Q Q' hQ ⟨J, hJ, h1, h2, h3⟩
    have n1 : ‖a' j₀‖ ≤ 1 := by rw [← h2, hJ]; exact (ha1 j₀).le
    have eQ : (J : Ω →ₐ[k] Ω).comp L.val = Q := AlgHom.ext h1
    refine ⟨n1, ?_⟩
    cases b
    · have := (spec hval (hneg (ha1 j₀).le)).1.map C j r hL i₀ (J : Ω →ₐ[k] Ω) hJ
      rw [eQ, ← E2, show (J : Ω →ₐ[k] Ω) (-a j₀) = -a' j₀ by simp [h2]] at this
      exact uniq hQ (hneg n1) (by convert this using 1; exact AlgHom.ext h3) (spec hQ (hneg n1)).1
    · have := I1.map C j r hL i₀ (J : Ω →ₐ[k] Ω) hJ
      rw [eQ, show (J : Ω →ₐ[k] Ω) (a j₀) = a' j₀ from h2 j₀] at this
      exact uniq hQ n1 (by convert this using 1; exact AlgHom.ext h3) (spec hQ n1).1
  have addF : ∀ P s t, PreservesValuation (normValuation Ω) P → ‖s‖ ≤ 1 → ‖t‖ ≤ 1 →
      shiftAction C j r hL i₀ (shiftAction C j r hL i₀ P t) s = shiftAction C j r hL i₀ P (s + t) := fun P s t hP hs ht =>
    have hst : ‖s + t‖ ≤ 1 := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hs ht)
    uniq hP hst ((spec hP ht).1.comp C j r hL i₀ (spec (preservesValuation_of_sameGraded hP (spec hP ht).2) hs).1) (spec hP hst).1
  have zer : ∀ P, PreservesValuation (normValuation Ω) P → shiftAction C j r hL i₀ P 0 = P := fun P hP =>
    uniq hP (by simp) (spec hP (by simp)).1 (isTranslateByCoord_zero C j r hL i₀ P)
  refine ⟨{
      γ := γ, iso := hγ, map_tuple := γa
      hens_eq := ?_
      linked := ⟨r, hr1, fun x hx => lkA I1 ⟨x, hgL x hx⟩ hx⟩
      act := fun P s => shiftAction C j r hL i₀ P (s 0)
      acti := fun P s => shiftAction C j r hL i₀ P (-s 0)
      hf := by have h := @let1 1; simp only [Int.cast_one, one_mul] at h; exact @h
      hfi := by have h := @let1 (-1); simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul] at h; exact @h
      lk := ⟨r, hr1, fun P s hP hs f hf => ⟨lkA (spec hP (hs 0)).1 f hf, lkA (spec hP (hneg (hs 0))).1 f hf⟩⟩
      act_eq := fun b a' Q Q' hQ h => by rw [(mv b a' Q Q' hQ h).2]; cases b <;> rfl
      gr := fun P s hP hs => (spec hP (hs 0)).2
      gri := fun P s hP hs => (spec hP (hneg (hs 0))).2
      inv := fun P s hP hs => ⟨by rw [addF P _ _ hP (hneg (hs 0)) (hs 0), neg_add_cancel, zer P hP],
        by rw [addF P _ _ hP (hs 0) (hneg (hs 0)), add_neg_cancel, zer P hP]⟩
      add := fun P s t hP hs ht => addF P s t hP hs ht
      ne := ?_
      grp := fun a' a'' Q₁ Q₂ Q₃ h1 h2 h3 => ?_
      grTrivial := fun f hf h => ?_ }, γz, fun i => ?_⟩
  · unfold henselizationOver
    rw [inf_eq_left.2 hgM]
    refine (step γ 1 hγ γa (by simpa using E1)).antisymm fun x hx => ⟨γ.symm x, step γ.symm (-1) hγs
      (fun i => by rw [AlgEquiv.symm_apply_eq, γa]) (by simpa using E2) ⟨x, hx, rfl⟩, by simp⟩
  · rintro ⟨θ, hθ, h⟩
    refine hR.2.2.2 K.val (z i₀ * a j₀) Q₀ (fun _ => rfl) ⟨fun i => ?_, fun F d => ?_⟩ ⟨⟨β, hβ, s1⟩, s2⟩ ⟨θ, hθ, fun f => ?_⟩
    · rw [Subsingleton.elim i 0]; refine NNReal.eq ?_
      show ‖z i₀ * a j₀‖ = r
      rw [norm_mul, ha1, mul_one]; exact congrArg NNReal.toReal ((hG.1 i₀).trans h0)
    · let u : Fin (m + N) := Fin.castAdd N i₀
      let v : Fin (m + N) := Fin.natAdd m j₀
      have huv : u ≠ v := fun e => by have := congrArg Fin.val e; simp [u, v] at this; omega
      let D : (Fin 1 →₀ ℕ) → (Fin (m + N) →₀ ℕ) := fun d => Finsupp.single u (d 0) + Finsupp.single v (d 0)
      have hD : Function.Injective D := fun d d' e => by
        refine Finsupp.ext fun i => ?_
        rw [Subsingleton.elim i 0]; simpa [D, huv.symm, huv] using congrArg (fun x => x u) e
      have hpr : ∀ {M : Type u} [CommMonoid M] (y : Fin (m + N) → M) d, ∏ i, y i ^ D d i = (y u * y v) ^ d 0 := fun y d => by
        simp only [D, Finsupp.add_apply, pow_add, Finset.prod_mul_distrib, mul_pow]
        rw [Finset.prod_eq_single u (fun i _ hi => by simp [hi]) (by simp),
          Finset.prod_eq_single v (fun i _ hi => by simp [hi]) (by simp)]; simp
      have h2 := norm_coeff_mul_prod_pow_le_norm_eval₂ hGa (∑ d' ∈ F.support, monomial (D d') (F.coeff d')) (D d)
      have c1 : (∑ d' ∈ F.support, monomial (D d') (F.coeff d')).coeff (D d) = F.coeff d := by
        simp only [coeff_sum, coeff_monomial, hD.eq_iff, Finset.sum_ite_eq']
        split_ifs with hd
        · rfl
        · exact (notMem_support_iff.1 hd).symm
      have c2 : eval₂ (K.val : K →+* Ω) (Fin.append z a) (∑ d' ∈ F.support, monomial (D d') (F.coeff d')) =
          eval₂ (K.val : K →+* Ω) ![z i₀ * a j₀] F := by
        rw [eval₂_sum, eval₂_eq' _ _ F]
        refine Finset.sum_congr rfl fun d' _ => ?_
        rw [eval₂_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), hpr]; simp [u, v]
      have c3 : ∏ i, ((Fin.append rz 1 i : ℝ≥0) : ℝ) ^ D d i = (r : ℝ) ^ d 0 := by
        simp only [D, Finsupp.add_apply, pow_add, Finset.prod_mul_distrib]
        rw [Finset.prod_eq_single u (fun i _ hi => by simp [hi]) (by simp),
          Finset.prod_eq_single v (fun i _ hi => by simp [hi]) (by simp)]; simp [u, v, h0]
      rw [c1, c2, c3] at h2
      rw [← NNReal.coe_le_coe]; simpa [coe_normValuation] using h2
    · have := h (inclusion (le_of_eq_adjoinTuple hL) f)
      simp only [Matrix.cons_val_zero] at this
      rw [← E1] at this; rw [← γK]; exact this
  · obtain ⟨n1, rfl⟩ := mv true a' _ _ hval h1
    obtain ⟨n2, rfl⟩ := mv true a'' _ _ (preservesValuation_of_sameGraded hval (spec hval n1).2) h2
    obtain ⟨-, rfl⟩ := mv true _ _ _ hval h3
    simp only [if_true]
    rw [addF _ _ _ hval n2 n1]
    exact ⟨0, one_pos, fun f => by simp [add_comm]⟩
  · have := (spec hval (ha1 j₀).le).2 ⟨f, hf⟩ fun e => h (congrArg Subtype.val e)
    rw [← E1] at this; exact this
  · exact (γK (Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.coordInField C i)).trans (s2 i _ rfl)

end Desingularization.LogResolution.ThickLocalUniformization.TranslationFamilies

end TranslationFamilyExistence

end TranslationFamilyExistence

open IntermediateField Cardinal MvPolynomial
open scoped NNReal
universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.TranslationFamilies
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.AbsorbingWords

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω}

theorem isGaussTuple_mono {L : IntermediateField k Ω} (h : K ≤ L) {n : ℕ} {y : Fin n → Ω} {ry : Fin n → ℝ≥0}
    (hG : Desingularization.LogResolution.PushedBall.IsGaussTuple (normValuation Ω) L.val y ry) : Desingularization.LogResolution.PushedBall.IsGaussTuple (normValuation Ω) K.val y ry :=
  ⟨hG.1, fun F d => by
    have := hG.2 (F.map (inclusion h : K →+* L)) d
    rwa [coeff_map, eval₂_map] at this⟩

theorem isGaussTuple_append {n n' : ℕ} {y : Fin n → Ω} {ry : Fin n → ℝ≥0} {y' : Fin n' → Ω} {ry' : Fin n' → ℝ≥0}
    (h1 : Desingularization.LogResolution.PushedBall.IsGaussTuple (normValuation Ω) K.val y ry) (h2 : Desingularization.LogResolution.PushedBall.IsGaussTuple (normValuation Ω) (adjoinTuple K y).val y' ry') :
    Desingularization.LogResolution.PushedBall.IsGaussTuple (normValuation Ω) K.val (Fin.append y y') (Fin.append ry ry') := by
  classical
  refine ⟨fun i => Fin.addCases (fun i => by simpa using h1.1 i) (fun i => by simpa using h2.1 i) i, fun F D => ?_⟩
  have hL : adjoinTuple K y = adjoinTuple K y := rfl
  let l : (Fin (n + n') →₀ ℕ) → (Fin n →₀ ℕ) := fun d => Finsupp.equivFunOnFinite.symm fun i => d (Fin.castAdd n' i)
  let u : (Fin (n + n') →₀ ℕ) → (Fin n' →₀ ℕ) := fun d => Finsupp.equivFunOnFinite.symm fun i => d (Fin.natAdd n i)
  have inj : ∀ d, u d = u D → l d = l D → d = D := fun d e1 e2 => Finsupp.ext fun i =>
    Fin.addCases (fun i => congrArg (fun x => x i) e2) (fun i => congrArg (fun x => x i) e1) i
  let G : MvPolynomial (Fin n') (adjoinTuple K y) := ∑ d ∈ F.support, monomial (u d) (aevalTuple hL (monomial (l d) (F.coeff d)))
  let H : MvPolynomial (Fin n) K := ∑ d ∈ F.support, if u d = u D then monomial (l d) (F.coeff d) else 0
  have c1 : G.coeff (u D) = aevalTuple hL H := by
    simp only [G, H, coeff_sum, coeff_monomial, map_sum]
    exact Finset.sum_congr rfl fun d _ => by split_ifs <;> simp
  have c2 : H.coeff (l D) = F.coeff D := by
    simp only [H, coeff_sum]
    rw [Finset.sum_eq_single D]
    · simp
    · intro d _ hd
      split_ifs with h
      · rw [coeff_monomial, if_neg fun e => hd (inj d h e)]
      · rfl
    · intro hD; simp [notMem_support_iff.1 hD]
  have c3 : eval₂ ((adjoinTuple K y).val : adjoinTuple K y →+* Ω) y' G = eval₂ (K.val : K →+* Ω) (Fin.append y y') F := by
    rw [eval₂_sum, eval₂_eq' _ _ F]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [eval₂_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_add]
    have := coe_aevalTuple hL (monomial (l d) (F.coeff d))
    rw [eval₂_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)] at this
    rw [show ((adjoinTuple K y).val : adjoinTuple K y →+* Ω) (aevalTuple hL (monomial (l d) (F.coeff d))) = _ from this]
    simp [l, u, mul_assoc]
  have a1 := h1.2 H (l D)
  have a2 := h2.2 G (u D)
  rw [c2, ← coe_aevalTuple hL] at a1
  rw [c1, c3] at a2
  rw [Fin.prod_univ_add, ← mul_assoc]
  simp only [Fin.append_left, Fin.append_right]
  exact (mul_le_mul_left a1 _).trans a2

variable (p : ℕ) [Fact p.Prime] [CharP Ω p] (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) [PerfectField k]
  [CompleteSpace Ω]
include p hk

theorem exists_translationFamily {c : Cardinal.{u}} (hB : IsCardinalSaturated k Ω c) (g : Subfield Ω) (K₀ : IntermediateField k Ω) (hE : HasLocalMonomialization g (normValuation Ω) K₀)
    (hT : Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.IsThick (normValuation Ω) K₀) (C : ValuationChart (normValuation Ω) K₀) (hC : C.IsCenterOfFiniteType g) (j : Fin C.c) {jT : ℕ} (T : Fin jT → Ω) (rT : Fin jT → ℝ≥0)
    (hrT : ∀ i, 0 < rT i) (hGT : Desingularization.LogResolution.PushedBall.IsGaussTuple (normValuation Ω) K₀.val T rT) {N : ℕ} (a : Fin N → Ω) (j₀ : Fin N)
    (ha : Desingularization.LogResolution.PushedBall.IsGaussTuple (normValuation Ω) (adjoinTuple K₀ T).val a 1) (M : IntermediateField k Ω) (hM : adjoinTuple (adjoinTuple K₀ T) a ≤ M) (hMc : #M < c) :
    ∃ (u : Ω) (r : ℝ≥0), 0 < r ∧ r < 1 ∧ Desingularization.LogResolution.PushedBall.IsGaussTuple (normValuation Ω) M.val ![u] ![r] ∧ ∃ S : TranslationFamily g (adjoinTuple (adjoinTuple K₀ T) ![u]) a j₀,
      S.γ u = u ∧ (∀ i, S.γ (T i) = T i) ∧
      ∀ i, S.γ (C.coords i) = C.coords i + if i = Sum.inr (Sum.inl j) then u * a j₀ else 0 := by
  have hle : K₀ ≤ M := le_sup_left.trans (le_sup_left.trans hM)
  have hK : #K₀ < c := (mk_le_of_injective (inclusion_injective hle)).trans_lt hMc
  obtain ⟨r, hR⟩ := existsSeparatingRadius p hk c hB g K₀ hK hE hT C hC j
  obtain ⟨b, hb⟩ := hB.gauss M hMc 1 ![r] fun i => by rw [Subsingleton.elim i 0]; exact hR.1
  obtain ⟨u, rfl⟩ : ∃ u, b = ![u] := ⟨b 0, by funext i; rw [Subsingleton.elim i 0]; rfl⟩
  have app : ∀ {n n'} (y : Fin n → Ω) (y' : Fin n' → Ω), adjoinTuple (adjoinTuple K₀ y) y' = adjoinTuple K₀ (Fin.append y y') := fun y y' => by
    unfold adjoinTuple
    rw [sup_assoc, ← adjoin_union]
    congr 2
    ext x
    constructor
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨Fin.castAdd _ i, Fin.append_left _ _ i⟩
      · exact ⟨Fin.natAdd _ i, Fin.append_right _ _ i⟩
    · rintro ⟨i, rfl⟩
      exact Fin.addCases (fun i => Or.inl ⟨i, (Fin.append_left _ _ i).symm⟩) (fun i => Or.inr ⟨i, (Fin.append_right _ _ i).symm⟩) i
  have g1 := isGaussTuple_append (isGaussTuple_append hGT ha) (isGaussTuple_mono ((app T a) ▸ hM) hb)
  let e : Fin (jT + 1 + N) → Fin (jT + N + 1) := Fin.append
    (Fin.append (fun i => Fin.castAdd 1 (Fin.castAdd N i)) fun i => Fin.natAdd (jT + N) i)
    fun i => Fin.castAdd 1 (Fin.natAdd jT i)
  have he : Function.Injective e := by
    intro x y h
    have hv := congrArg Fin.val h
    refine Fin.ext ?_
    revert hv
    refine Fin.addCases (fun x => Fin.addCases (fun x => ?_) (fun x => ?_) x) (fun x => ?_) x <;>
      refine Fin.addCases (fun y => Fin.addCases (fun y => ?_) (fun y => ?_) y) (fun y => ?_) y <;>
      simp only [e, Fin.append_left, Fin.append_right, Fin.val_castAdd, Fin.val_natAdd] <;> omega
  have g2 := isGaussTuple_comp_injective g1 e he
  have x1 : Fin.append (Fin.append T a) ![u] ∘ e = Fin.append (Fin.append T ![u]) a := funext fun x =>
    Fin.addCases (fun x => Fin.addCases (fun x => by simp [e]) (fun x => by simp [e]) x) (fun x => by simp [e]) x
  have x2 : Fin.append (Fin.append rT 1) ![r] ∘ e = Fin.append (Fin.append rT ![r]) 1 := funext fun x =>
    Fin.addCases (fun x => Fin.addCases (fun x => by simp [e]) (fun x => by simp [e]) x) (fun x => by simp [e]) x
  rw [x1, x2] at g2
  obtain ⟨S, h1, h2⟩ := existsTranslationFamily p hk c hB g K₀ hK C hC j r hR _ (Fin.append T ![u]) (Fin.append rT ![r]) (Fin.natAdd jT 0)
    (by simp) (fun i => Fin.addCases (fun i => by simp [hrT]) (fun i => by simpa using hR.1) i) N a j₀ g2 _ (app T ![u])
  exact ⟨u, r, hR.1, hR.2.1, hb, S, by simpa using h1 (Fin.natAdd jT 0), fun i => by simpa using h1 (Fin.castAdd 1 i),
    by simpa using h2⟩

end Desingularization.LogResolution.ThickLocalUniformization.TranslationFamilies
