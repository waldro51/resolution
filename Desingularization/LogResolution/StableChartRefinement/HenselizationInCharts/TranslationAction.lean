module

public import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.TranslationAutomorphism
public import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.TransportedTaylorMap
public import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.ConjugateAction
public import Desingularization.LogResolution.ThickLocalUniformization.HenselFactorOfAction

@[expose] public section

section TransportedTranslationAutomorphism

section MappedCenter

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
namespace TransportedTaylorExpansion
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.FormalFlows.TranslationAutomorphism.ExpansionCoefficients
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} (Q : L →ₐ[k] Ω)

def axisRingComap (A : PowerSeriesFlow L) : Subalgebra k L := A.Sg.comap L.val

def mappedFlowSubalgebra (A : PowerSeriesFlow L) : Subalgebra k Ω := (axisRingComap A).map Q

theorem inv_mem_axisRing (A : PowerSeriesFlow L) {x : Ω} (hx : x ∈ A.Sg) (h1 : ‖x‖ = 1) : x⁻¹ ∈ A.Sg := by
  obtain ⟨κg, B, _, hS⟩ := A.Sg_aff
  have hx' : x ∈ centerLocalization (normValuation Ω) B := by rw [← hS]; exact hx
  obtain ⟨g, hg, h, hh, hh1, rfl⟩ := hx'
  have hg1 : normValuation Ω g = 1 := by
    have hx1 : ‖g / h‖ = 1 := h1
    rw [norm_div, normValuation_eq_one_iff.1 hh1, div_one] at hx1; exact normValuation_eq_one_iff.2 hx1
  have : (g / h)⁻¹ ∈ centerLocalization (normValuation Ω) B := ⟨h, hh, g, hg, hg1, by rw [inv_div]⟩
  rw [← hS] at this; exact this

theorem norm_apply_eq_one_of_mem_axisRing (A : PowerSeriesFlow L) (hQ : ∀ f' : L, (f' : Ω) ∈ A.Sg → ‖Q f'‖ ≤ 1) {h : L} (hS : (h : Ω) ∈ A.Sg)
    (h1 : ‖(h : Ω)‖ = 1) : ‖Q h‖ = 1 := by
  have hh0 : h ≠ 0 := by rintro rfl; simp at h1
  have hi : ((h⁻¹ : L) : Ω) ∈ A.Sg := by simpa using inv_mem_axisRing A hS h1
  have a1 := hQ h hS
  have a2 := hQ h⁻¹ hi
  rw [map_inv₀, norm_inv] at a2
  have hpos : 0 < ‖Q h‖ := norm_pos_iff.2 (by simpa using hh0)
  have : 1 ≤ ‖Q h‖ := by rwa [inv_le_one₀ hpos] at a2
  linarith

theorem centerSubalgebra_map_eq_mappedCenter (A : PowerSeriesFlow L) (hQ : ∀ f' : L, (f' : Ω) ∈ A.Sg → ‖Q f'‖ ≤ 1) (BL : Subalgebra k L)
    (hB : (A.Sg : Set Ω) = centerLocalization (normValuation Ω) (BL.map L.val)) : centerSubalgebra (normValuation Ω) (BL.map Q) = centerSubalgebra (normValuation Ω) (mappedFlowSubalgebra Q A) := by
  have hBS : BL ≤ axisRingComap A := fun x hx => by
    show (x : Ω) ∈ A.Sg
    have : (x : Ω) ∈ centerLocalization (normValuation Ω) (BL.map L.val) := ExpansionCoefficients.le_centerSubalgebra _ ⟨x, hx, rfl⟩
    rw [← hB] at this; exact this
  refine (centerSubalgebra_eq_of_le (Subalgebra.map_mono hBS) ?_).symm
  rintro _ ⟨s, hs, rfl⟩
  have hs' : (s : Ω) ∈ centerLocalization (normValuation Ω) (BL.map L.val) := by rw [← hB]; exact hs
  obtain ⟨_, ⟨g, hg, rfl⟩, _, ⟨h, hh, rfl⟩, h1, hsd⟩ := hs'
  have hsgh : s = g / h := Subtype.ext (by simpa using hsd)
  have hQh : ‖Q h‖ = 1 := norm_apply_eq_one_of_mem_axisRing Q A hQ (hBS hh) (normValuation_eq_one_iff.1 h1)
  exact ⟨Q g, ⟨g, hg, rfl⟩, Q h, ⟨h, hh, rfl⟩, normValuation_eq_one_iff.2 hQh, by rw [hsgh, map_div₀]; rfl⟩

theorem map_comap_val {B : Subalgebra k Ω} (hB : ∀ x ∈ B, x ∈ L) : (B.comap L.val).map L.val = B := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩; exact hy
  · intro hx; exact ⟨⟨x, hB x hx⟩, hx, rfl⟩

def mappedGround (κ : Subfield Ω) : Subfield Ω := (κ.comap (L.val : L →+* Ω)).map (Q : L →+* Ω)

theorem frobenius_finite_mappedGround {κ : Subfield Ω} (hκ : ∀ c ∈ κ, c ∈ L)
    (h : ∃ _ : ExpChar κ (ringExpChar Ω), (frobenius κ (ringExpChar Ω)).Finite) :
    ∃ _ : ExpChar (mappedGround Q κ) (ringExpChar Ω), (frobenius (mappedGround Q κ) (ringExpChar Ω)).Finite := by
  obtain ⟨_, hf⟩ := h
  let i : κ →+* L := (κ.subtype).codRestrict L.toSubring fun c => hκ c c.2
  let φ : κ →+* mappedGround Q κ := ((Q : L →+* Ω).comp i).codRestrict _ fun c => ⟨i c, c.2, rfl⟩
  have hφ : Function.Surjective φ := by
    rintro ⟨_, y, hy, rfl⟩; exact ⟨⟨y, hy⟩, rfl⟩
  have hE : ExpChar (mappedGround Q κ) (ringExpChar Ω) := expChar_of_injective_ringHom φ.injective _
  refine ⟨hE, RingHom.Finite.of_comp_finite (f := φ) ?_⟩
  have e : (frobenius (mappedGround Q κ) (ringExpChar Ω)).comp φ = φ.comp (frobenius κ (ringExpChar Ω)) := by
    ext1 x; simp [frobenius_def]
  rw [e]
  exact (RingHom.Finite.of_surjective φ hφ).comp hf

theorem isAffineModel_map (A : PowerSeriesFlow L) (hQ : ∀ f' : L, (f' : Ω) ∈ A.Sg → ‖Q f'‖ ≤ 1) {κ : Subfield Ω} {B : Subalgebra k Ω}
    (hB : IsAffineModel κ (normValuation Ω) L B) (hS : (A.Sg : Set Ω) = centerLocalization (normValuation Ω) B) :
    IsAffineModel (mappedGround Q κ) (normValuation Ω) Q.fieldRange ((B.comap L.val).map Q) := by
  classical
  have hBL : ∀ x ∈ B, x ∈ L := fun x hx => (hB.2.2 x).2 ⟨x, hx, 1, one_mem _, by simp⟩
  have hBSg : ∀ x ∈ B, x ∈ A.Sg := fun x hx => by
    have : x ∈ centerLocalization (normValuation Ω) B := ExpansionCoefficients.le_centerSubalgebra B hx
    rw [← hS] at this; exact this
  obtain ⟨S, hSe⟩ := hB.exists_finset_eq_adjoin_union
  have hSubsetB : ∀ x ∈ S, x ∈ B := fun x hx => hSe ▸ Algebra.subset_adjoin (Or.inr hx)
  refine ⟨⟨?_, frobenius_finite_mappedGround Q (fun c hc => hBL c (hB.ground_subset c hc)) hB.1.2.1,
    S.attach.image fun x => Q ⟨x.1, hBL _ (hSubsetB _ x.2)⟩, ?_⟩, ?_, fun f => ⟨?_, ?_⟩⟩
  · rintro _ ⟨y, hy, rfl⟩; exact ⟨y, hB.ground_subset _ hy, rfl⟩
  · let T : Set L := L.val ⁻¹' ((κ : Set Ω) ∪ ↑S)
    have hT : L.val '' T = (κ : Set Ω) ∪ ↑S := Set.image_preimage_eq_of_subset (by
      rintro x hx; exact ⟨⟨x, hBL x (hSe ▸ Algebra.subset_adjoin hx)⟩, rfl⟩)
    have h1 : B.comap L.val = Algebra.adjoin k T := by
      apply Subalgebra.map_injective (f := L.val) Subtype.val_injective
      rw [map_comap_val hBL, AlgHom.map_adjoin, hT, ← hSe]
    rw [h1, AlgHom.map_adjoin]
    congr 1
    ext z
    constructor
    · rintro ⟨y, hy | hy, rfl⟩
      · exact Or.inl ⟨y, hy, rfl⟩
      · exact Or.inr (Finset.mem_coe.2 (Finset.mem_image.2 ⟨⟨y, hy⟩, Finset.mem_attach _ _, rfl⟩))
    · rintro (⟨y, hy, rfl⟩ | hz)
      · exact ⟨y, Or.inl hy, rfl⟩
      · obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
        exact ⟨_, Or.inr x.2, rfl⟩
  · rintro _ ⟨y, hy, rfl⟩; exact normValuation_le_one_iff.2 (hQ y (hBSg _ hy))
  · rintro ⟨f, rfl⟩
    obtain ⟨g, hg, h, hh, hf⟩ := (hB.2.2 f).1 f.2
    refine ⟨Q ⟨g, hBL g hg⟩, ⟨⟨g, hBL g hg⟩, hg, rfl⟩, Q ⟨h, hBL h hh⟩, ⟨⟨h, hBL h hh⟩, hh, rfl⟩, ?_⟩
    have hfe : f = ⟨g, hBL g hg⟩ / ⟨h, hBL h hh⟩ := Subtype.ext (by rw [hf]; rfl)
    rw [hfe]; exact map_div₀ Q _ _
  · rintro ⟨_, ⟨g, -, rfl⟩, _, ⟨h, -, rfl⟩, rfl⟩
    exact ⟨g / h, map_div₀ Q _ _⟩

theorem coe_centerSubalgebra_mappedCenter_eq_centerLocalization (A : PowerSeriesFlow L) (hQ : ∀ f' : L, (f' : Ω) ∈ A.Sg → ‖Q f'‖ ≤ 1) {κ : Subfield Ω} {B : Subalgebra k Ω}
    (hB : IsAffineModel κ (normValuation Ω) L B) (hS : (A.Sg : Set Ω) = centerLocalization (normValuation Ω) B) :
    ((centerSubalgebra (normValuation Ω) (mappedFlowSubalgebra Q A) : Subalgebra k Ω) : Set Ω) = centerLocalization (normValuation Ω) ((B.comap L.val).map Q) := by
  have hBL : ∀ x ∈ B, x ∈ L := fun x hx => (hB.2.2 x).2 ⟨x, hx, 1, one_mem _, by simp⟩
  rw [← centerSubalgebra_map_eq_mappedCenter Q A hQ (B.comap L.val) (by rw [map_comap_val hBL]; exact hS)]; rfl

theorem expansionCoeff_mem_centerSubalgebra_mappedCenter (A : PowerSeriesFlow L) (y : Q.fieldRange) (hy : (y : Ω) ∈ mappedFlowSubalgebra Q A) (e : ℕ) :
    expansionCoeff (transportedTaylor Q A.τ) e y ∈ centerSubalgebra (normValuation Ω) (mappedFlowSubalgebra Q A) := by
  obtain ⟨s, hs, hsy⟩ := hy
  have : y = equivFieldRange Q s := Subtype.ext hsy.symm
  rw [this, expansionCoeff_transportedTaylor]
  exact ExpansionCoefficients.le_centerSubalgebra _ ⟨_, A.Sg_co s e hs, rfl⟩

theorem mappedCenter_subset_fieldRange (A : PowerSeriesFlow L) : (mappedFlowSubalgebra Q A : Set Ω) ⊆ Q.fieldRange := by
  rintro _ ⟨y, _, rfl⟩; exact ⟨y, rfl⟩

end TransportedTaylorExpansion
end Desingularization.LogResolution.FormalFlows.TranslationAutomorphism

end MappedCenter

section TransportedTranslation

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
namespace TransportedTaylorExpansion
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.FormalFlows.TranslationAutomorphism.ExpansionCoefficients
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} (Q : L →ₐ[k] Ω)

theorem existsUnique_eq_sum_coords_pow_mul_pow (A : PowerSeriesFlow L) (f : Q.fieldRange) : ∃! c : (Fin A.D → Fin (ringExpChar Ω)) → Q.fieldRange,
    f = ∑ I, (∏ i, equivFieldRange Q (A.tt i) ^ (I i : ℕ)) * c I ^ ringExpChar Ω := by
  obtain ⟨c, hc, hu⟩ := A.pb ((equivFieldRange Q).symm f)
  refine ⟨fun I => equivFieldRange Q (c I), ?_, fun c' hc' => ?_⟩
  · have := congrArg (equivFieldRange Q) hc
    simpa using this
  · have := hu (fun I => (equivFieldRange Q).symm (c' I)) (by
      have := congrArg (equivFieldRange Q).symm hc'
      simpa using this)
    funext I
    rw [← this]; simp

theorem pSpansWithin_mappedCenter (A : PowerSeriesFlow L) : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PSpansWithin (ringExpChar Ω) ((mappedFlowSubalgebra Q A : Subalgebra k Ω) : Set Ω)
    (fun i => ((equivFieldRange Q (A.tt i) : Q.fieldRange) : Ω)) := by
  rintro _ ⟨s, hs, rfl⟩
  obtain ⟨c, hc, h⟩ := A.span s hs
  refine ⟨fun I => Q (c I), fun I => ⟨c I, hc I, rfl⟩, ?_⟩
  have := congrArg Q h
  simp only [map_sum, map_mul, map_prod, map_pow] at this
  exact this

variable [Fact (ringExpChar Ω).Prime]

noncomputable def transportedTranslation (A : PowerSeriesFlow L) (hQ : ∀ f' : L, (f' : Ω) ∈ A.Sg → ‖Q f'‖ ≤ 1) (hlaw : ‖Q A.lawc‖ ≤ 1) :
    PowerSeriesFlow Q.fieldRange where
  τ := transportedTaylor Q A.τ
  τ0 := constantCoeff_transportedTaylor Q A.τ A.τ0
  cap := A.cap
  cap_pos := A.cap_pos
  cap_lt := A.cap_lt
  Sg := centerSubalgebra (normValuation Ω) (mappedFlowSubalgebra Q A)
  Sg_aff := by
    obtain ⟨κg, B, hB, hS⟩ := A.Sg_aff
    exact ⟨_, _, isAffineModel_map Q A hQ hB hS, coe_centerSubalgebra_mappedCenter_eq_centerLocalization Q A hQ hB hS⟩
  Sg_co := fun f e hf => expansionCoeff_mem_centerSubalgebra _ (constantCoeff_transportedTaylor Q A.τ A.τ0) (mappedFlowSubalgebra Q A) (mappedCenter_subset_fieldRange Q A)
    (fun y hy e => expansionCoeff_mem_centerSubalgebra_mappedCenter Q A y hy e) f hf e
  D := A.D
  tt := fun i => equivFieldRange Q (A.tt i)
  tt_mem := fun i => ExpansionCoefficients.le_centerSubalgebra _ ⟨A.tt i, A.tt_mem i, rfl⟩
  pb := existsUnique_eq_sum_coords_pow_mul_pow Q A
  span := exists_eq_sum_pow_of_pSpansWithin (centerSubalgebra_subset (mappedCenter_subset_fieldRange Q A)) _ (pSpansWithin_centerSubalgebra (pSpansWithin_mappedCenter Q A))
  poly := fun i => by
    obtain ⟨d, hd⟩ := A.poly i
    refine ⟨d, fun e he => ?_⟩
    rw [expansionCoeff_transportedTaylor]
    have : PowerSeries.coeff e (A.τ (A.tt i)) = 0 := Subtype.val_injective (hd e he)
    rw [this, map_zero]
  lawc := equivFieldRange Q A.lawc
  law_le := hlaw
  map_lawConst_eq_C := by rw [transportedTaylor_equivFieldRange, A.map_lawConst_eq_C, PowerSeries.map_C]; rfl
  law := expansionCoeff_coeff_transportedTaylor_eq_sum Q A

end TransportedTaylorExpansion
end Desingularization.LogResolution.FormalFlows.TranslationAutomorphism

end TransportedTranslation

section AutomorphismSeries

open IntermediateField Filter Topology
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
namespace TransportedTaylorExpansion
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.FormalFlows.TranslationAutomorphism.ExpansionCoefficients
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} (Q : L →ₐ[k] Ω)

theorem hasSum_aut_of_mem_axisRing [CompleteSpace Ω] (A : PowerSeriesFlow L) (hQ : ∀ f' : L, (f' : Ω) ∈ A.Sg → ‖Q f'‖ ≤ 1)
    {N : ℕ} {a : Fin N → Ω} {z' : L} {j : Fin N} {Φ : IsometricAutFixing L a} {S : Subalgebra k Ω} {π : S →ₐ[k] Ω}
    (hΦ : IsTranslationAutomorphism A z' j Φ) (hSgS : (A.Sg : Set Ω) ⊆ S) (hz'S : (z' : Ω) ∈ S) (hz' : ‖(z' : Ω)‖ < 1)
    (haS : ∀ i, a i ∈ S)
    (htail : ∀ (f : L) (E : ℕ), (f : Ω) ∈ A.Sg →
      (Φ.g f - ∑ e ∈ Finset.range E, A.coeff e f * ((z' : Ω) * a j) ^ e) / (z' : Ω) ^ E ∈ S)
    (hπ1 : ∀ s : S, ‖π s‖ ≤ 1) (hπc : ∀ s : S, ‖(s : Ω)‖ < 1 → ‖π s‖ < 1)
    (hπa : ∀ i (s : S), (s : Ω) = a i → π s = a i) (hπQ : ∀ (f : L) (s : S), (f : Ω) = s → π s = Q f)
    (f : L) (hf : (f : Ω) ∈ A.Sg) (sS : S) (hsS : (sS : Ω) = Φ.g f) :
    HasSum (fun e => Q (PowerSeries.coeff e (A.τ f)) * (Q z' * a j) ^ e) (π sS) := by
  set zS : S := ⟨z', hz'S⟩
  set aS : S := ⟨a j, haS j⟩
  have hπz : π zS = Q z' := hπQ z' zS rfl
  have hπaj : π aS = a j := hπa j aS rfl
  have hQz : ‖Q z'‖ < 1 := by rw [← hπz]; exact hπc zS hz'
  have haj : ‖a j‖ ≤ 1 := by rw [← hπaj]; exact hπ1 aS
  have hY : ‖Q z' * a j‖ ≤ ‖Q z'‖ := by
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) haj
  have hY1 : ‖Q z' * a j‖ < 1 := hY.trans_lt hQz
  have hc : ∀ e, ‖Q (PowerSeries.coeff e (A.τ f))‖ ≤ 1 := fun e => hQ _ (A.Sg_co f e hf)
  have hsum := summable_norm_mul_pow_of_norm_le_one hY1 hc
  rw [hasSum_iff_tendsto_nat_of_summable_norm hsum]
  let cS : ℕ → S := fun e => ⟨A.coeff e f, hSgS (A.Sg_co f e hf)⟩
  have hπc' : ∀ e, π (cS e) = Q (PowerSeries.coeff e (A.τ f)) := fun e => hπQ _ (cS e) rfl
  let P : ℕ → S := fun E => ∑ e ∈ Finset.range E, cS e * (zS * aS) ^ e
  have hPΩ : ∀ E, (P E : Ω) = ∑ e ∈ Finset.range E, A.coeff e f * ((z' : Ω) * a j) ^ e := by
    intro E; simp [P, cS, zS, aS]
  have hPπ : ∀ E, π (P E) = ∑ e ∈ Finset.range E, Q (PowerSeries.coeff e (A.τ f)) * (Q z' * a j) ^ e := by
    intro E; simp only [P, map_sum, map_mul, map_pow, hπc', hπz, hπaj]
  by_cases hz0 : (z' : Ω) = 0
  · have hz0' : z' = 0 := Subtype.val_injective hz0
    have hv : Φ.g f = f := by
      have h := hΦ.1 f hf
      rw [hz0, zero_mul] at h
      have h2 : HasSum (fun e : ℕ => A.coeff e f * (0 : Ω) ^ e) (f : Ω) := by
        convert hasSum_ite_zero_mul_pow (f : Ω) 0 using 1
        funext e; rcases e with _ | e
        · simp [PowerSeriesFlow.coeff, expansionCoeff_zero _ A.τ0]
        · simp
      exact h.unique h2
    have hs : π sS = Q f := hπQ f sS (by rw [hsS, hv])
    rw [hs]
    refine tendsto_atTop_of_eventually_const (i₀ := 1) fun E hE => ?_
    rw [hz0', map_zero, zero_mul]
    obtain ⟨n, rfl⟩ : ∃ n, E = n + 1 := ⟨E - 1, by omega⟩
    rw [Finset.sum_range_succ']
    simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, A.τ0]
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun E => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hQz)
    set tS : S := ⟨_, htail f E hf⟩
    have hdec : sS - P E = zS ^ E * tS := by
      apply Subtype.val_injective
      simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, Subalgebra.coe_pow, tS, hsS, hPΩ, zS]
      field_simp
    rw [norm_sub_rev, ← hPπ, ← map_sub, hdec, map_mul, map_pow, hπz, norm_mul, norm_pow]
    exact mul_le_of_le_one_right (by positivity) (hπ1 tS)

end TransportedTaylorExpansion
end Desingularization.LogResolution.FormalFlows.TranslationAutomorphism

end AutomorphismSeries

section TransportedTranslationAutomorphism

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
namespace TransportedTaylorExpansion
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.FormalFlows.TranslationAutomorphism.ExpansionCoefficients
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Fact (ringExpChar Ω).Prime]
variable {L : IntermediateField k Ω} (Q : L →ₐ[k] Ω)

theorem isTranslationAutomorphism_transportedTranslation [CompleteSpace Ω] (A : PowerSeriesFlow L) (hQ : ∀ f' : L, (f' : Ω) ∈ A.Sg → ‖Q f'‖ ≤ 1)
    (hlaw : ‖Q A.lawc‖ ≤ 1)
    {N : ℕ} {a : Fin N → Ω} {z' : L} {j : Fin N} {Φ : IsometricAutFixing L a} {Φ₁ : IsometricAutFixing Q.fieldRange a}
    {S : Subalgebra k Ω} {π : S →ₐ[k] Ω}
    (hΦ : IsTranslationAutomorphism A z' j Φ) (hSgS : (A.Sg : Set Ω) ⊆ S) (hΦS : ∀ f : L, (f : Ω) ∈ A.Sg → Φ.g f ∈ S)
    (hz'S : (z' : Ω) ∈ S) (hz' : ‖(z' : Ω)‖ < 1) (haS : ∀ i, a i ∈ S)
    (htail : ∀ (f : L) (E : ℕ), (f : Ω) ∈ A.Sg →
      (Φ.g f - ∑ e ∈ Finset.range E, A.coeff e f * ((z' : Ω) * a j) ^ e) / (z' : Ω) ^ E ∈ S)
    (hπ1 : ∀ s : S, ‖π s‖ ≤ 1) (hπc : ∀ s : S, ‖(s : Ω)‖ < 1 → ‖π s‖ < 1)
    (hπa : ∀ i (s : S), (s : Ω) = a i → π s = a i) (hπQ : ∀ (f : L) (s : S), (f : Ω) = s → π s = Q f)
    (hΦ₁ : ∀ (f : L) (s : S), (f : Ω) ∈ A.Sg → (s : Ω) = Φ.g f → Φ₁.g (Q f) = π s)
    (hfix : ∀ f : Q.fieldRange, (f : Ω) = Q z' → Φ₁.g f = f) :
    IsTranslationAutomorphism (transportedTranslation Q A hQ hlaw) (Q z') j Φ₁ := by
  set T := transportedTaylor Q A.τ with hT
  set Y := Q z' * a j with hYdef
  have hY : ‖Y‖ < 1 := by
    set zS : S := ⟨z', hz'S⟩
    set aS : S := ⟨a j, haS j⟩
    have hπz : π zS = Q z' := hπQ z' zS rfl
    have hπaj : π aS = a j := hπa j aS rfl
    have hQz : ‖Q z'‖ < 1 := by rw [← hπz]; exact hπc zS hz'
    have haj : ‖a j‖ ≤ 1 := by rw [← hπaj]; exact hπ1 aS
    rw [hYdef, norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) haj).trans_lt hQz
  have hQSn : ∀ x ∈ mappedFlowSubalgebra Q A, ‖x‖ ≤ 1 := by rintro _ ⟨s, hs, rfl⟩; exact hQ s hs
  have hbd : ∀ x : Q.fieldRange, (x : Ω) ∈ centerSubalgebra (normValuation Ω) (mappedFlowSubalgebra Q A) → ∀ e, ‖expansionCoeff T e x‖ ≤ 1 := fun x hx e =>
    norm_le_one_of_mem_centerSubalgebra hQSn ((transportedTranslation Q A hQ hlaw).Sg_co x e hx)
  have hgen : ∀ s : L, s ∈ axisRingComap A → HasSum (fun e => expansionCoeff T e (equivFieldRange Q s) * Y ^ e) (Φ₁.g (Q s)) := by
    intro s hs
    have h := hasSum_aut_of_mem_axisRing Q A hQ hΦ hSgS hz'S hz' haS htail hπ1 hπc hπa hπQ s hs ⟨Φ.g s, hΦS s hs⟩ rfl
    rw [hΦ₁ s ⟨Φ.g s, hΦS s hs⟩ hs rfl]
    simpa only [hT, expansionCoeff_transportedTaylor] using h
  refine ⟨fun f' hf' => ?_, fun f hf => ?_⟩
  · obtain ⟨_, ⟨g0, hg0, rfl⟩, _, ⟨h0, hh0, rfl⟩, h1, hfe⟩ := hf'
    have hQh : ‖Q h0‖ = 1 := normValuation_eq_one_iff.1 h1
    set gE := equivFieldRange Q g0
    set hE := equivFieldRange Q h0
    have hE0 : hE ≠ 0 := by
      intro h'; have := congrArg Subtype.val h'; simp [hE] at this; rw [this, map_zero, norm_zero] at hQh; exact zero_ne_one hQh
    have hfx : f' = gE * hE⁻¹ := Subtype.ext (by simp [gE, hE, hfe, div_eq_mul_inv])
    have hgm : ((gE : Q.fieldRange) : Ω) ∈ centerSubalgebra (normValuation Ω) (mappedFlowSubalgebra Q A) := ExpansionCoefficients.le_centerSubalgebra _ ⟨g0, hg0, rfl⟩
    have hhm : ((hE : Q.fieldRange) : Ω) ∈ centerSubalgebra (normValuation Ω) (mappedFlowSubalgebra Q A) := ExpansionCoefficients.le_centerSubalgebra _ ⟨h0, hh0, rfl⟩
    have him : ((hE⁻¹ : Q.fieldRange) : Ω) ∈ centerSubalgebra (normValuation Ω) (mappedFlowSubalgebra Q A) := by
      simpa [hE] using ExpansionCoefficients.inv_mem_centerSubalgebra (X := mappedFlowSubalgebra Q A) ⟨h0, hh0, rfl⟩ h1
    have hsi := hasSum_expansionCoeff_inv T hY hE0 (hbd _ hhm) (hbd _ him) (hgen h0 hh0)
    have hsf := hasSum_expansionCoeff_mul T hY (hbd _ hgm) (hbd _ him) (hgen g0 hg0) hsi
    rw [hfx]
    change HasSum (fun e => expansionCoeff T e (gE * hE⁻¹) * Y ^ e) (Φ₁.g ((gE : Ω) * ((hE⁻¹ : Q.fieldRange) : Ω)))
    rw [map_mul]
    have : ((hE⁻¹ : Q.fieldRange) : Ω) = (Q h0)⁻¹ := by simp [hE]
    rw [this, map_inv₀]
    exact hsf
  · have hfz : f = equivFieldRange Q z' := Subtype.ext (by rw [hf]; rfl)
    obtain ⟨hτ, _⟩ := hΦ.2 z' rfl
    refine ⟨?_, ?_⟩
    · rw [hfz]
      change transportedTaylor Q A.τ (equivFieldRange Q z') = _
      rw [transportedTaylor_equivFieldRange, hτ, PowerSeries.map_C]; rfl
    · have := hfix f hf
      rw [hf] at this; exact this

end TransportedTaylorExpansion
end Desingularization.LogResolution.FormalFlows.TranslationAutomorphism

end TransportedTranslationAutomorphism

end TransportedTranslationAutomorphism

open IntermediateField Filter Topology
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts Desingularization.LogResolution.ThickLocalUniformization
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem exists_isGaussPoint_fin_one {c : Cardinal.{u}} (hBig : IsCardinalSaturated k Ω c) {L : IntermediateField k Ω}
    (hL : max (Cardinal.mk L) Cardinal.aleph0 < c) (r : ℝ≥0) (hr : 0 < r) :
    ∃ b : Fin 1 → Ω, IsGaussPoint (normValuation Ω) L.val b (fun _ => r) :=
  hBig.gaussS L ((le_max_left _ _).trans_lt hL) 1 _ fun _ => hr

open Desingularization.LogResolution.FormalFlows.TranslationAutomorphism.BoundedCoefficients in
theorem radius_spec_of_isLocalRingOfFiniteType [Desingularization.PerfectBaseField k] [CompleteSpace Ω] (p : ℕ) [Fact p.Prime] [CharP Ω p]
    (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) {c : Cardinal.{u}} (hBig : IsCardinalSaturated k Ω c) (L : IntermediateField k Ω)
    (hL : max (Cardinal.mk L) Cardinal.aleph0 < c) (κ : Subfield Ω) (A : PowerSeriesFlow L) (hA : A.IsLocalRingOfFiniteType κ) :
    A.IsNormNonincreasingOnDisc A.radius ∧ (Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.IsThick (normValuation Ω) L → HasLocalMonomialization κ (normValuation Ω) L → 0 < A.radius) ∧
    (0 < A.radius → ∀ g : ℝ≥0, 1 < g → ∃ S : Finset L, ∀ (Q : L →ₐ[k] Ω) (L' : IntermediateField k Ω) (hQ : Q.fieldRange = L')
      (A' : PowerSeriesFlow L'), A.IsTransport Q hQ A' → (∀ f ∈ S, ‖Q f‖ = ‖(f : Ω)‖) → A'.radius < A.radius * g) ∧
    (A.IsTightAt A.radius → ∃ S : Finset L, ∀ (Q : L →ₐ[k] Ω) (L' : IntermediateField k Ω) (hQ : Q.fieldRange = L')
      (A' : PowerSeriesFlow L'), A.IsTransport Q hQ A' → (∀ f ∈ S, ‖Q f‖ = ‖(f : Ω)‖) → A'.radius ≤ A.radius) ∧
    (HasLocalMonomialization κ (normValuation Ω) L → (∀ C : ValuationChart (normValuation Ω) L, C.IsCenterOfFiniteType κ → C.infLogJacobianNorm = 1) → A.IsTightAt A.radius ∨ A.radius = A.cap) ∧
    ∀ (N : ℕ) (a : Fin N → Ω) (z : Ω) (j : Fin N), IsGaussPoint (normValuation Ω) L.val a 1 →
      (∃ f : L, (f : Ω) = z ∧ A.τ f = PowerSeries.C f) → ‖z‖₊ ≤ A.radius →
      ∃ Φ : IsometricAutFixing L a, Φ.PreservesSharpClosure κ ∧ IsTranslationAutomorphism A z j Φ ∧ Φ.RespectsLaw ∧ (¬ A.IsTightAt ‖z‖₊ → Φ.IsTrivialOnGraded) := by
  refine ⟨isNormNonincreasingOnDisc_radius A, fun hF hE => radius_pos p hk A hA (exists_isGaussPoint_fin_one hBig hL) hF hE, fun hth g hg => exists_finset_radius_lt_mul_of_norm_eq A hth g hg, exists_finset_radius_le_self_of_norm_eq A,
    fun hE h1 => isTightAt_radius_or_radius_eq_radiusCap p hk A hA (exists_isGaussPoint_fin_one hBig hL) h1 hE, ?_⟩
  rintro N a _ j hG ⟨z', rfl, hzfix⟩ hz
  exact exists_isometricAutFixing_isTranslationAutomorphism p hk hBig hL A hA hG z' j hz hzfix

theorem exists_isExtension_adjoinFamily [CompleteSpace Ω] (p : ℕ) [Fact p.Prime] [CharP Ω p] (L : IntermediateField k Ω) (A : PowerSeriesFlow L)
    (m : ℕ) (b : Fin m → Ω) (r : Fin m → ℝ≥0) (hr : ∀ i, 0 < r i ∧ r i ≤ 1) (hG : IsGaussPoint (normValuation Ω) L.val b r) :
    ∃ A' : PowerSeriesFlow (adjoinFamily L b), A.IsExtension le_sup_left (Set.range b) A' ∧ A'.radius = A.radius ∧ ((A'.lawc : Ω) = A.lawc) ∧
      (A'.Sg : Set Ω) = centerSubalgebra (normValuation Ω) (A.Sg ⊔ Algebra.adjoin k (Set.range b)) ∧
      (∀ t, A.IsNormNonincreasingOnDisc t → (A'.IsTightAt t ↔ A.IsTightAt t)) ∧
      (∀ (N : ℕ) (a : Fin N → Ω) (z : Ω) (j : Fin N) (Φ : IsometricAutFixing L a) (Φ' : IsometricAutFixing (adjoinFamily L b) a),
        IsGaussPoint (normValuation Ω) (adjoinFamily L b).val a 1 → IsTranslationAutomorphism A z j Φ → (∃ f : L, (f : Ω) = z) → ‖z‖ < 1 →
        (∀ f ∈ L, Φ'.g f = Φ.g f) → (∀ i, Φ'.g (b i) = b i) → IsTranslationAutomorphism A' z j Φ') ∧
      ∀ κ, A.IsLocalRingOfFiniteType κ → A'.IsLocalRingOfFiniteType κ := by
  haveI := ExpansionCoefficients.fact_ringExpChar_prime (Ω := Ω) p
  have hr0 : ∀ i, 0 < r i := fun i => (hr i).1
  have hr1 : ∀ i, r i ≤ 1 := fun i => (hr i).2
  refine ⟨ExpansionCoefficients.extendedTranslation A hr0 hG hr1, ⟨rfl, fun f e => ExpansionCoefficients.expansionCoeff_extendedTaylorAlgHom_inclusion A hr0 hG e f, fun f hf => ?_⟩,
    ExpansionCoefficients.extendedTranslation_radius A hr0 hG hr1, rfl, rfl, fun t ht => ExpansionCoefficients.extendedTranslation_isTightAt_iff A hr0 hG hr1 t ht,
    fun N a z j Φ Φ' ha hΦ hzL hz hΦΦ hb => ExpansionCoefficients.isTranslationAutomorphism_extendedTranslation A hr0 hG hr1 ha hΦ hzL hz hΦΦ hb,
    fun κ h => ExpansionCoefficients.exists_isAffineModel_supAdjoinFamily A hG hr1 h⟩
  obtain ⟨i, hi⟩ := hf
  have : f = ExpansionCoefficients.familyElem b i := Subtype.ext hi.symm
  rw [this]
  exact ExpansionCoefficients.extendedTaylorAlgHom_familyElem A hr0 hG i

theorem exists_isTransport_fieldRange [CompleteSpace Ω] (p : ℕ) [Fact p.Prime] [CharP Ω p] (L : IntermediateField k Ω) (A : PowerSeriesFlow L)
    (Q : L →ₐ[k] Ω) (hQ : ∀ f' : L, (f' : Ω) ∈ A.Sg → ‖Q f'‖ ≤ 1) (hlaw : ‖Q A.lawc‖ ≤ 1) :
    ∃ A' : PowerSeriesFlow Q.fieldRange, A.IsTransport Q rfl A' ∧
      (∀ (κ : Subfield Ω) (B : Subalgebra k Ω), IsAffineModel κ (normValuation Ω) L B → (A.Sg : Set Ω) = centerLocalization (normValuation Ω) B →
        (A'.Sg : Set Ω) = centerLocalization (normValuation Ω) ((B.comap L.val).map Q) ∧
          IsAffineModel (TransportedTaylorExpansion.mappedGround Q κ) (normValuation Ω) Q.fieldRange ((B.comap L.val).map Q)) ∧
      (∀ (N : ℕ) (a : Fin N → Ω) (z' : L) (j : Fin N) (Φ : IsometricAutFixing L a) (Φ₁ : IsometricAutFixing Q.fieldRange a) (S : Subalgebra k Ω)
        (π : S →ₐ[k] Ω), IsTranslationAutomorphism A z' j Φ → (A.Sg : Set Ω) ⊆ S → (∀ f : L, (f : Ω) ∈ A.Sg → Φ.g f ∈ S) → (z' : Ω) ∈ S →
        ‖(z' : Ω)‖ < 1 → (∀ i, a i ∈ S) → (∀ (f : L) (E : ℕ), (f : Ω) ∈ A.Sg →
          (Φ.g f - ∑ e ∈ Finset.range E, A.coeff e f * ((z' : Ω) * a j) ^ e) / (z' : Ω) ^ E ∈ S) →
        (∀ s : S, ‖π s‖ ≤ 1) → (∀ s : S, ‖(s : Ω)‖ < 1 → ‖π s‖ < 1) → (∀ i (s : S), (s : Ω) = a i → π s = a i) →
        (∀ (f : L) (s : S), (f : Ω) = s → π s = Q f) →
        (∀ (f : L) (s : S), (f : Ω) ∈ A.Sg → (s : Ω) = Φ.g f → Φ₁.g (Q f) = π s) →
        (∀ f : Q.fieldRange, (f : Ω) = Q z' → Φ₁.g f = f) → IsTranslationAutomorphism A' (Q z') j Φ₁) ∧
      ∀ κ, A.IsLocalRingOfFiniteType κ → A'.IsLocalRingOfFiniteType (TransportedTaylorExpansion.mappedGround Q κ) := by
  haveI := ExpansionCoefficients.fact_ringExpChar_prime (Ω := Ω) p
  refine ⟨TransportedTaylorExpansion.transportedTranslation Q A hQ hlaw, ⟨rfl, fun f f' e hf' => ?_⟩,
    fun κ B hB hS => ⟨TransportedTaylorExpansion.coe_centerSubalgebra_mappedCenter_eq_centerLocalization Q A hQ hB hS, TransportedTaylorExpansion.isAffineModel_map Q A hQ hB hS⟩,
    fun N a z' j Φ Φ₁ S π hΦ hSgS hΦS hz'S hz' haS htail hπ1 hπc hπa hπQ hΦ₁ hfix =>
      TransportedTaylorExpansion.isTranslationAutomorphism_transportedTranslation Q A hQ hlaw hΦ hSgS hΦS hz'S hz' haS htail hπ1 hπc hπa hπQ hΦ₁ hfix,
    fun κ ⟨B, hB, hS⟩ => ⟨_, TransportedTaylorExpansion.isAffineModel_map Q A hQ hB hS, TransportedTaylorExpansion.coe_centerSubalgebra_mappedCenter_eq_centerLocalization Q A hQ hB hS⟩⟩
  have : f' = TransportedTaylorExpansion.equivFieldRange Q f := Subtype.ext hf'
  rw [this]
  exact TransportedTaylorExpansion.expansionCoeff_transportedTaylor Q A.τ e f

def algHomOfRingHom (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) {L : IntermediateField k Ω}
    (P : L →+* Ω) : L →ₐ[k] Ω :=
  { P with
    commutes' := fun c => by
      obtain ⟨y, hy, hyc⟩ := (bot_le : (⊥ : Subfield Ω) ≤
        (RingHom.eqLocusField P (L.val : L →+* Ω)).map (L.val : L →+* Ω)) (hk c)
      have : algebraMap k L c = y := Subtype.ext hyc.symm
      show P (algebraMap k L c) = _
      rw [this]; exact (show P y = (L.val : L →+* Ω) y from hy).trans hyc }

noncomputable def finOneFinsuppEquiv : (Fin 1 →₀ ℕ) ≃ ℕ where
  toFun d := d 0
  invFun n := Finsupp.single 0 n
  left_inv d := by ext; simp
  right_inv n := by simp

open Desingularization.LogResolution.FormalFlows.TranslationAutomorphism.SpecializationExtension in
theorem exists_action_hasSum_of_isTranslationAutomorphism [CompleteSpace Ω] (p : ℕ) [Fact p.Prime] [CharP Ω p] (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω))
    {c : Cardinal.{u}} (hBig : IsCardinalSaturated k Ω c) (L : IntermediateField k Ω) (hL : max (Cardinal.mk L) Cardinal.aleph0 < c)
    (hnt0 : ∃ x : L, x ≠ 0 ∧ ‖(x : Ω)‖ < 1) (κ : Subfield Ω) (A : PowerSeriesFlow L) (hA : A.IsLocalRingOfFiniteType κ)
    [Algebra κ (Desingularization.restrict (normValuation Ω) L).integer]
    (hκV : ∀ c : κ, (((algebraMap κ (Desingularization.restrict (normValuation Ω) L).integer c : (Desingularization.restrict (normValuation Ω) L).integer) : L) : Ω) = c)
    (N : ℕ) (a : Fin N → Ω) (z' : L) (j : Fin N) (Φ : IsometricAutFixing L a) (hGa : IsGaussPoint (normValuation Ω) L.val a 1) (hax : IsTranslationAutomorphism A z' j Φ)
    (hfix : A.IsNormNonincreasingOnDisc ‖(z' : Ω)‖₊) (hz : ‖(z' : Ω)‖ < 1) (hnt : ¬ A.IsTightAt ‖(z' : Ω)‖₊) :
    ∃ act : (L →ₐ[k] Ω) → (Fin 1 → Ω) → (L →ₐ[k] Ω),
      (∀ f : L, f ≠ 0 → ∃ c : (Desingularization.restrict (normValuation Ω) L).integer, Desingularization.restrict (normValuation Ω) L (c : L) = 1 ∧
        ∃ g : (MvPolynomial (Fin 1) (Desingularization.restrict (normValuation Ω) L).integer →+* Ω) → Ω,
          Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions.IsPresentedFunctionWithResidue κ (smallConstantsIdeal (Desingularization.restrict (normValuation Ω) L) 1) g (MvPolynomial.C c) ∧
          ∀ P s, PreservesValuation (normValuation Ω) P → (∀ i, ‖s i‖ ≤ 1) → act P s f =
            P f * g (MvPolynomial.eval₂Hom ((P : L →+* Ω).comp (Desingularization.restrict (normValuation Ω) L).integer.subtype) s)) ∧
      (∀ P s, PreservesValuation (normValuation Ω) P → (∀ i, ‖s i‖ ≤ 1) → ∀ f : L, (f : Ω) ∈ A.Sg → ‖act P s f - P f‖ ≤ ‖(z' : Ω)‖) ∧
      (Φ.IsTrivialOnGraded ∧ (∀ P s, PreservesValuation (normValuation Ω) P → (∀ i, ‖s i‖ ≤ 1) → ∀ f, f ≠ 0 → ‖act P s f - P f‖ < ‖P f‖) ∧
        ∀ a' Q Q', PreservesValuation (normValuation Ω) Q → Φ.IsConjugateAction true a' Q Q' → Q' = act Q ![a' j]) ∧
      ∀ P s, PreservesValuation (normValuation Ω) P → (∀ i, ‖s i‖ ≤ 1) → ∀ f : L, (f : Ω) ∈ A.Sg →
        HasSum (fun e => P (PowerSeries.coeff e (A.τ f)) * (P z' * s 0) ^ e) (act P s f) := by
  classical
  have H : RadiusHypotheses A z' := radiusHypotheses_of_isTranslationAutomorphism hGa hax hfix hnt
  have hlink : ∀ P s, PreservesValuation (normValuation Ω) P → (∀ i, ‖s i‖ ≤ 1) → ∀ f : L, (f : Ω) ∈ A.Sg → ‖specializeAt H P s f - P f‖ ≤ ‖(z' : Ω)‖ := by
    intro P s hP hs f hf
    have h := (hasSum_nat_add_iff' 1).2 (hasSum_specializeAt H hP hs hf)
    rw [Finset.sum_range_one, pow_zero, mul_one, PowerSeries.coeff_zero_eq_constantCoeff_apply, A.τ0] at h
    rw [← h.tsum_eq]
    refine norm_tsum_le_of_forall_norm_le (norm_nonneg _) fun e => (norm_seriesTerm_le (A := A) hP (norm_apply_mul_le_norm hP (hs 0)) f (e + 1)).trans ?_
    have h1 : ‖A.coeff (e + 1) f‖ ≤ 1 := ExpansionCoefficients.norm_le_one_of_mem_axisRing A (A.Sg_co f _ hf)
    calc _ ≤ 1 * ‖(z' : Ω)‖ ^ 1 :=
          mul_le_mul h1 (pow_le_pow_of_le_one (norm_nonneg _) hz.le (by omega)) (by positivity) zero_le_one
      _ = _ := by simp
  refine ⟨specializeAt H, ?_, hlink, ⟨isTrivialOnGraded_of_isTranslationAutomorphism H hGa hax, fun P s hP hs f hf => norm_specializeAt_sub_lt H hP hs hf,
    fun a' Q Q' hQ hM => eq_specializeAt_of_isConjugateAction H hGa hax a' Q Q' hQ hM⟩, fun P s hP hs f hf => hasSum_specializeAt H hP hs hf⟩
  obtain ⟨B, hB, hBS⟩ := hA
  have hκS := BoundedCoefficients.mem_axisRing_of_mem_subfield A hB hBS
  have hκL : ∀ c ∈ κ, c ∈ L := fun c hc => hB.le_toSubalgebra (hB.ground_subset c hc)
  letI := BoundedCoefficients.subfieldAlgebra hκL
  haveI := BoundedCoefficients.finiteType_of_isAffineModel hk hB hκL
  have hff : (frobenius κ p).Finite := frobenius_finite_of_isAffineModel hB
  obtain ⟨e', ⟨t₀⟩⟩ := Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization.exists_taylorDatum_of_frobenius_finite p κ hff
  let act' : (L →+* Ω) → (Fin 1 → Ω) → (L →+* Ω) := fun P s => (specializeAt H (algHomOfRingHom hk P) s : L →+* Ω)
  have hov : ∀ P (s : Fin 1 → Ω), IsIsometricPolydiscPoint (Desingularization.restrict (normValuation Ω) L) P s → PreservesValuation (normValuation Ω) (algHomOfRingHom hk P) := fun P s h f => NNReal.eq (h.1 f)
  choose dg hdg using A.poly
  obtain ⟨sg, hsg⟩ := exists_isGaussPoint_fin_one hBig hL 1 one_pos
  have happ : ∀ f : L, (f : Ω) ∈ A.Sg → IsUniformPolynomialLimit (Desingularization.restrict (normValuation Ω) L) act' f ∧ IsUniformlyGradedTrivial (Desingularization.restrict (normValuation Ω) L) act' f := fun f hf => by
    refine isUniformPolynomialLimit_and_isUniformlyGradedTrivial_of_hasSum (Desingularization.restrict (normValuation Ω) L) act' f (fun d => BoundedCoefficients.coeffElem A (d 0) f * z' ^ d 0) ?_ (fun d hd => ?_) (fun ε hε => ?_)
      fun P s h => ?_
    · apply Subtype.ext; simp [BoundedCoefficients.coe_coeffElem, BoundedCoefficients.coeff_zero_apply]
    · by_cases hf0 : f = 0
      · left; subst hf0; simp [BoundedCoefficients.coeffElem]
      · right
        have hd0 : 0 < d 0 := Nat.pos_of_ne_zero fun h => hd (by ext; simpa using h)
        have := norm_coeff_mul_norm_pow_lt H f (fun h => hf0 (Subtype.ext h)) _ hd0
        rw [← NNReal.coe_lt_coe]
        show ‖((BoundedCoefficients.coeffElem A (d 0) f * z' ^ d 0 : L) : Ω)‖ < ‖(f : Ω)‖
        simpa [BoundedCoefficients.coe_coeffElem] using this
    · have h1 := (H.nul f hf).eventually (gt_mem_nhds (show (0 : ℝ) < ε from hε))
      rw [← Nat.cofinite_eq_atTop, Filter.eventually_cofinite] at h1
      refine (h1.preimage (f := finOneFinsuppEquiv) finOneFinsuppEquiv.injective.injOn).subset fun d hd => ?_
      have hd' : (ε : ℝ) ≤ ‖((BoundedCoefficients.coeffElem A (d 0) f * z' ^ d 0 : L) : Ω)‖ := hd
      show ¬ _ < _
      rw [not_lt]
      simpa [BoundedCoefficients.coe_coeffElem, finOneFinsuppEquiv] using hd'
    · have := (finOneFinsuppEquiv.hasSum_iff).2 (hasSum_specializeAt H (hov P s h) h.2 hf)
      refine (congrArg (fun u => HasSum u _) (funext fun d => ?_)).mp this
      show P (BoundedCoefficients.coeffElem A (d 0) f) * (P z' * s 0) ^ d 0 = _
      rw [map_mul, map_pow, Fin.prod_univ_one, mul_pow, mul_assoc]
  have key := existsHenselFactorOfAction p e' κ t₀ L (Desingularization.restrict (normValuation Ω) L) (fun c => Subtype.ext (hκV c)) hff
    (by obtain ⟨x, h0, h1⟩ := hnt0; exact ⟨x, h0, by rw [← NNReal.coe_lt_coe]; exact h1⟩) A.D A.tt (BoundedCoefficients.isPBasis_coords A p) Ω 1 act'
    (fun i => ∑ e ∈ Finset.range (dg i + 1), MvPolynomial.C (BoundedCoefficients.coeffElem A e (A.tt i) * z' ^ e) * MvPolynomial.X 0 ^ e)
    (A.Sg.toSubring.comap (L.val : L →+* Ω))
    (fun f => by obtain ⟨x, y, hx, hy, h0, h⟩ := exists_memCenter_eq_div A f; exact ⟨x, hx, y, hy, h0, h⟩)
    ⟨(L.val : L →+* Ω), sg, ⟨fun f => rfl, fun i => by
      have : ‖sg i‖₊ = 1 := hsg.1 i
      exact (congrArg NNReal.toReal this).le⟩, fun q d => by
      have := hsg.2 q d
      simp only [one_pow, Finset.prod_const_one, mul_one] at this
      exact_mod_cast this⟩
    (fun P s h i => by
      have h1 := hasSum_specializeAt H (hov P s h) h.2 (A.tt_mem i)
      refine h1.unique ?_
      refine (congrArg (HasSum _) ?_).mp (hasSum_sum_of_ne_finset_zero (s := Finset.range (dg i + 1)) fun e he => ?_)
      · rw [MvPolynomial.eval₂_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        show P (BoundedCoefficients.coeffElem A e (A.tt i)) * (P z' * s 0) ^ e = _
        rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X, map_mul, map_pow,
          mul_pow, mul_assoc]
      · rw [Finset.mem_range, not_lt] at he
        have : PowerSeries.coeff e (A.τ (A.tt i)) = 0 := Subtype.ext (hdg i e (by omega))
        rw [this, map_zero, zero_mul])
    (fun P s h => ⟨_, hz, fun c => hlink _ s (hov P s h) h.2 _ (hκS c c.2)⟩)
    (fun f hf => (happ f hf).1) (fun f hf => (happ f hf).2)
  intro f hf
  obtain ⟨c, hc, g, hg, hv⟩ := key f hf
  refine ⟨c, hc, g, hg, fun P s hP hs => ?_⟩
  have hP' : algHomOfRingHom hk (P : L →+* Ω) = P := AlgHom.ext fun _ => rfl
  have := hv (P : L →+* Ω) s ⟨fun f => congrArg NNReal.toReal (hP f), hs⟩
  simp only [act', hP'] at this
  exact this

end Desingularization.LogResolution.FormalFlows.TranslationAutomorphism
