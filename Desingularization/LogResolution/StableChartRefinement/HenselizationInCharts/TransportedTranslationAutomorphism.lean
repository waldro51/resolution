module

public import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.TransportedTaylorMap

@[expose] public section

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
