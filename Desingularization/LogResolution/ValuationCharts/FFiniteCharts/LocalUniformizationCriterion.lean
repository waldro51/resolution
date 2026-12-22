module

public import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.EssentiallyFiniteTypeCenter
public import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.MonomialProperties

@[expose] public section

section MonomialChartUniformization

section LocalMonomialization

open IntermediateField Polynomial
open scoped NNReal
universe u

namespace Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts
open Desingularization.LogResolution.ThickLocalUniformization
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.FrobeniusFiniteness Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.AffineModelMonomials

theorem hasLocalMonomialization_of_monomialChartUniformization {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} (p : ℕ) [Fact p.Prime] [CharP Ω p]
    (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) (hDG : ChartGroundedOfDenOverOrLE k Ω w)
    (κ : Subfield Ω) (K : IntermediateField k Ω) (L : IntermediateField κ Ω) (hLK : (L : Set Ω) = K) (hE : Desingularization.MonomialChartUniformization κ (Desingularization.restrict w L)) : HasLocalMonomialization κ w K := by
  classical
  intro A hAff Ψ hΨ
  have hm : ∀ f, f ∈ L ↔ f ∈ K := fun f => Set.ext_iff.1 hLK f
  have hAK : toGroundSubalgebra A hAff.ground_subset ≤ L.toSubalgebra := fun f hf => (hm f).2 (hAff.le_toSubalgebra hf)
  have := essFiniteType_of_isAffineModel hk hLK hAff
  set A' : Subalgebra κ L := (toGroundSubalgebra A hAff.ground_subset).comap L.val with hA'
  have hmapA : A'.map L.val = toGroundSubalgebra A hAff.ground_subset := map_comap_val_of_le hAK
  have hfg : A'.FG := Subalgebra.fg_of_fg_map A' L.val val_injective (by rw [hmapA]; exact toGroundSubalgebra_fg hk hAff)
  have hfr : IsFractionRing A' L := isFractionRing_of_forall_eq_div fun f => by
    obtain ⟨g, hg, h, hh, hf⟩ := (hAff.2.2 f).1 ((hm _).1 f.2)
    by_cases h0 : h = 0
    · exact ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, Subtype.ext (by simp [hf, h0])⟩
    · exact ⟨⟨g, hAK hg⟩, hg, ⟨h, hAK hh⟩, hh, fun h' => h0 (congrArg Subtype.val h'),
        Subtype.ext (by simp [hf])⟩
  have hle : ∀ f ∈ A', Desingularization.restrict w L f ≤ 1 := fun f hf => hAff.2.1 _ hf
  let Ψ' : Finset L := Ψ.subtype (· ∈ L)
  have h0 : (0 : L) ∉ Ψ' := by
    intro h; rw [Finset.mem_subtype] at h; exact (hΨ _ h).2 rfl
  obtain ⟨R', x, ⟨⟨c, y, hReg⟩, hxI, W₀, hW₀⟩, hAR, ⟨sD, b, hsA, hbA, hbM, hBle, hRB⟩, hΨR⟩ :=
    hE A' hfg hfr hle Ψ' h0
  set B' : Subalgebra κ L := A' ⊔ Algebra.adjoin κ ((fun a => a / b) '' (sD : Set L)) with hB'
  set B : Subalgebra κ Ω := B'.map L.val with hB
  have hBfg : B.FG := by
    refine Subalgebra.FG.map _ (hfg.sup ⟨sD.image (fun a => a / b), ?_⟩)
    rw [Finset.coe_image]
  have hBle1 : ∀ f ∈ B, w f ≤ 1 := by
    intro f hf
    obtain ⟨g, hg, rfl⟩ := Subalgebra.mem_map.1 hf
    exact hBle g hg
  have hAB : toGroundSubalgebra A hAff.ground_subset ≤ B := by rw [← hmapA]; exact Subalgebra.map_mono le_sup_left
  have hAffB : IsAffineModel κ w K (ofGroundSubalgebra hk B) := by
    refine isAffineModel_ofGroundSubalgebra hk hAff hBfg hBle1 fun f => ⟨fun hf => ?_, ?_⟩
    · obtain ⟨g, hg, h, hh, e⟩ := (hAff.2.2 f).1 hf
      exact ⟨g, hAB hg, h, hAB hh, e⟩
    · rintro ⟨g, hg, h, hh, rfl⟩
      exact (hm _).1 (L.div_mem (map_val_le_toSubalgebra _ hg) (map_val_le_toSubalgebra _ hh))
  have hctr : centerSubalgebra w B = R'.map L.val := by
    ext f
    constructor
    · intro hf
      have hfK : f ∈ L := centerSubalgebra_le_toSubalgebra (map_val_le_toSubalgebra _) hf
      have := (exists_div_iff_mem_centerSubalgebra B' ⟨f, hfK⟩).2 hf
      exact coe_mem_map_val_iff.2 ((hRB ⟨f, hfK⟩).2 this)
    · intro hf
      obtain ⟨f', hf', rfl⟩ := Subalgebra.mem_map.1 hf
      exact (exists_div_iff_mem_centerSubalgebra B' f').1 ((hRB f').1 hf')
  obtain ⟨hRLR, -, -, hRle, hRmax, hspan, hdim⟩ := hReg
  let z : Fin (Desingularization.rationalRank (Desingularization.restrict w L) + c) → Ω := fun i => ((Fin.append x y i : R') : L)
  let x' : Fin (Desingularization.rationalRank (Desingularization.restrict w L)) → Ω := fun i => ((x i : R') : L)
  let y' : Fin c → Ω := fun j => ((y j : R') : L)
  have hz : ∀ i, z i ∈ centerSubalgebra w B ∧ w (z i) < 1 := by
    intro i
    rw [hctr]
    refine ⟨coe_mem_map_val_iff.2 (Fin.append x y i).2, (hRmax _).1 ?_⟩
    rw [← hspan]
    exact Ideal.subset_span ⟨i, rfl⟩
  have hInIdz : ∀ f ∈ centerSubalgebra w B, w f < 1 → MemIdealSpan (centerSubalgebra w B) z f := by
    rw [hctr]
    intro f hf hf1
    obtain ⟨f', hf', rfl⟩ := Subalgebra.mem_map.1 hf
    have hmem : (⟨f', hf'⟩ : R') ∈ Ideal.span (Set.range (Fin.append x y)) := by
      rw [hspan]; exact (hRmax _).2 hf1
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hmem
    refine ⟨fun i => ((a i : R') : L), fun i => coe_mem_map_val_iff.2 (a i).2, ?_⟩
    have := congrArg (fun g : R' => ((g : L) : Ω)) ha
    simp only [smul_eq_mul] at this
    change ((f' : L) : Ω) = _
    rw [← this]
    simp [z]
  have hdimB : ringKrullDim (centerSubalgebra w B) = (Desingularization.rationalRank (Desingularization.restrict w L) + c : ℕ) := by
    rw [hctr, ← ringKrullDim_eq_of_ringEquiv (Subalgebra.equivMapOfInjective R' L.val val_injective).toRingEquiv, hdim]
  have hint : ResidueIntegral w K (centerSubalgebra w (ofGroundSubalgebra hk B)) := by
    intro f hf h1
    obtain ⟨G, hG, hc, hv⟩ := ResidueIndependence.exists_monic_of_algebraicIndependentResidues (w := Desingularization.restrict w L) (restrict_algebraMap_eq_one_of_isAffineModel hAff) (R := R') (fun f hf => hRle ⟨f, hf⟩)
      (fun f hf h1 => by
        have : ((f : L) : Ω)⁻¹ ∈ centerSubalgebra w B := inv_mem_centerSubalgebra (by rw [hctr]; exact coe_mem_map_val_iff.2 hf) h1
        rw [hctr] at this
        exact coe_mem_map_val_iff.1 this) (fun l => (W₀ l).2) hW₀ (f := ⟨f, (hm f).2 hf⟩) h1
    refine ⟨G.map L.val.toRingHom, hG.map _, fun i => ?_, ?_⟩
    · rw [coeff_map]
      show _ ∈ centerSubalgebra w B
      rw [hctr]; exact coe_mem_map_val_iff.2 (hc i)
    · have e : (G.map L.val.toRingHom).eval f = ((G.eval ⟨f, (hm f).2 hf⟩ : L) : Ω) := by
        rw [eval_map]; exact (hom_eval₂ G (RingHom.id L) L.val.toRingHom ⟨f, (hm f).2 hf⟩).symm
      rw [e]; exact hv
  have hx' : ∀ i, x' i ∈ centerSubalgebra w B ∧ w (x' i) < 1 := fun i => by
    simpa [z, x'] using hz (Fin.castAdd c i)
  have hy' : ∀ j, y' j ∈ centerSubalgebra w B ∧ w (y' j) < 1 := fun j => by
    simpa [z, y'] using hz (Fin.natAdd _ j)
  have hInId : ∀ f ∈ centerSubalgebra w B, w f < 1 → MemIdealSpan (centerSubalgebra w B) (Sum.elim x' y') f := by
    intro f hf hf1
    obtain ⟨a, ha, rfl⟩ := hInIdz f hf hf1
    refine memIdealSpan_sum_elim.2 ⟨fun i => a (Fin.castAdd c i), fun j => a (Fin.natAdd _ j),
      fun i => ha _, fun j => ha _, ?_⟩
    rw [Fin.sum_univ_add]
    simp [z, x', y']
  obtain ⟨C0, -, hC0R, hC0xy⟩ := existsChartOfAffine_of_charP p hk κ K (ofGroundSubalgebra hk B) _ c x' y' hAffB hx' hy' hInId
    ((multiplicativelyIndependentValues_restrict_iff _).1 hxI) (rationalRank_restrict_eq_of_coe_eq hLK) hint hdimB
  have hmemR : ∀ f, f ∈ C0.R ↔ f ∈ R'.map L.val := fun f => by rw [hC0R, ← hctr]; rfl
  have hmono : ∀ ψ : L, Desingularization.IsUnitTimesMonomial R' x ψ → C0.IsMonomial (ψ : Ω) := by
    intro ψ h
    obtain ⟨e, he, he1, a, hψ⟩ := exists_eq_mul_prod_zpow_of_isUnitTimesMonomial hRle h
    refine hC0xy.isMonomial_iff.2 ⟨e, (hmemR e).2 he, he1, a, hψ⟩
  have hDen0 : C0.HasMonomialDenominators A := by
    refine ValuationChart.hasMonomialDenominators_of_eq_centerSubalgebra (C := C0) hC0R (by rw [hC0R]; exact fun f hf => le_centerSubalgebra (ofGroundSubalgebra hk B) (hAB hf)) ?_
    obtain ⟨D, hAD, hD⟩ := ValuationChart.exists_subalgebra_hasMonomialDenIn C0 A
    have hBD : B ≤ toGroundSubalgebra D (fun c hc => hAD (hAff.ground_subset c hc)) := by
      refine Subalgebra.map_le.2 (sup_le (fun f hf => hAD hf) (Algebra.adjoin_le ?_))
      rintro _ ⟨a, ha, rfl⟩
      change ((a / b : L) : Ω) ∈ D
      rw [hD, IntermediateField.coe_div]
      exact ValuationChart.HasMonomialDenIn.div (ValuationChart.HasMonomialDenIn.of_mem (C := C0) (hsA a ha)) (ValuationChart.HasMonomialDenIn.of_mem (C := C0) hbA) (hmono b hbM)
    exact fun g hg => (hD g).1 (hBD hg)
  have hΨm : ∀ ψ ∈ Ψ, C0.IsMonomial ψ := by
    intro ψ hψ
    exact hmono ⟨ψ, (hm _).2 (hΨ ψ hψ).1⟩ (hΨR _ (Finset.mem_subtype.2 hψ)).1
  obtain ⟨C', hLE, hSees, -⟩ := existsToricRefinement_of_charP p hk K C0 Ψ hΨm
  exact ⟨C', (hDG κ K C').1 A hAff (hDen0.of_isDominatedBy hLE), hDen0.of_isDominatedBy hLE, hSees⟩

end Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts

end LocalMonomialization

section MonomialChartUniformization

open IntermediateField Polynomial
open scoped NNReal
universe u

namespace Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts
open Desingularization.LogResolution.ThickLocalUniformization
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.FrobeniusFiniteness Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.AffineModelMonomials

set_option maxHeartbeats 800000 in
theorem monomialChartUniformization_of_hasLocalMonomialization {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} (p : ℕ) [Fact p.Prime] [CharP Ω p]
    (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) (hC : ChartIsRegularLocal k Ω w)
    (κ : Subfield Ω) (K : IntermediateField k Ω) (L : IntermediateField κ Ω) (hLK : (L : Set Ω) = K) (hG : IsFinGenOverGround κ w K) (hE : HasLocalMonomialization κ w K) : Desingularization.MonomialChartUniformization κ (Desingularization.restrict w L) := by
  classical
  intro A' hfg hfr hle Ψ' h0
  have hm : ∀ f, f ∈ L ↔ f ∈ K := fun f => Set.ext_iff.1 hLK f
  obtain ⟨A₀, hA₀⟩ := hG
  have := essFiniteType_of_isAffineModel hk hLK hA₀
  set A : Subalgebra k Ω := ofGroundSubalgebra hk (A'.map L.val) with hA
  have hAaff : IsAffineModel κ w K A := by
    refine isAffineModel_ofGroundSubalgebra hk hA₀ (hfg.map _) (fun f hf => ?_) fun f => ⟨fun hf => ?_, ?_⟩
    · obtain ⟨g, hg, rfl⟩ := Subalgebra.mem_map.1 hf
      exact hle g hg
    · obtain ⟨g, h, -, e⟩ := IsFractionRing.div_surjective (A := A') (⟨f, (hm f).2 hf⟩ : L)
      refine ⟨((g : A') : L), coe_mem_map_val_iff.2 g.2, ((h : A') : L), coe_mem_map_val_iff.2 h.2, ?_⟩
      have := congrArg Subtype.val e
      simp only [IntermediateField.coe_div] at this
      rw [← this]; rfl
    · rintro ⟨g, hg, h, hh, rfl⟩
      exact (hm _).1 (L.div_mem (map_val_le_toSubalgebra _ hg) (map_val_le_toSubalgebra _ hh))
  let Ψ : Finset Ω := Ψ'.map (Function.Embedding.subtype _)
  have hΨ : ∀ ψ ∈ Ψ, ψ ∈ K ∧ ψ ≠ 0 := by
    intro ψ hψ
    obtain ⟨ψ', hψ', rfl⟩ := Finset.mem_map.1 hψ
    refine ⟨(hm _).1 ψ'.2, fun h => h0 ?_⟩
    have : ψ' = 0 := Subtype.ext h
    rwa [this] at hψ'
  obtain ⟨C, hCG, hDO, hSees⟩ := hE A hAaff Ψ hΨ
  obtain ⟨hRLR, hdimC, hmaxC⟩ := hC K C
  have hκR : ∀ c ∈ κ, c ∈ C.R := fun c hc => hDO.1 (hAaff.ground_subset c hc)
  have hmL : ∀ {f}, f ∈ C.R → f ∈ L := fun hf => (hm _).2 (C.mem_of_mem_centerRing hf)
  have hRK : toGroundSubalgebra C.R hκR ≤ L.toSubalgebra := fun f hf => hmL hf
  set R' : Subalgebra κ L := (toGroundSubalgebra C.R hκR).comap L.val with hR'
  have hmapR : R'.map L.val = toGroundSubalgebra C.R hκR := map_comap_val_of_le hRK
  obtain ⟨B₀, hB₀, hRB₀⟩ := (isCenterOfFiniteType_iff C κ).1 hCG
  let e : R' ≃ₐ[κ] toGroundSubalgebra C.R hκR :=
    (Subalgebra.equivMapOfInjective R' L.val val_injective).trans (Subalgebra.equivOfEq _ _ hmapR)
  have hr := C.r_eq.trans (rationalRank_restrict_eq_of_coe_eq hLK).symm
  let x : Fin (Desingularization.rationalRank (Desingularization.restrict w L)) → R' := fun i =>
    ⟨⟨C.x (Fin.cast hr.symm i), hmL (C.x_mem _).1⟩, (C.x_mem _).1⟩
  let y : Fin C.c → R' := fun j => ⟨⟨C.y j, hmL (C.y_mem j).1⟩, (C.y_mem j).1⟩
  have hmonoR : ∀ ψ : L, C.IsMonomial (ψ : Ω) → Desingularization.IsUnitTimesMonomial R' x ψ := by
    rintro ψ ⟨u, hu, hu1, a, hψ⟩
    refine isUnitTimesMonomial_of_eq_mul_prod_zpow x (by rw [hmapR]; exact hu) hu1 (by rw [hmapR]; exact C.inv_mem hu hu1)
      (fun i => a (Fin.cast hr.symm i)) ψ ?_
    rw [hψ]
    congr 1
    exact (prod_comp_finCast hr (fun j => C.x j ^ a j)).symm
  have hreg : IsRegularLocalRing R' := IsRegularLocalRing.of_ringEquiv (R := C.R) e.toRingEquiv.symm
  have hEss : Algebra.EssFiniteType κ R' := by
    refine (Algebra.EssFiniteType.iff_of_algEquiv e).2 ?_
    rw [show toGroundSubalgebra C.R hκR = centerSubalgebra w (toGroundSubalgebra B₀ hB₀.ground_subset) from SetLike.ext fun f => by rw [mem_toGroundSubalgebra, hRB₀]; rfl]
    exact essFiniteType_centerSubalgebra_of_fg (toGroundSubalgebra_fg hk hB₀)
  have hfrR : IsFractionRing R' L := isFractionRing_of_forall_eq_div fun f => by
    obtain ⟨g, hg, h, hh, h0, hf⟩ := C.exists_eq_div ((hm _).1 f.2)
    exact ⟨⟨g, hmL hg⟩, hg, ⟨h, hmL hh⟩, hh, fun e => h0 (congrArg Subtype.val e),
      Subtype.ext (by simp [hf])⟩
  have hmaxR : ∀ f : R', f ∈ IsLocalRing.maximalIdeal R' ↔ Desingularization.restrict w L f < 1 := by
    intro f
    let e' : R' ≃+* C.R := e.toRingEquiv
    have h1 := hmaxC (e' f)
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_map_iff] at h1
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact h1
  have hspanR : Ideal.span (Set.range (Fin.append x y)) = IsLocalRing.maximalIdeal R' := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      refine (hmaxR _).2 ?_
      refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · simp only [Fin.append_left]; exact (C.x_mem _).2
      · simp only [Fin.append_right]; exact (C.y_mem _).2
    · intro f hf
      obtain ⟨a, b, ha, hb, hfab⟩ := C.max_eq ((f : L) : Ω) f.2 ((hmaxR f).1 hf)
      refine (Submodule.mem_span_range_iff_exists_fun _).2
        ⟨Fin.append (fun i => ⟨⟨a (Fin.cast hr.symm i), hmL (ha _)⟩, ha _⟩)
          (fun j => ⟨⟨b j, hmL (hb j)⟩, hb j⟩), ?_⟩
      apply Subtype.ext; apply Subtype.ext
      rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right, smul_eq_mul]
      push_cast
      rw [hfab, sum_comp_finCast hr (fun i => a i * C.x i)]
  have hdimR : ringKrullDim R' = ((Desingularization.rationalRank (Desingularization.restrict w L) + C.c : ℕ) : WithBot ℕ∞) := by
    rw [ringKrullDim_eq_of_ringEquiv e.toRingEquiv, ← hr]; exact hdimC
  have hRM : Desingularization.IsRegularLocalModel (Desingularization.restrict w L) R' (Fin.append x y) :=
    ⟨hreg, hEss, hfrR, fun f => C.valuation_le_one f.2, hmaxR, hspanR, hdimR⟩
  have hxI : Desingularization.MultiplicativelyIndependentValues (Desingularization.restrict w L) (fun i => (x i : L)) :=
    (multiplicativelyIndependentValues_restrict_iff _).2 (prop_comp_finCast hr (fun n x => Desingularization.MultiplicativelyIndependentValues w x) C.x C.valIndep)
  obtain ⟨W₀, hW₀, hWI⟩ := ResidueIndependence.exists_algebraicIndependentResidues_of_integral (w := Desingularization.restrict w L) (restrict_algebraMap_eq_one_of_isAffineModel hA₀) (R := R') (fun f hf => C.valuation_le_one hf)
    (fun f hf h1 => C.inv_mem hf h1) fun f h1 => by
      obtain ⟨G, hG, hc, hv⟩ := C.res_int f ((hm _).1 f.2) h1
      obtain ⟨G', hG', -, hmon⟩ := lifts_and_degree_eq_and_monic (f := L.val.toRingHom)
        ((lifts_iff_coeff_lifts G).2 fun n => ⟨⟨_, hmL (hc n)⟩, rfl⟩) hG
      refine ⟨G', hmon, fun i => ?_, ?_⟩
      · have := hc i
        rw [← hG', coeff_map] at this; exact this
      · rw [← hG', eval_map] at hv
        have e2 := hom_eval₂ G' (RingHom.id L) L.val.toRingHom f
        exact lt_of_eq_of_lt (congrArg w e2) hv
  let W : Fin (Desingularization.residueTrdeg κ (Desingularization.restrict w L)) → R' := fun l => ⟨W₀ l, hW₀ l⟩
  have hAR : A' ≤ R' := fun f hf => hDO.1 (coe_mem_map_val_iff.2 hf)
  obtain ⟨t, ht⟩ := hB₀.exists_finset_eq_adjoin_union
  have htR : ∀ g ∈ t, g ∈ C.R := fun g hg => by
    rw [hRB₀]; exact le_centerSubalgebra B₀ (ht ▸ Algebra.subset_adjoin (Or.inr hg))
  have key : ∀ u : Finset Ω, (∀ g ∈ u, g ∈ C.R) → ∃ b ∈ A, C.IsMonomial b ∧ ∀ g ∈ u, g * b ∈ A := by
    intro u
    refine Finset.induction_on u (fun _ => ⟨1, one_mem _, C.isMonomial_one, by simp⟩) ?_
    intro g u _ ih hmem
    obtain ⟨b₁, hb₁A, hb₁M, hb₁⟩ := ih fun g' h => hmem g' (Finset.mem_insert_of_mem h)
    obtain ⟨b₂, hb₂A, hb₂M, hb₂⟩ := hDO.2 g (hmem g (Finset.mem_insert_self _ _))
    refine ⟨b₁ * b₂, mul_mem hb₁A hb₂A, hb₁M.mul hb₂M, fun g' hg' => ?_⟩
    rcases Finset.mem_insert.1 hg' with rfl | hg'
    · rw [show g' * (b₁ * b₂) = g' * b₂ * b₁ by ring]; exact mul_mem hb₂ hb₁A
    · rw [show g' * (b₁ * b₂) = g' * b₁ * b₂ by ring]; exact mul_mem (hb₁ g' hg') hb₂A
  obtain ⟨b, hbA, hbM, htb⟩ := key t htR
  obtain ⟨b', hb', rfl⟩ := Subalgebra.mem_map.1 hbA
  have hb0 : ((b' : L) : Ω) ≠ 0 := hbM.ne_zero
  let sD : Finset L := (t.image (· * ((b' : L) : Ω))).subtype (· ∈ L)
  have hsD : ∀ a ∈ sD, a ∈ A' := by
    intro a ha
    rw [Finset.mem_subtype] at ha
    obtain ⟨g, hg, hga⟩ := Finset.mem_image.1 ha
    have : ((a : L) : Ω) ∈ A := hga ▸ htb g hg
    exact coe_mem_map_val_iff.1 this
  set B : Subalgebra κ L := A' ⊔ Algebra.adjoin κ ((fun a => a / b') '' (sD : Set L)) with hB
  have hBmap : B.map L.val ≤ toGroundSubalgebra C.R hκR := by
    refine Subalgebra.map_le.2 (sup_le (fun f hf => hDO.1 (coe_mem_map_val_iff.2 hf)) (Algebra.adjoin_le ?_))
    rintro _ ⟨a, ha, rfl⟩
    change (((a / b' : L)) : Ω) ∈ C.R
    rw [Finset.mem_coe, Finset.mem_subtype] at ha
    obtain ⟨g, hg, hga⟩ := Finset.mem_image.1 ha
    rw [IntermediateField.coe_div, ← hga, mul_div_cancel_right₀ _ hb0]
    exact htR g hg
  have hB₀le : B₀ ≤ ofGroundSubalgebra hk (B.map L.val) := by
    rw [ht]
    refine Algebra.adjoin_le fun g hg => ?_
    rcases hg with hg | hg
    · exact (B.map L.val).algebraMap_mem ⟨g, hg⟩
    have hgK : g ∈ L := hmL (htR g hg)
    have hgbK : g * ((b' : L) : Ω) ∈ L := L.mul_mem hgK b'.2
    have ha : (⟨g * ((b' : L) : Ω), hgbK⟩ : L) ∈ sD :=
      Finset.mem_subtype.2 (Finset.mem_image_of_mem _ hg)
    have : (((⟨g * ((b' : L) : Ω), hgbK⟩ : L) / b' : L) : Ω) = g := by
      rw [IntermediateField.coe_div]
      exact mul_div_cancel_right₀ _ hb0
    rw [← this]
    exact coe_mem_map_val_iff.2 ((le_sup_right : Algebra.adjoin κ _ ≤ B) (Algebra.subset_adjoin ⟨_, ha, rfl⟩))
  have hctrB : centerSubalgebra w (ofGroundSubalgebra hk (B.map L.val)) = C.R := by
    apply le_antisymm
    · rw [hRB₀]; exact centerSubalgebra_le_of_le_centerSubalgebra fun f hf => hRB₀.le (hBmap hf)
    · rw [hRB₀]; exact centerSubalgebra_mono hB₀le
  refine ⟨R', x, ⟨⟨C.c, y, hRM⟩, hxI, W, hWI⟩, hAR,
    ⟨sD, b', hsD, hb', hmonoR b' hbM, fun f hf => C.valuation_le_one (hBmap (coe_mem_map_val_iff.2 hf)), fun f => ?_⟩,
    fun ψ hψ => ?_⟩
  · rw [exists_div_iff_mem_centerSubalgebra]; exact (SetLike.ext_iff.1 hctrB (f : Ω)).symm
  · have hS := hSees (ψ : Ω) (Finset.mem_map_of_mem _ hψ)
    exact ⟨hmonoR ψ hS.1, fun h1 => hS.2.1 h1⟩

theorem localUniformizationOverGroundIff_of_chartIsRegularLocal {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} (p : ℕ) [Fact p.Prime] [CharP Ω p]
    (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) (hDG : ChartGroundedOfDenOverOrLE k Ω w) (hC : ChartIsRegularLocal k Ω w) : LocalUniformizationOverGroundIff k Ω w :=
  fun κ K L h hG => ⟨hasLocalMonomialization_of_monomialChartUniformization p hk hDG κ K L h, monomialChartUniformization_of_hasLocalMonomialization p hk hC κ K L h hG⟩

end Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts

end MonomialChartUniformization

end MonomialChartUniformization

open IntermediateField Polynomial
open scoped NNReal
universe u

namespace Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts
open Desingularization.LogResolution.ThickLocalUniformization

theorem localUniformizationIffMonomialCharts_of_charP {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} (p : ℕ) [Fact p.Prime] [CharP Ω p]
    (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) : LocalUniformizationIffMonomialCharts k Ω w :=
  localUniformizationIffMonomialCharts_of_chartGroundedOfDenOverOrLE p hk (chartGroundedOfDenOverOrLE_of_charP p hk)

theorem localUniformizationOverGroundIff_of_charP {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} (p : ℕ) [Fact p.Prime] [CharP Ω p]
    (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) : LocalUniformizationOverGroundIff k Ω w :=
  localUniformizationOverGroundIff_of_chartIsRegularLocal p hk (chartGroundedOfDenOverOrLE_of_charP p hk) (chartIsRegularLocal_of_charP p hk)

end Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts
