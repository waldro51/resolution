module

public import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.FiniteTypeCenterPBasis
public import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.CenterRingClosure
public import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.ProductCharts

@[expose] public section

section PointExtensionInCharP

open IntermediateField
open scoped NNReal
universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts Desingularization.LogResolution.ThickLocalUniformization.henselValues Desingularization.LogResolution.FFiniteRings.SharpClosureProperties
open Desingularization.LogResolution.PushedBall (normValuation adjoinTuple IsGaussTuple)

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κ : Subfield Ω} {K : IntermediateField k Ω}

theorem norm_le_pow_of_mem_span_pow {T : Type u} [CommRing T] (σ : T →+* Ω) (h : ∀ f, ‖σ f‖ ≤ 1) {m : ℕ} (z : Fin m → T) {δ : ℝ} (h0 : 0 ≤ δ)
    (hz : ∀ i, ‖σ (z i)‖ ≤ δ) : ∀ N : ℕ, ∀ f ∈ Ideal.span (Set.range z) ^ N, ‖σ f‖ ≤ δ ^ N
  | 0, f, _ => by rw [pow_zero]; exact h f
  | N + 1, f, hf => by
    rw [pow_succ] at hf
    refine Submodule.mul_induction_on hf (fun a ha b hb => ?_) fun x y hx hy => by rw [map_add]; exact DualDerivations.norm_add_le_of_le hx hy
    rw [map_mul, pow_succ]
    exact DualDerivations.norm_mul_le_of_le (norm_le_pow_of_mem_span_pow σ h z h0 hz N a ha) (MonomialBoundsOnBall.norm_map_le_of_mem_span σ h _ δ h0 (by rintro _ ⟨i, rfl⟩; exact hz i) b hb)

theorem exists_ringHom_extend_isPoint [CompleteSpace Ω] [IsAlgClosed Ω] {R T : Subring Ω} (hC : IsChartRing κ R) (hT : (T : Set Ω) ⊆ completionImage R)
    (hle : subring κ R hC.hκ ≤ T) (π : subring κ R hC.hκ →+* Ω) (hπ : IsPoint _ π) :
    ∃ σ : T →+* Ω, IsPoint T σ ∧ ∀ z : subring κ R hC.hκ, σ ⟨z, hle z.2⟩ = π z := by
  have h0 : IsPoint R (π.comp (Subring.inclusion (le_subring hC.hκ))) := fun r => hπ ⟨r, le_subring hC.hκ r.2⟩
  obtain ⟨σ, h1, h2⟩ := exists_isPoint_extension_of_subset_completionImage hC hT _ h0
  have := (existsUnique_isPoint_extension hC _ h0).unique (y₁ := σ.comp (Subring.inclusion hle)) (y₂ := π)
    ⟨fun x => h1 ⟨x, hle x.2⟩, RingHom.ext fun r => by
      have := h2 ⟨r, hle (le_subring hC.hκ r.2)⟩ (algebraMap R _ r) (extendPointToCompletion_algebraMap _ _ _ r)
      rw [extendPointToCompletion_algebraMap] at this; exact this⟩ ⟨hπ, rfl⟩
  exact ⟨σ, h1, fun z => RingHom.congr_fun this z⟩

theorem henselizationPointExtension_of_charP [CompleteSpace Ω] [IsAlgClosed Ω] (p : ℕ) [Fact p.Prime] [CharP Ω p]
    (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) : HenselizationPointExtension k Ω := by
  intro κ K C hG hT S h hS
  have hC := isChartRing_centerRing hk p hG hT
  have e : S.toSubring = subring κ C.R.toSubring hC.hκ := SetLike.ext' (hS.trans (localHenselization_centerRing_eq_henselValues κ C))
  let dn : (S →ₐ[k] Ω) → (subring κ C.R.toSubring hC.hκ →+* Ω) := fun π => π.toRingHom.comp (Subring.inclusion e.ge)
  have hdn : ∀ π, IsValuationPoint S ![] π → IsPoint _ (dn π) := fun π hπ f => hπ.1 ⟨f, e.ge f.2⟩
  refine ⟨fun π hπ => ?_, fun π hπ ρ hρ => ⟨fun hc f => ?_, fun θ hc f => ?_⟩, fun z => ⟨hC.hκ, ?_⟩⟩
  · obtain ⟨π', ⟨h1, h2⟩, hu⟩ := existsUnique_isPoint_extension hC π.toRingHom hπ.1
    let π₁ : S →ₐ[k] Ω :=
      { π'.comp (Subring.inclusion e.le) with
        commutes' := fun c => ringHom_apply_eq_of_mem_bot p (subring κ _ hC.hκ).subtype π' Subtype.val_injective ⟨_, e.le (S.algebraMap_mem c)⟩ (hk c) }
    refine ⟨π₁, ⟨⟨fun f => h1 ⟨f, e.le f.2⟩, fun i => i.elim0⟩, AlgHom.ext fun r => RingHom.congr_fun h2 r⟩, fun ρ hρ => ?_⟩
    have := hu (dn ρ) ⟨hdn ρ hρ.1, RingHom.ext fun r => AlgHom.congr_fun hρ.2 r⟩
    exact AlgHom.ext fun f => RingHom.congr_fun this ⟨f, e.le f.2⟩
  · exact norm_sub_lt_one_of_isPoint hC.loc.le hC.hκ (dn π) (dn ρ) (hdn π hπ) (hdn ρ hρ) hc ⟨f, e.le f.2⟩
  · have hd := isNoetherianLocalClosure_centerRing hk p C hT
    have hch := isNoetherianRing_centerRing_and_small_mem_pow hk p C hT
    have hH : ((centerRingClosure C : Subring Ω) : Set Ω) ⊆ completionImage C.R.toSubring := closure_subset_completionImage hC.loc.le hch.1 hch.2
    have hle : subring κ C.R.toSubring hC.hκ ≤ centerRingClosure C := fun x hx => mem_centerRingClosure_of_mem_localHenselization (κ := κ) C hch.1 (by rw [localHenselization_centerRing_eq_henselValues]; exact hx)
    have ext : ∀ π : S →ₐ[k] Ω, IsValuationPoint S ![] π → ∃ σ : centerRingClosure C →+* Ω, IsPoint _ σ ∧ (∀ r : C.R, σ (toCenterRingClosure C r) = π ⟨r, h r.2⟩) ∧
        σ ⟨f, hle (e.le f.2)⟩ = π f := fun π hπ => by
      obtain ⟨σ, h1, h2⟩ := exists_ringHom_extend_isPoint hC hH hle (dn π) (hdn π hπ)
      exact ⟨σ, h1, fun r => h2 ⟨r, le_subring hC.hκ r.2⟩, h2 ⟨f, e.le f.2⟩⟩
    obtain ⟨σ, s1, s2, s3⟩ := ext π hπ
    obtain ⟨τ, t1, t2, t3⟩ := ext ρ hρ
    have hu : ∀ i, ‖((toCenterRingClosure C ∘ paramInRing C) i : Ω)‖ < 1 := fun i => normValuation_lt_one_iff.1 (C.params_mem_and_valuation_lt_one _).2
    obtain ⟨δ, d0, d1, hδ⟩ := exists_norm_le_lt_one (F := Ω) (Fin.append (fun i => σ ((toCenterRingClosure C ∘ paramInRing C) i)) fun i => τ ((toCenterRingClosure C ∘ paramInRing C) i))
      fun i => by
        induction i using Fin.addCases with
        | left i => rw [Fin.append_left]; exact (s1 _).2 (hu i)
        | right i => rw [Fin.append_right]; exact (t1 _).2 (hu i)
    have h0 : 0 ≤ θ := (norm_nonneg _).trans (hc 0)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε d1
    obtain ⟨r, hr⟩ := hd.dec N ⟨f, hle (e.le f.2)⟩
    have a1 := norm_le_pow_of_mem_span_pow σ (fun x => (s1 x).1) _ d0 (fun i => by simpa using hδ (Fin.castAdd _ i)) N _ hr
    have a2 := norm_le_pow_of_mem_span_pow τ (fun x => (t1 x).1) _ d0 (fun i => by simpa only [Fin.append_right] using hδ (Fin.natAdd _ i)) N _ hr
    rw [map_sub, s2, s3] at a1
    rw [map_sub, t2, t3] at a2
    rw [show ρ f - π f = (ρ ⟨r, h r.2⟩ - π ⟨r, h r.2⟩) + ((ρ f - ρ ⟨r, h r.2⟩) - (π f - π ⟨r, h r.2⟩)) by ring]
    exact (norm_add_le _ _).trans (add_le_add (hc r) ((DualDerivations.norm_sub_le_of_le a2 a1).trans hN.le))
  · letI := algebraOfLE hC.hκ
    obtain ⟨_, F, a, hF, hz⟩ := e.le z.2
    refine ⟨F, a, ?_, hF, fun π hπ => apply_comp_inclusion_eq_of_isPresentedFunctionWithResidue hC hF (dn π) (hdn π hπ) ⟨z, e.le z.2⟩ hz⟩
    rw [hz]; exact ((closedUnderRingOperations κ _).2.2.2.2.1 F a hF _ (isAdmissible_normLtOneIdeal_subtype hC.loc.le)).1

end Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization

end PointExtensionInCharP

section PMonomialExpansion

open IntermediateField
open scoped NNReal
universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts Desingularization.LogResolution.ThickLocalUniformization.henselValues Desingularization.LogResolution.FFiniteRings.SharpClosureProperties
open Desingularization.LogResolution.PushedBall (normValuation adjoinTuple IsGaussTuple)

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness Desingularization.LogResolution.ThickLocalUniformization.MonomialDenominators
variable {κ : Subfield Ω} {K K' : IntermediateField k Ω}

def regularParamIndices (r c s : ℕ) : Finset (Fin r ⊕ Fin c ⊕ Fin s) := Finset.univ.filter fun i => ∀ l, i ≠ .inr (.inr l)
def extendByZero {r c s p : ℕ} [NeZero p] (J : Fin s → Fin p) : Fin r ⊕ Fin c ⊕ Fin s → Fin p := Sum.elim 0 (Sum.elim 0 J)

omit [IsUltrametricDist Ω] in
theorem sum_pMonomial_filter_eq_sum_extendByZero {r c s p : ℕ} [NeZero p] (t : Fin r ⊕ Fin c ⊕ Fin s → Ω) (a : (Fin r ⊕ Fin c ⊕ Fin s → Fin p) → Ω) :
    ∑ I ∈ Finset.univ.filter (fun I : Fin r ⊕ Fin c ⊕ Fin s → Fin p => ∀ i ∈ regularParamIndices r c s, (I i : ℕ) = 0), pMonomial p t I * a I ^ p =
      ∑ J : Fin s → Fin p, (∏ l, t (.inr (.inr l)) ^ (J l : ℕ)) * a (extendByZero J) ^ p := by
  symm
  refine Finset.sum_bij' (fun J _ => extendByZero J) (fun I _ l => I (.inr (.inr l))) (fun J _ => ?_) (fun _ _ => Finset.mem_univ _)
    (fun J _ => rfl) (fun I hI => ?_) fun J _ => ?_
  · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rintro (i | j | l) h
    exacts [rfl, rfl, absurd rfl ((Finset.mem_filter.1 h).2 l)]
  · have := (Finset.mem_filter.1 hI).2
    funext i
    rcases i with i | j | l
    · exact Fin.ext (this _ (by simp [regularParamIndices])).symm
    · exact Fin.ext (this _ (by simp [regularParamIndices])).symm
    · rfl
  · simp [pMonomial, extendByZero, Fintype.prod_sum_type]

omit [IsUltrametricDist Ω] in
theorem sum_regularParamIndices {r c s : ℕ} (f : Fin r ⊕ Fin c ⊕ Fin s → Ω) : ∑ i ∈ regularParamIndices r c s, f i = ∑ i, f (.inl i) + ∑ j, f (.inr (.inl j)) := by
  simp [regularParamIndices, Finset.sum_filter, Fintype.sum_sum_type]

variable [CompleteSpace Ω]

omit [CompleteSpace Ω] in
theorem normValuation_lt_one_of_sum_residueCoords_lt_one (C : ValuationChart (normValuation Ω) K) (hd : IsNoetherianLocalClosure (ringExpChar Ω) C) (W : Fin C.s → Ω) (hW : ∀ l, W l ∈ centerRingClosure C)
    (hW' : ∀ l, ‖W l - C.W l‖ < 1) (g : (Fin C.s → Fin (ringExpChar Ω)) → Ω) (hg : ∀ J, g J ∈ centerRingClosure C)
    (h : normValuation Ω (∑ J, (∏ l, W l ^ (J l : ℕ)) * g J ^ ringExpChar Ω) < 1) (J) : normValuation Ω (g J) < 1 := by
  choose r hr using fun J => hd.res ⟨g J, hg J⟩
  have ms := fun a : centerRingClosure C => mem_normLtOneIdeal_iff hd.loc.le a
  have : Ideal.Quotient.mk (normLtOneIdeal (centerRingClosure C)) (∑ J, (∏ l, (⟨W l, hW l⟩ : centerRingClosure C) ^ (J l : ℕ)) * ⟨g J, hg J⟩ ^ ringExpChar Ω) =
      Ideal.Quotient.mk _ (∑ J, (∏ l, toCenterRingClosure C ⟨C.W l, C.W_mem l⟩ ^ (J l : ℕ)) * toCenterRingClosure C (r J) ^ ringExpChar Ω) := by
    simp only [map_sum, map_mul, map_prod, map_pow]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [Ideal.Quotient.eq.2 ((ms (⟨g J, hg J⟩ - toCenterRingClosure C (r J))).2 (hr J))]
    congr 1
    exact Finset.prod_congr rfl fun l _ => by rw [Ideal.Quotient.eq.2 ((ms (⟨W l, hW l⟩ - toCenterRingClosure C ⟨C.W l, C.W_mem l⟩)).2 (hW' l))]
  have h2 := (ms _).1 (Ideal.Quotient.eq.1 this)
  have e : ∀ x : C.R, ((toCenterRingClosure C x : centerRingClosure C) : Ω) = x := fun _ => rfl
  push_cast [e] at h2
  have h3 := C.res_pind (fun J => r J) (fun J => (r J).2) (by
    rw [← sub_sub_cancel (∑ J, (∏ l, W l ^ (J l : ℕ)) * g J ^ ringExpChar Ω) (∑ J, _)]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h (normValuation_lt_one_iff.2 h2))) J
  rw [show g J = (g J - r J) + r J by ring]
  exact lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (normValuation_lt_one_iff.2 (hr J)) h3)

omit [CompleteSpace Ω] in
theorem monomialCoords_dvd_or_dvd_of_dvd_mul (p : ℕ) [Fact p.Prime] [CharP Ω p] (C : ValuationChart (normValuation Ω) K) (hd : IsNoetherianLocalClosure p C) (i : Fin C.r) :
    ∀ a ∈ centerRingClosure C, ∀ b ∈ centerRingClosure C, (∃ y ∈ centerRingClosure C, a * b = C.x i * y) → (∃ y ∈ centerRingClosure C, a = C.x i * y) ∨ ∃ y ∈ centerRingClosure C, b = C.x i * y := by
  classical
  haveI := hd.noeth
  haveI := isLocalRing_of_isValuationLocal hd.loc
  haveI : CharP (centerRingClosure C) p := RingHom.charP (centerRingClosure C).subtype Subtype.val_injective p
  have hte : coordInClosure C ∘ (paramToIdx C ∘ finSumFinEquiv.symm) = toCenterRingClosure C ∘ paramInRing C := funext fun j => Subtype.ext (params_eq_coords_paramToIdx C _).symm
  have h := (Desingularization.LogResolution.ThickLocalUniformization.ChartPrimeIdeals.isPrime_span_image_and_not_mem (coordInClosure C) hd.pb (paramToIdx C ∘ finSumFinEquiv.symm) ((paramToIdx_injective C).comp finSumFinEquiv.symm.injective) (by
    rw [hte, maximalIdeal_eq_normLtOneIdeal hd.loc]
    refine le_antisymm (Ideal.span_le.2 ?_) fun s hs => hd.max s ((mem_normLtOneIdeal_iff hd.loc.le s).1 hs)
    rintro _ ⟨j, rfl⟩; exact (mem_normLtOneIdeal_iff hd.loc.le _).2 (normValuation_lt_one_iff.1 (C.params_mem_and_valuation_lt_one _).2)) (fun j => j = finSumFinEquiv (.inl i))).1
  have e : (coordInClosure C ∘ (paramToIdx C ∘ finSumFinEquiv.symm)) '' {j | j = finSumFinEquiv (.inl i)} = {coordInClosure C (.inl i)} := by
    rw [Set.setOf_eq_eq_singleton, Set.image_singleton]; simp [paramToIdx]
  rw [e] at h
  rintro a ha b hb ⟨y, hy, e⟩
  have := h.mem_or_mem (x := ⟨a, ha⟩) (y := ⟨b, hb⟩) (Ideal.mem_span_singleton'.2 ⟨⟨y, hy⟩, Subtype.ext (by
    change y * C.x i = a * b; rw [e, mul_comm])⟩)
  refine this.imp (fun h => ?_) fun h => ?_ <;>
  · obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 h
    exact ⟨z, z.2, by rw [mul_comm]; exact (congrArg Subtype.val hz).symm⟩

omit [CompleteSpace Ω] in
theorem eq_zero_of_sum_pMonomial_eq_zero_of_mem_closure (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) (p : ℕ) [Fact p.Prime] [CharP Ω p]
    (C : ValuationChart (normValuation Ω) K) (hT : Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.IsThick (normValuation Ω) K) (a : (C.CoordinateIndex → Fin p) → Ω) (ha : ∀ I, a I ∈ closure (K : Set Ω))
    (h : ∑ I, pMonomial p C.coords I * a I ^ p = 0) (I) : a I = 0 := by
  classical
  obtain ⟨c, hc, hb⟩ := AdmissibleGaussIdeals.exists_pos_mul_valuation_pow_le_sum_pMonomial (isThickPBasisRing_comap_chartRing p hk C hT)
  let E := (finIdxEquiv C).arrowCongr (Equiv.refl (Fin p))
  have hcl : IsClosed {a : (C.CoordinateIndex → Fin p) → Ω | (c : ℝ) * ‖a I‖ ^ p ≤ ‖∑ I, pMonomial p C.coords I * a I ^ p‖} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have hsub : Set.pi Set.univ (fun _ => (K : Set Ω)) ⊆ {a : (C.CoordinateIndex → Fin p) → Ω | (c : ℝ) * ‖a I‖ ^ p ≤ ‖∑ I, pMonomial p C.coords I * a I ^ p‖} := by
    intro b hb'
    have := hb (fun J => ⟨b (E J), hb' _ trivial⟩) (E.symm I)
    have e : ((∑ J, pMonomial p (coordInField C ∘ finIdxEquiv C) J * (⟨b (E J), hb' _ trivial⟩ : K) ^ p : K) : Ω) = ∑ I, pMonomial p C.coords I * b I ^ p := by
      push_cast
      refine Fintype.sum_equiv E _ _ fun J => ?_
      congr 1
      simp only [pMonomial]; push_cast
      exact Fintype.prod_equiv (finIdxEquiv C) _ _ fun i => by simp [E, coordInField]
    have h2 : c * normValuation Ω (b (E (E.symm I))) ^ p ≤ normValuation Ω ((_ : K) : Ω) := this
    rw [e, Equiv.apply_symm_apply] at h2
    exact_mod_cast h2
  have := closure_minimal hsub hcl (by rw [closure_pi_set]; exact fun J _ => ha J)
  rw [Set.mem_setOf_eq, h, norm_zero] at this
  have hc' : (0 : ℝ) < c := hc
  have : ‖a I‖ ^ p ≤ 0 := by nlinarith [pow_nonneg (norm_nonneg (a I)) p]
  exact norm_eq_zero.1 (pow_eq_zero_iff (Fact.out : p.Prime).ne_zero |>.1 (le_antisymm this (by positivity)))

omit [CompleteSpace Ω] in
theorem centerRingClosure_le_topologicalClosure {p : ℕ} (C : ValuationChart (normValuation Ω) K) (hd : IsNoetherianLocalClosure p C) (R : Subring Ω) (hR : R ≤ centerRingClosure C)
    (h0 : ∀ f ∈ C.R, ∃ g ∈ R, ‖f - g‖ < 1)
    (h1 : ∀ j, ∃ g : centerRingClosure C, (g : Ω) ∈ R ∧ (toCenterRingClosure C ∘ paramInRing C) j - g ∈ Ideal.span (Set.range (toCenterRingClosure C ∘ paramInRing C)) ^ 2) :
    centerRingClosure C ≤ R.topologicalClosure := by
  set J := Ideal.span (Set.range (toCenterRingClosure C ∘ paramInRing C))
  have P0 : ∀ f : centerRingClosure C, ∃ g : centerRingClosure C, (g : Ω) ∈ R ∧ f - g ∈ J := fun f => by
    obtain ⟨r, hr⟩ := hd.res f
    obtain ⟨g, hg, h⟩ := h0 r r.2
    refine ⟨⟨g, hR hg⟩, hg, hd.max _ ?_⟩
    change ‖(f : Ω) - g‖ < 1
    rw [show (f : Ω) - g = (f - r) + (r - g) by ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hr h)
  have P1 : ∀ f ∈ J, ∃ g ∈ J, (g : Ω) ∈ R ∧ f - g ∈ J ^ 2 := fun f hf => by
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      obtain ⟨g, hg, h⟩ := h1 j
      refine ⟨g, ?_, hg, h⟩
      rw [← sub_sub_cancel ((toCenterRingClosure C ∘ paramInRing C) j) g]
      exact J.sub_mem (Ideal.subset_span ⟨j, rfl⟩) (Ideal.pow_le_self two_ne_zero h)
    | zero => exact ⟨0, J.zero_mem, R.zero_mem, by simp⟩
    | add x y _ _ ix iy =>
      obtain ⟨g, a1, a2, a3⟩ := ix; obtain ⟨g', b1, b2, b3⟩ := iy
      exact ⟨g + g', J.add_mem a1 b1, R.add_mem a2 b2, by rw [add_sub_add_comm]; exact Ideal.add_mem _ a3 b3⟩
    | smul a x _ ix =>
      obtain ⟨g, a1, a2, a3⟩ := ix; obtain ⟨g', b2, b3⟩ := P0 a
      refine ⟨g' * g, J.mul_mem_left _ a1, R.mul_mem b2 a2, ?_⟩
      rw [smul_eq_mul, show a * x - g' * g = a * (x - g) + (a - g') * g by ring]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ a3) (pow_two J ▸ Ideal.mul_mem_mul b3 a1)
  have PN : ∀ N : ℕ, ∀ f ∈ J ^ N, ∃ g ∈ J ^ N, (g : Ω) ∈ R ∧ f - g ∈ J ^ (N + 1) := fun N => by
    induction N with
    | zero => intro f _; obtain ⟨g, a, b⟩ := P0 f; exact ⟨g, by simp, a, by simpa using b⟩
    | succ N ih =>
      intro f hf
      rw [pow_succ] at hf
      refine Submodule.mul_induction_on hf (fun a ha b hb => ?_) ?_
      · obtain ⟨g, a1, a2, a3⟩ := ih a ha; obtain ⟨g', b1, b2, b3⟩ := P1 b hb
        refine ⟨g * g', pow_succ J N ▸ Ideal.mul_mem_mul a1 b1, R.mul_mem a2 b2, ?_⟩
        rw [show a * b - g * g' = (a - g) * b + g * (b - g') by ring]
        exact Ideal.add_mem _ (pow_succ J (N + 1) ▸ Ideal.mul_mem_mul a3 hb) (pow_add J N 2 ▸ Ideal.mul_mem_mul a1 b3)
      · rintro x y ⟨g, a1, a2, a3⟩ ⟨g', b1, b2, b3⟩
        exact ⟨g + g', Ideal.add_mem _ a1 b1, R.add_mem a2 b2, by rw [add_sub_add_comm]; exact Ideal.add_mem _ a3 b3⟩
  have Q : ∀ (N : ℕ) (f : centerRingClosure C), ∃ g : centerRingClosure C, (g : Ω) ∈ R ∧ f - g ∈ J ^ N := fun N f => by
    induction N with
    | zero => exact ⟨0, R.zero_mem, by simp⟩
    | succ N ih =>
      obtain ⟨g, a, b⟩ := ih; obtain ⟨g', -, a', b'⟩ := PN N _ b
      exact ⟨g + g', R.add_mem a a', by rw [← sub_sub]; exact b'⟩
  obtain ⟨δ, d0, d1, hδ⟩ := exists_norm_le_lt_one (F := Ω) (fun j => ((toCenterRingClosure C ∘ paramInRing C) j : Ω)) fun j => normValuation_lt_one_iff.1 (C.params_mem_and_valuation_lt_one _).2
  intro f hf
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε d1
  obtain ⟨g, a, b⟩ := Q N ⟨f, hf⟩
  exact ⟨g, a, by rw [dist_eq_norm]; exact (norm_le_pow_of_mem_span_pow (centerRingClosure C).subtype (fun x => hd.loc.le x x.2) _ d0 hδ N _ b).trans_lt hN⟩

omit [CompleteSpace Ω] in
theorem exists_eq_add_pow_mul_of_mem_centerRingClosure {p : ℕ} (C₂ : ValuationChart (normValuation Ω) K) (hd : IsNoetherianLocalClosure p C₂) (S : Subring Ω) (hS : centerRingClosure C₂ ≤ S) {μ : Ω}
    (hμ : ∀ f ∈ C₂.R, ‖f‖ < 1 → ∃ s ∈ S, f = μ * s) (N : ℕ) {z : Ω} (hz : z ∈ centerRingClosure C₂) :
    ∃ r ∈ C₂.R, ∃ s ∈ S, z = r + μ ^ N * s := by
  set J := Ideal.span (Set.range (toCenterRingClosure C₂ ∘ paramInRing C₂))
  have h1 : ∀ f ∈ J, ∃ s ∈ S, (f : Ω) = μ * s := fun f hf => by
    induction hf using Submodule.span_induction with
    | mem x hx => obtain ⟨j, rfl⟩ := hx; exact hμ _ (paramInRing C₂ j).2 (normValuation_lt_one_iff.1 (C₂.params_mem_and_valuation_lt_one _).2)
    | zero => exact ⟨0, S.zero_mem, by simp⟩
    | add x y _ _ ix iy =>
      obtain ⟨s, a, b⟩ := ix; obtain ⟨s', a', b'⟩ := iy
      exact ⟨s + s', S.add_mem a a', by rw [Subring.coe_add, b, b', mul_add]⟩
    | smul c x _ ix =>
      obtain ⟨s, a, b⟩ := ix
      exact ⟨c * s, S.mul_mem (hS c.2) a, by rw [smul_eq_mul, Subring.coe_mul, b]; ring⟩
  have h2 : ∀ N : ℕ, ∀ f ∈ J ^ N, ∃ s ∈ S, (f : Ω) = μ ^ N * s := fun N => by
    induction N with
    | zero => exact fun f _ => ⟨f, hS f.2, by simp⟩
    | succ N ih =>
      intro f hf
      rw [pow_succ] at hf
      refine Submodule.mul_induction_on hf (fun a ha b hb => ?_) ?_
      · obtain ⟨s, a1, a2⟩ := ih a ha; obtain ⟨s', b1, b2⟩ := h1 b hb
        exact ⟨s * s', S.mul_mem a1 b1, by rw [Subring.coe_mul, a2, b2]; ring⟩
      · rintro x y ⟨s, a, b⟩ ⟨s', a', b'⟩
        exact ⟨s + s', S.add_mem a a', by rw [Subring.coe_add, b, b', mul_add]⟩
  obtain ⟨r, hr⟩ := hd.dec N ⟨z, hz⟩
  obtain ⟨s, a, b⟩ := h2 N _ hr
  exact ⟨r, r.2, s, a, by rw [← b]; change z = r + (z - r); ring⟩

end Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization

end PMonomialExpansion

section ValuationChartHenselization

open IntermediateField
open scoped NNReal
universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts Desingularization.LogResolution.ThickLocalUniformization.henselValues Desingularization.LogResolution.FFiniteRings.SharpClosureProperties
open Desingularization.LogResolution.PushedBall (normValuation adjoinTuple IsGaussTuple)

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness Desingularization.LogResolution.ThickLocalUniformization.MonomialDenominators

theorem exists_valuationChart_localHenselization_eq [CompleteSpace Ω] [IsAlgClosed Ω] [Fact (ringExpChar Ω).Prime] [CharP Ω (ringExpChar Ω)]
    (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) {κ κ' : Subfield Ω} {K : IntermediateField k Ω} {A₁ A₂ A' : Subalgebra k Ω}
    {C₂ C₀ : ValuationChart (normValuation Ω) K} {ϑ : K →ₐ[k] Ω} {hκ : ∀ c : κ, (c : Ω) ∈ K} {C' : ValuationChart (normValuation Ω) ϑ.fieldRange} {S' : Finset Ω}
    (hκ' : ∀ z, z ∈ κ' ↔ ∃ c : κ, ϑ ⟨c, hκ c⟩ = z) (hlk : ∃ ρ : ℝ, ρ < 1 ∧ ∀ c : κ, ‖ϑ ⟨c, hκ c⟩ - c‖ ≤ ρ)
    (hT : Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.IsThick (normValuation Ω) K) (hT' : Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.IsThick (normValuation Ω) ϑ.fieldRange) (hr0 : 0 < C'.r) (hA₂ : IsAffineModel κ (normValuation Ω) K A₂)
    (hR₂ : C₂.R = centerSubalgebra (normValuation Ω) A₂) (hG' : C'.IsCenterOfFiniteType κ') (hG₀ : C₀.IsCenterOfFiniteType κ) (h20 : C₂.R ≤ C₀.R) (hr : C'.r = C₀.r)
    (hϑ : ∀ f : K, (f : Ω) ∈ A₁ → ϑ f ∈ localHenselization κ C₂.R) (h2l : C₂.R ≤ (isBoundedAlgebraOverGround_centerRing (p := ringExpChar Ω) hG').henselizationSubalgebra)
    (hDen : C'.HasMonomialDenominators ((A₁.comap K.val).map ϑ)) (hS' : A' = Algebra.adjoin k ((κ' : Set Ω) ∪ S'))
    (hR' : C'.R = centerSubalgebra (normValuation Ω) A') (h0H : ∀ f ∈ C₀.R, f ∈ centerRingClosure C')
    (hmono : ∀ b ∈ C₀.R, IsUnitTimesMonomial (normValuation Ω) (centerRingClosure C') C'.x b → C₀.IsMonomial b)
    (hden : ∀ f ∈ C₀.R, ∃ b ∈ C₂.R, IsUnitTimesMonomial (normValuation Ω) (centerRingClosure C') C'.x b ∧ f * b ∈ C₂.R)
    (hx₂ : ∀ i, IsUnitTimesMonomial (normValuation Ω) (centerRingClosure C') C'.x (C₂.x i)) (hS'q : ∀ f ∈ S', ∃ g ∈ C₀.R, ‖f - g‖ < 1)
    (hκl : ∀ c : κ, ϑ ⟨c, hκ c⟩ ∈ localHenselization κ C₂.R)
    (htt : ∀ i, ∃ g ∈ C₀.R, ∃ z ∈ centerRingClosure C', g = C'.coords i + (∏ l, C'.x l) ^ ringExpChar Ω * z)
    (hun : ∀ i, ∃ e ∈ centerRingClosure C', normValuation Ω e = 1 ∧ C₀.x (Fin.cast hr i) = C'.x i * e) :
    ∃ C₀ : ValuationChart (normValuation Ω) K, C₀.IsCenterOfFiniteType κ ∧ C₀.HasMonomialDenominators A₂ ∧ C₂.IsDominatedBy C₀ ∧ localHenselization κ C₀.R = localHenselization κ' C'.R ∧
      ∃ hr : C'.r = C₀.r, ∀ i, C'.x i / C₀.x (Fin.cast hr i) ∈ localHenselization κ C₀.R ∧ ‖C'.x i / C₀.x (Fin.cast hr i)‖ = 1 := by
  classical
  set H' := isBoundedAlgebraOverGround_centerRing (p := ringExpChar Ω) hG'
  have H₀ : IsBoundedAlgebraOverGround (ringExpChar Ω) κ C₀.R := isBoundedAlgebraOverGround_centerRing hG₀
  have hd' := isNoetherianLocalClosure_centerRing hk (ringExpChar Ω) C' hT'
  have hD₂ : C₀.HasMonomialDenominators C₂.R := ⟨h20, fun f hf => by
    obtain ⟨b, hb, h1, h2⟩ := hden f hf; exact ⟨b, hb, hmono b (h20 hb) h1, h2⟩⟩
  have hA2 : A₂ ≤ C₂.R := hR₂ ▸ le_centerSubalgebra A₂
  have hDA : C₀.HasMonomialDenominators A₂ := hD₂.of_hasMonomialDenIn (hA2.trans h20) fun g hg => by
    rw [hR₂] at hg
    obtain ⟨u, hu, d, hd, h1, rfl⟩ := hg
    exact ⟨d, hd, C₀.isMonomial_of_valuation_eq_one (h20 (hA2 hd)) h1, by rw [div_mul_cancel₀ _ (ne_zero_of_valuation_eq_one h1)]; exact hu⟩
  have hHH : centerRingClosure C' ≤ centerRingClosure C₀ := by
    refine centerRingClosure_le_topologicalClosure C' hd' C₀.R.toSubring h0H ?_ fun j => ?_
    · let T : Subalgebra k Ω :=
        { carrier := {f | ‖f‖ ≤ 1 ∧ ∃ g ∈ C₀.R, ‖f - g‖ < 1}
          mul_mem' := by
            rintro a b ⟨a1, g, hg, a2⟩ ⟨b1, g', hg', b2⟩
            refine ⟨by rw [norm_mul]; exact mul_le_one₀ a1 (norm_nonneg _) b1, g * g', mul_mem hg hg', ?_⟩
            rw [show a * b - g * g' = a * (b - g') + (a - g) * g' by ring]
            refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_) <;> rw [norm_mul]
            exacts [(mul_le_of_le_one_left (norm_nonneg _) a1).trans_lt b2,
              (mul_le_of_le_one_right (norm_nonneg _) (H₀.le _ hg')).trans_lt a2]
          add_mem' := by
            rintro a b ⟨a1, g, hg, a2⟩ ⟨b1, g', hg', b2⟩
            refine ⟨DualDerivations.norm_add_le_of_le a1 b1, g + g', add_mem hg hg', ?_⟩
            rw [add_sub_add_comm]; exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt a2 b2)
          algebraMap_mem' := fun c => ⟨H₀.le _ (C₀.R.algebraMap_mem c), _, C₀.R.algebraMap_mem c, by simp⟩ }
      have hA'R : A' ≤ C'.R := hR' ▸ le_centerSubalgebra A'
      have hA : A' ≤ T := by
        rw [hS'] at hA'R ⊢
        refine Algebra.adjoin_le fun x hx => ⟨H'.le _ (hA'R (Algebra.subset_adjoin hx)), ?_⟩
        rcases hx with hx | hx
        · obtain ⟨c, rfl⟩ := (hκ' x).1 hx
          obtain ⟨ρ, h1, h2⟩ := hlk
          exact ⟨c, H₀.gr _ c.2, (h2 c).trans_lt h1⟩
        · exact hS'q x hx
      intro f hf
      rw [hR'] at hf
      obtain ⟨u, hu, d, hd, h1, rfl⟩ := hf
      obtain ⟨-, g, hg, h2⟩ := hA hd
      have d1 := normValuation_eq_one_iff.1 h1
      have g1 := norm_eq_one_of_norm_sub_lt_one d1 h2
      have d0 : d ≠ 0 := ne_zero_of_valuation_eq_one h1
      have g0 : g ≠ 0 := norm_ne_zero_iff.1 (by rw [g1]; exact one_ne_zero)
      have : d⁻¹ ∈ T := ⟨by rw [norm_inv, d1, inv_one], g⁻¹, C₀.inv_mem hg (normValuation_eq_one_iff.2 g1), by
        rw [show d⁻¹ - g⁻¹ = -(d - g) * (d⁻¹ * g⁻¹) by field_simp; ring, norm_mul, norm_neg, norm_mul, norm_inv, norm_inv, d1, g1]
        simpa using h2⟩
      rw [div_eq_mul_inv]; exact (mul_mem (hA hu) this).2
    · obtain ⟨g, hg, z, hz, e⟩ := htt (paramToIdx C' (finSumFinEquiv.symm j))
      refine ⟨⟨g, h0H g hg⟩, hg, ?_⟩
      let xH : Fin C'.r → centerRingClosure C' := fun l => toCenterRingClosure C' (paramInRing C' (finSumFinEquiv (.inl l)))
      have ex : ∀ l, (xH l : Ω) = C'.x l := fun l => by
        change C'.params (finSumFinEquiv.symm (finSumFinEquiv (.inl l))) = _
        rw [Equiv.symm_apply_apply]; rfl
      have : (toCenterRingClosure C' ∘ paramInRing C') j - ⟨g, h0H g hg⟩ = -((∏ l, xH l) ^ ringExpChar Ω * ⟨z, hz⟩) := Subtype.ext (by
        push_cast [ex]
        rw [e, ← params_eq_coords_paramToIdx]; change C'.params _ - _ = _; ring)
      rw [this]
      refine neg_mem (Ideal.mul_mem_right _ _ (Ideal.pow_le_pow_right (Fact.out : (ringExpChar Ω).Prime).two_le
        (Ideal.pow_mem_pow ?_ _)))
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ ⟨0, hr0⟩)]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨_, rfl⟩)
  have h0l : C₀.R ≤ H'.henselizationSubalgebra := fun f hf => by
    obtain ⟨b, hb, h1, h2⟩ := hden f hf
    have b0 : b ≠ 0 := (hmono b (h20 hb) h1).ne_zero
    rw [← mul_div_cancel_right₀ f b0]
    exact H'.mem_henselizationSubalgebra_iff.2 (div_mem_localHenselization_of_mem_closure hk _ hG' hT' (H'.mem_henselizationSubalgebra_iff.1 (h2l h2)) (H'.mem_henselizationSubalgebra_iff.1 (h2l hb)) (by rw [mul_div_cancel_right₀ f b0]; exact h0H f hf))
  have hC'H : ∀ f ∈ C'.R, f ∈ centerRingClosure C' := fun f hf => C'.R.toSubring.le_topologicalClosure hf
  have h'l : C'.R ≤ H₀.henselizationSubalgebra := fun f hf => by
    obtain ⟨_, ⟨b, hb, rfl⟩, mb, a, ha, hab⟩ := hDen.2 f hf
    have e : f = ϑ a / ϑ b := (eq_div_iff (show ϑ b ≠ 0 from mb.ne_zero)).2 hab.symm
    rw [e]
    exact H₀.mem_henselizationSubalgebra_iff.2 (div_mem_localHenselization_of_mem_closure hk _ hG₀ hT (localHenselization_mono κ h20 (hϑ a ha)) (localHenselization_mono κ h20 (hϑ b hb)) (e ▸ hHH (hC'H f hf)))
  let lam : κ →+* Ω := ϑ.toRingHom.comp (κ.subtype.codRestrict K.toSubfield hκ)
  have hlam : lam.fieldRange = κ' := by ext z; rw [hκ']; rfl
  let E : κ ≃+* κ' := lam.rangeRestrictFieldEquiv.trans (RingEquiv.subfieldCongr hlam)
  let lam' : κ' →+* Ω := κ.subtype.comp E.symm.toRingHom
  have hlam' : lam'.fieldRange = κ := by
    ext z
    exact ⟨fun ⟨c, hc⟩ => hc ▸ (E.symm c).2, fun hz => ⟨E ⟨z, hz⟩, by simp [lam']⟩⟩
  have heq : localHenselization κ C₀.R = localHenselization κ' C'.R := by
    apply Set.Subset.antisymm
    · have := H'.localHenselization_fieldRange_subset lam' (hlk.imp fun ρ h => ⟨h.1, fun c => by
        obtain ⟨c, rfl⟩ := E.surjective c
        have : lam' (E c) = c := by simp [lam']
        rw [this, norm_sub_rev]; exact h.2 c⟩) (fun c => h0l (H₀.gr _ (E.symm c).2)) h0l
      rwa [hlam'] at this
    · have := H₀.localHenselization_fieldRange_subset lam hlk (fun c => H₀.mem_henselizationSubalgebra_iff.2 (localHenselization_mono κ h20 (hκl c))) h'l
      rwa [hlam] at this
  refine ⟨C₀, hG₀, hDA, ⟨hD₂, fun i => hmono _ (h20 (C₂.x_mem i).1) (hx₂ i)⟩, heq, hr, fun i => ?_⟩
  obtain ⟨e, he, h1, h⟩ := hun i
  have e' : C'.x i / C₀.x (Fin.cast hr i) = e⁻¹ := by
    have := C'.monomialCoords_ne_zero i
    have := ne_zero_of_valuation_eq_one h1
    rw [h]; field_simp
  refine ⟨div_mem_localHenselization_of_denominator_mem hk _ hG₀ hT (H₀.mem_henselizationSubalgebra_iff.1 (h'l (C'.x_mem i).1)) (C₀.mem_of_mem_centerRing (C₀.x_mem _).1) ?_, ?_⟩
  · rw [e']; exact hHH (hd'.loc.inv e he (normValuation_eq_one_iff.1 h1))
  · rw [e', norm_inv, normValuation_eq_one_iff.1 h1, inv_one]

end Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization

end ValuationChartHenselization

section ChartDescentOfMonomials

open IntermediateField
open scoped NNReal
universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts Desingularization.LogResolution.ThickLocalUniformization.henselValues Desingularization.LogResolution.FFiniteRings.SharpClosureProperties
open Desingularization.LogResolution.PushedBall (normValuation adjoinTuple IsGaussTuple)

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
open Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness Desingularization.LogResolution.ThickLocalUniformization.MonomialDenominators

omit [IsUltrametricDist Ω] in
theorem eq_of_hasPDegree_fieldRange (p : ℕ) [Fact p.Prime] [CharP Ω p] {K : IntermediateField k Ω} (ϑ : K →ₐ[k] Ω) {m n : ℕ}
    (h1 : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.HasPDegree p K m) (h2 : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.HasPDegree p ϑ.fieldRange n) : m = n := by
  haveI : CharP K p := RingHom.charP K.val.toRingHom Subtype.val_injective p
  haveI : CharP ϑ.fieldRange p := RingHom.charP ϑ.fieldRange.val.toRingHom Subtype.val_injective p
  obtain ⟨t, ht⟩ := h1
  exact (PBasisComponents.hasUniquePDegreeOfFrobeniusFinite (p := p) _ (PBasisComponents.frobeniusFiniteOfHasPDegree (p := p) _ n h2)).2 m n
    ⟨_, ValuationClosure.isPBasis_map_ringEquiv ht ϑ.equivFieldRange.toRingEquiv⟩ h2

theorem existsChartDescent_of_monomialProperties [CompleteSpace Ω] [IsAlgClosed Ω] (p : ℕ) [Fact p.Prime] [CharP Ω p]
    (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) (hM : MonomialProperties k Ω (normValuation Ω)) : ExistsChartDescent k Ω := by
  classical
  obtain rfl := LogJacobian.eq_ringExpChar_of_charP (Ω := Ω) p
  intro κ K A₁ A₂ C₂ ϑ hκ κ' C' hκ' hlk hT hT' hr hA₁ hA₂ hR₂ hG' hϑ hA₂l hm hDen hx₂
  have hG₂ : C₂.IsCenterOfFiniteType κ := ⟨A₂, hA₂, hR₂⟩
  have H' : IsBoundedAlgebraOverGround (ringExpChar Ω) κ' C'.R := isBoundedAlgebraOverGround_centerRing hG'
  have H₂ : IsBoundedAlgebraOverGround (ringExpChar Ω) κ C₂.R := isBoundedAlgebraOverGround_centerRing hG₂
  have hd' := isNoetherianLocalClosure_centerRing hk (ringExpChar Ω) C' hT'
  have hd₂ := isNoetherianLocalClosure_centerRing hk (ringExpChar Ω) C₂ hT
  have hR₂' : C₂.R = centerSubalgebra (normValuation Ω) A₂ := SetLike.ext' hR₂
  have lh' : ∀ {z}, z ∈ localHenselization κ' C'.R → z ∈ centerRingClosure C' := mem_centerRingClosure_of_mem_localHenselization C' (isNoetherianRing_centerRing_and_small_mem_pow hk _ C' hT').1
  have lh₂ : ∀ {z}, z ∈ localHenselization κ C₂.R → z ∈ centerRingClosure C₂ := mem_centerRingClosure_of_mem_localHenselization C₂ (isNoetherianRing_centerRing_and_small_mem_pow hk _ C₂ hT).1
  have h2l : C₂.R ≤ H'.henselizationSubalgebra := hR₂' ▸ H'.centerSubalgebra_le_of_le fun f hf => H'.mem_henselizationSubalgebra_iff.2 (hA₂l f hf)
  have h2H : ∀ f ∈ C₂.R, f ∈ centerRingClosure C' := fun f hf => lh' (H'.mem_henselizationSubalgebra_iff.1 (h2l hf))
  have hHH : centerRingClosure C₂ ≤ centerRingClosure C' := Subring.topologicalClosure_minimal _ h2H (Subring.isClosed_topologicalClosure _)
  have hC'H : ∀ f ∈ C'.R, f ∈ centerRingClosure C' := fun f hf => C'.R.toSubring.le_topologicalClosure hf
  let S : Subalgebra κ Ω := { centerRingClosure C' with algebraMap_mem' := fun c => h2H _ (H₂.gr _ c.2) }
  set μ := ∏ i, C'.x i with hμ
  have μ0 : μ ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => C'.monomialCoords_ne_zero i
  have μH : μ ∈ centerRingClosure C' := hC'H _ (prod_mem fun i _ => (C'.x_mem i).1)
  have μ1 : ‖μ‖ < 1 := by
    rw [hμ, ← Finset.mul_prod_erase _ _ (Finset.mem_univ ⟨0, hr⟩), norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (H'.le _ (prod_mem fun i _ => (C'.x_mem i).1))).trans_lt
      (normValuation_lt_one_iff.1 (C'.x_mem _).2)
  have hp0 : ringExpChar Ω ≠ 0 := (Fact.out : (ringExpChar Ω).Prime).ne_zero
  have small : ∀ z ∈ centerRingClosure C', ‖μ ^ ringExpChar Ω * z‖ < 1 := fun z hz => by
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_right (by positivity) (hd'.loc.le z hz)).trans_lt (pow_lt_one₀ (norm_nonneg _) μ1 hp0)
  have appr := fun N {z} (hz : z ∈ localHenselization κ C₂.R) => exists_eq_add_pow_mul_of_mem_centerRingClosure C₂ hd₂ (centerRingClosure C') hHH (μ := μ)
    (fun f hf h1 => ⟨f / μ, lh' (hm f hf h1), by field_simp⟩) N (lh₂ hz)
  obtain ⟨S₂, hS₂⟩ := hA₂.exists_finset_eq_adjoin_union
  let T₂ : Finset Ω := S₂ ∪ Finset.univ.image C₂.coords
  have hA2R : ∀ f ∈ A₂, f ∈ C₂.R := fun f hf => hR₂' ▸ le_centerSubalgebra A₂ hf
  have h22 : ∀ f ∈ A₂, f ∈ Algebra.adjoin κ (T₂ : Set Ω) := fun f hf =>
    Algebra.adjoin_mono (Finset.coe_subset.2 Finset.subset_union_left) ((mem_adjoin_union_iff_mem_adjoin hk κ _).1 (hS₂ ▸ hf))
  have h2R : ∀ f ∈ Algebra.adjoin κ (T₂ : Set Ω), f ∈ C₂.R := fun f hf => by
    have : Algebra.adjoin k ((κ : Set Ω) ∪ T₂) ≤ C₂.R := Algebra.adjoin_le (by
      rintro x (hx | hx)
      · exact H₂.gr x hx
      · rcases Finset.mem_union.1 hx with hx | hx
        · exact hA2R x (hS₂ ▸ Algebra.subset_adjoin (Or.inr hx))
        · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx; exact C₂.coords_mem i)
    exact this ((mem_adjoin_union_iff_mem_adjoin hk κ _).2 hf)
  have hcen : centerLocalizationSet (normValuation Ω) (Algebra.adjoin κ (T₂ : Set Ω) : Set Ω) = C₂.R := by
    ext x
    constructor
    · rintro ⟨g, hg, h, hh, h1, rfl⟩
      rw [div_eq_mul_inv]; exact mul_mem (h2R g hg) (C₂.inv_mem (h2R h hh) h1)
    · rw [hR₂]; rintro ⟨g, hg, h, hh, h1, rfl⟩; exact ⟨g, h22 g hg, h, h22 h hh, h1, rfl⟩
  have monoS : ∀ b, C'.IsMonomial b → IsUnitTimesMonomial (normValuation Ω) S C'.x b := fun b ⟨e, he, h1, α, hb⟩ => ⟨e, hC'H e he, h1, α, hb⟩
  have happ : ∀ f ∈ C'.R, ∃ q, (∃ z ∈ centerRingClosure C', f = q + μ ^ ringExpChar Ω * z) ∧ ∃ b ∈ Algebra.adjoin κ (T₂ : Set Ω),
      IsUnitTimesMonomial (normValuation Ω) S C'.x b ∧ q * b ∈ Algebra.adjoin κ (T₂ : Set Ω) := fun f hf => by
    obtain ⟨_, ⟨b, hb, rfl⟩, mb, a, ha, hab⟩ := hDen.2 f hf
    have hbR : ϑ b ∈ C'.R := hDen.1 ⟨b, hb, rfl⟩
    obtain ⟨N, hN⟩ := (hM _ C').2.2.1 _ hbR mb
    obtain ⟨a₀, ha₀, s, hs, ea⟩ := appr (N + ringExpChar Ω) (hϑ a ha)
    obtain ⟨b₀, hb₀, s', hs', eb⟩ := appr (N + ringExpChar Ω) (hϑ b hb)
    have b0 : ϑ b ≠ 0 := mb.ne_zero
    have hab' : ϑ a = f * ϑ b := hab
    set n := μ ^ N / ϑ b
    have hn : n ∈ centerRingClosure C' := hC'H _ hN
    let u := 1 - μ ^ ringExpChar Ω * (n * s')
    have huH : u ∈ centerRingClosure C' := sub_mem (one_mem _) (mul_mem (pow_mem μH _) (mul_mem hn hs'))
    have hu1 : normValuation Ω u = 1 := Valuation.map_one_sub_of_lt _ (normValuation_lt_one_iff.2 (small _ (mul_mem hn hs')))
    have u0 : u ≠ 0 := ne_zero_of_valuation_eq_one hu1
    have eb' : b₀ = ϑ b * u := by
      rw [eq_sub_of_add_eq eb.symm]; simp only [u, n]; field_simp; ring
    obtain ⟨g, hg, h, hh, h1, rfl⟩ : a₀ ∈ centerLocalizationSet (normValuation Ω) (Algebra.adjoin κ (T₂ : Set Ω) : Set Ω) := hcen ▸ ha₀
    obtain ⟨g', hg', h', hh', h1', e'⟩ : b₀ ∈ centerLocalizationSet (normValuation Ω) (Algebra.adjoin κ (T₂ : Set Ω) : Set Ω) := hcen ▸ hb₀
    have h0 := ne_zero_of_valuation_eq_one h1
    have h0' := ne_zero_of_valuation_eq_one h1'
    have eg : g' = ϑ b * u * h' := by rw [← eb', e']; field_simp
    refine ⟨g / h / (ϑ b * u), ⟨(n * s - f * (n * s')) * u⁻¹, mul_mem (sub_mem (mul_mem hn hs) (mul_mem (hC'H f hf)
      (mul_mem hn hs'))) (hd'.loc.inv u huH (normValuation_eq_one_iff.1 hu1)), ?_⟩, g' * h, mul_mem hg' hh, ?_, ?_⟩
    · have e1 : g / h = f * ϑ b - μ ^ (N + ringExpChar Ω) * s := by rw [← hab', ea]; ring
      rw [e1]; simp only [n]
      have : u = 1 - μ ^ ringExpChar Ω * (μ ^ N / ϑ b * s') := rfl
      field_simp
      rw [this]; field_simp; ring
    · rw [eg]
      have X := C'.monomialCoords_ne_zero
      exact isUnitTimesMonomial_mul X (isUnitTimesMonomial_mul X (isUnitTimesMonomial_mul X (monoS _ mb) (isUnitTimesMonomial_of_valuation_eq_one huH hu1)) (isUnitTimesMonomial_of_valuation_eq_one (h2H _ (h2R _ hh')) h1'))
        (isUnitTimesMonomial_of_valuation_eq_one (h2H _ (h2R _ hh)) h1)
    · rw [eg, show g / h / (ϑ b * u) * (ϑ b * u * h' * h) = g * h' by field_simp]; exact mul_mem hg hh'
  choose! q hq hqd using happ
  obtain ⟨A', hA', hR'⟩ := id hG'
  obtain ⟨S', hS'⟩ := hA'.exists_finset_eq_adjoin_union
  have hR'' : C'.R = centerSubalgebra (normValuation Ω) A' := SetLike.ext' hR'
  let Tg : Finset Ω := S' ∪ Finset.univ.image C'.coords
  have hTg : ∀ f ∈ Tg, f ∈ C'.R := fun f hf => by
    rcases Finset.mem_union.1 hf with hf | hf
    · exact hR'' ▸ le_centerSubalgebra A' (hS' ▸ Algebra.subset_adjoin (Or.inr hf))
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hf; exact C'.coords_mem i
  have hqH : ∀ f ∈ C'.R, q f ∈ centerRingClosure C' := fun f hf => by
    obtain ⟨z, hz, e⟩ := hq f hf
    rw [eq_sub_of_add_eq e.symm]; exact sub_mem (hC'H f hf) (mul_mem (pow_mem μH _) hz)
  obtain ⟨e⟩ : Nonempty (C'.CoordinateIndex ≃ C₂.CoordinateIndex) := Fintype.card_eq.1 (by
    rw [← Fintype.card_congr (finIdxEquiv C'), ← Fintype.card_congr (finIdxEquiv C₂), Fintype.card_fin, Fintype.card_fin]
    exact (eq_of_hasPDegree_fieldRange _ ϑ (chartCoordsSpanPBasis_of_charP _ hk K C₂).2 (chartCoordsSpanPBasis_of_charP _ hk _ C').2).symm)
  obtain ⟨T', R, t, hRc, hGeneratorsMem, hRS, hT'K, htR, htt, hun, hsp, hpb, hmax, hmono, hden⟩ :=
    exists_finiteType_center_with_pBasis (ringExpChar Ω) κ ϑ.fieldRange.toSubfield.topologicalClosure K.toSubfield H₂.ff C'.coords (C₂.coords ∘ e) C'.r Sum.inl
      (regularParamIndices _ _ _) S T₂ (T₂ ∪ Tg.image q) hr (fun x hx => closure_mono (fun y hy => C'.mem_of_mem_centerRing hy) hx) (fun c hc => hκ ⟨c, hc⟩)
      (fun f hf => normValuation_le_one_iff.2 (hd'.loc.le f hf)) (fun f hf h => hd'.loc.inv f hf (normValuation_eq_one_iff.1 h))
      (eq_zero_of_sum_pMonomial_eq_zero_of_mem_closure hk _ C' hT') (fun i => hC'H _ (C'.coords_mem i))
      (fun f hf => by
        obtain ⟨a, ha⟩ := (hd'.pb ⟨f, hf⟩).exists
        exact ⟨fun I => a I, fun I => (a I).2, by
          have := congrArg Subtype.val ha
          simp only [pMonomial] at this ⊢
          push_cast at this
          exact this⟩)
      (fun i => by simp [regularParamIndices]) (by
        rintro (i | j | l) h
        exacts [(C'.x_mem i).2, (C'.y_mem j).2, absurd rfl ((Finset.mem_filter.1 h).2 l)])
      (fun a ha h I hI => by
        rw [sum_pMonomial_filter_eq_sum_extendByZero] at h
        have := normValuation_lt_one_of_sum_residueCoords_lt_one C' hd' C'.W (fun l => hC'H _ (C'.W_mem l)) (by simp) _ (fun J => ha _) h fun l => I (.inr (.inr l))
        convert this using 3
        funext i
        rcases i with i | j | l
        exacts [Fin.ext (hI _ (by simp [regularParamIndices])), Fin.ext (hI _ (by simp [regularParamIndices])), rfl])
      (monomialCoords_dvd_or_dvd_of_dvd_mul _ C' hd') Finset.subset_union_left
      (Algebra.adjoin_le fun x hx => (Finset.mem_union.1 hx).elim (fun h => h2H _ (h2R _ (Algebra.subset_adjoin h))) fun h => by
        obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 h; exact hqH f (hTg f hf))
      (fun f => ⟨fun hf => by
        obtain ⟨g, hg, h, hh, e⟩ := (hA₂.2.2 f).1 hf; exact ⟨g, h22 g hg, h, h22 h hh, e⟩,
        fun ⟨g, hg, h, hh, e⟩ => e ▸ K.div_mem (C₂.mem_of_mem_centerRing (h2R g hg)) (C₂.mem_of_mem_centerRing (h2R h hh))⟩)
      (fun i => Algebra.subset_adjoin (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
      (by
        rw [hcen]; intro f hf
        obtain ⟨a, ha⟩ := (isPBasis_comp_equiv e (isPBasis_coordInRing C₂ hk) ⟨f, hf⟩).exists
        exact ⟨fun I => a I, fun I => (a I).2, by have := congrArg Subtype.val ha; rw [Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.coe_sum_pMonomial_mul_pow] at this; exact this⟩)
      (fun f hf => (Finset.mem_union.1 hf).elim
        (fun h => ⟨1, one_mem _, isUnitTimesMonomial_one, by rw [mul_one]; exact Algebra.subset_adjoin h⟩) fun h => by
          obtain ⟨f', hf', rfl⟩ := Finset.mem_image.1 h; exact hqd f' (hTg f' hf'))
      (fun i => ⟨q (C'.coords i), Finset.mem_union_right _ (Finset.mem_image_of_mem _
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))), hq _ (C'.coords_mem i)⟩)
  have hAR : ∀ f ∈ Algebra.adjoin κ (T' : Set Ω), f ∈ R := fun f hf => by
    have : f ∈ (R : Set Ω) := hRc ▸ le_centerLocalization (v := normValuation Ω) _ hf
    exact this
  have h2T : Algebra.adjoin κ (T₂ : Set Ω) ≤ Algebra.adjoin κ (T' : Set Ω) :=
    Algebra.adjoin_le fun x hx => hGeneratorsMem x (Finset.mem_union_left _ hx)
  let A₀ := Algebra.adjoin k ((κ : Set Ω) ∪ T')
  have m0 : ∀ f, f ∈ A₀ ↔ f ∈ Algebra.adjoin κ (T' : Set Ω) := fun f => mem_adjoin_union_iff_mem_adjoin hk κ _
  have hA₀K : A₀ ≤ K.toSubalgebra := Algebra.adjoin_le (by rintro x (hx | hx); exacts [hκ ⟨x, hx⟩, hT'K x hx])
  have hA₀ : IsAffineModel κ (normValuation Ω) K A₀ := ⟨⟨fun c hc => Algebra.subset_adjoin (Or.inl hc), hA₂.1.2.1, T', rfl⟩,
    fun f hf => normValuation_le_one_iff.2 (hd'.loc.le f (hRS (hAR f ((m0 f).1 hf)))), fun f => ⟨fun hf => by
      obtain ⟨g, hg, h, hh, e⟩ := (hA₂.2.2 f).1 hf
      exact ⟨g, (m0 g).2 (h2T (h22 g hg)), h, (m0 h).2 (h2T (h22 h hh)), e⟩,
      fun ⟨g, hg, h, hh, e⟩ => e ▸ K.div_mem (hA₀K hg) (hA₀K hh)⟩⟩
  have mR : ∀ f, f ∈ centerSubalgebra (normValuation Ω) A₀ ↔ f ∈ R := fun f => by
    change _ ↔ f ∈ (R : Set Ω)
    rw [hRc]
    exact ⟨fun ⟨g, hg, h, hh, e⟩ => ⟨g, (m0 g).1 hg, h, (m0 h).1 hh, e⟩, fun ⟨g, hg, h, hh, e⟩ => ⟨g, (m0 g).2 hg, h, (m0 h).2 hh, e⟩⟩
  have h2R₀ : C₂.R ≤ centerSubalgebra (normValuation Ω) A₀ := fun f hf => by
    obtain ⟨g, hg, h, hh, e⟩ : f ∈ centerLocalizationSet (normValuation Ω) (Algebra.adjoin κ (T₂ : Set Ω) : Set Ω) := hcen ▸ hf
    exact ⟨g, (m0 g).2 (h2T hg), h, (m0 h).2 (h2T hh), e⟩
  have tt : ∀ i, ‖t i - C'.coords i‖ < 1 := fun i => by
    obtain ⟨z, hz, e⟩ := htt i; rw [e, add_sub_cancel_left]; exact small z hz
  have tlt : ∀ i ∈ regularParamIndices C'.r C'.c C'.s, normValuation Ω (t i) < 1 := fun i hi => by
    rw [show t i = (t i - C'.coords i) + C'.coords i by ring]
    refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (normValuation_lt_one_iff.2 (tt i)) ?_)
    rcases i with i | j | l
    exacts [(C'.x_mem i).2, (C'.y_mem j).2, absurd rfl ((Finset.mem_filter.1 hi).2 l)]
  have wx : ∀ i, normValuation Ω (t (.inl i)) = normValuation Ω (C'.x i) := fun i => by
    obtain ⟨e, -, h1, h⟩ := hun i; rw [h, map_mul, h1, mul_one]; rfl
  have hvi : Desingularization.MultiplicativelyIndependentValues (normValuation Ω) fun i => t (.inl i) := ⟨fun i h => C'.monomialCoords_ne_zero i (by
    have := wx i; rw [show t (.inl i) = 0 from h, map_zero] at this; exact (Valuation.zero_iff _).1 this.symm), fun a h => C'.valIndep.2 a (by simpa only [wx] using h)⟩
  let C₀ : ValuationChart (normValuation Ω) K :=
    { r := C'.r, c := C'.c, s := C'.s, x := fun i => t (.inl i), y := fun j => t (.inr (.inl j)), W := fun l => t (.inr (.inr l))
      R := centerSubalgebra (normValuation Ω) A₀, aff := ⟨κ, A₀, hA₀, rfl⟩
      x_mem := fun i => ⟨(mR _).2 (htR _), tlt _ (by simp [regularParamIndices])⟩
      y_mem := fun i => ⟨(mR _).2 (htR _), tlt _ (by simp [regularParamIndices])⟩
      W_mem := fun i => (mR _).2 (htR _)
      max_eq := fun f hf h1 => by
        obtain ⟨a, ha, e⟩ := hmax f ((mR f).1 hf) h1
        exact ⟨fun i => a (.inl i), fun j => a (.inr (.inl j)), fun _ => (mR _).2 (ha _), fun _ => (mR _).2 (ha _), by rw [e, sum_regularParamIndices]⟩
      valIndep := hvi
      r_eq := Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions.eq_rationalRank_restrict (fun i => centerSubalgebra_le_toSubalgebra hA₀K ((mR _).2 (htR _))) hvi fun f hf f0 => by
        have hcl : f ∈ closure (ϑ.fieldRange : Set Ω) := by
          obtain ⟨g, hg, h, hh, -, rfl⟩ := C₂.exists_eq_div hf
          exact ϑ.fieldRange.toSubfield.topologicalClosure.div_mem (closure_mono (fun y hy => C'.mem_of_mem_centerRing hy) (h2H g hg))
            (closure_mono (fun y hy => C'.mem_of_mem_centerRing hy) (h2H h hh))
        obtain ⟨f', hf', hd⟩ := Metric.mem_closure_iff.1 hcl _ (norm_pos_iff.2 f0)
        have e : normValuation Ω f' = normValuation Ω f := Valuation.map_eq_of_sub_lt _ (by
          rw [dist_comm, dist_eq_norm] at hd; exact_mod_cast hd)
        obtain ⟨n, hn, α, h⟩ := Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions.monomialValuesSpan_monomialCoords_of_algebraMap_mem_bot hk C' f' hf' (by rintro rfl; rw [map_zero] at e; exact f0 ((Valuation.zero_iff _).1 e.symm))
        exact ⟨n, hn, α, by rw [← e, h]; simp only [laurentMonomial, map_prod, map_zpow₀, wx]⟩
      res_pb := fun f hf => by
        obtain ⟨a, ha, e⟩ := hsp f ((mR f).1 hf)
        refine ⟨fun J => a (extendByZero J), fun J => (mR _).2 (ha _), ?_⟩
        rw [← sum_pMonomial_filter_eq_sum_extendByZero, e, ← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun I : C'.CoordinateIndex → Fin (ringExpChar Ω) => ∀ i ∈ regularParamIndices C'.r C'.c C'.s, (I i : ℕ) = 0), add_sub_cancel_left]
        refine Valuation.map_sum_lt _ one_ne_zero fun I hI => ?_
        have := (Finset.mem_filter.1 hI).2
        simp only [not_forall] at this
        obtain ⟨i, hi, h0⟩ := this
        rw [pMonomial, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), mul_assoc, map_mul, map_pow]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' (normValuation_le_one_iff.2 (hd'.loc.le _ (hRS (mul_mem
          (prod_mem fun _ _ => pow_mem (htR _) _) (pow_mem (ha I) _)))))) (pow_lt_one₀ zero_le (tlt i hi) h0)
      res_pind := fun g hg h => normValuation_lt_one_of_sum_residueCoords_lt_one C' hd' _ (fun l => hRS (htR _)) (fun l => tt (.inr (.inr l))) g
        (fun J => hRS ((mR _).1 (hg J))) h
      res_int := fun f hf h1 => (C₂.res_int f hf h1).imp fun G hG => ⟨hG.1, fun i => h2R₀ (hG.2.1 i), hG.2.2⟩
      pb := fun f hf => by
        have e : Sum.elim (fun i => t (.inl i)) (Sum.elim (fun j => t (.inr (.inl j))) fun l => t (.inr (.inr l))) = t := by
          funext i; rcases i with i | j | l <;> rfl
        rw [e]; exact hpb f hf }
  exact exists_valuationChart_localHenselization_eq hk hκ' hlk hT hT' hr hA₂ hR₂' hG' (C₀ := C₀) ⟨A₀, hA₀, rfl⟩ h2R₀ rfl hϑ h2l hDen hS' hR''
    (fun f hf => hRS ((mR f).1 hf))
    (fun b hb hm => by obtain ⟨e, he, h⟩ := hmono b ((mR b).1 hb) hm; exact ⟨e, (mR e).2 he, h⟩)
    (fun f hf => by obtain ⟨b, hb, h1, h2⟩ := hden f ((mR f).1 hf); exact ⟨b, h2R b hb, h1, h2R _ h2⟩)
    (fun i => by obtain ⟨a, h1, h2⟩ := hx₂ i; exact ⟨_, lh' h1, normValuation_eq_one_iff.2 h2, a, (div_mul_cancel₀ _
      (Finset.prod_ne_zero_iff.2 fun l _ => zpow_ne_zero _ (C'.monomialCoords_ne_zero l))).symm⟩)
    (fun f hf => by
      obtain ⟨z, hz, e⟩ := hq f (hTg f (Finset.mem_union_left _ hf))
      exact ⟨q f, (mR _).2 (hAR _ (hGeneratorsMem _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_union_left _ hf))))),
        by rw [sub_eq_of_eq_add' e]; exact small z hz⟩)
    (fun c => hϑ _ (hA₁.ground_subset _ c.2))
    (fun i => by obtain ⟨z, hz, e⟩ := htt i; exact ⟨t i, (mR _).2 (htR i), z, hz, e⟩) hun

end Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization

end ChartDescentOfMonomials
