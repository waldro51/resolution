module

public import Desingularization.LogResolution.ThickLocalUniformization.HenselValuesBasic
public import Desingularization.LogResolution.ThickLocalUniformization.MaximalIdealPowerApproximation
public import Desingularization.LogResolution.ThickLocalUniformization.CommonPresentation
public import Desingularization.LogResolution.ThickLocalUniformization.RepresentingSubringDefs
public import Desingularization.LogResolution.ThickLocalUniformization.HenselFunctionIdentityPrinciple

@[expose] public section

section ValuationLocalRing

open MvPolynomial IsLocalRing

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.henselValues
open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions

variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {κ : Subfield Ω} {R : Subring Ω}

omit [IsUltrametricDist Ω] in
theorem isUnit_iff_norm_eq_one (hR : IsValuationLocal R) (x : R) : IsUnit x ↔ ‖(x : Ω)‖ = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have h1 : ‖((u : R) : Ω)‖ * ‖((↑u⁻¹ : R) : Ω)‖ = 1 := by
      rw [← norm_mul, ← Subring.coe_mul, Units.mul_inv]; simp
    have h2 := hR.le _ (u : R).2
    have h3 := hR.le _ (↑u⁻¹ : R).2
    nlinarith [norm_nonneg ((u : R) : Ω), norm_nonneg ((↑u⁻¹ : R) : Ω)]
  · intro h
    have h0 : (x : Ω) ≠ 0 := by rintro h0; simp [h0] at h
    exact IsUnit.of_mul_eq_one ⟨_, hR.inv x x.2 h⟩ (Subtype.ext (by simp [h0]))

theorem isLocalRing_of_isValuationLocal (hR : IsValuationLocal R) : IsLocalRing R :=
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x => by
    rcases (hR.le x x.2).eq_or_lt with h | h
    · exact Or.inl ((isUnit_iff_norm_eq_one hR x).2 h)
    · exact Or.inr ((isUnit_iff_norm_eq_one hR _).2 (norm_eq_one_of_norm_sub_lt_one (x := 1) norm_one (by simpa using h)))

theorem maximalIdeal_eq_normLtOneIdeal (hR : IsValuationLocal R) : haveI := isLocalRing_of_isValuationLocal hR; maximalIdeal R = normLtOneIdeal R := by
  haveI := isLocalRing_of_isValuationLocal hR
  ext x
  rw [mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_norm_eq_one hR, mem_normLtOneIdeal_iff hR.le]
  exact ⟨fun h => lt_of_le_of_ne (hR.le x x.2) h, fun h => h.ne⟩

variable [CompleteSpace Ω] [IsAlgClosed Ω] {p e : ℕ} [Fact p.Prime] [CharP κ p] (t : TaylorDatum κ p e)

theorem tsum_mvPowerSeries_mem (hR : ∀ x ∈ R, ‖x‖ ≤ 1) (h : κ.toSubring ≤ R) (χ : κ →+* Ω) (hχ : ∀ c, χ c ∈ henselValues κ R)
    (hl : IsSmallTwistWithin t (henselValues κ R) χ) {N : ℕ} (z : Fin N → Ω) (hz : ∀ i, z i ∈ henselValues κ R) (hs : ∀ i, ‖z i‖ < 1)
    (ψ : MvPowerSeries (Fin N) κ) : ∑' d : Fin N →₀ ℕ, χ (ψ d) * ∏ i, z i ^ d i ∈ henselValues κ R := by
  let B := MvPolynomial (ULift.{u} (Fin N)) κ
  let π : B →+* Ω := eval₂Hom χ fun i => z i.down
  have hC : ∀ c, π (C c) = χ c := fun c => eval₂Hom_C _ _ c
  have hX : ∀ i, π (X i) = z i.down := fun i => eval₂Hom_X' _ _ i
  have hπ : ∀ b, π b ∈ subring κ R h := fun b => by
    induction b using MvPolynomial.induction_on with
    | C c => rw [hC]; exact hχ c
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
    | mul_X a i ha => rw [map_mul]; exact mul_mem ha (by rw [hX]; exact hz i.down)
  have hS : ∀ x ∈ subring κ R h, ‖x‖ ≤ 1 := fun x hx => (norm_le_one_and_exists_close_of_mem hR hx).1
  let J : Ideal B := (normLtOneIdeal (subring κ R h)).comap (π.codRestrict _ hπ)
  have hJ : ∀ b, b ∈ J ↔ ‖π b‖ < 1 := fun b => mem_normLtOneIdeal_iff hS _
  have hf := isPresentedFunctionWithResidue_tsum (F := Ω) (I := J) t (fun i ρ => ρ (X ⟨i⟩)) (fun i => X ⟨i⟩)
    (fun i => (hJ _).2 (by rw [hX]; exact hs i)) (fun i => (henselValues.closedUnderRingOperations κ J).1 _) ψ
  have hc : π.comp (algebraMap κ B) = χ := RingHom.ext hC
  have := apply_mem_of_isPresentedFunctionWithResidue t hR h hf π hπ (fun b hb => (hJ b).1 hb) (hc ▸ hl)
  simp only [hX] at this
  exact (show _ = _ from tsum_congr fun d => congrArg (· * _) (hC _)) ▸ this

theorem sub_div_mem_of_isPresentedFunctionWithResidue (hR : IsValuationLocal R) (h : κ.toSubring ≤ R) {A : Type u} [CommRing A] [Algebra κ A] {I : Ideal A}
    {f : (A →+* Ω) → Ω} {a₀ : A} (hf : IsPresentedFunctionWithResidue κ I f a₀) (π : A →+* Ω) (hπ : ∀ z, π z ∈ henselValues κ R) (hI : ∀ z ∈ I, ‖π z‖ < 1)
    (hl : IsSmallTwistWithin t (henselValues κ R) (π.comp (algebraMap κ A))) (μ : Ω) (hμ : ∀ z ∈ I, π z / μ ∈ henselValues κ R) :
    (f π - π a₀) / μ ∈ henselValues κ R := by
  classical
  let S := subring κ R h
  have hS : IsValuationLocal S := isValuationLocal_subring hR h
  haveI := isLocalRing_of_isValuationLocal hS
  have hA : IsAdmissible I π := ⟨fun a => (norm_le_one_and_exists_close_of_mem hR.le (hπ a)).1, hI⟩
  obtain ⟨P, z, hz, hfz⟩ := hf
  obtain ⟨y, hy, hyu⟩ := UniqueSolutionOnBall.existsUnique_isSolutionAt_of_isAdmissible P π hA
  have hyS : ∀ a, y a ∈ S := fun a => by
    have h1 : IsPresentedFunctionWithResidue κ I (fun ρ : A →+* Ω => if hρ : IsAdmissible I ρ then (UniqueSolutionOnBall.existsUnique_isSolutionAt_of_isAdmissible P ρ hρ).exists.choose a else 0) (P.y₀ a) :=
      ⟨P, X (Sum.inl a), by simp, fun ρ hρ y' hy' => by
        simp only [dif_pos hρ, eval₂_X, Sum.elim_inl]
        rw [(UniqueSolutionOnBall.existsUnique_isSolutionAt_of_isAdmissible P ρ hρ).unique (UniqueSolutionOnBall.existsUnique_isSolutionAt_of_isAdmissible P ρ hρ).exists.choose_spec hy']⟩
    have h2 := apply_mem_of_isPresentedFunctionWithResidue t hR.le h h1 π hπ hI hl
    simp only [dif_pos hA] at h2
    rwa [hyu _ (UniqueSolutionOnBall.existsUnique_isSolutionAt_of_isAdmissible P π hA).exists.choose_spec] at h2
  let ι : A →+* S := π.codRestrict S hπ
  let χ := π.comp (algebraMap κ A)
  let ev : ∀ l, MvPowerSeries (Fin (P.n l)) κ →+* S := fun l =>
    (evalSeriesHom χ (fun _ => hA.1 _) (fun i => y (P.arg l i)) (norm_solution_seriesArgument_lt_one hA hy l)).codRestrict S fun ψ =>
      tsum_mvPowerSeries_mem t hR.le h χ (fun _ => hπ _) hl _ (fun i => hyS _) (norm_solution_seriesArgument_lt_one hA hy l) ψ
  let w : Fin P.m → S := fun a => ⟨y a, hyS a⟩ - ι (P.y₀ a)
  let M : Ideal S :=
    { carrier := {x | (x : Ω) / μ ∈ S}
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb => by
        show ((a + b : S) : Ω) / μ ∈ S
        rw [Subring.coe_add, add_div]; exact add_mem ha hb
      smul_mem' := fun c a ha => by
        show ((c * a : S) : Ω) / μ ∈ S
        rw [Subring.coe_mul, mul_div_assoc]; exact mul_mem c.2 ha }
  have hM : ∀ a ∈ I, ι a ∈ M := fun a ha => hμ a ha
  let W : Ideal S := Ideal.span (Set.range w)
  have hwW : ∀ a, w a ∈ W := fun a => Ideal.subset_span ⟨a, rfl⟩
  have hC : ∀ l c, ev l (MvPowerSeries.C c) = ι (algebraMap κ A c) := fun l c => Subtype.ext (evalSeriesHom_C _ _ _ _ c)
  have hX : ∀ l i, ev l (MvPowerSeries.X i) = ι (P.y₀ (P.arg l i)) + w (P.arg l i) := fun l i => by
    apply Subtype.ext; simp only [w, add_sub_cancel]; exact evalSeriesHom_X _ _ _ _ i
  have hval : ∀ G : MvPolynomial (Fin P.m ⊕ Fin P.r) A,
      ((eval₂ ι (Sum.elim (fun a => ι (P.y₀ a) + w a) fun l => ev l (P.φ l)) G : S) : Ω) =
        eval₂ π (Sum.elim y (P.seriesValue π y)) G := fun G => by
    refine (eval₂_comp_left S.subtype ι _ G).trans ?_
    congr 1; funext v; rcases v with a | l
    · simp [w]
    · rfl
  have hXK : ∀ K : Ideal S, M ≤ K → (∀ a, w a ∈ K) → ∀ l i, ev l (MvPowerSeries.X i) ∈ K := fun K h1 h2 l i => by
    rw [hX]; exact add_mem (h1 (hM _ (P.harg l i))) (h2 _)
  have hK := hXK (M ⊔ W) le_sup_left fun a => Ideal.mem_sup_right (hwW a)
  have hstep := HenselRepresentatives.mem_sup_sq_of_sub_initialValue_mem ι M (M ⊔ W) le_sup_left hM P w (fun l => ev l (P.φ l))
    (fun a => Ideal.mem_sup_right (hwW a)) (fun l => by rw [← hC]; exact HenselRepresentatives.map_sub_map_C_constantCoeff_mem _ _ (hK l) _)
    (fun l => by have := HenselRepresentatives.map_sub_linear_mem_sq _ _ (hK l) (P.φ l); simp only [hC, hX] at this; exact this)
    (fun j => Subtype.ext (by rw [hval]; exact hy.1 j))
  have hWm : W ≤ maximalIdeal S := by
    rw [maximalIdeal_eq_normLtOneIdeal hS, Ideal.span_le]; rintro _ ⟨a, rfl⟩; exact (mem_normLtOneIdeal_iff hS.le _).2 (hy.2 a)
  have hle : W ≤ M ⊔ (maximalIdeal S) • W := by
    rw [Ideal.span_le]; rintro _ ⟨a, rfl⟩
    refine (show M ⊔ (M ⊔ W) ^ 2 ≤ M ⊔ (maximalIdeal S) • W from sup_le le_sup_left ?_) (hstep a)
    rw [pow_two, Ideal.mul_sup, Ideal.sup_mul M W W]
    have e1 : (M ⊔ W) * M ≤ M := Ideal.mul_le.2 fun a _ b hb => M.mul_mem_left a hb
    have e2 : M * W ≤ M := Ideal.mul_le.2 fun a ha b _ => M.mul_mem_right b ha
    have e3 : W * W ≤ maximalIdeal S * W := Ideal.mul_mono_left hWm
    exact sup_le (e1.trans le_sup_left) (sup_le (e2.trans le_sup_left) (e3.trans le_sup_right))
  have hWM : W ≤ M := Submodule.le_of_le_smul_of_le_jacobson_bot (Submodule.fg_span (Set.finite_range w))
    (maximalIdeal_le_jacobson _) hle
  have hcong : Ideal.Quotient.mk M (eval₂ ι (Sum.elim (fun a => ι (P.y₀ a) + w a) fun l => ev l (P.φ l)) z) =
      Ideal.Quotient.mk M (ι (aeval (Sum.elim P.y₀ fun l => algebraMap κ A (P.φ l 0)) z)) := by
    rw [aeval_def, eval₂_comp_left, eval₂_comp_left, eval₂_comp_left]
    congr 1; funext v; rcases v with a | l
    · exact Ideal.Quotient.eq.2 (by simpa using hWM (hwW a))
    · exact Ideal.Quotient.eq.2 (by
        simp only [Sum.elim_inr, Function.comp]; rw [← hC]
        exact HenselRepresentatives.map_sub_map_C_constantCoeff_mem _ _ (hXK M le_rfl (fun a => hWM (hwW a)) l) _)
  have hfin := add_mem (Ideal.Quotient.eq.1 hcong) (hM _ hz)
  rw [map_sub, sub_add_sub_cancel] at hfin
  have : ((_ : S) : Ω) / μ ∈ S := hfin
  rwa [AddSubgroupClass.coe_sub, hval, ← hfz π hA y hy] at this

end Desingularization.LogResolution.ThickLocalUniformization.henselValues

end ValuationLocalRing

section HenselRepresentatives

open IsLocalRing MvPolynomial

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.HenselRepresentatives
open Desingularization.LogResolution.ThickLocalUniformization.SeriesLimits Desingularization.LogResolution.ThickLocalUniformization.PolynomialPresentations Desingularization.LogResolution.FFiniteRings.SharpClosureProperties Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions

variable {κ R F : Type u} [Field κ] [CommRing R] [Algebra κ R] [IsNoetherianRing R] [IsLocalRing R]
  [NormedField F] [IsUltrametricDist F] [CompleteSpace F]

instance instIsAdicCompleteMapAdicCompletion : IsAdicComplete
    (Ideal.map (algebraMap R (AdicCompletion (maximalIdeal R) R)) (maximalIdeal R))
    (AdicCompletion (maximalIdeal R) R) :=
  AdicCompletion.isAdicComplete_self _ (IsNoetherian.noetherian _)

variable (κ F) in
def IsHenselRepresentative (c : AdicCompletion (maximalIdeal R) R) : Prop :=
  ∃ (g : (R →+* F) → F) (a : R), IsPresentedFunctionWithResidue κ (maximalIdeal R) g a ∧ Represents (maximalIdeal R) g c ∧
    c - algebraMap R (AdicCompletion (maximalIdeal R) R) a ∈
      Ideal.map (algebraMap R (AdicCompletion (maximalIdeal R) R)) (maximalIdeal R)

theorem map_algebraMap_of_isCompletionExtension {π : R →+* F} {π' : AdicCompletion (maximalIdeal R) R →+* F}
    (h : IsCompletionExtension (maximalIdeal R) π π') (a : R) :
    π' (algebraMap R (AdicCompletion (maximalIdeal R) R) a) = π a :=
  RingHom.congr_fun h.1 a

theorem isHenselRepresentative_algebraMap (hR : ClosedUnderRingOperations κ (maximalIdeal R) (F := F)) (a : R) :
    IsHenselRepresentative κ F (algebraMap R (AdicCompletion (maximalIdeal R) R) a) :=
  ⟨fun π => π a, a, hR.1 a, fun _ _ _ h => (map_algebraMap_of_isCompletionExtension h a).symm, by simp⟩

theorem isHenselRepresentative_add (hR : ClosedUnderRingOperations κ (maximalIdeal R) (F := F)) {c d : AdicCompletion (maximalIdeal R) R}
    (hc : IsHenselRepresentative κ F c) (hd : IsHenselRepresentative κ F d) : IsHenselRepresentative κ F (c + d) := by
  obtain ⟨f, a, h1, h2, h3⟩ := hc
  obtain ⟨g, b, k1, k2, k3⟩ := hd
  refine ⟨_, _, (hR.2.1 f g a b h1 k1).1, fun π hπ π' h => by
    beta_reduce; rw [map_add, h2 π hπ π' h, k2 π hπ π' h], ?_⟩
  have e : c + d - algebraMap R (AdicCompletion (maximalIdeal R) R) (a + b) =
      (c - algebraMap R (AdicCompletion (maximalIdeal R) R) a) +
        (d - algebraMap R (AdicCompletion (maximalIdeal R) R) b) := by
    rw [map_add]; ring
  rw [e]; exact add_mem h3 k3

theorem isHenselRepresentative_mul (hR : ClosedUnderRingOperations κ (maximalIdeal R) (F := F)) {c d : AdicCompletion (maximalIdeal R) R}
    (hc : IsHenselRepresentative κ F c) (hd : IsHenselRepresentative κ F d) : IsHenselRepresentative κ F (c * d) := by
  obtain ⟨f, a, h1, h2, h3⟩ := hc
  obtain ⟨g, b, k1, k2, k3⟩ := hd
  refine ⟨_, _, (hR.2.1 f g a b h1 k1).2.1, fun π hπ π' h => by
    beta_reduce; rw [map_mul, h2 π hπ π' h, k2 π hπ π' h], ?_⟩
  have e : c * d - algebraMap R (AdicCompletion (maximalIdeal R) R) (a * b) =
      (c - algebraMap R (AdicCompletion (maximalIdeal R) R) a) * d +
        algebraMap R (AdicCompletion (maximalIdeal R) R) a *
          (d - algebraMap R (AdicCompletion (maximalIdeal R) R) b) := by
    rw [map_mul]; ring
  rw [e]; exact add_mem (Ideal.mul_mem_right _ _ h3) (Ideal.mul_mem_left _ _ k3)

theorem isUnit_of_sub_algebraMap_mem {c : AdicCompletion (maximalIdeal R) R} {a : R} (hc : IsUnit c)
    (h : c - algebraMap R (AdicCompletion (maximalIdeal R) R) a ∈
      Ideal.map (algebraMap R (AdicCompletion (maximalIdeal R) R)) (maximalIdeal R)) : IsUnit a := by
  by_contra ha
  have h1 : algebraMap R (AdicCompletion (maximalIdeal R) R) a ∈
      Ideal.map (algebraMap R (AdicCompletion (maximalIdeal R) R)) (maximalIdeal R) :=
    Ideal.mem_map_of_mem _ ha
  have e : c = (c - algebraMap R (AdicCompletion (maximalIdeal R) R) a) +
      algebraMap R (AdicCompletion (maximalIdeal R) R) a := by ring
  exact not_isUnit_of_mem (e ▸ add_mem h h1) hc

theorem isHenselRepresentative_of_mul_eq_one (hR : ClosedUnderRingOperations κ (maximalIdeal R) (F := F)) {c d : AdicCompletion (maximalIdeal R) R}
    (hcd : c * d = 1) (hc : IsHenselRepresentative κ F c) : IsHenselRepresentative κ F d := by
  obtain ⟨f, a, h1, h2, h3⟩ := hc
  obtain ⟨u, hu⟩ := (isUnit_of_sub_algebraMap_mem (IsUnit.of_mul_eq_one d hcd) h3).exists_left_inv
  refine ⟨_, u, hR.2.2.2.2.2 f a u h1 (by simp [hu]), fun π hπ π' h => ?_, ?_⟩
  · beta_reduce
    rw [h2 π hπ π' h]
    exact (eq_inv_of_mul_eq_one_right (by rw [← map_mul, hcd, map_one])).symm
  · have hu' : algebraMap R (AdicCompletion (maximalIdeal R) R) u *
        algebraMap R (AdicCompletion (maximalIdeal R) R) a = 1 := by
      rw [← map_mul, hu, map_one]
    have e : d - algebraMap R (AdicCompletion (maximalIdeal R) R) u =
        -(d * algebraMap R (AdicCompletion (maximalIdeal R) R) u) *
          (c - algebraMap R (AdicCompletion (maximalIdeal R) R) a) := by
      linear_combination (-d) * hu' + algebraMap R (AdicCompletion (maximalIdeal R) R) u * hcd
    rw [e]; exact Ideal.mul_mem_left _ _ h3

theorem map_seriesLimit_of_isCompletionExtension {π : R →+* F} {π' : AdicCompletion (maximalIdeal R) R →+* F}
    (h : IsCompletionExtension (maximalIdeal R) π π') {N : ℕ} (ψ : MvPowerSeries (Fin N) κ)
    (x : Fin N → AdicCompletion (maximalIdeal R) R)
    (hx : ∀ i, x i ∈ Ideal.map (algebraMap R (AdicCompletion (maximalIdeal R) R)) (maximalIdeal R)) :
    π' (seriesLimit (Ideal.map (algebraMap R (AdicCompletion (maximalIdeal R) R)) (maximalIdeal R))
      (fun d => algebraMap R (AdicCompletion (maximalIdeal R) R) (algebraMap κ R (ψ d))) x) =
      ∑' d : Fin N →₀ ℕ, π (algebraMap κ R (ψ d)) * ∏ i, π' (x i) ^ d i := by
  obtain ⟨θ, h0, h1, hb⟩ := ExtensionToCompletion.exists_norm_le_pow_of_mem_pow
    (Ideal.map (algebraMap R (AdicCompletion (maximalIdeal R) R)) (maximalIdeal R))
    (Ideal.FG.map (IsNoetherian.noetherian _) _) π' h.2
  rw [map_seriesLimit_eq_tsum (Ideal.map (algebraMap R (AdicCompletion (maximalIdeal R) R)) (maximalIdeal R))
    _ x hx π' θ h0 h1 hb]
  simp only [map_algebraMap_of_isCompletionExtension h]

variable (P : ImplicitPresentation κ (maximalIdeal R)) (y : Fin P.m → AdicCompletion (maximalIdeal R) R)
  (hy : ∀ a, y a - algebraMap R _ (P.y₀ a) ∈
    Ideal.map (algebraMap R (AdicCompletion (maximalIdeal R) R)) (maximalIdeal R))
include hy

theorem mem_of_initialValue_mem {a : Fin P.m} (ha : P.y₀ a ∈ maximalIdeal R) :
    y a ∈ Ideal.map (algebraMap R (AdicCompletion (maximalIdeal R) R)) (maximalIdeal R) := by
  have e : y a = (y a - algebraMap R (AdicCompletion (maximalIdeal R) R) (P.y₀ a)) +
      algebraMap R (AdicCompletion (maximalIdeal R) R) (P.y₀ a) := by ring
  rw [e]; exact add_mem (hy a) (Ideal.mem_map_of_mem _ ha)

theorem map_eval₂_extendedValues_of_isCompletionExtension {π : R →+* F} {π' : AdicCompletion (maximalIdeal R) R →+* F}
    (h : IsCompletionExtension (maximalIdeal R) π π') (z : MvPolynomial (Fin P.m ⊕ Fin P.r) R) :
    π' (eval₂ (algebraMap R (AdicCompletion (maximalIdeal R) R))
      (extendedValues (Ideal.map (algebraMap R (AdicCompletion (maximalIdeal R) R)) (maximalIdeal R))
        (algebraMap R (AdicCompletion (maximalIdeal R) R)) P y) z) =
      eval₂ π (Sum.elim (fun a => π' (y a)) (P.seriesValue π fun a => π' (y a))) z := by
  rw [eval₂_comp_left, h.1]
  congr 1
  funext v
  rcases v with a | l
  · rfl
  · exact map_seriesLimit_of_isCompletionExtension h (P.φ l) (fun i => y (P.arg l i)) fun i => mem_of_initialValue_mem P y hy (P.harg l i)

variable (hG : ∀ j, eval₂ (algebraMap R _) (extendedValues (Ideal.map (algebraMap R (AdicCompletion (maximalIdeal R) R))
  (maximalIdeal R)) (algebraMap R _) P y) (P.G j) = 0)
include hG

theorem isSolutionAt_of_isCompletionExtension {π : R →+* F} {π' : AdicCompletion (maximalIdeal R) R →+* F}
    (h : IsCompletionExtension (maximalIdeal R) π π') : P.IsSolutionAt π fun a => π' (y a) := by
  refine ⟨fun j => ?_, fun a => ?_⟩
  · rw [← map_eval₂_extendedValues_of_isCompletionExtension P y hy h, hG j, map_zero]
  · rw [← map_algebraMap_of_isCompletionExtension h, ← map_sub]; exact h.2.2 _ (hy a)

theorem represents_eval₂_of_isGivenByPolynomial {z : MvPolynomial (Fin P.m ⊕ Fin P.r) R} {f : (R →+* F) → F} {a : R}
    (hz : IsGivenByPolynomial P z f a) :
    Represents (maximalIdeal R) f (eval₂ (algebraMap R (AdicCompletion (maximalIdeal R) R))
      (extendedValues (Ideal.map (algebraMap R (AdicCompletion (maximalIdeal R) R)) (maximalIdeal R))
        (algebraMap R (AdicCompletion (maximalIdeal R) R)) P y) z) := fun π hπ π' h => by
  rw [map_eval₂_extendedValues_of_isCompletionExtension P y hy h]; exact hz.2 π hπ _ (isSolutionAt_of_isCompletionExtension P y hy hG h)

open Classical in
omit hy hG in
noncomputable def representedFunction (c : AdicCompletion (maximalIdeal R) R) (π : R →+* F) : F :=
  if hπ : IsAdmissible (maximalIdeal R) π then
    ExtensionToCompletion.extendToCompletion (maximalIdeal R) π hπ (IsNoetherian.noetherian _) c else 0

omit hy hG in
theorem represents_representedFunction (c : AdicCompletion (maximalIdeal R) R) : Represents (maximalIdeal R) (representedFunction (F := F) c) c :=
  fun π hπ π' h => by
    rw [representedFunction, dif_pos hπ, ExtensionToCompletion.eq_extendToCompletion_of_isCompletionExtension (maximalIdeal R) π hπ (IsNoetherian.noetherian _) π' h]

theorem exists_isCompletionExtension_of_isSolutionAt (hS : ExistsUniqueSolution κ (maximalIdeal R) (F := F)) {π : R →+* F} (hπ : IsAdmissible (maximalIdeal R) π)
    {Y : Fin P.m → F} (hY : P.IsSolutionAt π Y) :
    ∃ π', IsCompletionExtension (maximalIdeal R) π π' ∧ Y = fun a => π' (y a) := by
  have h := ExtensionToCompletion.isCompletionExtension_extendToCompletion (maximalIdeal R) π hπ (IsNoetherian.noetherian _)
  exact ⟨_, h, (hS P π hπ).unique hY (isSolutionAt_of_isCompletionExtension P y hy hG h)⟩

theorem isHenselRepresentative_solution (hS : ExistsUniqueSolution κ (maximalIdeal R) (F := F)) (a : Fin P.m) : IsHenselRepresentative κ F (y a) := by
  refine ⟨representedFunction (y a), P.y₀ a, ⟨P, X (Sum.inl a), by simp, fun π hπ Y hY => ?_⟩, represents_representedFunction _, hy a⟩
  obtain ⟨π', h, rfl⟩ := exists_isCompletionExtension_of_isSolutionAt P y hy hG hS hπ hY
  rw [represents_representedFunction (y a) π hπ π' h, eval₂_X]; rfl

theorem isHenselRepresentative_seriesLimit (hS : ExistsUniqueSolution κ (maximalIdeal R) (F := F)) {N : ℕ} (e : Fin N → Fin P.m)
    (he : ∀ i, P.y₀ (e i) ∈ maximalIdeal R) (ψ : MvPowerSeries (Fin N) κ) :
    IsHenselRepresentative κ F (seriesLimit (Ideal.map (algebraMap R (AdicCompletion (maximalIdeal R) R)) (maximalIdeal R))
      (fun d => algebraMap R (AdicCompletion (maximalIdeal R) R) (algebraMap κ R (ψ d)))
      fun i => y (e i)) := by
  have hx : ∀ i, y (e i) ∈
      Ideal.map (algebraMap R (AdicCompletion (maximalIdeal R) R)) (maximalIdeal R) :=
    fun i => mem_of_initialValue_mem P y hy (he i)
  refine ⟨representedFunction _, algebraMap κ R (ψ 0), isPresentedFunctionWithResidue_of_tsum P e he ψ _ fun π hπ Y hY => ?_, represents_representedFunction _,
    seriesLimit_sub_const_mem (Ideal.map (algebraMap R (AdicCompletion (maximalIdeal R) R)) (maximalIdeal R))
      _ _ hx⟩
  obtain ⟨π', h, rfl⟩ := exists_isCompletionExtension_of_isSolutionAt P y hy hG hS hπ hY
  rw [represents_representedFunction _ π hπ π' h, map_seriesLimit_of_isCompletionExtension h ψ _ hx]

end Desingularization.LogResolution.ThickLocalUniformization.HenselRepresentatives

end HenselRepresentatives

section NoetherianRepresentingSubring

open IsLocalRing MvPolynomial

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization
open Desingularization.LogResolution.ThickLocalUniformization.SeriesLimits Desingularization.LogResolution.ThickLocalUniformization.PolynomialPresentations Desingularization.LogResolution.ThickLocalUniformization.HenselRepresentatives Desingularization.LogResolution.FFiniteRings.SharpClosureProperties Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions

theorem exists_isNoetherianRing_subring_localization_range {A C : Type u} [CommRing A] [IsNoetherianRing A] [CommRing C] (Θ : A →+* C) :
    ∃ B : Subring C, IsNoetherianRing B ∧ ∀ c, c ∈ B ↔ ∃ x s, IsUnit (Θ s) ∧ c * Θ s = Θ x := by
  let S : Submonoid A := (IsUnit.submonoid C).comap Θ
  have hS : ∀ s : S, IsUnit (Θ s) := fun s => s.2
  have : IsNoetherianRing (Localization S) := IsLocalization.isNoetherianRing S _ inferInstance
  refine ⟨(IsLocalization.lift (S := Localization S) hS).range, isNoetherianRing_range _, fun c => ⟨?_, ?_⟩⟩
  · rintro ⟨z, rfl⟩
    obtain ⟨⟨x, s⟩, rfl⟩ := IsLocalization.mk'_surjective S z
    refine ⟨x, s, s.2, ?_⟩
    rw [mul_comm]
    exact ((IsLocalization.lift_mk'_spec hS x _ s).1 rfl).symm
  · rintro ⟨x, s, hs, h⟩
    exact ⟨IsLocalization.mk' _ x (⟨s, hs⟩ : S), (IsLocalization.lift_mk'_spec hS x c _).2 (by rw [← h, mul_comm])⟩

theorem existsNoetherianRepresentingSubring : ExistsNoetherianRepresentingSubring.{u} := by
  intro κ R F _ _ _ _ _ _ _ _ _ hS hR n f hf
  classical
  obtain ⟨P, hP⟩ := exists_common_presentation n f hf
  set C := AdicCompletion (maximalIdeal R) R
  set ι : R →+* C := algebraMap R C with hιdef
  set J : Ideal C := (maximalIdeal R).map ι with hJdef
  obtain ⟨y, hy, hG⟩ := exists_eval₂_equations_eq_zero J ι (fun a ha => Ideal.mem_map_of_mem _ ha) P
  let g : κ →+* C := ι.comp (algebraMap κ R)
  let N := Fintype.card (Σ l, Fin (P.n l))
  let e : Fin N ≃ Σ l, Fin (P.n l) := (Fintype.equivFin _).symm
  let ar : Fin N → Fin P.m := fun i => P.arg (e i).1 (e i).2
  have har : ∀ i, P.y₀ (ar i) ∈ maximalIdeal R := fun i => P.harg _ _
  have hx : ∀ i, y (ar i) ∈ J := fun i => mem_of_initialValue_mem P y hy (har i)
  obtain ⟨ev, hev, hevC, hevX⟩ := exists_evalHom_eq_seriesLimit J g (fun i => y (ar i)) hx
  let emb : ∀ l, Fin (P.n l) → Fin N := fun l i => e.symm ⟨l, i⟩
  have hemb : ∀ l i, ar (emb l i) = P.arg l i := fun l i => by
    show (fun s : Σ l, Fin (P.n l) => P.arg s.1 s.2) (e (e.symm ⟨l, i⟩)) = _
    rw [Equiv.apply_symm_apply]
  let ρ : ∀ l, MvPowerSeries (Fin (P.n l)) κ →+* MvPowerSeries (Fin N) κ := fun l =>
    (MvPowerSeries.rename (R := κ) (emb l)).toRingHom
  have hρC : ∀ l c, ρ l (MvPowerSeries.C c) = MvPowerSeries.C c := fun l c => MvPowerSeries.rename_C _ c
  have hρX : ∀ l i, ρ l (MvPowerSeries.X i) = MvPowerSeries.X (emb l i) := fun l i => MvPowerSeries.rename_X _ i
  have hΦ : ∀ l, extendedValues J ι P y (Sum.inr l) = ev (ρ l (P.φ l)) := by
    intro l
    have hxl : ∀ i, y (P.arg l i) ∈ J := fun i => mem_of_initialValue_mem P y hy (P.harg l i)
    obtain ⟨el, hel, helC, helX⟩ := exists_evalHom_eq_seriesLimit J g (fun i => y (P.arg l i)) hxl
    have : el = ev.comp (ρ l) := ringHom_ext_of_map_X_mem J _ _ (fun i => by rw [helX]; exact hxl i)
      (fun c => by rw [RingHom.comp_apply, hρC, helC, hevC])
      (fun i => by rw [RingHom.comp_apply, hρX, helX, hevX, hemb])
    have h2 := hel (P.φ l)
    rw [this] at h2
    exact h2.symm
  obtain ⟨σ, hσ⟩ := (Algebra.essFiniteType_iff κ R).1 (inferInstance : Algebra.EssFiniteType κ R)
  let Θ : MvPolynomial (σ ⊕ Fin P.m) (MvPowerSeries (Fin N) κ) →+* C :=
    eval₂Hom ev (Sum.elim (fun s => ι s) y)
  obtain ⟨B, hBn, hmem⟩ := exists_isNoetherianRing_subring_localization_range Θ
  have hΘB : ∀ x, Θ x ∈ B := fun x => (hmem _).2 ⟨x, 1, by simp, by simp⟩
  have hΘC : ∀ ψ, Θ (MvPolynomial.C ψ) = ev ψ := fun ψ => by simp [Θ]
  have hadj : ∀ t ∈ Algebra.adjoin κ (σ : Set R), ∃ x, Θ x = ι t := by
    intro t ht
    induction ht using Algebra.adjoin_induction with
    | mem s hs => exact ⟨X (Sum.inl ⟨s, hs⟩), by simp [Θ]⟩
    | algebraMap c => exact ⟨MvPolynomial.C (MvPowerSeries.C c), by rw [hΘC, hevC]; rfl⟩
    | add a b _ _ ha hb =>
      obtain ⟨x, hx⟩ := ha; obtain ⟨x', hx'⟩ := hb
      exact ⟨x + x', by rw [map_add, map_add, hx, hx']⟩
    | mul a b _ _ ha hb =>
      obtain ⟨x, hx⟩ := ha; obtain ⟨x', hx'⟩ := hb
      exact ⟨x * x', by rw [map_mul, map_mul, hx, hx']⟩
  have hB : ∀ r : R, ι r ∈ B := by
    intro r
    obtain ⟨t, ht, htu, hrt⟩ := hσ r
    obtain ⟨s, hs⟩ := hadj t ht
    obtain ⟨x, hx⟩ := hadj _ hrt
    exact (hmem _).2 ⟨x, s, hs ▸ htu.map ι, by rw [hs, hx, map_mul]⟩
  have hu : ∀ b : B, IsUnit (b : C) → IsUnit b := by
    intro b hb
    obtain ⟨x, s, hs, h⟩ := (hmem b).1 b.2
    obtain ⟨d, hd⟩ := hb.exists_right_inv
    have hdB : d ∈ B := (hmem d).2 ⟨s, x, h ▸ hb.mul hs, by rw [← h]; linear_combination Θ s * hd⟩
    exact IsUnit.of_mul_eq_one ⟨d, hdB⟩ (Subtype.ext hd)
  have hloc : IsLocalRing B := isLocalRing_of_isUnit_coe B hu
  let ιB : R →+* B := ι.codRestrict B hB
  let ΘB := Θ.codRestrict B hΘB
  let evB : MvPowerSeries (Fin N) κ →+* B := ΘB.comp MvPolynomial.C
  have hevB : ∀ ψ, (evB ψ : C) = ev ψ := hΘC
  let M : Ideal B := (maximalIdeal R).map ιB
  let w : Fin P.m → B := fun a => ΘB (X (Sum.inr a)) - ιB (P.y₀ a)
  have hwc : ∀ a, ((ιB (P.y₀ a) + w a : B) : C) = y a := fun a => by
    show ((ιB (P.y₀ a) + (ΘB (X (Sum.inr a)) - ιB (P.y₀ a)) : B) : C) = y a
    rw [add_sub_cancel]; show Θ _ = _; simp [Θ]
  have hJmax : ∀ b : B, (b : C) ∈ J → b ∈ maximalIdeal B := fun b hb hbu =>
    not_isUnit_of_mem hb (hbu.map B.subtype)
  let K : Ideal B := M ⊔ Ideal.span (Set.range w)
  have hιM : ∀ a ∈ maximalIdeal R, ιB a ∈ M := fun a ha => Ideal.mem_map_of_mem _ ha
  have hwK : ∀ a, w a ∈ K := fun a => Submodule.mem_sup_right (Ideal.subset_span ⟨a, rfl⟩)
  have hKmax : K ≤ maximalIdeal B := by
    refine sup_le (Ideal.map_le_iff_le_comap.2 fun a ha => hJmax _ (Ideal.mem_map_of_mem ι ha)) (Ideal.span_le.2 ?_)
    rintro _ ⟨a, rfl⟩
    refine hJmax _ ?_
    have : (w a : C) = y a - ι (P.y₀ a) := by rw [← hwc a]; show _ = ι (P.y₀ a) + (w a : C) - _; ring
    rw [this]; exact hy a
  have hevBX : ∀ i, evB (MvPowerSeries.X i) = ιB (P.y₀ (ar i)) + w (ar i) := fun i =>
    Subtype.ext (by rw [hevB, hevX, hwc])
  have hevBC : ∀ c, evB (MvPowerSeries.C c) = ιB (algebraMap κ R c) := fun c => Subtype.ext (by rw [hevB, hevC]; rfl)
  have hXK : ∀ i, evB (MvPowerSeries.X i) ∈ K := fun i => by
    rw [hevBX]; exact add_mem (Submodule.mem_sup_left (hιM _ (har i))) (hwK _)
  have hcoe : ∀ z : MvPolynomial (Fin P.m ⊕ Fin P.r) R,
      ((eval₂ ιB (Sum.elim (fun a => ιB (P.y₀ a) + w a) fun l => evB (ρ l (P.φ l))) z : B) : C) =
        eval₂ ι (extendedValues J ι P y) z := by
    intro z
    rw [← B.coe_subtype, eval₂_comp_left]
    congr 1
    funext v
    rcases v with a | l
    · exact hwc a
    · exact (hevB _).trans (hΦ l).symm
  have hKM : K ≤ M := by
    refine Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian K)
      (IsLocalRing.maximalIdeal_le_jacobson ⊥) (sup_le le_sup_left (Ideal.span_le.2 ?_))
    rintro _ ⟨a, rfl⟩
    have hXl : ∀ l i, (evB.comp (ρ l)) (MvPowerSeries.X i) ∈ K := fun l i => by
      rw [RingHom.comp_apply, hρX]; exact hXK _
    have h := mem_sup_sq_of_sub_initialValue_mem ιB M K le_sup_left hιM P w (fun l => evB (ρ l (P.φ l))) hwK
      (fun l => by
        have := map_sub_map_C_constantCoeff_mem K (evB.comp (ρ l)) (hXl l) (P.φ l)
        simpa only [RingHom.comp_apply, hρC, hevBC] using this)
      (fun l => by
        have := map_sub_linear_mem_sq K (evB.comp (ρ l)) (hXl l) (P.φ l)
        simpa only [RingHom.comp_apply, hρC, hρX, hevBC, hevBX, hemb] using this)
      (fun j => Subtype.ext ((hcoe _).trans (hG j))) a
    refine sup_le_sup_left ?_ M h
    rw [pow_two, smul_eq_mul]; exact Ideal.mul_mono_left hKmax
  have hpoly : ∀ x, ∃ r, ΘB x - ιB r ∈ M := by
    intro x
    induction x using MvPolynomial.induction_on with
    | C ψ => exact ⟨algebraMap κ R (ψ 0), hKM (hevBC _ ▸ map_sub_map_C_constantCoeff_mem K evB hXK ψ)⟩
    | add p q hp hq =>
      obtain ⟨r, hr⟩ := hp; obtain ⟨s, hs⟩ := hq
      refine ⟨r + s, ?_⟩
      have e : ΘB (p + q) - ιB (r + s) = (ΘB p - ιB r) + (ΘB q - ιB s) := by rw [map_add, map_add]; ring
      rw [e]; exact add_mem hr hs
    | mul_X p v hp =>
      obtain ⟨r, hr⟩ := hp
      obtain ⟨s, hs⟩ : ∃ s, ΘB (X v) - ιB s ∈ M := by
        rcases v with s | a
        · refine ⟨s, ?_⟩
          have : ΘB (X (Sum.inl s)) = ιB s := Subtype.ext (by show Θ _ = ι _; simp [Θ])
          rw [this, sub_self]; exact zero_mem _
        · exact ⟨P.y₀ a, hKM (hwK a)⟩
      refine ⟨r * s, ?_⟩
      have e : ΘB (p * X v) - ιB (r * s) = (ΘB p - ιB r) * ΘB (X v) + ιB r * (ΘB (X v) - ιB s) := by
        rw [map_mul, map_mul]; ring
      rw [e]; exact add_mem (Ideal.mul_mem_right _ _ hr) (Ideal.mul_mem_left _ _ hs)
  have h1 : ∀ b : B, ∃ r, b - ιB r ∈ M := by
    intro b
    obtain ⟨x, s, hs, h⟩ := (hmem b).1 b.2
    obtain ⟨rx, hrx⟩ := hpoly x
    obtain ⟨rs, hrs⟩ := hpoly s
    have h2 := coe_mem_pow_of_mem_map_pow B hB 1 _ (by rw [pow_one]; exact hrs)
    rw [pow_one] at h2
    obtain ⟨t, ht⟩ := (isUnit_of_sub_algebraMap_mem (a := rs) hs h2).exists_right_inv
    have hb : b * ΘB s = ΘB x := Subtype.ext h
    have ht' : ιB rs * ιB t = 1 := by rw [← map_mul, ht, map_one]
    refine ⟨rx * t, ?_⟩
    have e : b - ιB (rx * t) = ιB t * (ΘB x - ιB rx) - b * ιB t * (ΘB s - ιB rs) := by
      rw [map_mul]; linear_combination (-b) * ht' + ιB t * hb
    rw [e]; exact sub_mem (Ideal.mul_mem_left _ _ hrx) (Ideal.mul_mem_left _ _ hrs)
  have hd := exists_sub_mem_map_maximalIdeal_pow B hB h1
  have hHΘ : ∀ x, IsHenselRepresentative κ F (Θ x) := by
    intro x
    induction x using MvPolynomial.induction_on with
    | C ψ => rw [hΘC, hev]; exact isHenselRepresentative_seriesLimit P y hy hG hS ar har ψ
    | add p q hp hq => rw [map_add]; exact isHenselRepresentative_add hR hp hq
    | mul_X p v hp =>
      rw [map_mul]
      refine isHenselRepresentative_mul hR hp ?_
      rcases v with s | a
      · have : Θ (X (Sum.inl s)) = ι s := by simp [Θ]
        rw [this]; exact isHenselRepresentative_algebraMap hR _
      · have : Θ (X (Sum.inr a)) = y a := by simp [Θ]
        rw [this]; exact isHenselRepresentative_solution P y hy hG hS a
  refine ⟨B, hB, hBn, hloc, hu, fun i => ?_, fun b hb => ?_, dvd_of_coe_dvd B hB hd, hd⟩
  · obtain ⟨z, a, hz⟩ := hP i
    exact ⟨_, hcoe z ▸ Subtype.coe_prop _, represents_eval₂_of_isGivenByPolynomial P y hy hG hz⟩
  · obtain ⟨x, s, hs, h⟩ := (hmem b).1 hb
    obtain ⟨d, hd'⟩ := hs.exists_right_inv
    have e : b = Θ x * d := by rw [← h, mul_assoc, hd', mul_one]
    obtain ⟨g', a, k1, k2, -⟩ := isHenselRepresentative_mul hR (hHΘ x) (isHenselRepresentative_of_mul_eq_one hR hd' (hHΘ s))
    exact ⟨g', ⟨a, k1⟩, e ▸ k2⟩

end Desingularization.LogResolution.ThickLocalUniformization

end NoetherianRepresentingSubring

section PointExtensionToCompletion

open IsLocalRing
open scoped NNReal

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.henselValues
open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions

variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] {κ : Subfield Ω} {R : Subring Ω}

noncomputable def extendPointToCompletion (hN : IsNoetherianRing R) (π : R →+* Ω) (hπ : IsAdmissible (normLtOneIdeal R) π) : AdicCompletion (normLtOneIdeal R) R →+* Ω :=
  ExtensionToCompletion.extendToCompletion _ π hπ (IsNoetherian.noetherian _)

theorem isCompletionExtension_extendPointToCompletion (hN : IsNoetherianRing R) (π : R →+* Ω) (hπ : IsAdmissible (normLtOneIdeal R) π) : IsCompletionExtension (normLtOneIdeal R) π (extendPointToCompletion hN π hπ) :=
  ExtensionToCompletion.isCompletionExtension_extendToCompletion _ π hπ _

theorem extendPointToCompletion_algebraMap (hN : IsNoetherianRing R) (π : R →+* Ω) (hπ : IsAdmissible (normLtOneIdeal R) π) (r : R) :
    extendPointToCompletion hN π hπ (algebraMap R _ r) = π r := RingHom.congr_fun (isCompletionExtension_extendPointToCompletion hN π hπ).1 r

theorem completionImage_eq_range (hR : ∀ x ∈ R, ‖x‖ ≤ 1) (hN : IsNoetherianRing R) :
    completionImage R = ((extendPointToCompletion hN R.subtype (isAdmissible_normLtOneIdeal_subtype hR)).range : Set Ω) := by
  ext x
  exact ⟨fun ⟨π', h1, h2⟩ => by rwa [ExtensionToCompletion.eq_extendToCompletion_of_isCompletionExtension _ _ (isAdmissible_normLtOneIdeal_subtype hR) (IsNoetherian.noetherian _) π' h1] at h2,
    fun h => ⟨_, isCompletionExtension_extendPointToCompletion hN _ _, h⟩⟩

omit [CompleteSpace Ω] in
theorem isNoetherianRing_and_chevalley_of_isThickPBasisRing {p : ℕ} [Fact p.Prime] (K : Subfield Ω) [CharP K p] (v : Valuation K ℝ≥0) (hv : ∀ f : K, ‖(f : Ω)‖₊ = v f)
    (R₀ : Subring K) {D : ℕ} (t : Fin D → K) (hT : IsThickPBasisRing p v R₀ t) (hR : R = R₀.map K.subtype) (hl : ∀ x ∈ R, ‖x‖ ≤ 1) :
    IsNoetherianRing R ∧ ∀ N : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∀ a : R, ‖(a : Ω)‖ < ε → a ∈ normLtOneIdeal R ^ N := by
  subst hR
  let E : R₀ ≃+* R₀.map K.subtype := R₀.equivMapOfInjective K.subtype Subtype.val_injective
  haveI := hT.noeth
  refine ⟨isNoetherianRing_of_ringEquiv R₀ E, fun N => ?_⟩
  let m : Ideal R₀ := (normLtOneIdeal (R₀.map K.subtype)).comap E
  have hm : ∀ r : R₀, r ∈ m ↔ v (r : K) < 1 := fun r => by
    rw [← hv]; exact (mem_normLtOneIdeal_iff hl (E r)).trans (by exact_mod_cast Iff.rfl)
  obtain ⟨ε, hε, hch⟩ := AdmissibleGaussIdeals.exists_pos_forall_valuation_lt_mem_pow hT m hm N
  refine ⟨ε, by exact_mod_cast hε, fun a ha => ?_⟩
  obtain ⟨r, rfl⟩ := E.surjective a
  have h4 := Ideal.mem_map_of_mem E (hch r (by rw [← hv]; exact_mod_cast ha))
  rwa [Ideal.map_pow, Ideal.map_comap_of_surjective E E.surjective] at h4

omit [CompleteSpace Ω] in
theorem isChartRing_of_isNoetherianRing (hκ : κ.toSubring ≤ R) (hl : IsValuationLocal R) (hN : IsNoetherianRing R)
    (he : letI := algebraOfLE hκ; Algebra.EssFiniteType κ R)
    (hch : ∀ N : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∀ a : R, ‖(a : Ω)‖ < ε → a ∈ normLtOneIdeal R ^ N) : IsChartRing κ R := by
  refine ⟨hκ, hl, hN, he, fun π' hπ' => AdmissibleGaussIdeals.injective_of_isCompletionExtension _ (IsNoetherian.noetherian _) _ π' hπ' fun x θ h0 h1 hb hc N => ?_⟩
  obtain ⟨ε, hε, hch⟩ := hch N
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε h1
  have h2 := hch (x (max n N)) (((hb (max n N)).trans (pow_le_pow_of_le_one h0 h1.le (le_max_left n N))).trans_lt hn)
  have := add_mem (hc N (max n N) (le_max_right _ _)) h2
  rwa [sub_add_cancel] at this

variable [IsAlgClosed Ω]

theorem henselProperty_normLtOneIdeal (hC : IsChartRing κ R) {n : ℕ} (f : Fin n → (R →+* Ω) → Ω)
    (hf : letI := algebraOfLE hC.hκ; ∀ i, IsHenselFunction κ (normLtOneIdeal R) (f i)) : letI := algebraOfLE hC.hκ
    ∃ (B : Subring (AdicCompletion (normLtOneIdeal R) R)) (hB : ∀ r : R, algebraMap R _ r ∈ B),
      (∀ i, ∃ b ∈ B, Represents (normLtOneIdeal R) (f i) b) ∧ (∀ b ∈ B, ∃ g : (R →+* Ω) → Ω, IsHenselFunction κ (normLtOneIdeal R) g ∧ Represents (normLtOneIdeal R) g b) ∧
      (∀ b c : B, (b : AdicCompletion (normLtOneIdeal R) R) ∣ c → b ∣ c) ∧ ∀ (k : ℕ) (b : B), ∃ r : R,
        b - (algebraMap R _).codRestrict B hB r ∈ ((normLtOneIdeal R).map ((algebraMap R _).codRestrict B hB)) ^ k := by
  letI := algebraOfLE hC.hκ
  haveI := isLocalRing_of_isValuationLocal hC.loc; haveI := hC.noeth; haveI := hC.eft
  have hm := maximalIdeal_eq_normLtOneIdeal hC.loc
  revert hf
  rw [← hm]
  intro hf
  obtain ⟨B, hB, -, -, -, h1, h2, h3, h4⟩ := existsNoetherianRepresentingSubring κ R Ω (existsUniqueSolution_forall κ R Ω _) (henselValues.closedUnderRingOperations κ _) n f hf
  exact ⟨B, hB, h1, h2, h3, h4⟩

theorem henselValues_subset_completionImage (hR : ∀ x ∈ R, ‖x‖ ≤ 1) (hN : IsNoetherianRing R) : henselValues κ R ⊆ completionImage R := by
  rintro _ ⟨h, f, a, hf, rfl⟩
  letI := algebraOfLE h
  obtain ⟨c, hc⟩ := existsAdicCompletionRepresentative_forall κ R Ω _ hN f ⟨a, hf⟩
  exact ⟨_, isCompletionExtension_extendPointToCompletion hN _ (isAdmissible_normLtOneIdeal_subtype hR), c, (hc _ (isAdmissible_normLtOneIdeal_subtype hR) _ (isCompletionExtension_extendPointToCompletion hN _ _)).symm⟩

theorem div_mem_henselValues_of_mem_completionImage (hC : IsChartRing κ R) {f b : Ω} (hf : f ∈ henselValues κ R) (hb : b ∈ henselValues κ R) (hq : f / b ∈ completionImage R) : f / b ∈ henselValues κ R := by
  letI := algebraOfLE hC.hκ
  rcases eq_or_ne b 0 with rfl | hb0
  · rw [div_zero]; exact (subring κ R hC.hκ).zero_mem
  obtain ⟨_, F, a, hF, rfl⟩ := hf
  obtain ⟨_, G, a', hG, rfl⟩ := hb
  obtain ⟨π', hπ', c, hc⟩ := hq
  have hA := isAdmissible_normLtOneIdeal_subtype hC.loc.le
  obtain ⟨B, hB, h1, h2, h3, -⟩ := henselProperty_normLtOneIdeal hC ![F, G] fun i => by fin_cases i; exacts [⟨a, hF⟩, ⟨a', hG⟩]
  obtain ⟨x, hx, hx'⟩ := h1 0
  obtain ⟨y, hy, hy'⟩ := h1 1
  have e1 : F R.subtype = π' x := hx' _ hA _ hπ'
  have e2 : G R.subtype = π' y := hy' _ hA _ hπ'
  have e3 : x = y * c := hC.inj π' hπ' (by rw [map_mul, hc, ← e1, ← e2, mul_div_cancel₀ _ hb0])
  obtain ⟨d, hd⟩ := h3 ⟨y, hy⟩ ⟨x, hx⟩ ⟨c, e3⟩
  obtain ⟨g, ⟨a₁, hg⟩, hg'⟩ := h2 d d.2
  refine ⟨hC.hκ, g, a₁, hg, ?_⟩
  have e4 : x = y * d := congrArg Subtype.val hd
  rw [hg' _ hA _ hπ', e1, e4, map_mul, ← e2, mul_div_cancel_left₀ _ hb0]

theorem exists_isPoint_extension_of_subset_completionImage (hC : IsChartRing κ R) {S : Subring Ω} (hS : (S : Set Ω) ⊆ completionImage R) (π : R →+* Ω) (hπ : IsPoint R π) :
    ∃ π' : S →+* Ω, IsPoint S π' ∧ ∀ (z : S) c, extendPointToCompletion hC.noeth _ (isAdmissible_normLtOneIdeal_subtype hC.loc.le) c = z →
      π' z = extendPointToCompletion hC.noeth π ((isAdmissible_normLtOneIdeal_iff_isPoint hC.loc.le π).2 hπ) c := by
  haveI := hC.noeth
  have hA := (isAdmissible_normLtOneIdeal_iff_isPoint hC.loc.le π).2 hπ
  let ι := extendPointToCompletion hC.noeth _ (isAdmissible_normLtOneIdeal_subtype hC.loc.le)
  have hι : Function.Injective ι := hC.inj _ (isCompletionExtension_extendPointToCompletion _ _ _)
  let E := RingEquiv.ofBijective ι.rangeRestrict ⟨fun a b h => hι (congrArg Subtype.val h), ι.rangeRestrict_surjective⟩
  have hle : S ≤ ι.range := fun x hx => by have := hS hx; rwa [completionImage_eq_range hC.loc.le hC.noeth] at this
  let π' : S →+* Ω := (extendPointToCompletion hC.noeth π hA).comp (E.symm.toRingHom.comp (Subring.inclusion hle))
  have key : ∀ (z : S) c, ι c = z → π' z = extendPointToCompletion hC.noeth π hA c := fun z c hc => by
    have : Subring.inclusion hle z = E c := Subtype.ext hc.symm
    simp [π', this]
  refine ⟨π', fun z => ?_, key⟩
  obtain ⟨c, hc⟩ := hle z.2
  rw [key z c hc]
  refine ⟨(isCompletionExtension_extendPointToCompletion hC.noeth π hA).2.1 c, fun hz => (isCompletionExtension_extendPointToCompletion hC.noeth π hA).2.2 c ?_⟩
  obtain ⟨s, rfl⟩ := AdicCompletion.mk_surjective _ _ c
  have h1 := ExtensionToCompletion.mk_sub_algebraMap_mem_map_pow _ (IsNoetherian.noetherian (normLtOneIdeal R)) s 1
  rw [pow_one] at h1
  have h2 := (isCompletionExtension_extendPointToCompletion hC.noeth _ (isAdmissible_normLtOneIdeal_subtype hC.loc.le)).2.2 _ h1
  rw [map_sub, extendPointToCompletion_algebraMap] at h2
  have h3 : s 1 ∈ normLtOneIdeal R := (mem_normLtOneIdeal_iff hC.loc.le _).2 (by
    have : ((s 1 : R) : Ω) = z - (ι (AdicCompletion.mk _ _ s) - R.subtype (s 1)) := by rw [hc]; simp
    rw [this]; exact (norm_sub_le_max _ _).trans_lt (max_lt hz h2))
  have := add_mem h1 (Ideal.mem_map_of_mem _ h3)
  rwa [sub_add_cancel] at this

section
variable (hC : IsChartRing κ R)

theorem apply_comp_inclusion_eq_of_isPresentedFunctionWithResidue {f : (R →+* Ω) → Ω} {a : R} (hf : letI := algebraOfLE hC.hκ; IsPresentedFunctionWithResidue κ (normLtOneIdeal R) f a)
    (π' : subring κ R hC.hκ →+* Ω) (hπ' : IsPoint _ π') (z : subring κ R hC.hκ) (hz : (z : Ω) = f R.subtype) :
    f (π'.comp (Subring.inclusion (le_subring hC.hκ))) = π' z := by
  letI := algebraOfLE hC.hκ
  haveI := hC.noeth
  set π := π'.comp (Subring.inclusion (le_subring hC.hκ))
  have hA : IsAdmissible (normLtOneIdeal R) π := (isAdmissible_normLtOneIdeal_iff_isPoint hC.loc.le π).2 fun r => hπ' _
  have hI := isAdmissible_normLtOneIdeal_subtype hC.loc.le
  obtain ⟨B, hB, h1, h2, -, h4⟩ := henselProperty_normLtOneIdeal hC ![f] fun i => by fin_cases i; exact ⟨a, hf⟩
  obtain ⟨x, hx, hx'⟩ := h1 0
  let ι := extendPointToCompletion hC.noeth _ hI
  let j : B →+* subring κ R hC.hκ := (ι.comp B.subtype).codRestrict _ fun b => by
    obtain ⟨g, ⟨a₁, hg⟩, hg'⟩ := h2 b b.2
    exact ⟨hC.hκ, g, a₁, hg, (hg' _ hI ι (isCompletionExtension_extendPointToCompletion hC.noeth _ hI)).symm⟩
  let ρ₁ : B →+* Ω := π'.comp j
  let ρ₂ : B →+* Ω := (extendPointToCompletion hC.noeth π hA).comp B.subtype
  let α : R →+* B := (algebraMap R _).codRestrict B hB
  have e1 : ∀ r, ρ₁ (α r) = π r := fun r => congrArg π' (Subtype.ext (extendPointToCompletion_algebraMap hC.noeth _ hI r))
  have e2 : ∀ r, ρ₂ (α r) = π r := fun r => extendPointToCompletion_algebraMap hC.noeth _ hA r
  have adm : ∀ ρ : B →+* Ω, (∀ b, ‖ρ b‖ ≤ 1) → (∀ r, ρ (α r) = π r) → IsAdmissible ((normLtOneIdeal R).map α) ρ := fun ρ hb hr =>
    ⟨hb, fun b hb' => by
      obtain ⟨θ, h0, h1, hθ⟩ := ExtensionToCompletion.exists_norm_le_pow_of_mem_pow _ (IsNoetherian.noetherian (normLtOneIdeal R)) π hA
      have : (normLtOneIdeal R).map α ≤ ExtensionToCompletion.normLeIdeal ρ hb θ h0 := Ideal.map_le_iff_le_comap.2 fun r hr' => by
        show ‖ρ (α r)‖ ≤ θ
        rw [hr]; simpa using hθ 1 r (by simpa using hr')
      exact lt_of_le_of_lt (this hb') h1⟩
  have hfg : ((normLtOneIdeal R).map α).FG := Ideal.FG.map (IsNoetherian.noetherian (normLtOneIdeal R)) _
  obtain ⟨θ₁, p0, p1, hb1⟩ := ExtensionToCompletion.exists_norm_le_pow_of_mem_pow _ hfg ρ₁ (adm ρ₁ (fun b => (hπ' _).1) e1)
  obtain ⟨θ₂, q0, q1, hb2⟩ := ExtensionToCompletion.exists_norm_le_pow_of_mem_pow _ hfg ρ₂ (adm ρ₂ (fun b => (isCompletionExtension_extendPointToCompletion hC.noeth π hA).2.1 _) e2)
  have heq : ρ₂ ⟨x, hx⟩ = ρ₁ ⟨x, hx⟩ := by
    refine sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm ?_ (norm_nonneg _)))
    refine ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (le_max_of_le_left p0) (max_lt p1 q1)) fun n => ?_
    obtain ⟨r, hr⟩ := h4 n ⟨x, hx⟩
    have : ρ₂ ⟨x, hx⟩ - ρ₁ ⟨x, hx⟩ = ρ₂ (⟨x, hx⟩ - α r) - ρ₁ (⟨x, hx⟩ - α r) := by simp only [map_sub, e1, e2]; ring
    rw [this]
    exact (norm_sub_le_max _ _).trans (max_le ((hb2 n _ hr).trans (pow_le_pow_left₀ q0 (le_max_right _ _) n))
      ((hb1 n _ hr).trans (pow_le_pow_left₀ p0 (le_max_left _ _) n)))
  have hj : j ⟨x, hx⟩ = z := Subtype.ext (by rw [hz]; exact (hx' _ hI ι (isCompletionExtension_extendPointToCompletion hC.noeth _ hI)).symm)
  rw [← hj]
  exact (hx' _ hA _ (isCompletionExtension_extendPointToCompletion hC.noeth π hA)).trans heq

theorem existsUnique_isPoint_extension (π : R →+* Ω) (hπ : IsPoint R π) :
    ∃! π' : subring κ R hC.hκ →+* Ω, IsPoint _ π' ∧ π'.comp (Subring.inclusion (le_subring hC.hκ)) = π := by
  obtain ⟨π', h1, h2⟩ := exists_isPoint_extension_of_subset_completionImage hC (S := subring κ R hC.hκ) (henselValues_subset_completionImage hC.loc.le hC.noeth) π hπ
  have h3 : π'.comp (Subring.inclusion (le_subring hC.hκ)) = π := RingHom.ext fun r =>
    (h2 (Subring.inclusion (le_subring hC.hκ) r) (algebraMap R _ r) (extendPointToCompletion_algebraMap hC.noeth _ _ r)).trans (extendPointToCompletion_algebraMap hC.noeth _ _ r)
  refine ⟨π', ⟨h1, h3⟩, fun ρ ⟨k1, k2⟩ => RingHom.ext fun z => ?_⟩
  obtain ⟨_, f, a, hf, hz⟩ := z.2
  rw [← apply_comp_inclusion_eq_of_isPresentedFunctionWithResidue hC hf ρ k1 z hz, ← apply_comp_inclusion_eq_of_isPresentedFunctionWithResidue hC hf π' h1 z hz, k2, h3]
end

theorem norm_sub_lt_one_of_isPoint (hR : ∀ x ∈ R, ‖x‖ ≤ 1) (h : κ.toSubring ≤ R) (π' ρ' : subring κ R h →+* Ω) (hπ : IsPoint _ π') (hρ : IsPoint _ ρ')
    (hc : ∀ f : R, ‖ρ' ⟨f, le_subring h f.2⟩ - π' ⟨f, le_subring h f.2⟩‖ < 1) (z) : ‖ρ' z - π' z‖ < 1 := by
  obtain ⟨-, a, ha, h1⟩ := norm_le_one_and_exists_close_of_mem hR z.2
  have : ρ' z - π' z = (ρ' (z - ⟨a, le_subring h ha⟩) - π' (z - ⟨a, le_subring h ha⟩)) +
      (ρ' ⟨a, le_subring h ha⟩ - π' ⟨a, le_subring h ha⟩) := by simp only [map_sub]; ring
  rw [this]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
    (max_lt ((norm_sub_le_max _ _).trans_lt (max_lt ((hρ _).2 h1) ((hπ _).2 h1))) (hc ⟨a, ha⟩))

end Desingularization.LogResolution.ThickLocalUniformization.henselValues

end PointExtensionToCompletion

section CompletionImageClosure

open Filter Topology

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.henselValues
open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions

variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] {R : Subring Ω}

theorem completionImage_subset_closure (hR : ∀ x ∈ R, ‖x‖ ≤ 1) (hN : IsNoetherianRing R) : completionImage R ⊆ closure (R : Set Ω) := by
  rw [completionImage_eq_range hR hN]
  rintro _ ⟨c, rfl⟩
  obtain ⟨s, rfl⟩ := AdicCompletion.mk_surjective _ _ c
  exact mem_closure_of_tendsto (ExtensionToCompletion.tendsto_extendToCompletionFun_mk _ _ (isAdmissible_normLtOneIdeal_subtype hR) (IsNoetherian.noetherian _) s)
    (Eventually.of_forall fun n => (s n).2)

theorem closure_subset_completionImage (hR : ∀ x ∈ R, ‖x‖ ≤ 1) (hN : IsNoetherianRing R)
    (hch : ∀ N : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∀ a : R, ‖(a : Ω)‖ < ε → a ∈ normLtOneIdeal R ^ N) : closure (R : Set Ω) ⊆ completionImage R := by
  intro x hx
  choose ε hε hch using hch
  have h1 : ∀ n : ℕ, ∃ r : R, ‖x - r‖ < 1 / (n + 1) ∧ ∀ N ≤ n, ‖x - r‖ < ε N := fun n => by
    obtain ⟨δ, hδ, hδ'⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / (n + 1) ∧ ∀ N ≤ n, δ ≤ ε N := by
      refine ⟨min (1 / (n + 1)) ((Finset.range (n + 1)).inf' ⟨0, by simp⟩ ε), lt_min (by positivity)
        ((Finset.lt_inf'_iff _).2 fun i _ => hε i), min_le_left _ _, fun N hN' => (min_le_right _ _).trans
        (Finset.inf'_le _ (Finset.mem_range.2 (Nat.lt_succ_of_le hN')))⟩
    obtain ⟨r, hr, h⟩ := Metric.mem_closure_iff.1 hx δ hδ
    rw [dist_eq_norm] at h
    exact ⟨⟨r, hr⟩, h.trans_le hδ'.1, fun N hN' => h.trans_le (hδ'.2 N hN')⟩
  choose r hr hr' using h1
  let s : AdicCompletion.AdicCauchySequence (normLtOneIdeal R) R := ⟨r, fun {m n} hmn => by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    refine hch m _ ?_
    have : ((r m - r n : R) : Ω) = (x - r n) - (x - r m) := by simp
    rw [this]; exact (norm_sub_le_max _ _).trans_lt (max_lt (hr' n m hmn) (hr' m m le_rfl))⟩
  rw [completionImage_eq_range hR hN]
  refine ⟨AdicCompletion.mk _ _ s, tendsto_nhds_unique
    (ExtensionToCompletion.tendsto_extendToCompletionFun_mk _ _ (isAdmissible_normLtOneIdeal_subtype hR) (IsNoetherian.noetherian _) s) ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
  rw [norm_sub_rev]; exact (hr n).le

end Desingularization.LogResolution.ThickLocalUniformization.henselValues

end CompletionImageClosure
