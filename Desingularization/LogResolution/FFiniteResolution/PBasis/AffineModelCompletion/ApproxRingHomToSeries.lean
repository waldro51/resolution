module

public import Mathlib.RingTheory.Noetherian.Nilpotent
public import Desingularization.LogResolution.FFiniteResolution.PBasis.AffineModelCompletion.AdicSeries
public import Desingularization.LogResolution.FFiniteResolution.PBasis.PBasisTheorems
public import Mathlib.Algebra.CharP.Quotient
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

section ApproximateRingHom

open scoped NNReal IntermediateField

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.ApproxRingHomModPow

open Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.GroundFieldChange Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness

universe u

variable (p : ℕ) [Fact p.Prime]

lemma isPBasis_comp_ringEquiv {R S : Type u} [CommRing R] [CommRing S] (e : R ≃+* S) {ι : Type} [Fintype ι] [DecidableEq ι]
    (t : ι → R) (ht : IsPBasis p t) : IsPBasis p (e ∘ t) := by
  have hm : ∀ I, pMonomial p (e ∘ t) I = e (pMonomial p t I) := fun I => by simp [pMonomial, map_prod, map_pow]
  intro f
  obtain ⟨a, ha, hu⟩ := ht (e.symm f)
  refine ⟨fun I => e (a I), ?_, fun b hb => ?_⟩
  · have := congrArg e ha
    rw [e.apply_symm_apply] at this
    rw [this, map_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [map_mul, map_pow, hm]
  · have h3 : (fun I => e.symm (b I)) = a := by
      apply hu
      rw [hb, map_sum]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [map_mul, map_pow, hm]
      simp
    funext I; rw [← h3]; simp

section
variable {Ω : Type u} [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0)

theorem exists_pow_mul_eq_sum_pMonomial_mul_pow (κ₁ : Subfield Ω) (L₁ : IntermediateField κ₁ Ω) (hk : IsFFinite κ₁ p)
    (A₁ : Subalgebra κ₁ Ω) (hA : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.IsAffineModel w L₁ A₁) {N : ℕ} (τ₁ : Fin N → L₁) (hb : IsPBasis p τ₁)
    (hτ1 : ∀ i, (τ₁ i : Ω) ∈ A₁) :
    ∃ j : A₁, j ≠ 0 ∧ ∀ a : A₁, ∃ b : (Fin N → Fin p) → A₁,
      j ^ p * a = ∑ I, pMonomial p (fun i => (⟨(τ₁ i : Ω), hτ1 i⟩ : A₁)) I * b I ^ p := by
  classical
  have hAL : ∀ a ∈ A₁, a ∈ L₁ := fun a ha => (hA.2.2 a).2 ⟨a, ha, 1, A₁.one_mem, by simp⟩
  let ι : A₁ →+* L₁ :=
    { toFun := fun a => ⟨a, hAL a a.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  let _ : Algebra A₁ L₁ := ι.toAlgebra
  have hinj : Function.Injective (algebraMap A₁ L₁) := fun x y h => by
    apply Subtype.ext; have := congrArg (fun z : L₁ => (z : Ω)) h; exact this
  have : FaithfulSMul A₁ L₁ := (faithfulSMul_iff_algebraMap_injective A₁ L₁).2 hinj
  have : IsFractionRing A₁ L₁ := by
    refine IsFractionRing.of_field A₁ L₁ ?_
    intro z
    obtain ⟨g, hg, h, hh, e⟩ := (hA.2.2 z).1 z.2
    exact ⟨⟨g, hg⟩, ⟨h, hh⟩, by apply Subtype.ext; simp [e]; rfl⟩
  let e : L₁ ≃+* FractionRing A₁ := (FractionRing.algEquiv A₁ L₁).symm.toRingEquiv
  have hPB : IsPBasis p (algebraMap A₁ (FractionRing A₁) ∘ fun i => (⟨(τ₁ i : Ω), hτ1 i⟩ : A₁)) := by
    have h := isPBasis_comp_ringEquiv p e τ₁ hb
    convert h using 1
    funext i
    show _ = (FractionRing.algEquiv A₁ L₁).symm (algebraMap A₁ L₁ ⟨_, hτ1 i⟩)
    exact ((FractionRing.algEquiv A₁ L₁).symm.commutes _).symm
  have : Algebra.FiniteType κ₁ A₁ := ⟨(Subalgebra.fg_top A₁).2 hA.1⟩
  obtain ⟨j, hj0, hj, -⟩ := PBasisProperties.existsConductorPBasisLocalization p κ₁ A₁ hk _ hPB
  exact ⟨j, hj0, hj⟩

end

def adicParameter {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) {κ : Subfield Ω} (B : Subalgebra κ Ω) (hB : ∀ f ∈ B, w f ≤ 1)
    {ζ : Ω} (hζ : ζ ∈ B) : adicSeriesSubring w B hB ζ hζ :=
  ⟨ζ, mem_adicSeriesSet_of_mem_centerLocalization w hB (mem_centerLocalization w hζ)⟩

instance instCharPSubring {Ω : Type u} [Field Ω] (p : ℕ) [CharP Ω p] (S : Subring Ω) : CharP S p := by
  refine ⟨fun n => ?_⟩
  rw [← CharP.cast_eq_zero_iff Ω p n]
  constructor
  · intro h; have := congrArg Subtype.val h; simpa using this
  · intro h; exact Subtype.ext (by simpa using h)

def ExistsApproxRingHomModPow : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), IsCompleteValuation w →
    ∀ (κ₁ : Subfield Ω) (L₁ : IntermediateField κ₁ Ω) (κ₂ : Subfield Ω) (L₂ : IntermediateField κ₂ Ω),
    IsThickGroundChangeSetting p w κ₁ L₁ κ₂ L₂ →
    ∀ {N : ℕ} (τ₁ : Fin N → L₁) (τ₂ : Fin N → L₂), (∀ i, (τ₁ i : Ω) = τ₂ i ∧ w (τ₁ i : Ω) ≤ 1) →
      IsPBasis p τ₁ → IsPBasis p τ₂ →
    ∀ (D : Subalgebra κ₂ Ω) (Ac : Subring Ω) (nn : Ideal Ac) (φ : κ₁ →+* Ac ⧸ nn) (ρ : ℝ≥0),
      D.FG → (∀ x ∈ D, x ∈ L₂ ∧ w x ≤ 1) → (Ac : Set Ω) = Desingularization.LogResolution.LocalMonomialization.centerLocalization w D → ρ < 1 →
      (∀ x ∈ nn, w (x : Ω) ≤ ρ) →
      (∀ (a : κ₁) (y : Ac), Ideal.Quotient.mk nn y = φ a → w ((y : Ω) - (a : Ω)) ≤ ρ) →
    ∀ (A₁ : Subalgebra κ₁ Ω) (A₂ : Subalgebra κ₂ Ω), Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.IsAffineModel w L₁ A₁ → Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.IsAffineModel w L₂ A₂ →
      ∀ (hτ1 : ∀ i, (τ₁ i : Ω) ∈ A₁), (∀ i, (τ₂ i : Ω) ∈ A₂) → D ≤ A₂ →
    ∀ ζ, ∀ hζ : ζ ∈ A₂, 0 < w ζ → w ζ < 1 →
    ∀ j : A₁, j ≠ 0 → (∀ a : A₁, ∃ b : (Fin N → Fin p) → A₁,
          j ^ p * a = ∑ I, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial p (fun i => (⟨(τ₁ i : Ω), hτ1 i⟩ : A₁)) I * b I ^ p) →
    ∃ (A₂' : Subalgebra κ₂ Ω) (hA' : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.IsAffineModel w L₂ A₂') (hle : A₂ ≤ A₂') (m M : ℕ), 1 ≤ m ∧ 3 * p * m ≤ M ∧
      ∃ φ₀ : A₁ →+* adicSeriesSubring w A₂' hA'.2.1 ζ (hle hζ) ⧸
          Ideal.span {adicParameter w A₂' hA'.2.1 (hle hζ) ^ M},
        (∀ i (c : adicSeriesSubring w A₂' hA'.2.1 ζ (hle hζ)), (c : Ω) = τ₁ i →
          Ideal.Quotient.mk _ c = φ₀ ⟨(τ₁ i : Ω), hτ1 i⟩) ∧
        (∃ js : adicSeriesSubring w A₂' hA'.2.1 ζ (hle hζ), Ideal.Quotient.mk _ js = φ₀ j ∧
          js ∣ adicParameter w A₂' hA'.2.1 (hle hζ) ^ m) ∧
        ∃ ε : ℝ≥0, ε ^ (p - 1) < w ζ ^ (m * p) ∧
          ∀ a : A₁, ∃ c : adicSeriesSubring w A₂' hA'.2.1 ζ (hle hζ), Ideal.Quotient.mk _ c = φ₀ a ∧
            w ((c : Ω) - a) ≤ ε

theorem existsApproxRingHomToSeries_of_existsApproxRingHomModPow (hAp : ExistsApproxRingHomModPow.{u} p) : ExistsApproxRingHomToSeries.{u} p := by
  intro Ω _ _ _ w hc κ₁ L₁ κ₂ L₂ hC N τ₁ τ₂ hτ hb1 hb2 D Ac nn φ ρ hD1 hD2 hD3 hρ hnn hφ A₁ A₂ hA₁ hA₂ hτ1
    hτ2 hDA ζ hζ hζ0 hζ1
  obtain ⟨j, hj0, hj⟩ := exists_pow_mul_eq_sum_pMonomial_mul_pow p w κ₁ L₁ hC.1.1.1 A₁ hA₁ τ₁ hb1 hτ1
  obtain ⟨A', hA', hle, m, M, hm1, hmM, φ₀, hφτ, ⟨js, hjs, hdiv⟩, ε, hε, hεc⟩ :=
    hAp Ω w hc κ₁ L₁ κ₂ L₂ hC τ₁ τ₂ hτ hb1 hb2 D Ac nn φ ρ hD1 hD2 hD3 hρ hnn hφ A₁ A₂ hA₁ hA₂ hτ1 hτ2 hDA
      ζ hζ hζ0 hζ1 j hj0 hj
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hτS : ∀ i, (τ₁ i : Ω) ∈ adicSeriesSet w A' ζ := fun i => by
    rw [(hτ i).1]; exact mem_adicSeriesSet_of_mem_centerLocalization w hA'.2.1 (mem_centerLocalization w (hle (hτ2 i)))
  let τS : Fin N → adicSeriesSubring w A' hA'.2.1 ζ (hle hζ) := fun i => ⟨(τ₁ i : Ω), hτS i⟩
  have hAL : ∀ x ∈ A₁, x ∈ L₁ := fun x hx => (hA₁.2.2 x).2 ⟨x, hx, 1, A₁.one_mem, by simp⟩
  have hpi : IsPIndependent p (fun i => (⟨(τ₁ i : Ω), hτ1 i⟩ : A₁)) := by
    intro a ha I
    obtain ⟨c, -, hu⟩ := hb1 0
    have e1 : (fun I => (⟨(a I : Ω), hAL _ (a I).2⟩ : L₁)) = c := hu _ (by
      apply Subtype.ext
      have := congrArg Subtype.val ha
      simpa [pMonomial] using this.symm)
    have e0 : (fun _ => (0 : L₁)) = c := hu _ (by simp [zero_pow (Fact.out : p.Prime).ne_zero])
    have := congrFun (e1.trans e0.symm) I
    apply Subtype.ext
    simpa using congrArg Subtype.val this
  have hz0 : adicParameter w A' hA'.2.1 (hle hζ) ≠ 0 := by
    intro h
    have := congrArg Subtype.val h
    simp only [adicParameter, ZeroMemClass.coe_zero] at this
    rw [this, map_zero] at hζ0; exact lt_irrefl _ hζ0
  obtain ⟨Φ, hΦτ, hΦc⟩ := PBasisProperties.existsLiftModPowOfPIndepConductor p A₁ (adicSeriesSubring w A' hA'.2.1 ζ (hle hζ)) _ j hpi hj0 hj
    (adicParameter w A' hA'.2.1 (hle hζ)) (isAdicComplete_adicSeriesSubring w hA'.2.1 (hle hζ) hc hζ0 hζ1)
    (mem_nonZeroDivisors_of_ne_zero hz0) M m hm1 hmM φ₀ τS js (fun i => hφτ i (τS i) rfl) hjs hdiv
  have hrep : ∀ (a : A₁) (c : adicSeriesSubring w A' hA'.2.1 ζ (hle hζ)), Ideal.Quotient.mk _ c = φ₀ a →
      w ((Φ a : Ω) - c) ≤ w ζ ^ (M - p * m) := by
    intro a c hcq
    obtain ⟨e, he⟩ := Ideal.mem_span_singleton'.1 (hΦc a c hcq)
    have he' : (e : Ω) * ζ ^ (M - p * m) = (Φ a : Ω) - c := by
      have := congrArg Subtype.val he; simpa [adicParameter] using this
    rw [← he', map_mul, map_pow]
    calc w (e : Ω) * w ζ ^ (M - p * m) ≤ 1 * w ζ ^ (M - p * m) :=
          mul_le_mul_of_nonneg_right (valuation_le_one_of_mem_adicSeriesSet w e.2) (zero_le)
      _ = _ := one_mul _
  have hpm : 0 < p * m := Nat.mul_pos (by omega) hm1
  have hK : 2 * (p * m) ≤ M - p * m := by
    have : 3 * p * m = 3 * (p * m) := by ring
    omega
  have hmK : m < M - p * m := by
    have : m ≤ p * m := Nat.le_mul_of_pos_left m (by omega)
    omega
  refine ⟨A', hA', hle, (adicSeriesSubring w A' hA'.2.1 ζ (hle hζ)).subtype.comp Φ, j, max (w ζ ^ (M - p * m)) ε,
    fun a => (Φ a).2, fun i => ?_, hj, fun a => ?_, ?_⟩
  · show ((Φ ⟨(τ₁ i : Ω), hτ1 i⟩ : adicSeriesSubring w A' hA'.2.1 ζ (hle hζ)) : Ω) = _
    rw [hΦτ i]
  · obtain ⟨c, hcq, hcw⟩ := hεc a
    show w ((Φ a : Ω) - a) ≤ _
    have : (Φ a : Ω) - a = ((Φ a : Ω) - c) + ((c : Ω) - a) := by ring
    rw [this]
    exact (w.map_add _ _).trans (max_le_max (hrep a c hcq) hcw)
  · show _ < w ((Φ j : Ω)) ^ p
    obtain ⟨q, hq⟩ := hdiv
    have hq' : ζ ^ m = (js : Ω) * q := by
      have := congrArg Subtype.val hq; simpa [adicParameter] using this
    have hjsw : w ζ ^ m ≤ w (js : Ω) := by
      have h := congrArg w hq'
      rw [map_pow, map_mul] at h
      rw [h]
      calc w (js : Ω) * w (q : Ω) ≤ w (js : Ω) * 1 := mul_le_mul_of_nonneg_left (valuation_le_one_of_mem_adicSeriesSet w q.2) (zero_le)
        _ = _ := mul_one _
    have hd := hrep j js hjs
    have hdlt : w ((Φ j : Ω) - js) < w (js : Ω) :=
      lt_of_le_of_lt hd (lt_of_lt_of_le (pow_lt_pow_right_of_lt_one₀ hζ0 hζ1 hmK) hjsw)
    have hΦj : w ζ ^ m ≤ w (Φ j : Ω) := by
      have h1 : w (js : Ω) ≤ max (w (Φ j : Ω)) (w ((Φ j : Ω) - js)) := by
        have := w.map_sub (Φ j : Ω) ((Φ j : Ω) - js)
        rwa [show (Φ j : Ω) - ((Φ j : Ω) - js) = js by ring] at this
      rcases le_max_iff.1 h1 with h | h
      · exact hjsw.trans h
      · exact absurd (lt_of_le_of_lt h hdlt) (lt_irrefl _)
    have hfin : w ζ ^ (m * p) ≤ w (Φ j : Ω) ^ p := by
      rw [pow_mul]; exact pow_le_pow_left₀ (zero_le) hΦj p
    rcases le_total (w ζ ^ (M - p * m)) ε with h | h
    · rw [max_eq_right h]; exact lt_of_lt_of_le hε hfin
    · rw [max_eq_left h, ← pow_mul]
      refine lt_of_lt_of_le (pow_lt_pow_right_of_lt_one₀ hζ0 hζ1 ?_) hfin
      have h1 : M - p * m ≤ (M - p * m) * (p - 1) := Nat.le_mul_of_pos_right _ (by omega)
      have h2 : m * p = p * m := Nat.mul_comm _ _
      omega

section
variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

def closedUnitBall {κ : Subfield Ω} (A : Subalgebra κ Ω) (hA : ∀ f ∈ A, w f ≤ 1) : Subalgebra κ Ω where
  carrier := {f | w f ≤ 1}
  mul_mem' := fun {a b} ha hb => by
    simp only [Set.mem_setOf_eq, map_mul] at *
    calc w a * w b ≤ 1 * 1 := mul_le_mul' ha hb
      _ = 1 := one_mul 1
  one_mem' := by simp
  add_mem' := fun {a b} ha hb => (w.map_add a b).trans (max_le ha hb)
  zero_mem' := by simp
  algebraMap_mem' := fun c => hA _ (A.algebraMap_mem c)

lemma isAffineModel_sup {κ : Subfield Ω} {L : IntermediateField κ Ω} {A B : Subalgebra κ Ω}
    (hA : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.IsAffineModel w L A) (hBfg : B.FG) (hBL : ∀ x ∈ B, x ∈ L) (hB1 : ∀ x ∈ B, w x ≤ 1) :
    Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.IsAffineModel w L (A ⊔ B) := by
  have hAL : ∀ a ∈ A, a ∈ L := fun a ha => (hA.2.2 a).2 ⟨a, ha, 1, A.one_mem, by simp⟩
  have hle : A ⊔ B ≤ L.toSubalgebra := sup_le (fun a ha => hAL a ha) (fun b hb => hBL b hb)
  refine ⟨hA.1.sup hBfg, fun f hf => (sup_le (c := closedUnitBall w A hA.2.1) (fun g hg => hA.2.1 g hg)
    (fun g hg => hB1 g hg)) hf, fun f => ⟨fun hf => ?_, ?_⟩⟩
  · obtain ⟨g, hg, h, hh, rfl⟩ := (hA.2.2 f).1 hf
    exact ⟨g, (le_sup_left : A ≤ _) hg, h, (le_sup_left : A ≤ _) hh, rfl⟩
  · rintro ⟨g, hg, h, hh, rfl⟩
    exact div_mem (hle hg) (hle hh)

lemma isAffineModel_sup_adjoin {κ : Subfield Ω} {L : IntermediateField κ Ω} {A : Subalgebra κ Ω}
    (hA : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.IsAffineModel w L A) (s : Finset Ω) (hs : ∀ x ∈ s, x ∈ L ∧ w x ≤ 1) :
    Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.IsAffineModel w L (A ⊔ Algebra.adjoin κ (s : Set Ω)) := by
  refine isAffineModel_sup w hA ⟨s, rfl⟩ (fun x hx => ?_) (fun x hx => ?_)
  · exact (Algebra.adjoin_le (S := L.toSubalgebra) (fun y hy => (hs y hy).1)) hx
  · have hb : Algebra.adjoin κ (s : Set Ω) ≤ closedUnitBall w A hA.2.1 := Algebra.adjoin_le (fun y hy => (hs y hy).2)
    exact hb hx

lemma eval₂_le_one_and_sub_le_of_close {κ : Subfield Ω} {σ : Type*} (ψ₁ ψ₂ : κ →+* Ω) (x₁ x₂ : σ → Ω) (ε : ℝ≥0)
    (h1 : ∀ c, w (ψ₁ c) ≤ 1) (h2 : ∀ c, w (ψ₂ c) ≤ 1) (hx1 : ∀ i, w (x₁ i) ≤ 1) (hx2 : ∀ i, w (x₂ i) ≤ 1)
    (hc : ∀ c, w (ψ₁ c - ψ₂ c) ≤ ε) (hx : ∀ i, w (x₁ i - x₂ i) ≤ ε) (f : MvPolynomial σ κ) :
    w (MvPolynomial.eval₂ ψ₁ x₁ f) ≤ 1 ∧ w (MvPolynomial.eval₂ ψ₂ x₂ f) ≤ 1 ∧
      w (MvPolynomial.eval₂ ψ₁ x₁ f - MvPolynomial.eval₂ ψ₂ x₂ f) ≤ ε := by
  induction f using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.eval₂_C]; exact ⟨h1 c, h2 c, hc c⟩
  | add f g hf hg =>
    simp only [MvPolynomial.eval₂_add]
    refine ⟨(w.map_add _ _).trans (max_le hf.1 hg.1), (w.map_add _ _).trans (max_le hf.2.1 hg.2.1), ?_⟩
    have : MvPolynomial.eval₂ ψ₁ x₁ f + MvPolynomial.eval₂ ψ₁ x₁ g -
        (MvPolynomial.eval₂ ψ₂ x₂ f + MvPolynomial.eval₂ ψ₂ x₂ g) =
        (MvPolynomial.eval₂ ψ₁ x₁ f - MvPolynomial.eval₂ ψ₂ x₂ f) +
        (MvPolynomial.eval₂ ψ₁ x₁ g - MvPolynomial.eval₂ ψ₂ x₂ g) := by ring
    rw [this]; exact (w.map_add _ _).trans (max_le hf.2.2 hg.2.2)
  | mul_X f n hf =>
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, map_mul]
    refine ⟨(mul_le_mul' hf.1 (hx1 n)).trans (by simp), (mul_le_mul' hf.2.1 (hx2 n)).trans (by simp), ?_⟩
    have : MvPolynomial.eval₂ ψ₁ x₁ f * x₁ n - MvPolynomial.eval₂ ψ₂ x₂ f * x₂ n =
        MvPolynomial.eval₂ ψ₁ x₁ f * (x₁ n - x₂ n) + (MvPolynomial.eval₂ ψ₁ x₁ f - MvPolynomial.eval₂ ψ₂ x₂ f) * x₂ n := by
      ring
    rw [this]
    refine (w.map_add _ _).trans (max_le ?_ ?_) <;> rw [map_mul]
    · exact (mul_le_mul' hf.1 (hx n)).trans (by simp)
    · exact (mul_le_mul' hf.2.2 (hx2 n)).trans (by simp)

end

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.ApproxRingHomModPow

end ApproximateRingHom

section CloseLiftOfGroundField

open scoped NNReal IntermediateField

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.ApproxRingHomModPow

open Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.GroundFieldChange Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness

universe u

variable (p : ℕ) [Fact p.Prime]

def ExistsCloseLiftOfGroundField : Prop :=
  ∀ (Ω : Type u) [Field Ω] [CharP Ω p] [IsAlgClosed Ω] (w : Valuation Ω ℝ≥0), IsCompleteValuation w →
    ∀ (κ₁ : Subfield Ω) (L₁ : IntermediateField κ₁ Ω) (κ₂ : Subfield Ω) (L₂ : IntermediateField κ₂ Ω),
    IsThickGroundChangeSetting p w κ₁ L₁ κ₂ L₂ →
    ∀ {N : ℕ} (τ₁ : Fin N → L₁) (τ₂ : Fin N → L₂), (∀ i, (τ₁ i : Ω) = τ₂ i ∧ w (τ₁ i : Ω) ≤ 1) →
      IsPBasis p τ₁ → IsPBasis p τ₂ →
    ∀ (D : Subalgebra κ₂ Ω) (Ac : Subring Ω) (nn : Ideal Ac) (φ : κ₁ →+* Ac ⧸ nn) (ρ : ℝ≥0),
      D.FG → (∀ x ∈ D, x ∈ L₂ ∧ w x ≤ 1) → (Ac : Set Ω) = Desingularization.LogResolution.LocalMonomialization.centerLocalization w D → ρ < 1 →
      (∀ x ∈ nn, w (x : Ω) ≤ ρ) →
      (∀ (a : κ₁) (y : Ac), Ideal.Quotient.mk nn y = φ a → w ((y : Ω) - (a : Ω)) ≤ ρ) →
    ∀ (A₁ : Subalgebra κ₁ Ω) (A₂ : Subalgebra κ₂ Ω), Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.IsAffineModel w L₁ A₁ → Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.IsAffineModel w L₂ A₂ →
      (∀ i, (τ₁ i : Ω) ∈ A₁) → (∀ i, (τ₂ i : Ω) ∈ A₂) → D ≤ A₂ →
    ∀ ζ ∈ A₂, 0 < w ζ → w ζ < 1 → ∀ δ : ℝ≥0, 0 < δ →
    ∃ A₂' : Subalgebra κ₂ Ω, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.IsAffineModel w L₂ A₂' ∧ A₂ ≤ A₂' ∧
      ∃ ψ : κ₁ →+* Ω, (∀ a, ψ a ∈ adicSeriesSet w A₂' ζ) ∧ ∀ a : κ₁, w (ψ a - a) ≤ δ

theorem existsApproxRingHomModPow_of_existsCloseLiftOfGroundField (hK : ExistsCloseLiftOfGroundField.{u} p) : ExistsApproxRingHomModPow.{u} p := by
  intro Ω _ _ _ w hc κ₁ L₁ κ₂ L₂ hC N τ₁ τ₂ hτ hb1 hb2 D Ac nn φ ρ hD1 hD2 hD3 hρ hnn hφ A₁ A₂ hA₁ hA₂ hτ1
    hτ2 hDA ζ hζ hζ0 hζ1 j hj0 hj
  classical
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hζne : ζ ≠ 0 := fun h => by rw [h, map_zero] at hζ0; exact lt_irrefl _ hζ0
  have hwj : 0 < w (j : Ω) := (Valuation.pos_iff w).2 (fun h => hj0 (Subtype.ext h))
  obtain ⟨m0, hm0⟩ := NNReal.exists_pow_lt_of_lt_one hwj hζ1
  have hm : w ζ ^ (m0 + 1) < w (j : Ω) :=
    lt_of_le_of_lt (pow_le_pow_right_of_le_one' hζ1.le (Nat.le_succ m0)) hm0
  set m := m0 + 1 with hmdef
  set M := 3 * p * m with hMdef
  have hpm : m ≤ p * m := Nat.le_mul_of_pos_left m (by omega)
  have h3 : 3 * p * m = 3 * (p * m) := by ring
  have hmp : m * p = p * m := Nat.mul_comm _ _
  set E := M + m * p + 1 with hEdef
  set ε : ℝ≥0 := w ζ ^ E with hεdef
  have hε0 : 0 < ε := pow_pos hζ0 _
  have hεM : ε ≤ w ζ ^ M := pow_le_pow_right_of_le_one' hζ1.le (by omega)
  have hεm : ε < w ζ ^ m := pow_lt_pow_right_of_lt_one₀ hζ0 hζ1 (by omega)
  have hε1 : ε ≤ 1 := pow_le_one₀ (zero_le) hζ1.le
  have hεp : ε ^ (p - 1) < w ζ ^ (m * p) := by
    rw [hεdef, ← pow_mul]
    refine pow_lt_pow_right_of_lt_one₀ hζ0 hζ1 ?_
    have : E ≤ E * (p - 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  obtain ⟨baseAlgebra, hA0, hA20, ψ, hψS, hψc⟩ := hK Ω w hc κ₁ L₁ κ₂ L₂ hC τ₁ τ₂ hτ hb1 hb2 D Ac nn φ ρ hD1 hD2 hD3 hρ
    hnn hφ A₁ A₂ hA₁ hA₂ hτ1 hτ2 hDA ζ hζ hζ0 hζ1 ε hε0
  obtain ⟨t, ht⟩ := hA₁.1
  set t' : Finset Ω := t ∪ Finset.univ.image (fun i => (τ₁ i : Ω)) with ht'def
  have ht'A : ∀ x ∈ t', x ∈ A₁ := by
    intro x hx
    rcases Finset.mem_union.1 hx with h | h
    · rw [← ht]; exact Algebra.subset_adjoin h
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h; exact hτ1 i
  have hAL : ∀ a ∈ A₁, a ∈ L₁ := fun a ha => (hA₁.2.2 a).2 ⟨a, ha, 1, A₁.one_mem, by simp⟩
  have hcl : InValuationClosure w (L₁ : Set Ω) (L₂ : Set Ω) := hC.1.1.2.2.2.2.1
  have happ : ∀ x : t', ∃ y, y ∈ L₂ ∧ w ((x : Ω) - y) ≤ ε ∧ ((x : Ω) ∈ L₂ → y = x) := by
    intro x
    by_cases h : (x : Ω) ∈ L₂
    · exact ⟨x, h, by simp, fun _ => rfl⟩
    · obtain ⟨b, hb, hbw⟩ := hcl x (hAL _ (ht'A _ x.2)) ε hε0
      exact ⟨b, hb, hbw.le, fun h' => absurd h' h⟩
  choose y hyL hyw hyx using happ
  have hx1 : ∀ x : t', w (x : Ω) ≤ 1 := fun x => hA₁.2.1 _ (ht'A _ x.2)
  have hy1 : ∀ x : t', w (y x) ≤ 1 := by
    intro x
    have : y x = (x : Ω) - ((x : Ω) - y x) := by ring
    rw [this]; exact (w.map_sub _ _).trans (max_le (hx1 x) ((hyw x).trans hε1))
  set A1 : Subalgebra κ₂ Ω := baseAlgebra ⊔ Algebra.adjoin κ₂ ((Finset.univ.image y : Finset Ω) : Set Ω) with hA1def
  have hA1 : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.IsAffineModel w L₂ A1 := isAffineModel_sup_adjoin w hA0 _ (by
    intro z hz; obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hz; exact ⟨hyL x, hy1 x⟩)
  have h01 : baseAlgebra ≤ A1 := le_sup_left
  have hyA1 : ∀ x, y x ∈ A1 := fun x =>
    (le_sup_right : _ ≤ A1) (Algebra.subset_adjoin (by simp))
  have hζ1' : ζ ∈ A1 := h01 (hA20 hζ)
  let xg : t' → Ω := fun x => x
  have hrange : (MvPolynomial.aeval (R := κ₁) xg).range = A₁ := by
    rw [← Algebra.adjoin_range_eq_range_aeval]
    apply le_antisymm
    · exact Algebra.adjoin_le (by rintro _ ⟨x, rfl⟩; exact ht'A _ x.2)
    · rw [← ht]; exact Algebra.adjoin_mono (fun z hz => ⟨⟨z, Finset.mem_union_left _ hz⟩, rfl⟩)
  have hmemA : ∀ P, MvPolynomial.aeval (R := κ₁) xg P ∈ A₁ := fun P => hrange ▸ ⟨P, rfl⟩
  let aevA : MvPolynomial t' κ₁ →+* A₁ :=
    ((MvPolynomial.aeval (R := κ₁) xg).codRestrict A₁ hmemA).toRingHom
  have haevA : ∀ P, ((aevA P : A₁) : Ω) = MvPolynomial.aeval (R := κ₁) xg P := fun P => rfl
  have hsurj : Function.Surjective aevA := by
    intro a
    have : (a : Ω) ∈ (MvPolynomial.aeval (R := κ₁) xg).range := hrange ▸ a.2
    obtain ⟨P, hP⟩ := this
    exact ⟨P, Subtype.ext (by rw [haevA]; exact hP)⟩
  obtain ⟨S, hS⟩ : (RingHom.ker aevA).FG := IsNoetherian.noetherian _
  let E0 : MvPolynomial t' κ₁ →+* Ω := MvPolynomial.eval₂Hom ψ y
  have hψ1 : ∀ c, w (ψ c) ≤ 1 := fun c => valuation_le_one_of_mem_adicSeriesSet w (hψS c)
  have hk1 : ∀ c : κ₁, w (algebraMap κ₁ Ω c) ≤ 1 := fun c => hA₁.2.1 _ (A₁.algebraMap_mem c)
  have hclose : ∀ P, w (E0 P) ≤ 1 ∧ w (E0 P - ((aevA P : A₁) : Ω)) ≤ ε := by
    intro P
    have h := eval₂_le_one_and_sub_le_of_close w ψ (algebraMap κ₁ Ω) y xg ε hψ1 hk1 hy1 hx1 (fun c => hψc c)
      (fun x => by rw [← Valuation.map_neg, neg_sub]; exact hyw x) P
    refine ⟨h.1, ?_⟩
    rw [haevA, MvPolynomial.aeval_def]; exact h.2.2
  have hE0S : ∀ (B : Subalgebra κ₂ Ω) (hB : ∀ f ∈ B, w f ≤ 1) (hζB : ζ ∈ B), A1 ≤ B →
      ∀ P, E0 P ∈ adicSeriesSubring w B hB ζ hζB := by
    intro B hB hζB hle P
    refine MvPolynomial.eval₂_mem (fun i _ => adicSeriesSet_mono w (h01.trans hle) (hψS _)) (fun x => ?_)
    exact mem_adicSeriesSet_of_mem_centerLocalization w hB (mem_centerLocalization w (hle (hyA1 x)))
  have hB1 := hA1.2.1
  have hrel : ∀ f ∈ S, ∃ g ∈ A1, ∃ h ∈ A1, w h = 1 ∧ w g ≤ w ζ ^ M ∧ ∃ x' ∈ adicSeriesSet w A1 ζ,
      E0 f = g / h + ζ ^ M * x' := by
    intro f hf
    have hker : f ∈ RingHom.ker aevA := hS ▸ Ideal.subset_span hf
    have h0 : ((aevA f : A₁) : Ω) = 0 := by rw [RingHom.mem_ker.1 hker]; rfl
    have hw : w (E0 f) ≤ ε := by have := (hclose f).2; rwa [h0, sub_zero] at this
    obtain ⟨c, ⟨g, hg, h, hh, hwh, rfl⟩, x', hx', e⟩ := exists_eq_add_pow_mul_of_mem_adicSeriesSet w hζ1' hζ0 (hE0S A1 hB1 hζ1' le_rfl f) M
    refine ⟨g, hg, h, hh, hwh, ?_, x', hx', e⟩
    have hgw : w (g / h) = w g := by rw [map_div₀, hwh, div_one]
    rw [← hgw]
    have : g / h = E0 f - ζ ^ M * x' := by rw [e]; ring
    rw [this]
    refine (w.map_sub _ _).trans (max_le (hw.trans hεM) ?_)
    rw [map_mul, map_pow]
    calc w ζ ^ M * w x' ≤ w ζ ^ M * 1 := mul_le_mul_of_nonneg_left (valuation_le_one_of_mem_adicSeriesSet w hx') (zero_le)
      _ = _ := mul_one _
  choose! gR hgR hR hhR hwhR hwgR xR hxR heR using hrel
  obtain ⟨Pj, hPj⟩ := hsurj j
  set J := E0 Pj with hJdef
  have hJw : w J = w (j : Ω) := by
    have h := (hclose Pj).2
    rw [hPj] at h
    have hlt : w (J - j) < w (j : Ω) := lt_of_le_of_lt h (lt_trans hεm hm)
    have : J = (J - j) + j := by ring
    rw [this, Valuation.map_add_eq_of_lt_right _ hlt]
  obtain ⟨cj, ⟨gj, hgj, hj', hhj, hwhj, rfl⟩, xj, hxj, ej⟩ :=
    exists_eq_add_pow_mul_of_mem_adicSeriesSet w hζ1' hζ0 (hE0S A1 hB1 hζ1' le_rfl Pj) (m + 1)
  have hsmall : w (ζ ^ (m + 1) * xj) < w (j : Ω) := by
    rw [map_mul, map_pow]
    calc w ζ ^ (m + 1) * w xj ≤ w ζ ^ (m + 1) * 1 := mul_le_mul_of_nonneg_left (valuation_le_one_of_mem_adicSeriesSet w hxj) (zero_le)
      _ = w ζ ^ (m + 1) := mul_one _
      _ ≤ w ζ ^ m := pow_le_pow_right_of_le_one' hζ1.le (Nat.le_succ m)
      _ < _ := hm
  have hgjw : w gj = w (j : Ω) := by
    have : gj / hj' = J - ζ ^ (m + 1) * xj := by rw [hJdef, ej]; ring
    have h2 := congrArg w this
    rw [map_div₀, hwhj, div_one, Valuation.map_sub_eq_of_lt_left _ (by rw [hJw]; exact hsmall), hJw] at h2
    exact h2
  have hgj0 : gj ≠ 0 := fun h => by rw [h, map_zero] at hgjw; rw [← hgjw] at hwj; exact lt_irrefl _ hwj
  have hhj0 : hj' ≠ 0 := fun h => by rw [h, map_zero] at hwhj; exact zero_ne_one hwhj
  set eJ := ζ ^ m / gj with heJ
  have heJ1 : w eJ ≤ 1 := by
    rw [heJ, map_div₀, map_pow, hgjw]
    exact (div_le_one₀ hwj).2 hm.le
  have hA1L : ∀ z ∈ A1, z ∈ L₂ := fun z hz => (hA1.2.2 z).2 ⟨z, hz, 1, A1.one_mem, by simp⟩
  have hζL : ζ ∈ L₂ := hA1L ζ hζ1'
  set T : Finset Ω := S.image (fun f => gR f / ζ ^ M) ∪ {eJ} with hTdef
  have hT : ∀ z ∈ T, z ∈ L₂ ∧ w z ≤ 1 := by
    intro z hz
    rcases Finset.mem_union.1 hz with h | h
    · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 h
      refine ⟨div_mem (hA1L _ (hgR f hf)) (pow_mem hζL M), ?_⟩
      rw [map_div₀, map_pow]; exact (div_le_one₀ (pow_pos hζ0 M)).2 (hwgR f hf)
    · rw [Finset.mem_singleton.1 h]
      exact ⟨div_mem (pow_mem hζL m) (hA1L _ hgj), heJ1⟩
  set A' : Subalgebra κ₂ Ω := A1 ⊔ Algebra.adjoin κ₂ (T : Set Ω) with hA'def
  have hA' : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.IsAffineModel w L₂ A' := isAffineModel_sup_adjoin w hA1 T hT
  have h1' : A1 ≤ A' := le_sup_left
  have hTA : ∀ z ∈ T, z ∈ A' := fun z hz => (le_sup_right : _ ≤ A') (Algebra.subset_adjoin hz)
  have hle : A₂ ≤ A' := hA20.trans (h01.trans h1')
  have hB' := hA'.2.1
  have hζ' : ζ ∈ A' := hle hζ
  let E0S : MvPolynomial t' κ₁ →+* adicSeriesSubring w A' hA'.2.1 ζ (hle hζ) :=
    E0.codRestrict _ (hE0S A' hA'.2.1 (hle hζ) h1')
  have hE0Sv : ∀ P, ((E0S P : adicSeriesSubring w A' hA'.2.1 ζ (hle hζ)) : Ω) = E0 P := fun P => rfl
  let gq := (Ideal.Quotient.mk (Ideal.span {adicParameter w A' hA'.2.1 (hle hζ) ^ M})).comp E0S
  have hker : RingHom.ker aevA ≤ RingHom.ker gq := by
    rw [← hS, Ideal.span_le]
    intro f hf
    rw [SetLike.mem_coe, RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton']
    have hmem : gR f / ζ ^ M / hR f + xR f ∈ adicSeriesSet w A' ζ := by
      refine add_mem_adicSeriesSet w (mem_adicSeriesSet_of_mem_centerLocalization w hB' ⟨_, hTA _ ?_, hR f, h1' (hhR f hf), hwhR f hf, rfl⟩)
        (adicSeriesSet_mono w h1' (hxR f hf))
      exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨f, hf, rfl⟩)
    refine ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
    have hh0 : hR f ≠ 0 := fun h => by have := hwhR f hf; rw [h, map_zero] at this; exact zero_ne_one this
    show (gR f / ζ ^ M / hR f + xR f) * ζ ^ M = E0 f
    rw [heR f hf]
    field_simp
  let φ₀ := aevA.liftOfSurjective hsurj ⟨gq, hker⟩
  have hφ₀ : ∀ P, φ₀ (aevA P) = Ideal.Quotient.mk _ (E0S P) := fun P =>
    RingHom.liftOfSurjective_comp_apply aevA hsurj ⟨gq, hker⟩ P
  refine ⟨A', hA', hle, m, M, by omega, le_rfl, φ₀, ?_, ?_, ε, hεp, ?_⟩
  · intro i c hc'
    have hxi : (τ₁ i : Ω) ∈ t' := Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)
    have hX : aevA (MvPolynomial.X ⟨_, hxi⟩) = ⟨(τ₁ i : Ω), hτ1 i⟩ :=
      Subtype.ext (by rw [haevA, MvPolynomial.aeval_X])
    rw [← hX, hφ₀]
    congr 1
    apply Subtype.ext
    rw [hE0Sv, hc']
    show (τ₁ i : Ω) = MvPolynomial.eval₂ ψ y (MvPolynomial.X ⟨_, hxi⟩)
    rw [MvPolynomial.eval₂_X, hyx _ (by rw [(hτ i).1]; exact (τ₂ i).2)]
  · have hJ0 : J ≠ 0 := fun h => by rw [h, map_zero] at hJw; rw [← hJw] at hwj; exact lt_irrefl _ hwj
    set u := 1 + (ζ * eJ * hj') * xj with hudef
    have hcen : ζ * eJ * hj' ∈ A' := A'.mul_mem (A'.mul_mem hζ' (hTA _ (Finset.mem_union_right _ (by simp))))
      (h1' hhj)
    have hu : u ∈ adicSeriesSet w A' ζ :=
      add_mem_adicSeriesSet w (mem_adicSeriesSet_of_mem_centerLocalization w hB' (mem_centerLocalization w A'.one_mem))
        (mul_mem_adicSeriesSet w hB' hζ' (mem_adicSeriesSet_of_mem_centerLocalization w hB' (mem_centerLocalization w hcen)) (adicSeriesSet_mono w h1' hxj))
    have hlt : w ((ζ * eJ * hj') * xj) < 1 := by
      rw [map_mul, map_mul, map_mul, hwhj, mul_one]
      calc w ζ * w eJ * w xj ≤ w ζ * 1 * 1 :=
            mul_le_mul' (mul_le_mul_of_nonneg_left heJ1 (zero_le)) (valuation_le_one_of_mem_adicSeriesSet w (adicSeriesSet_mono w h1' hxj))
        _ < 1 := by rw [mul_one, mul_one]; exact hζ1
    have hu1 : w u = 1 := by
      rw [hudef, add_comm, Valuation.map_add_eq_of_lt_right _ (by rw [map_one]; exact hlt), map_one]
    have hu0 : u ≠ 0 := fun h => by rw [h, map_zero] at hu1; exact zero_ne_one hu1
    have huinv := inv_mem_adicSeriesSet w hB' hζ' hζ0 hζ1 hu hu1
    have hJu : J = gj / hj' * u := by
      rw [hJdef, ej, hudef, heJ]; field_simp; ring
    have hq : ζ ^ m / J = eJ * hj' * u⁻¹ := by
      rw [hJu, heJ]; field_simp
    have hqS : ζ ^ m / J ∈ adicSeriesSet w A' ζ := by
      rw [hq]
      exact mul_mem_adicSeriesSet w hB' hζ' (mul_mem_adicSeriesSet w hB' hζ'
        (mem_adicSeriesSet_of_mem_centerLocalization w hB' (mem_centerLocalization w (hTA _ (Finset.mem_union_right _ (by simp)))))
        (mem_adicSeriesSet_of_mem_centerLocalization w hB' (mem_centerLocalization w (h1' hhj)))) huinv
    refine ⟨E0S Pj, by rw [← hPj, hφ₀], ⟨⟨_, hqS⟩, Subtype.ext ?_⟩⟩
    show ζ ^ m = J * (ζ ^ m / J)
    field_simp
  · intro a
    obtain ⟨P, rfl⟩ := hsurj a
    exact ⟨E0S P, (hφ₀ P).symm, (hclose P).2⟩

theorem existsApproxRingHomToSeries_of_existsCloseLiftOfGroundField (hK : ExistsCloseLiftOfGroundField.{u} p) : ExistsApproxRingHomToSeries.{u} p := existsApproxRingHomToSeries_of_existsApproxRingHomModPow p (existsApproxRingHomModPow_of_existsCloseLiftOfGroundField p hK)

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.ApproxRingHomModPow

end CloseLiftOfGroundField

section ApproxRingHomToSeries

open scoped NNReal IntermediateField

namespace Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.ApproxRingHomModPow

open Desingularization.LogResolution.ThickLocalUniformization Desingularization.LogResolution.FFiniteRings.GroundFieldChange Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness

universe u

variable (p : ℕ) [Fact p.Prime]

lemma natCast_eq_zero_of_valuation_lt_one {Ω : Type u} [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0) (n : ℕ) (h : w (n : Ω) < 1) :
    (n : Ω) = 0 := by
  have hp2 := (Fact.out : p.Prime).two_le
  by_contra hne
  have hF : (n : Ω) ^ p = n := by
    have h2 := congrArg (ZMod.castHom (dvd_refl p) Ω) (ZMod.pow_card (n : ZMod p))
    rw [map_pow, map_natCast] at h2
    exact h2
  have h1 : (n : Ω) ^ (p - 1) = 1 := by
    have hp1 : p = (p - 1) + 1 := by omega
    have : (n : Ω) ^ (p - 1) * n = 1 * n := by rw [← pow_succ, ← hp1, hF, one_mul]
    exact mul_right_cancel₀ hne this
  have h3 := congrArg w h1
  rw [map_pow, map_one] at h3
  have hlt : w (n : Ω) ^ (p - 1) < 1 := pow_lt_one₀ (zero_le) h (by omega)
  rw [h3] at hlt; exact lt_irrefl _ hlt

lemma charP_quotient_span_adicParameter {Ω : Type u} [Field Ω] [CharP Ω p] (w : Valuation Ω ℝ≥0) {κ : Subfield Ω} {B : Subalgebra κ Ω}
    (hB : ∀ f ∈ B, w f ≤ 1) {ζ : Ω} (hζ : ζ ∈ B) (hζ1 : w ζ < 1) :
    CharP (adicSeriesSubring w B hB ζ hζ ⧸ Ideal.span {adicParameter w B hB hζ}) p := by
  refine CharP.quotient' p _ (fun x hx => ?_)
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hx
  have h2 : (c : Ω) * ζ = (x : Ω) := by have := congrArg Subtype.val hc; simpa [adicParameter] using this
  apply Subtype.ext
  simp only [SubringClass.coe_natCast, ZeroMemClass.coe_zero]
  apply natCast_eq_zero_of_valuation_lt_one p w
  rw [← h2, map_mul]
  calc w (c : Ω) * w ζ ≤ 1 * w ζ := mul_le_mul_of_nonneg_right (valuation_le_one_of_mem_adicSeriesSet w c.2) (zero_le)
    _ < 1 := by rw [one_mul]; exact hζ1

theorem existsCloseLiftOfGroundField : ExistsCloseLiftOfGroundField.{u} p := by
  intro Ω _ _ _ w hc κ₁ L₁ κ₂ L₂ hC N τ₁ τ₂ hτ hb1 hb2 D Ac nn φ ρ hD1 hD2 hD3 hρ hnn hφ A₁ A₂ hA₁ hA₂ hτ1
    hτ2 hDA ζ hζ hζ0 hζ1 δ hδ
  classical
  obtain ⟨⟨e, s, hs⟩, -⟩ := PBasisProperties.hasUniquePDegreeOfFrobeniusFinite p κ₁ hC.1.1.1
  have hcl : InValuationClosure w (L₁ : Set Ω) (L₂ : Set Ω) := hC.1.1.2.2.2.2.1
  set δ₀ : ℝ≥0 := min δ (1 / 2) with hδ₀
  have hδ₀0 : 0 < δ₀ := lt_min hδ (by norm_num)
  have hδ₀1 : δ₀ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have happ : ∀ i, ∃ z ∈ (L₂ : Set Ω), w ((s i : Ω) - z) < δ₀ := fun i =>
    hcl (s i : Ω) (L₁.algebraMap_mem (s i)) δ₀ hδ₀0
  choose sS hsL hsw using happ
  have hk1 : ∀ c : κ₁, w (c : Ω) ≤ 1 := fun c => hA₁.2.1 _ (A₁.algebraMap_mem c)
  have hsS1 : ∀ i, w (sS i) ≤ 1 := by
    intro i
    have : sS i = (s i : Ω) - ((s i : Ω) - sS i) := by ring
    rw [this]; exact (w.map_sub _ _).trans (max_le (hk1 _) ((hsw i).le.trans hδ₀1.le))
  set B : Subalgebra κ₂ Ω := A₂ ⊔ Algebra.adjoin κ₂ ((Finset.univ.image sS : Finset Ω) : Set Ω) with hBdef
  have hB : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.IsAffineModel w L₂ B := isAffineModel_sup_adjoin w hA₂ _ (by
    intro z hz; obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz; exact ⟨hsL i, hsS1 i⟩)
  have h2B : A₂ ≤ B := le_sup_left
  have hsB : ∀ i, sS i ∈ B := fun i => (le_sup_right : _ ≤ B) (Algebra.subset_adjoin (by simp))
  have hBL : ∀ z ∈ B, z ∈ L₂ := fun z hz => (hB.2.2 z).2 ⟨z, hz, 1, B.one_mem, by simp⟩
  let mB : Ideal B :=
    { carrier := {b | w (b : Ω) < 1}
      add_mem' := fun {a b} ha hb => lt_of_le_of_lt (w.map_add _ _) (max_lt ha hb)
      zero_mem' := by simp
      smul_mem' := fun c {b} hb => by
        show w ((c : Ω) * b) < 1
        rw [map_mul]
        calc w (c : Ω) * w (b : Ω) ≤ 1 * w (b : Ω) := mul_le_mul_of_nonneg_right (hB.2.1 _ c.2) (zero_le)
          _ < 1 := by rw [one_mul]; exact hb }
  have : Algebra.FiniteType κ₂ B := ⟨(Subalgebra.fg_top B).2 hB.1⟩
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing κ₂ B
  obtain ⟨G, hG⟩ : mB.FG := IsNoetherian.noetherian _
  have hGw : ∀ d ∈ G, w (d : Ω) < 1 := fun d hd => by
    have : d ∈ mB := hG ▸ Ideal.subset_span hd
    exact this
  set ρG : ℝ≥0 := G.sup (fun d => w (d : Ω)) with hρG
  have hρG1 : ρG < 1 := (Finset.sup_lt_iff (by norm_num)).2 hGw
  have hdρ : ∀ d ∈ G, w (d : Ω) ≤ ρG := fun d hd => Finset.le_sup (f := fun d : B => w (d : Ω)) hd
  have hcomb : ∀ x ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w B, w x < 1 →
      ∃ c : B → Ω, (∀ d, c d ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w B) ∧ x = ∑ d ∈ G, c d * d := by
    rintro x ⟨g, hg, h, hh, hwh, rfl⟩ hx
    have hgm : (⟨g, hg⟩ : B) ∈ mB := by
      show w g < 1
      rwa [map_div₀, hwh, div_one] at hx
    rw [← hG] at hgm
    obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.1 hgm
    refine ⟨fun d => (f d : Ω) / h, fun d => ⟨_, (f d).2, h, hh, hwh, rfl⟩, ?_⟩
    have hh0 : h ≠ 0 := fun h0 => by rw [h0, map_zero] at hwh; exact zero_ne_one hwh
    have := congrArg Subtype.val hf
    simp only [smul_eq_mul] at this
    rw [← this]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun d _ => ?_
    field_simp
  obtain ⟨k, hk⟩ := NNReal.exists_pow_lt_of_lt_one hζ0 hρG1
  have hζL : ζ ∈ L₂ := hBL ζ (h2B hζ)
  set T : Finset Ω := G.image (fun d : B => (d : Ω) ^ k / ζ) with hTdef
  have hT : ∀ z ∈ T, z ∈ L₂ ∧ w z ≤ 1 := by
    intro z hz
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hz
    refine ⟨div_mem (pow_mem (hBL _ d.2) k) hζL, ?_⟩
    rw [map_div₀, map_pow]
    exact (div_le_one₀ hζ0).2 ((pow_le_pow_left₀ (zero_le) (hdρ d hd) k).trans hk.le)
  set A' : Subalgebra κ₂ Ω := B ⊔ Algebra.adjoin κ₂ (T : Set Ω) with hA'def
  have hA' : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.IsAffineModel w L₂ A' := isAffineModel_sup_adjoin w hB T hT
  have hBA' : B ≤ A' := le_sup_left
  have hTA : ∀ z ∈ T, z ∈ A' := fun z hz => (le_sup_right : _ ≤ A') (Algebra.subset_adjoin hz)
  have hζ' : ζ ∈ A' := hBA' (h2B hζ)
  have hB' := hA'.2.1
  have hcS : ∀ x ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w B, x ∈ adicSeriesSet w A' ζ := fun x hx =>
    mem_adicSeriesSet_of_mem_centerLocalization w hB' (centerLocalization_mono w hBA' hx)
  have hAcB : ∀ x : Ac, (x : Ω) ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w B := fun x =>
    centerLocalization_mono w (hDA.trans h2B) (by rw [← hD3]; exact x.2)
  have hAcC : Ac ≤ adicSeriesSubring w A' hA'.2.1 ζ hζ' := fun x hx => hcS _ (hAcB ⟨x, hx⟩)
  let inc : Ac →+* adicSeriesSubring w A' hA'.2.1 ζ hζ' := Subring.inclusion hAcC
  have hinc : ∀ x : Ac, ((inc x : adicSeriesSubring w A' hA'.2.1 ζ hζ') : Ω) = x := fun x => rfl
  let zz := adicParameter w A' hA'.2.1 hζ'
  let mkZ := Ideal.Quotient.mk (Ideal.span {zz})
  have : CharP (adicSeriesSubring w A' hA'.2.1 ζ hζ' ⧸ Ideal.span {zz}) p := charP_quotient_span_adicParameter p w hA'.2.1 hζ' hζ1
  let toC : B → adicSeriesSubring w A' hA'.2.1 ζ hζ' := fun d => ⟨d, hcS _ (mem_centerLocalization w d.2)⟩
  let I : Ideal (adicSeriesSubring w A' hA'.2.1 ζ hζ') := Ideal.span ((G.image toC : Finset _) : Set _)
  let N' := I.map mkZ
  have hI : ∀ z : adicSeriesSubring w A' hA'.2.1 ζ hζ', (z : Ω) ∈ Desingularization.LogResolution.LocalMonomialization.centerLocalization w B → w (z : Ω) < 1 → z ∈ I := by
    intro z hz hzw
    obtain ⟨c, hcc, hzc⟩ := hcomb _ hz hzw
    have : z = ∑ d ∈ G, (⟨c d, hcS _ (hcc d)⟩ : adicSeriesSubring w A' hA'.2.1 ζ hζ') * toC d :=
      Subtype.ext (by push_cast; exact hzc)
    rw [this]
    exact Ideal.sum_mem _ fun d hd => Ideal.mul_mem_left _ _
      (Ideal.subset_span (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hd)))
  have hIb : ∀ z ∈ I, w (z : Ω) ≤ ρG := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
      exact hdρ d hd
    | zero => simp
    | add x y _ _ hx hy =>
      show w ((x : Ω) + (y : Ω)) ≤ ρG
      exact (w.map_add _ _).trans (max_le hx hy)
    | smul a x _ hx =>
      show w ((a : Ω) * (x : Ω)) ≤ ρG
      rw [map_mul]
      calc w (a : Ω) * w (x : Ω) ≤ 1 * ρG := mul_le_mul' (valuation_le_one_of_mem_adicSeriesSet w a.2) hx
        _ = ρG := one_mul _
  have hnil : ∃ a : ℕ, N' ^ a = ⊥ := by
    have hfg : N'.FG := Ideal.FG.map ⟨G.image toC, rfl⟩ mkZ
    have hle : N' ≤ nilradical _ := by
      show Ideal.map mkZ (Ideal.span _) ≤ _
      rw [Ideal.map_span, Ideal.span_le]
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hz)
      refine (mem_nilradical).2 ⟨k, ?_⟩
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton']
      have hdT : (d : Ω) ^ k / ζ ∈ adicSeriesSet w A' ζ :=
        mem_adicSeriesSet_of_mem_centerLocalization w hB' (mem_centerLocalization w (hTA _ (Finset.mem_image_of_mem _ hd)))
      refine ⟨⟨_, hdT⟩, Subtype.ext ?_⟩
      have hζne : ζ ≠ 0 := fun h => by rw [h, map_zero] at hζ0; exact lt_irrefl _ hζ0
      show (d : Ω) ^ k / ζ * ζ = ((toC d : adicSeriesSubring w A' hA'.2.1 ζ hζ') : Ω) ^ k
      rw [div_mul_cancel₀ _ hζne]
    obtain ⟨a, ha⟩ := (Ideal.FG.isNilpotent_iff_le_nilradical hfg).2 hle
    exact ⟨a, by rw [ha, Ideal.zero_eq_bot]⟩
  obtain ⟨a, ha⟩ := hnil
  let q : Ac →+* (adicSeriesSubring w A' hA'.2.1 ζ hζ' ⧸ Ideal.span {zz}) ⧸ N' :=
    (Ideal.Quotient.mk N').comp (mkZ.comp inc)
  have hq0 : ∀ x ∈ nn, q x = 0 := by
    intro x hx
    have hxI : inc x ∈ I := hI _ (hAcB x) (lt_of_le_of_lt (hnn x hx) hρ)
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem mkZ hxI)
  let φ₀' := (Ideal.Quotient.lift nn q hq0).comp φ
  have hφ₀' : ∀ (g : κ₁) (y : Ac), Ideal.Quotient.mk nn y = φ g → φ₀' g = q y := by
    intro g y hy
    show Ideal.Quotient.lift nn q hq0 (φ g) = q y
    rw [← hy, Ideal.Quotient.lift_mk]
  choose yv hyv using fun i => Ideal.Quotient.mk_surjective (φ (s i))
  let sC : Fin e → adicSeriesSubring w A' hA'.2.1 ζ hζ' := fun i => ⟨sS i, hcS _ (mem_centerLocalization w (hsB i))⟩
  have hv : ∀ i, Ideal.Quotient.mk N' (mkZ (sC i)) = φ₀' (s i) := by
    intro i
    rw [hφ₀' (s i) (yv i) (hyv i)]
    show Ideal.Quotient.mk N' (mkZ (sC i)) = Ideal.Quotient.mk N' (mkZ (inc (yv i)))
    rw [Ideal.Quotient.eq, ← map_sub]
    refine Ideal.mem_map_of_mem mkZ (hI _ ?_ ?_)
    · show sS i - (yv i : Ω) ∈ _
      rw [sub_eq_add_neg]
      exact add_mem_centerLocalization w (mem_centerLocalization w (hsB i)) (neg_mem_centerLocalization w (hAcB (yv i)))
    · show w (sS i - (yv i : Ω)) < 1
      have h1 := hφ (s i) (yv i) (hyv i)
      have : sS i - (yv i : Ω) = -((s i : Ω) - sS i) - ((yv i : Ω) - s i) := by ring
      rw [this]
      refine lt_of_le_of_lt ((w.map_sub _ _).trans (max_le_max (by rw [Valuation.map_neg]; exact (hsw i).le) h1))
        (max_lt hδ₀1 hρ)
  obtain ⟨φ₁, ⟨hφ₁, hφ₁s⟩, -⟩ := PBasisProperties.pBasisLiftUniqueOfNilpotent p κ₁ _ s hs N' a ha φ₀' (fun i => mkZ (sC i)) hv
  obtain ⟨ψC, ⟨hψ1, hψs⟩, -⟩ := PBasisProperties.pBasisLiftUniqueOfAdicComplete p κ₁ (adicSeriesSubring w A' hA'.2.1 ζ hζ') s hs (Ideal.span {zz})
    (isAdicComplete_adicSeriesSubring w hA'.2.1 hζ' hc hζ0 hζ1) φ₁ sC (fun i => (hφ₁s i).symm)
  refine ⟨A', hA', h2B.trans hBA', (adicSeriesSubring w A' hA'.2.1 ζ hζ').subtype.comp ψC, fun g => (ψC g).2, fun g => ?_⟩
  set ρ₂ : ℝ≥0 := max (max ρG (w ζ)) ρ with hρ₂
  have hρ₂1 : ρ₂ < 1 := max_lt (max_lt hρG1 hζ1) hρ
  have hrough : ∀ g : κ₁, w (((adicSeriesSubring w A' hA'.2.1 ζ hζ').subtype.comp ψC) g - algebraMap κ₁ Ω g) ≤ ρ₂ := by
    intro g
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (φ g)
    have h1 : Ideal.Quotient.mk N' (mkZ (ψC g)) = Ideal.Quotient.mk N' (mkZ (inc y)) := by
      have e1 : mkZ (ψC g) = φ₁ g := by rw [← hψ1]; rfl
      have e2 : Ideal.Quotient.mk N' (φ₁ g) = φ₀' g := by rw [← hφ₁]; rfl
      rw [e1, e2, hφ₀' g y hy]; rfl
    rw [Ideal.Quotient.eq, ← map_sub] at h1
    have h2 : ψC g - inc y ∈ Ideal.comap mkZ (Ideal.map mkZ I) := h1
    rw [Ideal.comap_map_of_surjective mkZ Ideal.Quotient.mk_surjective] at h2
    obtain ⟨y₁, hy₁, z₁, hz₁, hsum⟩ := Submodule.mem_sup.1 h2
    have hz₁' : mkZ z₁ = 0 := by simpa using hz₁
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 hz₁')
    have hz₁w : w (z₁ : Ω) ≤ w ζ := by
      rw [← hc]
      show w ((c : Ω) * ζ) ≤ w ζ
      rw [map_mul]
      calc w (c : Ω) * w ζ ≤ 1 * w ζ := mul_le_mul_of_nonneg_right (valuation_le_one_of_mem_adicSeriesSet w c.2) (zero_le)
        _ = w ζ := one_mul _
    have hdiff : w ((ψC g : Ω) - y) ≤ max ρG (w ζ) := by
      have : (ψC g : Ω) - y = (y₁ : Ω) + z₁ := by
        exact (congrArg Subtype.val hsum).symm
      rw [this]; exact (w.map_add _ _).trans (max_le_max (hIb _ hy₁) hz₁w)
    have h3 := hφ g y hy
    show w ((ψC g : Ω) - g) ≤ ρ₂
    have : (ψC g : Ω) - g = ((ψC g : Ω) - y) + ((y : Ω) - g) := by ring
    rw [this]
    exact (w.map_add _ _).trans (max_le_max hdiff h3)
  have hbasis : ∀ i, w (((adicSeriesSubring w A' hA'.2.1 ζ hζ').subtype.comp ψC) (s i) - algebraMap κ₁ Ω (s i)) ≤ δ := by
    intro i
    show w ((ψC (s i) : Ω) - s i) ≤ δ
    rw [hψs i]
    show w (sS i - s i) ≤ δ
    rw [← Valuation.map_neg, neg_sub]
    exact (hsw i).le.trans (min_le_left _ _)
  exact ringHomCloseOfCloseOnPBasis p κ₁ Ω s hs w _ (algebraMap κ₁ Ω) ρ₂ δ hρ₂1 (fun g => valuation_le_one_of_mem_adicSeriesSet w (ψC g).2) hk1 hrough hbasis g

theorem existsApproxRingHomToSeries : ExistsApproxRingHomToSeries.{u} p := existsApproxRingHomToSeries_of_existsCloseLiftOfGroundField p (existsCloseLiftOfGroundField p)

end Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.AdicApproximationCompletion.ApproxRingHomModPow

end ApproxRingHomToSeries
