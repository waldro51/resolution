module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.GaussNormAndCarriers
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.PreservationOfNormalization
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.PowerSeriesCoeffSpan

@[expose] public section

section PreservationOfLocalizationAndRadical

section PreservationSpanAndLocalization

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CoefficientLifting
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}

theorem hasCoeffsIn_mul {R : Subalgebra k K} {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (R : Set K) F)
    (hG : HasCoeffsIn (R : Set K) G) : HasCoeffsIn (R : Set K) (F * G) := by
  classical
  intro d
  rw [MvPowerSeries.coeff_mul]
  exact Subalgebra.sum_mem _ fun p _ => Subalgebra.mul_mem _ (hF _) (hG _)

theorem hasCoeffsIn_spanIn_mul {R : Subalgebra k K} {T : Set K} {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (R : Set K) F)
    (hG : HasCoeffsIn (spanIn R T) G) : HasCoeffsIn (spanIn R T) (F * G) := by
  classical
  intro d
  rw [MvPowerSeries.coeff_mul]
  refine Submodule.sum_mem _ fun p _ => ?_
  have e : coeff p.1 F * coeff p.2 G = (⟨_, hF p.1⟩ : R) • coeff p.2 G := rfl
  rw [e]
  exact Submodule.smul_mem _ _ (hG p.2)

theorem preserves_and_radius_mem_of_isAdaptedToChart {p : LocalPresentation k K} {A : Subalgebra k K} (h : p.IsAdaptedToChart A) : Preserves p.τ A ∧ p.T ∈ A :=
  ⟨h.2.1, h.1⟩

theorem hasCoeffsIn_spanIn_of_mem_spanIn (τ : PowerSeriesHom k K σ) {R : Subalgebra k K} {S T : Set K} (hR : Preserves τ R)
    (hS : ∀ f ∈ S, HasCoeffsIn (spanIn R T) (τ f)) : ∀ f ∈ spanIn R S, HasCoeffsIn (spanIn R T) (τ f) := by
  intro f hf
  change f ∈ Submodule.span R S at hf
  induction hf using Submodule.span_induction with
  | mem x hx => exact hS x hx
  | zero => intro d; rw [map_zero, map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => intro d; rw [map_add, map_add]; exact Submodule.add_mem _ (hx d) (hy d)
  | smul a x _ hx => change HasCoeffsIn _ (τ ((a : K) * x)); rw [map_mul]; exact hasCoeffsIn_spanIn_mul (hR _ a.2) hx

theorem hasCoeffsIn_of_mem_adjoin (τ : PowerSeriesHom k K σ) {B : Subalgebra k K} {S : Set K}
    (hk : ∀ c : k, HasCoeffsIn (B : Set K) (τ (algebraMap k K c))) (h : ∀ f ∈ S, HasCoeffsIn (B : Set K) (τ f)) :
    ∀ f ∈ Algebra.adjoin k S, HasCoeffsIn (B : Set K) (τ f) := by
  intro f hf
  induction hf using Algebra.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap r => exact hk r
  | add x y _ _ hx hy => intro d; rw [map_add, map_add]; exact B.add_mem (hx d) (hy d)
  | mul x y _ _ hx hy => rw [map_mul]; exact hasCoeffsIn_mul hx hy

theorem isUnitMultiple_of_isNormal (hIc : BirationalSubalgebras.IntegralClosureProperties k) (τ : PowerSeriesHom k K σ) {R : Subalgebra k K} {g : K} (hτ : IsConstantCoeffSection τ) (hR : IsNormal R)
    (hg0 : g ≠ 0) (h : HasCoeffsIn (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (spanIn R {g})) (τ g)) : IsUnitMultiple R τ g := by
  refine ⟨C g⁻¹ * τ g, fun d => ?_, ?_, ?_⟩
  · rw [MvPowerSeries.coeff_C_mul]
    have hd := h d
    rw [(hIc.span (R := R) (I := {g})).2.1, hIc.princ hR] at hd
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hd
    rw [← hr]
    have e : g⁻¹ * (r • g) = r := by
      change g⁻¹ * ((r : K) * g) = r
      field_simp
    rw [e]; exact r.2
  · rw [map_mul, constantCoeff_C, hτ g, inv_mul_cancel₀ hg0]
  · rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hg0, map_one, one_mul]

theorem preserves_of_isLocalizationOf (hA : PowerSeriesMapProperties k) (τ : PowerSeriesHom k K σ) {A R : Subalgebra k K} (hτ : IsConstantCoeffSection τ) (hk : Preserves τ A)
    (hl : IsLocalizationOf A R) : Preserves τ R := by
  intro x hx
  obtain ⟨a, ha, b, hb, hbU, rfl⟩ := hl.2 x hx
  have hb0 : b ≠ 0 := hbU.2.1
  have hbR : HasCoeffsIn (R : Set K) (τ b) := fun d => hl.1 (hk b hb d)
  have hc : IsUnitIn R (constantCoeff (τ b)) := by rw [hτ b]; exact hbU
  obtain ⟨hinv, hmul⟩ := hA.coefIn_inv hbR hc
  have h1 : τ b * τ b⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hb0, map_one]
  have e : τ b⁻¹ = (τ b)⁻¹ := by
    calc τ b⁻¹ = (τ b * (τ b)⁻¹) * τ b⁻¹ := by rw [hmul, one_mul]
      _ = (τ b)⁻¹ * (τ b * τ b⁻¹) := by rw [mul_comm (τ b), mul_assoc]
      _ = _ := by rw [h1, mul_one]
  rw [div_eq_mul_inv, map_mul, e]
  exact hasCoeffsIn_mul (fun d => hl.1 (hk a ha d)) hinv

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CoefficientLifting

end PreservationSpanAndLocalization

section LiftCoeffs

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CoefficientLifting
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}

def liftCoeffs (τ : K → MvPowerSeries σ K) {R : Subalgebra k K} (hR : Preserves τ R) (f : R) : MvPowerSeries σ R :=
  fun d => ⟨coeff d (τ f), hR _ f.2 d⟩

theorem map_val_liftCoeffs (τ : K → MvPowerSeries σ K) {R : Subalgebra k K} (hR : Preserves τ R) (f : R) :
    MvPowerSeries.map (R.val : R →+* K) (liftCoeffs τ hR f) = τ f := by
  ext d
  rw [coeff_map]
  rfl

theorem eq_of_map_val_eq {R : Subalgebra k K} {F G : MvPowerSeries σ R}
    (h : MvPowerSeries.map (R.val : R →+* K) F = MvPowerSeries.map (R.val : R →+* K) G) : F = G := by
  ext d
  have h' := congrArg (coeff d) h
  rw [coeff_map, coeff_map] at h'
  exact h'

noncomputable def liftRingHom (τ : PowerSeriesHom k K σ) {R : Subalgebra k K} (hR : Preserves τ R) : R →+* MvPowerSeries σ R where
  toFun := liftCoeffs τ hR
  map_one' := eq_of_map_val_eq (by rw [map_val_liftCoeffs, map_one, OneMemClass.coe_one, map_one])
  map_mul' f g := eq_of_map_val_eq (by rw [map_val_liftCoeffs, map_mul, map_val_liftCoeffs, map_val_liftCoeffs, MulMemClass.coe_mul, map_mul])
  map_zero' := eq_of_map_val_eq (by rw [map_val_liftCoeffs, map_zero, ZeroMemClass.coe_zero, map_zero])
  map_add' f g := eq_of_map_val_eq (by rw [map_val_liftCoeffs, map_add, map_val_liftCoeffs, map_val_liftCoeffs, AddMemClass.coe_add, map_add])

def comapSpan (R : Subalgebra k K) (I : Set K) : Ideal R :=
  Submodule.comap (Algebra.linearMap R K) (Submodule.span R I)

theorem mem_comapSpan {R : Subalgebra k K} {I : Set K} {x : R} : x ∈ comapSpan R I ↔ (x : K) ∈ spanIn R I := Iff.rfl

theorem mem_radicalIn_iff {R : Subalgebra k K} {I : Set K} {x : R} : (x : K) ∈ radicalIn R I ↔ x ∈ (comapSpan R I).radical := by
  constructor
  · rintro ⟨-, n, hn⟩
    exact ⟨n, by rw [mem_comapSpan, SubmonoidClass.coe_pow]; exact hn⟩
  · rintro ⟨n, hn⟩
    rw [mem_comapSpan, SubmonoidClass.coe_pow] at hn
    exact ⟨x.2, n, hn⟩

theorem comapSpan_le {R : Subalgebra k K} {I : Set K} (hI : I ⊆ R) (L : Ideal R)
    (hL : ∀ s (hs : s ∈ I), (⟨s, hI hs⟩ : R) ∈ L) : comapSpan R I ≤ L := by
  intro y hy
  have hle : Submodule.span R I ≤ Submodule.map (Algebra.linearMap R K) L :=
    Submodule.span_le.mpr fun s hs => ⟨⟨s, hI hs⟩, hL s hs, rfl⟩
  obtain ⟨z, hz, hzy⟩ := hle hy
  have hzy' : z = y := Subtype.ext hzy
  rwa [← hzy']

theorem preserves_radicalIn_of_hasCoeffsIn (τ : PowerSeriesHom k K σ) {R : Subalgebra k K} {I : Set K} (hR : Preserves τ R) (hI : I ⊆ R)
    (h : ∀ f ∈ I, HasCoeffsIn (radicalIn R I) (τ f)) : Preserves τ (radicalIn R I) := by
  intro f hf d
  have hfR : f ∈ R := hf.1
  set x : R := ⟨f, hfR⟩
  have hx : x ∈ (comapSpan R I).radical := mem_radicalIn_iff.mp hf
  have key : coeff d (liftRingHom τ hR x) ∈ (comapSpan R I).radical := by
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro P ⟨hJP, hP⟩
    let ψ : R →+* MvPowerSeries σ (R ⧸ P) := (MvPowerSeries.map (Ideal.Quotient.mk P)).comp (liftRingHom τ hR)
    have hker : comapSpan R I ≤ RingHom.ker ψ := by
      refine comapSpan_le hI _ fun s hs => ?_
      rw [RingHom.mem_ker]
      ext e
      rw [coeff_zero]
      change coeff e (MvPowerSeries.map (Ideal.Quotient.mk P) (liftRingHom τ hR ⟨s, hI hs⟩)) = 0
      rw [coeff_map, Ideal.Quotient.eq_zero_iff_mem]
      exact (hP.radical_le_iff.mpr hJP) (mem_radicalIn_iff.mp (h s hs e))
    obtain ⟨n, hn⟩ := hx
    have h0 : ψ x ^ n = 0 := by rw [← map_pow]; exact hker hn
    haveI := hP
    have h1 : ψ x = 0 := eq_zero_of_pow_eq_zero h0
    have h2 := congrArg (coeff d) h1
    change coeff d (MvPowerSeries.map (Ideal.Quotient.mk P) (liftRingHom τ hR x)) = _ at h2
    rw [coeff_map, coeff_zero, Ideal.Quotient.eq_zero_iff_mem] at h2
    exact h2
  exact mem_radicalIn_iff.mpr key

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CoefficientLifting

end LiftCoeffs

section GenericTranslateLocalization

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CoefficientLifting
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}

theorem coe_ne_zero_of_not_mem {A : Subalgebra k K} {p : Ideal A} {c : A} (hc : c ∉ p) : (c : K) ≠ 0 := by
  intro h
  apply hc
  have hc0 : c = 0 := Subtype.ext h
  rw [hc0]
  exact p.zero_mem

theorem exists_eq_div_of_mem_localizationAt {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime) {x : K} (hx : x ∈ localizationAt A p) :
    ∃ b c : A, c ∉ p ∧ x = (b : K) / c := by
  have h1 : (1 : A) ∉ p := (Ideal.ne_top_iff_one p).mp hp.ne_top
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨c, hc, rfl⟩
    · exact ⟨⟨x, hx⟩, 1, h1, by simp⟩
    · exact ⟨1, c, hc, by simp⟩
  | algebraMap r => exact ⟨algebraMap k A r, 1, h1, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨b, c, hc, rfl⟩ := hx
    obtain ⟨b', c', hc', rfl⟩ := hy
    refine ⟨b * c' + b' * c, c * c', fun h => (hp.mem_or_mem h).elim hc hc', ?_⟩
    push_cast
    rw [div_add_div _ _ (coe_ne_zero_of_not_mem hc) (coe_ne_zero_of_not_mem hc')]
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨b, c, hc, rfl⟩ := hx
    obtain ⟨b', c', hc', rfl⟩ := hy
    refine ⟨b * b', c * c', fun h => (hp.mem_or_mem h).elim hc hc', ?_⟩
    push_cast
    rw [div_mul_div_comm]

theorem isUnitIn_localizationAt_iff {A : Subalgebra k K} {p : Ideal A} (hp : p.IsPrime) (a : A) :
    IsUnitIn (localizationAt A p) (a : K) ↔ a ∉ p := by
  constructor
  · rintro ⟨-, ha0, hinv⟩ hap
    obtain ⟨b, c, hc, he⟩ := exists_eq_div_of_mem_localizationAt hp hinv
    have hc0 := coe_ne_zero_of_not_mem hc
    have e : (c : K) = a * b := by
      rw [eq_div_iff hc0] at he
      calc (c : K) = a * ((a : K)⁻¹ * c) := by field_simp
        _ = a * b := by rw [he]
    have e' : c = a * b := Subtype.ext (by push_cast; exact e)
    exact hc (e' ▸ p.mul_mem_right b hap)
  · intro hap
    exact ⟨Algebra.subset_adjoin (Or.inl a.2), coe_ne_zero_of_not_mem hap,
      Algebra.subset_adjoin (Or.inr ⟨a, hap, rfl⟩)⟩

theorem exists_isGenericTranslate (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (τ : PowerSeriesHom k K σ) {z : Subalgebra k K} (hz : IsPoint z) (hk : Preserves τ z) :
    ∃ ξ, IsGenericTranslate τ z ξ := by
  haveI : IsLocalRing z := hB.loc_iff.mp (hB.pt hz).1
  let ψ : z →+* MvPowerSeries σ (IsLocalRing.ResidueField z) :=
    (MvPowerSeries.map (IsLocalRing.residue z)).comp (liftRingHom τ hk)
  haveI : IsDomain (MvPowerSeries σ (IsLocalRing.ResidueField z)) := NoZeroDivisors.to_isDomain _
  have hp : (RingHom.ker ψ).IsPrime := RingHom.ker_isPrime ψ
  have hc : ∀ (f : z) (d : σ →₀ ℕ), coeff d (ψ f) = 0 ↔ ¬ IsUnitIn z (coeff d (τ f)) := by
    intro f d
    change coeff d (MvPowerSeries.map (IsLocalRing.residue z) (liftRingHom τ hk f)) = 0 ↔ _
    rw [coeff_map, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      ← hB.isU_iff]
    rfl
  refine ⟨localizationAt z (RingHom.ker ψ), ⟨_, hp, rfl⟩, fun f hf => ?_⟩
  change IsUnitIn _ ((⟨f, hf⟩ : z) : K) ↔ _
  rw [isUnitIn_localizationAt_iff hp, RingHom.mem_ker]
  constructor
  · intro h
    by_contra hn
    push_neg at hn
    apply h
    ext d
    rw [coeff_zero]
    exact (hc _ d).mpr (hn d)
  · rintro ⟨d, hd⟩ h
    have h2 := congrArg (coeff d) h
    rw [coeff_zero] at h2
    exact (hc _ d).mp h2 hd

theorem mem_spanIn_of_le {R ξ : Subalgebra k K} (h : R ≤ ξ) {S : Set K} {x : K} (hx : x ∈ spanIn R S) :
    x ∈ spanIn ξ S := by
  change x ∈ Submodule.span R S at hx
  change x ∈ Submodule.span ξ S
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact Submodule.zero_mem _
  | add y y' _ _ hy hy' => exact Submodule.add_mem _ hy hy'
  | smul a y _ hy => exact Submodule.smul_mem _ (⟨a, h a.2⟩ : ξ) hy

theorem hasCoeffsIn_C {R : Subalgebra k K} {a : K} (ha : a ∈ R) : HasCoeffsIn (R : Set K) (C a : MvPowerSeries σ K) := by
  classical
  intro d
  rw [coeff_C]
  split_ifs
  · exact ha
  · exact R.zero_mem

theorem hasCoeffsIn_pow {R : Subalgebra k K} {F : MvPowerSeries σ K} (hF : HasCoeffsIn (R : Set K) F) (n : ℕ) :
    HasCoeffsIn (R : Set K) (F ^ n) := by
  induction n with
  | zero => rw [pow_zero, ← map_one C]; exact hasCoeffsIn_C R.one_mem
  | succ n ih => rw [pow_succ]; exact hasCoeffsIn_mul ih hF

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CoefficientLifting

end GenericTranslateLocalization

section RadicalUnits

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CoefficientLifting
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}

theorem isUnitIn_of_mem_radicalIn {R ξ : Subalgebra k K} (hl : R ≤ ξ) {m g : K} (hm : m ∈ R) (hm0 : m ≠ 0)
    (hg : g ∈ radicalIn R {m}) (hgu : IsUnitIn ξ g) : IsUnitIn ξ m := by
  obtain ⟨-, n, hn⟩ := hg
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hn
  change (r : K) * m = g ^ n at hr
  have hr0 : (r : K) ≠ 0 := fun h => by
    rw [h, zero_mul] at hr; exact pow_ne_zero n hgu.2.1 hr.symm
  refine ⟨hl hm, hm0, ?_⟩
  have e : m⁻¹ = (r : K) * (g⁻¹) ^ n := by
    rw [inv_pow, ← hr]
    field_simp [hgu.2.1]
  rw [e]
  exact ξ.mul_mem (hl r.2) (ξ.pow_mem hgu.2.2 n)

theorem isUnitIn_pow {ξ : Subalgebra k K} {y : K} (hy : IsUnitIn ξ y) (n : ℕ) : IsUnitIn ξ (y ^ n) :=
  ⟨ξ.pow_mem hy.1 n, pow_ne_zero n hy.2.1, by rw [← inv_pow]; exact ξ.pow_mem hy.2.2 n⟩

theorem hasCoeffsIn_C_inv_mul_of_dvr (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (hA : PowerSeriesMapProperties k) (τ : PowerSeriesHom k K σ) {R ξ : Subalgebra k K} {πR : Set K} {m : K}
    (hτ : IsConstantCoeffSection τ) (hk : Preserves τ R) (hξ : ξ ∈ spec R) [IsDiscreteValuationRing ξ] (hπ : πR ⊆ R)
    (hne : ∃ f ∈ πR, f ≠ 0) (hrad : ∀ f ∈ πR, HasCoeffsIn (radicalIn R πR) (τ f)) (hm : m ∈ R) (hm0 : m ≠ 0)
    (hπm : πR ⊆ radicalIn R {m}) : HasCoeffsIn (ξ : Set K) (C m⁻¹ * τ m) := by
  have hl : IsLocalizationOf R ξ := (hB.spec_iff.mp hξ).2
  have hloc : IsLocalSubalgebra ξ := (hB.spec_iff.mp hξ).1
  have hkξ : Preserves τ ξ := preserves_of_isLocalizationOf hA τ hτ hk hl
  by_cases hu : IsUnitIn ξ m
  · exact hasCoeffsIn_mul (hasCoeffsIn_C hu.2.2) (hkξ m (hl.1 hm))
  have hπn : πR ⊆ nonUnitsIn ξ := fun g hg => ⟨hl.1 (hπ hg), fun hgu => hu (isUnitIn_of_mem_radicalIn hl.1 hm hm0 (hπm hg) hgu)⟩
  obtain ⟨f, hf, hf0⟩ := hne
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible ξ
  have hϖ0 : (ϖ : K) ≠ 0 := fun h => hϖ.ne_zero (Subtype.ext h)
  have hfξ : (⟨f, hl.1 (hπ hf)⟩ : ξ) ≠ 0 := fun h => hf0 (congrArg Subtype.val h)
  obtain ⟨a, u, hfu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hfξ hϖ
  have hϖrad : (ϖ : K) ∈ radicalIn ξ πR := by
    refine ⟨ϖ.2, a, ?_⟩
    have e : ((u⁻¹ : ξˣ) : ξ) * ⟨f, hl.1 (hπ hf)⟩ = ϖ ^ a := by
      rw [hfu, ← mul_assoc, Units.inv_mul, one_mul]
    have e' : (ϖ : K) ^ a = ((u⁻¹ : ξˣ) : ξ) • f := by
      rw [← SubmonoidClass.coe_pow, ← e]; rfl
    rw [e']
    exact Submodule.smul_mem _ _ (Submodule.subset_span hf)
  have hkrad : Preserves τ (radicalIn ξ πR) := preserves_radicalIn_of_hasCoeffsIn τ hkξ (fun x hx => hl.1 (hπ hx))
    (fun g hg d => ⟨hl.1 (hrad g hg d).1, (hrad g hg d).2.imp fun n hn => mem_spanIn_of_le hl.1 hn⟩)
  have : IsLocalRing ξ := hB.loc_iff.mp hloc
  have hdvd : ∀ y ∈ radicalIn ξ πR, ∃ g ∈ ξ, y = ϖ * g := by
    rintro y ⟨hyξ, n, hn⟩
    have hyn : ¬ IsUnitIn ξ y := by
      intro hyu
      have h1 : y ^ n ∈ nonUnitsIn ξ := by
        rw [← hB.nonU_add hloc]
        exact Submodule.span_mono hπn hn
      exact h1.2 (isUnitIn_pow hyu n)
    have hmax : (⟨y, hyξ⟩ : ξ) ∈ IsLocalRing.maximalIdeal ξ := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, ← hB.isU_iff]
      exact hyn
    rw [hϖ.maximalIdeal_eq, Ideal.mem_span_singleton'] at hmax
    obtain ⟨g, hg⟩ := hmax
    exact ⟨g, g.2, by rw [mul_comm]; exact (congrArg Subtype.val hg).symm⟩
  set G : MvPowerSeries σ K := C (ϖ : K)⁻¹ * τ ϖ with hGdef
  have hG : HasCoeffsIn (ξ : Set K) G := by
    intro d
    rw [hGdef, coeff_C_mul]
    obtain ⟨g, hg, e⟩ := hdvd _ (hkrad _ hϖrad d)
    rw [e, ← mul_assoc, inv_mul_cancel₀ hϖ0, one_mul]
    exact hg
  have hτϖ : τ ϖ = C (ϖ : K) * G := by
    rw [hGdef, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hϖ0, map_one, one_mul]
  have hmξ : (⟨m, hl.1 hm⟩ : ξ) ≠ 0 := fun h => hm0 (congrArg Subtype.val h)
  obtain ⟨n, w, hmw⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hmξ hϖ
  have hmK : m = ((w : ξ) : K) * (ϖ : K) ^ n := congrArg Subtype.val hmw
  have hwinv : (((w⁻¹ : ξˣ) : ξ) : K) = ((w : ξ) : K)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← MulMemClass.coe_mul, Units.inv_mul]; rfl
  have hpow : C ((ϖ : K) ^ n)⁻¹ * C ((ϖ : K) ^ n) = (1 : MvPowerSeries σ K) := by
    rw [← map_mul, inv_mul_cancel₀ (pow_ne_zero _ hϖ0), map_one]
  have e : C m⁻¹ * τ m = C ((w : ξ) : K)⁻¹ * (τ ((w : ξ) : K) * G ^ n) := by
    rw [hmK, map_mul, map_pow, hτϖ, mul_pow, ← map_pow, mul_inv, map_mul]
    linear_combination (C ((w : ξ) : K)⁻¹ * τ ((w : ξ) : K) * G ^ n) * hpow
  rw [e]
  refine hasCoeffsIn_mul (hasCoeffsIn_C ?_) (hasCoeffsIn_mul (hkξ _ (w : ξ).2) (hasCoeffsIn_pow hG n))
  rw [← hwinv]; exact ((w⁻¹ : ξˣ) : ξ).2

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CoefficientLifting

end RadicalUnits

section PreservationOfLocalizationAndRadical

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CoefficientLifting
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem preserves_and_radius_mem : ∀ {K : Type u} [Field K] [Algebra k K] {p : LocalPresentation k K} {A : Subalgebra k K}, p.IsAdaptedToChart A →
    Preserves p.τ A ∧ p.T ∈ A := by
  intro K _ _ p A h
  exact preserves_and_radius_mem_of_isAdaptedToChart h

theorem preserves_localization (hA : PowerSeriesMapProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} (τ : PowerSeriesHom k K σ) {A R : Subalgebra k K},
    IsConstantCoeffSection τ → Preserves τ A → IsLocalizationOf A R → Preserves τ R := by
  intro K _ _ σ τ A R hτ hk hl
  exact preserves_of_isLocalizationOf hA τ hτ hk hl

theorem forall_mem_spanIn_hasCoeffsIn : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} (τ : PowerSeriesHom k K σ) {R : Subalgebra k K} {S T : Set K},
    Preserves τ R → (∀ f ∈ S, HasCoeffsIn (spanIn R T) (τ f)) → ∀ f ∈ spanIn R S, HasCoeffsIn (spanIn R T) (τ f) := by
  intro K _ _ σ τ R S T hR hS
  exact hasCoeffsIn_spanIn_of_mem_spanIn τ hR hS

theorem forall_mem_adjoin_hasCoeffsIn : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} (τ : PowerSeriesHom k K σ) {B : Subalgebra k K} {S : Set K},
    (∀ c : k, HasCoeffsIn B (τ (algebraMap k K c))) →
    (∀ f ∈ S, HasCoeffsIn B (τ f)) → ∀ f ∈ Algebra.adjoin k S, HasCoeffsIn B (τ f) := by
  intro K _ _ σ τ B S hk h
  exact hasCoeffsIn_of_mem_adjoin τ hk h

theorem preserves_radicalIn : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} (τ : PowerSeriesHom k K σ) {R : Subalgebra k K} {I : Set K},
    Preserves τ R → I ⊆ R → (∀ f ∈ I, HasCoeffsIn (radicalIn R I) (τ f)) → Preserves τ (radicalIn R I) := by
  intro K _ _ σ τ R I hR hI h
  exact preserves_radicalIn_of_hasCoeffsIn τ hR hI h

theorem isUnitMultiple_of_mem_of_isNormal (hIc : BirationalSubalgebras.IntegralClosureProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} (τ : PowerSeriesHom k K σ) {R : Subalgebra k K}
    {g : K}, IsConstantCoeffSection τ → IsNormal R → g ∈ R → g ≠ 0 → HasCoeffsIn (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (spanIn R {g})) (τ g) → IsUnitMultiple R τ g := by
  intro K _ _ σ τ R g hτ hR _ hg0 h
  exact isUnitMultiple_of_isNormal hIc τ hτ hR hg0 h

theorem isUnitMultiple_of_radicalIn (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (hK : BirationalSubalgebras.KrullProperty k) (hA : PowerSeriesMapProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type}
    (τ : PowerSeriesHom k K σ) {R : Subalgebra k K} {πR : Set K} {m : K}, IsConstantCoeffSection τ → IsPoint R →
    Preserves τ R → πR ⊆ R → (∃ f ∈ πR, f ≠ 0) → (∀ f ∈ πR, HasCoeffsIn (radicalIn R πR) (τ f)) → m ∈ R → m ≠ 0 →
    πR ⊆ radicalIn R {m} → IsUnitMultiple R τ m := by
  intro K _ _ σ τ R πR m hτ hR hk hπ hne hrad hm hm0 hπm
  refine ⟨C m⁻¹ * τ m, fun d => ?_, by rw [map_mul, constantCoeff_C, hτ m, inv_mul_cancel₀ hm0],
    by rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hm0, map_one, one_mul]⟩
  change _ ∈ R
  rw [hK.mem hR]
  intro ξ hξ hdvr
  exact hasCoeffsIn_C_inv_mul_of_dvr hB hA τ hτ hk hξ hπ hne hrad hm hm0 hπm d

theorem exists_isGenericTranslate_of_isConstantCoeffSection (hB : BirationalSubalgebras.SubalgebraSpecProperties k) : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} (τ : PowerSeriesHom k K σ) {z : Subalgebra k K},
    IsConstantCoeffSection τ → IsPoint z → Preserves τ z → ∃ ξ, IsGenericTranslate τ z ξ := by
  intro K _ _ σ τ z _ hz hk
  exact exists_isGenericTranslate hB τ hz hk

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CoefficientLifting

end PreservationOfLocalizationAndRadical

end PreservationOfLocalizationAndRadical

section CoeffsInScaling

section SpanInGenerators

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.SpanInGenerators
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mul_mem_spanIn {R : Subalgebra k K} {S : Set K} {r x : K} (hr : r ∈ R) (hx : x ∈ spanIn R S) :
    r * x ∈ spanIn R S := by
  have := Submodule.smul_mem (Submodule.span R S) (⟨r, hr⟩ : R) hx
  show r * x ∈ Submodule.span R S
  simpa [Subalgebra.smul_def] using this

theorem subset_spanIn {R : Subalgebra k K} {S : Set K} : S ⊆ spanIn R S :=
  fun _ hx => Submodule.subset_span hx

theorem zero_mem_spanIn {R : Subalgebra k K} {S : Set K} : (0 : K) ∈ spanIn R S :=
  (Submodule.span R S).zero_mem

theorem isUnitIn_mul {R : Subalgebra k K} {a b : K} (ha : IsUnitIn R a) (hb : IsUnitIn R b) : IsUnitIn R (a * b) := by
  obtain ⟨ha1, ha2, ha3⟩ := ha
  obtain ⟨hb1, hb2, hb3⟩ := hb
  refine ⟨R.mul_mem ha1 hb1, mul_ne_zero ha2 hb2, ?_⟩
  rw [mul_inv]
  exact R.mul_mem ha3 hb3

theorem isUnitIn_one (R : Subalgebra k K) : IsUnitIn R 1 :=
  ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

theorem exists_addSubgroup_coe_eq_of_spanIn_eq {R : Subalgebra k K} {I : Set K} (h : spanIn R I = I) :
    ∃ S : AddSubgroup K, (S : Set K) = I :=
  ⟨(Submodule.span R I).toAddSubgroup,
    (show ((Submodule.span R I).toAddSubgroup : Set K) = spanIn R I from rfl).trans h⟩

theorem exists_addSubgroup_coe_eq_subalgebra (R : Subalgebra k K) : ∃ S : AddSubgroup K, (S : Set K) = (R : Set K) :=
  ⟨R.toSubring.toAddSubgroup, rfl⟩

theorem exists_algEquiv_map_C_eq_and_hasCoeffsIn_iff (hS : PowerSeriesHomExtensionLaws k) {σ : Type} [Finite σ] (τ : PowerSeriesHom k K σ) (hm : IsConstantCoeffSection τ) :
    ∃ θ : MvPowerSeries σ K ≃ₐ[(⊥ : Subfield k)] MvPowerSeries σ K, (∀ f, θ (C f) = τ f) ∧
      ∀ I : Set K, (∃ S : AddSubgroup K, (S : Set K) = I) → Preserves τ I → ∀ F, HasCoeffsIn I (θ F) ↔ HasCoeffsIn I F := by
  obtain ⟨θ, -, -, hC, -, hK⟩ := hS.til τ hm
  refine ⟨θ, hC, ?_⟩
  rintro I ⟨S, rfl⟩ hI F
  exact hK S hI F

theorem mul_mem_spanIn_of_forall_mem {R : Subalgebra k K} {T S : Set K} {b : K} (_hb : b ∈ R)
    (hT : ∀ t ∈ T, b * t ∈ spanIn R S) : ∀ f ∈ spanIn R T, b * f ∈ spanIn R S := by
  intro f hf
  have hle : Submodule.span R T ≤ (Submodule.span R S).comap (LinearMap.mulLeft R b) := by
    rw [Submodule.span_le]
    intro t ht
    exact hT t ht
  exact hle hf

theorem exists_isUnitIn_mul_mem_spanIn_of_subset_spanIn (hB : SubalgebraSpecProperties k) {z ξ : Subalgebra k K} {S I : Set K} (hξ : ξ ∈ spec z) (hzn : IsNoetherianRing z)
    (hI : I ⊆ z) (hIs : spanIn z I = I) (hsub : I ⊆ spanIn ξ S) :
    ∃ b ∈ z, IsUnitIn ξ b ∧ ∀ f ∈ I, b * f ∈ spanIn z S := by
  classical
  have hloc : IsLocalizationOf z ξ := (hB.spec_iff.mp hξ).2
  obtain ⟨T, hTSubIdeal, hTf, hTs⟩ := hB.fin_span hzn hI
  have key : ∀ T' : Finset K, (T' : Set K) ⊆ I → ∃ b ∈ z, IsUnitIn ξ b ∧ ∀ t ∈ T', b * t ∈ spanIn z S := by
    intro T'
    refine Finset.induction_on T' ?_ ?_
    · intro _
      exact ⟨1, z.one_mem, isUnitIn_one ξ, fun t ht => absurd ht (Finset.notMem_empty t)⟩
    · intro a s _ ih hsub'
      obtain ⟨b, hbz, hbU, hb⟩ := ih (fun x hx => hsub' (by simp [hx]))
      have haI : a ∈ I := hsub' (by simp)
      obtain ⟨c, hcz, hcU, hc⟩ := (hB.span_loc hloc).mp (hsub haI)
      refine ⟨c * b, z.mul_mem hcz hbz, isUnitIn_mul hcU hbU, fun t ht => ?_⟩
      rcases Finset.mem_insert.mp ht with rfl | ht'
      · rw [mul_comm c b, mul_assoc]
        exact mul_mem_spanIn hbz hc
      · rw [mul_assoc]
        exact mul_mem_spanIn hcz (hb t ht')
  obtain ⟨b, hbz, hbU, hb⟩ := key hTf.toFinset (by rw [Set.Finite.coe_toFinset]; exact hTSubIdeal)
  refine ⟨b, hbz, hbU, ?_⟩
  have := mul_mem_spanIn_of_forall_mem (R := z) (T := T) (S := S) hbz (fun t ht => hb t (hTf.mem_toFinset.mpr ht))
  intro f hf
  apply this
  rw [hTs, hIs]
  exact hf

theorem exists_eq_sum_C_mul_of_hasCoeffsIn_spanIn {σ : Type} {R : Subalgebra k K} (T : Finset K) (P : MvPowerSeries σ K)
    (hP : HasCoeffsIn (spanIn R (T : Set K)) P) :
    ∃ G : K → MvPowerSeries σ K, (∀ t, HasCoeffsIn (R : Set K) (G t)) ∧ P = ∑ t ∈ T, C t * G t := by
  have h : ∀ d, ∃ c : K → R, ∑ t ∈ T, c t • t = coeff d P := fun d => by
    have := hP d
    simp only [spanIn, SetLike.mem_coe] at this
    obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.mp this
    exact ⟨c, hc⟩
  choose c hc using h
  obtain ⟨G, hG⟩ : ∃ G : K → MvPowerSeries σ K, ∀ t d, coeff d (G t) = (c d t : K) :=
    ⟨fun t d => (c d t : K), fun t d => rfl⟩
  refine ⟨G, fun t d => by rw [hG]; exact (c d t).2, ?_⟩
  ext d
  rw [map_sum, ← hc d]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [coeff_C_mul, hG, Subalgebra.smul_def, smul_eq_mul, mul_comm]

theorem hasCoeffsIn_spanIn_mul {σ : Type} {R : Subalgebra k K} {S : Set K} {F G : MvPowerSeries σ K}
    (hF : HasCoeffsIn (spanIn R S) F) (hG : HasCoeffsIn (R : Set K) G) : HasCoeffsIn (spanIn R S) (F * G) := by
  classical
  intro d
  rw [coeff_mul]
  show _ ∈ Submodule.span R S
  refine Submodule.sum_mem _ fun e _ => ?_
  rw [mul_comm]
  exact mul_mem_spanIn (hG e.2) (hF e.1)

theorem hasCoeffsIn_spanIn_sum {σ : Type} {R : Subalgebra k K} {S : Set K} (T : Finset K) (P : K → MvPowerSeries σ K)
    (hP : ∀ t ∈ T, HasCoeffsIn (spanIn R S) (P t)) : HasCoeffsIn (spanIn R S) (∑ t ∈ T, P t) := by
  intro d
  rw [map_sum]
  show _ ∈ Submodule.span R S
  exact Submodule.sum_mem _ fun t ht => hP t ht d

theorem hasCoeffsIn_C_of_mem {σ : Type} {R : Subalgebra k K} {I : Set K} {f : K} (hIs : spanIn R I = I) (hf : f ∈ I) :
    HasCoeffsIn I (C f : MvPowerSeries σ K) := by
  classical
  intro d
  rw [coeff_C]
  split_ifs
  · exact hf
  · rw [← hIs]
    exact zero_mem_spanIn

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.SpanInGenerators

end SpanInGenerators

section CoeffsInScaling

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.SpanInGenerators
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem hasCoeffsIn_symm_C_of_mem {σ : Type} (τ : PowerSeriesHom k K σ) (θ : MvPowerSeries σ K ≃ₐ[(⊥ : Subfield k)] MvPowerSeries σ K)
    (hθ : ∀ I : Set K, (∃ S : AddSubgroup K, (S : Set K) = I) → Preserves τ I → ∀ F, HasCoeffsIn I (θ F) ↔ HasCoeffsIn I F)
    {R : Subalgebra k K} {I : Set K} {f : K} (hIs : spanIn R I = I) (hI : Preserves τ I) (hf : f ∈ I) :
    HasCoeffsIn I (θ.symm (C f)) := by
  refine (hθ I (exists_addSubgroup_coe_eq_of_spanIn_eq hIs) hI _).mp ?_
  rw [θ.apply_symm_apply]
  exact hasCoeffsIn_C_of_mem hIs hf

theorem exists_hasCoeffsIn_mul_C_eq_mul {σ : Type} (τ : PowerSeriesHom k K σ) (θ : MvPowerSeries σ K ≃ₐ[(⊥ : Subfield k)] MvPowerSeries σ K) (hθC : ∀ f, θ (C f) = τ f)
    (hθ : ∀ I : Set K, (∃ S : AddSubgroup K, (S : Set K) = I) → Preserves τ I → ∀ F, HasCoeffsIn I (θ F) ↔ HasCoeffsIn I F)
    {z : Subalgebra k K} {I : Set K} {b g f : K} (hz : Preserves τ z) (hIs : spanIn z I = I) (hI : Preserves τ I)
    (hbI : ∀ x ∈ I, b * x ∈ spanIn z {g}) (hf : f ∈ I) :
    ∃ F, HasCoeffsIn (z : Set K) F ∧ τ b * C f = τ g * F := by
  set H := θ.symm (C f) with hHdef
  have hH : HasCoeffsIn I H := hasCoeffsIn_symm_C_of_mem τ θ hθ hIs hI hf
  have h : ∀ d, ∃ c ∈ z, b * coeff d H = g * c := fun d => by
    have := hbI _ (hH d)
    simp only [spanIn, SetLike.mem_coe] at this
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp this
    exact ⟨a, a.2, by rw [← ha, Subalgebra.smul_def, smul_eq_mul, mul_comm]⟩
  choose c hcz hc using h
  obtain ⟨F', hF'⟩ : ∃ F' : MvPowerSeries σ K, ∀ d, coeff d F' = c d := ⟨fun d => c d, fun d => rfl⟩
  refine ⟨θ F', (hθ (z : Set K) (exists_addSubgroup_coe_eq_subalgebra z) hz _).mpr fun d => by rw [hF']; exact hcz d, ?_⟩
  have hmul : C b * H = C g * F' := by
    ext d; rw [coeff_C_mul, coeff_C_mul, hc, hF']
  calc τ b * C f = θ (C b) * θ H := by rw [hθC, hHdef, θ.apply_symm_apply]
    _ = θ (C b * H) := (map_mul θ _ _).symm
    _ = θ (C g * F') := by rw [hmul]
    _ = τ g * θ F' := by rw [map_mul, hθC]

theorem isUnit_apply_of_ne_zero {σ : Type} (τ : PowerSeriesHom k K σ) (hm : IsConstantCoeffSection τ) {g : K} (hg : g ≠ 0) : IsUnit (τ g) := by
  have h0 : constantCoeff (τ g) ≠ 0 := by rw [hm g]; exact hg
  have h1 := MvPowerSeries.mul_inv_cancel _ h0
  exact ⟨⟨τ g, (τ g)⁻¹, h1, by rw [mul_comm]; exact h1⟩, rfl⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.SpanInGenerators

end CoeffsInScaling

end CoeffsInScaling

section PrincipalSpanInGenericTranslate

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.SpanInGenerators
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem subset_of_spanIn_subset_of_isGenericTranslate (hB : SubalgebraSpecProperties k) (hS : PowerSeriesHomExtensionLaws k) : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] (τ : PowerSeriesHom k K σ)
    {z ξ : Subalgebra k K} {I I' : Set K}, IsConstantCoeffSection τ → IsPoint z →
    Preserves τ z → IsGenericTranslate τ z ξ → I ⊆ z → I' ⊆ z → spanIn z I = I → spanIn z I' = I' → Preserves τ I → Preserves τ I' →
    spanIn ξ I' ⊆ spanIn ξ I → I' ⊆ I := by
  intro K _ _ σ _ τ z ξ I I' hm hz _hzk hg _hIz hI'z hIs hI's hIk hI'k hsub
  have hzn : IsNoetherianRing z := (hB.pt hz).2.2.2.1
  obtain ⟨b, hbz, hbU, hb⟩ := exists_isUnitIn_mul_mem_spanIn_of_subset_spanIn hB hg.1 hzn hI'z hI's (fun x hx => hsub (subset_spanIn hx))
  obtain ⟨θ, hθC, hθ⟩ := exists_algEquiv_map_C_eq_and_hasCoeffsIn_iff hS τ hm
  obtain ⟨d0, hd0⟩ := (hg.2 b hbz).mp hbU
  intro f hf
  have hH := hasCoeffsIn_symm_C_of_mem τ θ hθ hI's hI'k hf
  have h1 : HasCoeffsIn I (C b * θ.symm (C f)) := fun d => by
    rw [coeff_C_mul, ← hIs]; exact hb _ (hH d)
  have h2 := (hθ I (exists_addSubgroup_coe_eq_of_spanIn_eq hIs) hIk _).mpr h1
  rw [map_mul, hθC, θ.apply_symm_apply] at h2
  have h3 := h2 d0
  rw [coeff_mul_C] at h3
  obtain ⟨_, hu0, huinv⟩ := hd0
  have hfe : f = (coeff d0 (τ b))⁻¹ * (coeff d0 (τ b) * f) := by
    rw [← mul_assoc, inv_mul_cancel₀ hu0, one_mul]
  rw [hfe, ← hIs]
  exact mul_mem_spanIn huinv (by rw [hIs]; exact h3)

theorem exists_eq_spanIn_singleton_of_mem_of_subset_spanIn (hB : SubalgebraSpecProperties k) (hS : PowerSeriesHomExtensionLaws k) {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ]
    (τ : PowerSeriesHom k K σ) {z ξ : Subalgebra k K} {I : Set K} {g : K} (hm : IsConstantCoeffSection τ) (hz : IsPoint z) (hzk : Preserves τ z)
    (hg : IsGenericTranslate τ z ξ) (hIz : I ⊆ z) (hIs : spanIn z I = I) (hIk : Preserves τ I) (hgI : g ∈ I) (hg0 : g ≠ 0)
    (hsub : I ⊆ spanIn ξ {g}) : ∃ g' ∈ I, I = spanIn z {g'} := by
  classical
  obtain ⟨hzl, -, -, hzn, -⟩ := hB.pt hz
  obtain ⟨T, hTSubIdeal, hTf, hTs⟩ := hB.fin_span hzn hIz
  have hTf' : (hTf.toFinset : Set K) = T := hTf.coe_toFinset
  have hTfI : ∀ t ∈ hTf.toFinset, t ∈ I := fun t ht => hTSubIdeal (hTf.mem_toFinset.mp ht)
  obtain ⟨b, hbz, hbU, hb⟩ := exists_isUnitIn_mul_mem_spanIn_of_subset_spanIn hB hg.1 hzn hIz hIs hsub
  obtain ⟨θ, hθC, hθ⟩ := exists_algEquiv_map_C_eq_and_hasCoeffsIn_iff hS τ hm
  have hF : ∀ f ∈ I, ∃ F, HasCoeffsIn (z : Set K) F ∧ τ b * C f = τ g * F :=
    fun f hf => exists_hasCoeffsIn_mul_C_eq_mul τ θ hθC hθ hzk hIs hIk hb hf
  choose! F hFz hFe using hF
  obtain ⟨G, hGz, hG⟩ := exists_eq_sum_C_mul_of_hasCoeffsIn_spanIn (R := z) hTf.toFinset (τ g) (by rw [hTf', hTs, hIs]; exact hIk g hgI)
  have hu := isUnit_apply_of_ne_zero τ hm hg0
  have key : τ b = ∑ t ∈ hTf.toFinset, F t * G t := by
    apply hu.mul_left_cancel
    calc τ g * τ b = τ b * ∑ t ∈ hTf.toFinset, C t * G t := by rw [mul_comm, ← hG]
      _ = ∑ t ∈ hTf.toFinset, (τ b * C t) * G t := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
      _ = ∑ t ∈ hTf.toFinset, (τ g * F t) * G t := Finset.sum_congr rfl fun t ht => by rw [hFe t (hTfI t ht)]
      _ = τ g * ∑ t ∈ hTf.toFinset, F t * G t := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
  obtain ⟨d0, hd0⟩ := (hg.2 b hbz).mp hbU
  have hex : ∃ t ∈ hTf.toFinset, ∃ e, IsUnitIn z (coeff e (F t)) := by
    by_contra hcon
    push Not at hcon
    have hnon : HasCoeffsIn (spanIn z (nonUnitsIn z)) (∑ t ∈ hTf.toFinset, F t * G t) :=
      hasCoeffsIn_spanIn_sum _ _ fun t ht => hasCoeffsIn_spanIn_mul (fun e => subset_spanIn ⟨hFz t (hTfI t ht) e, hcon t ht e⟩) (hGz t)
    have h1 := hnon d0
    rw [← key, hB.nonU_add hzl] at h1
    simp only [nonUnitsIn, Set.mem_ofPred_eq] at h1
    exact h1.2 hd0
  obtain ⟨t, ht, e, he⟩ := hex
  have htI := hTfI t ht
  refine ⟨t, htI, Set.Subset.antisymm ?_ ?_⟩
  · intro f hf
    have hcross : F f * C t = F t * C f := by
      apply hu.mul_left_cancel
      calc τ g * (F f * C t) = (τ b * C f) * C t := by rw [hFe f hf]; ring
        _ = (τ b * C t) * C f := by ring
        _ = τ g * (F t * C f) := by rw [hFe t htI]; ring
    have hc := congrArg (coeff e) hcross
    rw [coeff_mul_C, coeff_mul_C] at hc
    obtain ⟨_, he0, heinv⟩ := he
    have hfe : f = (coeff e (F t))⁻¹ * (coeff e (F f) * t) := by
      rw [hc, ← mul_assoc, inv_mul_cancel₀ he0, one_mul]
    rw [hfe]
    exact mul_mem_spanIn heinv (mul_mem_spanIn (hFz f hf e) (subset_spanIn (Set.mem_singleton t)))
  · intro x hx
    rw [← hIs]
    exact Submodule.span_mono (Set.singleton_subset_iff.mpr htI) hx

theorem exists_eq_spanIn_singleton_of_spanIn_eq_singleton (hB : SubalgebraSpecProperties k) (hS : PowerSeriesHomExtensionLaws k) : ∀ {K : Type u} [Field K] [Algebra k K] {σ : Type} [Finite σ] (τ : PowerSeriesHom k K σ)
    {z ξ : Subalgebra k K} {I : Set K} {g : K}, IsConstantCoeffSection τ →
    IsPoint z → Preserves τ z → IsGenericTranslate τ z ξ → I ⊆ z → spanIn z I = I → Preserves τ I → spanIn ξ I = spanIn ξ {g} →
    ∃ g' ∈ I, I = spanIn z {g'} := by
  intro K _ _ σ _ τ z ξ I g hm hz hzk hg hIz hIs hIk hspan
  by_cases hg0 : g = 0
  · subst hg0
    have h0 : ∀ x ∈ I, x = 0 := fun x hx => by
      have : x ∈ spanIn ξ I := subset_spanIn hx
      rw [hspan] at this
      simpa [spanIn, Submodule.span_zero_singleton] using this
    refine ⟨0, by rw [← hIs]; exact zero_mem_spanIn, Set.Subset.antisymm (fun x hx => ?_) (fun x hx => ?_)⟩
    · rw [h0 x hx]; exact zero_mem_spanIn
    · have : x = 0 := by simpa [spanIn, Submodule.span_zero_singleton] using hx
      rw [this, ← hIs]; exact zero_mem_spanIn
  · have hξl : IsLocalSubalgebra ξ := (hB.spec_iff.mp hg.1).1
    obtain ⟨t, htI, ht0, hts⟩ := hB.gen_of_princ hξl hg0 hspan
    exact exists_eq_spanIn_singleton_of_mem_of_subset_spanIn k hB hS τ hm hz hzk hg hIz hIs hIk htI ht0 (fun x hx => by rw [← hts]; exact subset_spanIn hx)

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.SpanInGenerators

end PrincipalSpanInGenericTranslate

namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem preservationProperties (hB : BirationalSubalgebras.SubalgebraSpecProperties k) (hK : BirationalSubalgebras.KrullProperty k) (hIc : BirationalSubalgebras.IntegralClosureProperties k) (hN : BirationalSubalgebras.NormalizationFinite k)
    (hA : PowerSeriesMapProperties k) (hS : PowerSeriesHomExtensionLaws k) : PreservationProperties k where
  kalg := CoefficientLifting.preserves_and_radius_mem k
  kloc := CoefficientLifting.preserves_localization k hA
  kspan := CoefficientLifting.forall_mem_spanIn_hasCoeffsIn k
  kadjoin := CoefficientLifting.forall_mem_adjoin_hasCoeffsIn k
  krad := CoefficientLifting.preserves_radicalIn k
  cic := NormalizationPreservation.hasCoeffsIn_of_mul_pow_hasCoeffsIn k
  mapsCoeffsInto_normalization := NormalizationPreservation.preserves_normalization k hB hN
  kicl := NormalizationPreservation.preserves_integralClosureIdeal k hB hIc
  preserves_normalizedBlowupChart := NormalizationPreservation.preserves_normalizedBlowupChart k hB hN hIc hA
  princ := CoefficientLifting.isUnitMultiple_of_mem_of_isNormal k hIc
  kmono := CoefficientLifting.isUnitMultiple_of_radicalIn k hB hK hA
  ff := SpanInGenerators.subset_of_spanIn_subset_of_isGenericTranslate k hB hS
  exists_eq_span_singleton_of_isGenericTranslate := SpanInGenerators.exists_eq_spanIn_singleton_of_spanIn_eq_singleton k hB hS
  exists_isGenericTranslate := CoefficientLifting.exists_isGenericTranslate_of_isConstantCoeffSection k hB

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
