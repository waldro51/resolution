module

public import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.StableConvergentModels
public import Desingularization.LogResolution.UniformizationStates.ResidueLiftRingHom
public import Mathlib.Algebra.Field.ULift
public import Desingularization.LogResolution.UniformizationStates.CompletionEmbedding
public import Desingularization.LogResolution.UniformizationStates.AlgebraicIndependenceCriterion
public import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.CoefficientFieldConstruction.ValuationClosure
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

@[expose] public section

section PrimeFieldSubalgebra

open scoped NNReal

universe u
namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.CoefficientFields

variable (p : ℕ) [Fact p.Prime]

abbrev PrimeField := ULift.{u} (ZMod p)

variable {K : Type u} [Field K] [CharP K p]

noncomputable def primeFieldRingHom (R : Type u) [CommRing R] [CharP R p] : PrimeField.{u} p →+* R :=
  (ZMod.castHom dvd_rfl R).comp ULift.ringEquiv.toRingHom

theorem primeField_ringHom_ext {R : Type u} [Semiring R] (f g : PrimeField.{u} p →+* R) : f = g := by
  have : f.comp ULift.ringEquiv.symm.toRingHom = g.comp ULift.ringEquiv.symm.toRingHom :=
    RingHom.ext_zmod _ _
  ext x
  have h := congrArg (fun φ => φ (ULift.ringEquiv x)) this
  simpa using h

noncomputable instance instAlgebraPrimeField (R : Type u) [CommRing R] [CharP R p] : Algebra (PrimeField.{u} p) R :=
  (primeFieldRingHom p R).toAlgebra

theorem map_algebraMap_primeField (θ : K →+* PowerSeries K) (c : PrimeField.{u} p) :
    θ (algebraMap (PrimeField.{u} p) K c) = algebraMap (PrimeField.{u} p) (PowerSeries K) c :=
  congrArg (fun φ => φ c)
    (primeField_ringHom_ext p (θ.comp (algebraMap (PrimeField.{u} p) K)) (algebraMap (PrimeField.{u} p) (PowerSeries K)))

noncomputable def primeFieldAlgHom (θ : K →+* PowerSeries K) : K →ₐ[PrimeField.{u} p] PowerSeries K :=
  { θ with commutes' := map_algebraMap_primeField p θ }

theorem algebraMap_primeField_mem (A : Subring K) (c : PrimeField.{u} p) :
    algebraMap (PrimeField.{u} p) K c ∈ A := by
  have h : algebraMap (PrimeField.{u} p) K c = (((ULift.down c).val : ℕ) : K) := by
    show (ZMod.castHom dvd_rfl K) (ULift.down c) = _
    conv_lhs => rw [← ZMod.natCast_zmod_val (ULift.down c)]
    exact map_natCast _ _
  rw [h]
  exact natCast_mem A _

def subalgebraOfSubring (A : Subring K) : Subalgebra (PrimeField.{u} p) K :=
  { A with algebraMap_mem' := algebraMap_primeField_mem p A }

variable (v : Valuation K ℝ≥0) (θ : K →+* PowerSeries K) (ρ : ℝ≥0)

theorem taylorCoeffBound_primeFieldAlgHom_subalgebraOfSubring {A : Subring K} {c : ℝ≥0} (h : IsAlmostIterativeAtRadius v θ ρ A c) :
    Desingularization.LogResolution.AlgClosedValuedFields.AlmostIterativeTaylorExpansion v (primeFieldAlgHom p θ) ρ (subalgebraOfSubring p A) c :=
  ⟨h.pos, h.lt, h.const, h.irr, h.conv, h.stab, h.unit, h.characterDegree, h.nontriv⟩

theorem isDivisionData_of_dividesUpToIndexZero {A : Subring K} {W : K} (h : DividesUpToIndexZero v θ ρ A W) :
    Desingularization.LogResolution.AlgClosedValuedFields.IsDivisionData v (primeFieldAlgHom p θ) ρ (subalgebraOfSubring p A) W :=
  h

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.CoefficientFields

end PrimeFieldSubalgebra

section ResidueLift

open scoped NNReal
open Filter Topology

universe u
namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.CoefficientFields
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.LogResolution.AlgClosedValuedFields.GaussNorm

variable {p : ℕ} [Fact p.Prime]

theorem weierstrassDivisionData_primeFieldAlgHom_of_dividesUpToIndexZero {K : Type u} [Field K] [CharP K p] {v : Valuation K ℝ≥0} {θ : K →+* PowerSeries K} {ρ c0 : ℝ≥0}
    {A : Subring K} {W : K} (hS : IsAlmostIterativeAtRadius v θ ρ A c0) (hDv : DividesUpToIndexZero v θ ρ A W) :
    WeierstrassDivisionData v (primeFieldAlgHom p θ) ρ (subalgebraOfSubring p A) W :=
  weierstrassDivisionData_of_isDivisionData (taylorCoeffBound_primeFieldAlgHom_subalgebraOfSubring p v θ ρ hS) (isDivisionData_of_dividesUpToIndexZero p v θ ρ hDv)

def HasBoundedPBasisDecomposition {H : Type u} [Field H] (vH : Valuation H ℝ≥0) : Prop :=
  ∀ c : ℝ≥0, 1 < c → ∃ (n : ℕ) (u : Fin n → H), ThickLocalUniformization.IsPBasis p u ∧
    ∀ g : H, ∃ a : (Fin n → Fin p) → H, g = ∑ I, (∏ i, u i ^ (I i : ℕ)) * a I ^ p ∧
      ∀ I, vH ((∏ i, u i ^ (I i : ℕ)) * a I ^ p) ≤ c * vH g

set_option maxHeartbeats 400000 in
theorem exists_isResidueLift {K : Type u} [Field K] [CharP K p] {v : Valuation K ℝ≥0} {θ : K →+* PowerSeries K} {ρ c0 : ℝ≥0}
    {A : Subring K} {W : K} (hS : IsAlmostIterativeAtRadius v θ ρ A c0) (hDv : DividesUpToIndexZero v θ ρ A W)
    {F : Type*} [NormedField F] [CompleteSpace F] [IsUltrametricDist F] [CharP F p]
    (σ0 : K →+* F) (hσ0 : ∀ x, ‖σ0 x‖₊ = v x)
    (hO : letI := fieldQuotient (weierstrassDivisionData_primeFieldAlgHom_of_dividesUpToIndexZero hS hDv); HasBoundedPBasisDecomposition (p := p) (residueValuation (weierstrassDivisionData_primeFieldAlgHom_of_dividesUpToIndexZero hS hDv))) :
    ∃ (ρ' t : ℝ≥0) (jH : subalgebraOfSubring p A ⧸ residueZeroIdeal (weierstrassDivisionData_primeFieldAlgHom_of_dividesUpToIndexZero hS hDv) →+* F), t < 1 ∧ IsResidueLift (weierstrassDivisionData_primeFieldAlgHom_of_dividesUpToIndexZero hS hDv) σ0 ρ' jH ∧
      (∀ s : subalgebraOfSubring p A, IsConstantTermDominant v θ ρ s →
        ‖jH (Ideal.Quotient.mk (residueZeroIdeal (weierstrassDivisionData_primeFieldAlgHom_of_dividesUpToIndexZero hS hDv)) s) - σ0 s‖₊ ≤ t * v s) ∧
      letI := fieldQuotient (weierstrassDivisionData_primeFieldAlgHom_of_dividesUpToIndexZero hS hDv); ∃ (n : ℕ) (u : Fin n → subalgebraOfSubring p A ⧸ residueZeroIdeal (weierstrassDivisionData_primeFieldAlgHom_of_dividesUpToIndexZero hS hDv)), ThickLocalUniformization.IsPBasis p u ∧
        ∀ i, ∃ a : subalgebraOfSubring p A, Ideal.Quotient.mk (residueZeroIdeal (weierstrassDivisionData_primeFieldAlgHom_of_dividesUpToIndexZero hS hDv)) a = u i ∧ jH (u i) = σ0 a := by
  have h := weierstrassDivisionData_primeFieldAlgHom_of_dividesUpToIndexZero hS hDv
  obtain ⟨ρ', ϑ0, hρ'0, hρ'le, hϑ0, hWlt', hWx⟩ := exists_radius_gaussNorm_mul_le_mul h (taylorCoeffBound_primeFieldAlgHom_subalgebraOfSubring p v θ ρ hS) (isDivisionData_of_dividesUpToIndexZero p v θ ρ hDv)
  set ϑ : ℝ≥0 := max ϑ0 (1 / 2) with hϑdef
  have hϑ1 : ϑ < 1 := max_lt hϑ0 (by norm_num)
  have hϑpos : 0 < ϑ := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  obtain ⟨c, hc1, hc3⟩ := exists_one_lt_pow_three_mul_lt_one hϑpos hϑ1
  letI := fieldQuotient h
  obtain ⟨n, u, hPB, hdec⟩ := hO c hc1
  let e : subalgebraOfSubring p A ⧸ residueZeroIdeal h → (Fin n → Fin p) → subalgebraOfSubring p A ⧸ residueZeroIdeal h := fun y => (hdec y).choose
  have he : ∀ y, y = ∑ I, evalMonomial u I * e y I ^ p := fun y => (hdec y).choose_spec.1
  have hbd : ∀ y I, residueValuation h (evalMonomial u I * e y I ^ p) ≤ c * residueValuation h y := fun y => (hdec y).choose_spec.2
  have huniq : ∀ a : (Fin n → Fin p) → subalgebraOfSubring p A ⧸ residueZeroIdeal h, ∑ I, evalMonomial u I * a I ^ p = 0 → a = 0 := by
    intro a ha
    have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
    refine (hPB 0).unique (y₁ := a) (y₂ := 0) ha.symm ?_
    simp [zero_pow hp0]
  haveI : CharP (subalgebraOfSubring p A) p :=
    (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 (Subtype.ext (by simp))
  haveI : CharP (subalgebraOfSubring p A ⧸ residueZeroIdeal h) p :=
    (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 (by
      rw [← map_natCast (Ideal.Quotient.mk (residueZeroIdeal h)) p, CharP.cast_eq_zero, map_zero])
  let σ : subalgebraOfSubring p A →+* F := σ0.comp (algebraMap (subalgebraOfSubring p A) K)
  have hσa : ∀ a : subalgebraOfSubring p A, σ a = σ0 (a : K) := fun a => rfl
  have hker : ∀ g : subalgebraOfSubring p A, Ideal.Quotient.mk (residueZeroIdeal h) g = 0 → gaussNorm v (primeFieldAlgHom p θ) ρ' g ≤ ϑ * gaussNorm v (primeFieldAlgHom p θ) ρ g :=
    fun g hg => (gaussNorm_le_mul_of_residueSeminorm_eq_zero h hρ'le hϑ0 hWx g.2 ((mk_eq_zero_iff_residueSeminorm_eq_zero h g).1 hg)).trans
      (mul_le_mul' (le_max_left _ _) le_rfl)
  have hc1' : 1 ≤ c := hc1.le
  have hcc : c ≤ c ^ 3 := le_self_pow₀ hc1' (by norm_num)
  have hϑc : ϑ * c < 1 := lt_of_le_of_lt (by rw [mul_comm]; exact mul_le_mul' hcc le_rfl) hc3
  have hp1 : p - 1 ≠ 0 := by have := (Fact.out : p.Prime).two_le; omega
  have hpow : (ϑ * c) ^ (p - 1) ≤ ϑ * c := pow_le_of_le_one zero_le hϑc.le hp1
  have hr2 : c ^ 2 * (ϑ * c) ^ (p - 1) < 1 :=
    lt_of_le_of_lt (mul_le_mul' le_rfl hpow) (by rw [show c ^ 2 * (ϑ * c) = c ^ 3 * ϑ by ring]; exact hc3)
  have hr : c * (ϑ * c) ^ (p - 1) ≤ 1 :=
    (mul_le_mul' (le_self_pow₀ hc1' (by norm_num) : c ≤ c ^ 2) le_rfl).trans hr2.le
  have T : TeichmullerData (residueLift h) p u e (Ideal.Quotient.mk (residueZeroIdeal h)) (fun a : subalgebraOfSubring p A => gaussNorm v (primeFieldAlgHom p θ) ρ' a)
      (fun a : subalgebraOfSubring p A => gaussNorm v (primeFieldAlgHom p θ) ρ a) (residueValuation h) ϑ c :=
    { hπ := fun y => (mk_residueLift_and_isIndexZero h y).1, he := he, hbd := hbd, hν := isUltrametricSubmultiplicative_gaussNorm h hρ'le,
      hN := isUltrametricSubmultiplicative_gaussNorm h le_rfl, hνℓ := fun y => (gaussNorm_residueLift h hρ'le y).le,
      hNℓ := fun y => (gaussNorm_residueLift h le_rfl y).le, hker := hker, hc := hc1', hr := hr }
  have J : TeichmullerLimitData (residueLift h) p u e (Ideal.Quotient.mk (residueZeroIdeal h)) (fun a : subalgebraOfSubring p A => gaussNorm v (primeFieldAlgHom p θ) ρ' a)
      (fun a : subalgebraOfSubring p A => gaussNorm v (primeFieldAlgHom p θ) ρ a) (residueValuation h) ϑ c σ :=
    { T := T
      hσ := fun a => by rw [hσa, hσ0]; exact valuation_le_gaussNorm h.const ((h.conv _ a.2).mono hρ'le)
      hσℓ := fun y => by rw [hσa, hσ0]; exact valuation_residueLift h y
      h0 := residueLift_zero h, h1 := residueLift_one h, huniq := huniq, hr2 := hr2, hϑc := hϑc }
  have closeLe : ∀ s : subalgebraOfSubring p A, IsConstantTermDominant v θ ρ s →
      ‖J.liftRingHom (Ideal.Quotient.mk (residueZeroIdeal h) s) - σ0 s‖₊ ≤ ϑ * c * v s := by
    intro s hs
    have hQ : residueValuation h (Ideal.Quotient.mk (residueZeroIdeal h) s) = v s := by rw [residueValuation_mk, residueSeminorm_eq_valuation_of_isIndexZero h s.2 hs]
    have h1 := J.nnnorm_teichmullerLift_sub_le (Ideal.Quotient.mk (residueZeroIdeal h) s)
    rw [hQ] at h1
    obtain ⟨d, hd⟩ : ∃ d : subalgebraOfSubring p A, d = residueLift h (Ideal.Quotient.mk (residueZeroIdeal h) s) - s := ⟨_, rfl⟩
    have hd0 : Ideal.Quotient.mk (residueZeroIdeal h) d = 0 := by rw [hd, map_sub, (mk_residueLift_and_isIndexZero h _).1, sub_self]
    have h2 : ‖σ d‖₊ ≤ ϑ * v s := by
      refine (J.hσ d).trans ((hker d hd0).trans (mul_le_mul' le_rfl ?_))
      have h5 := T.hN.apply_sub_le (residueLift h (Ideal.Quotient.mk (residueZeroIdeal h) s)) s
      rw [← hd] at h5
      exact h5.trans (max_le ((T.hNℓ _).trans hQ.le) (gaussNorm_eq_valuation_of_isIndexZero h.const le_rfl hs).le)
    have hσd : σ d = σ (residueLift h (Ideal.Quotient.mk (residueZeroIdeal h) s)) - σ0 s := by
      rw [hd, map_sub, hσa s]
    have e1 : J.liftRingHom (Ideal.Quotient.mk (residueZeroIdeal h) s) - σ0 s =
        (teichmullerLift (residueLift h) p u e σ (Ideal.Quotient.mk (residueZeroIdeal h) s) - σ (residueLift h (Ideal.Quotient.mk (residueZeroIdeal h) s))) +
          σ d := by
      rw [hσd, TeichmullerLimitData.liftRingHom_apply]; ring
    rw [e1]
    refine (IsUltrametricDist.nnnorm_add_le_max _ _).trans (max_le h1 (h2.trans ?_))
    rw [mul_assoc]; exact mul_le_mul' le_rfl (le_mul_of_one_le_left zero_le hc1')
  refine ⟨ρ', ϑ * c, J.liftRingHom, hϑc, ⟨J.nnnorm_teichmullerLift, fun s hs => ?_, fun y δ hδ => ?_, hρ'le, hρ'0, hWlt'⟩, closeLe,
    n, u, hPB, fun i => ⟨residueLift h (u i), (mk_residueLift_and_isIndexZero h _).1, ?_⟩⟩
  · refine lt_of_le_of_lt (closeLe s hs) ?_
    have hv : 0 < v s := IndexZero.valuation_pos hs
    calc ϑ * c * v s < 1 * v s := mul_lt_mul_of_pos_right hϑc hv
      _ = v s := one_mul _
  · obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (J.tendsto_teichmullerLift y) δ (by exact_mod_cast hδ)
    refine ⟨(teichmullerApprox (residueLift h) p u e N y : subalgebraOfSubring p A), map_teichmullerApprox _ T.hπ T.he N y, ?_, ?_⟩
    · have := hN N le_rfl
      rw [dist_comm, dist_eq_norm, ← coe_nnnorm] at this
      exact le_of_lt (by exact_mod_cast this)
    · have := T.teichmullerApprox_sub_le N y
      have h3 : gaussNorm v (primeFieldAlgHom p θ) ρ' ((teichmullerApprox (residueLift h) p u e N y : subalgebraOfSubring p A) : K) ≤
          max (gaussNorm v (primeFieldAlgHom p θ) ρ' ((teichmullerApprox (residueLift h) p u e N y - residueLift h y : subalgebraOfSubring p A) : K))
            (gaussNorm v (primeFieldAlgHom p θ) ρ' (residueLift h y : K)) := by
        have := T.hν.add (teichmullerApprox (residueLift h) p u e N y - residueLift h y) (residueLift h y)
        rwa [sub_add_cancel] at this
      refine h3.trans (max_le (this.trans ?_) (gaussNorm_residueLift h hρ'le y).le)
      exact mul_le_of_le_one_left zero_le hϑc.le
  · have := J.teichmullerLift_evalMonomial (Pi.single i ⟨1, (Fact.out : p.Prime).one_lt⟩)
    rwa [evalMonomial_single, ringMonomial_single] at this

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.CoefficientFields

end ResidueLift

section CompletionFactorization

open scoped NNReal
open Filter Topology

universe u
namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.CoefficientFields
open Desingularization.LogResolution.AlgClosedValuedFields.GaussNorm

variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0}

theorem exists_toCompletion_eq (hc : ThickLocalUniformization.IsCompleteValuation w) (z : Desingularization.LogResolution.Henselization.SpectralValuation.ValuationCompletion w)
    (hz : ∀ δ : ℝ≥0, 0 < δ → ∃ x : Ω, ‖z - toCompletion w x‖₊ ≤ δ) : ∃ y : Ω, toCompletion w y = z := by
  have hδ : ∀ n : ℕ, (0 : ℝ≥0) < 1 / ((n : ℝ≥0) + 1) := fun n => by positivity
  choose x hx using fun n : ℕ => hz _ (hδ n)
  have hsmall : ∀ ε : ℝ≥0, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, 1 / ((n : ℝ≥0) + 1) < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun n hn => ?_⟩
    rw [div_lt_iff₀ (by positivity)]
    have : 1 / ε < (n : ℝ≥0) + 1 := lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hn)
    rw [div_lt_iff₀ hε] at this
    rwa [mul_comm]
  have hcau : ∀ m n : ℕ, w (x m - x n) ≤ max (1 / ((m : ℝ≥0) + 1)) (1 / ((n : ℝ≥0) + 1)) := by
    intro m n
    rw [← nnnorm_toCompletion w, map_sub]
    have : toCompletion w (x m) - toCompletion w (x n) = -(z - toCompletion w (x m)) + (z - toCompletion w (x n)) := by ring
    rw [this]
    refine (IsUltrametricDist.nnnorm_add_le_max _ _).trans ?_
    rw [nnnorm_neg]
    exact max_le_max (hx m) (hx n)
  obtain ⟨y, hy⟩ := hc x fun ε hε => by
    obtain ⟨N, hN⟩ := hsmall ε hε
    exact ⟨N, fun m hm n hn => lt_of_le_of_lt (hcau m n) (max_lt (hN m hm) (hN n hn))⟩
  refine ⟨y, ?_⟩
  rw [eq_comm, ← sub_eq_zero, ← nnnorm_eq_zero]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) zero_le
  rw [zero_add]
  obtain ⟨N1, hN1⟩ := hsmall ε hε
  obtain ⟨N2, hN2⟩ := hy ε hε
  set n := max N1 N2
  have : z - toCompletion w y = (z - toCompletion w (x n)) + toCompletion w (x n - y) := by rw [map_sub]; ring
  rw [this]
  refine (IsUltrametricDist.nnnorm_add_le_max _ _).trans
    (max_le ((hx n).trans (hN1 n (le_max_left _ _)).le) ?_)
  rw [nnnorm_toCompletion]
  exact (hN2 n (le_max_right _ _)).le

theorem exists_ringHom_factor_toCompletion {H : Type*} [Field H] (hc : ThickLocalUniformization.IsCompleteValuation w) (jH : H →+* Desingularization.LogResolution.Henselization.SpectralValuation.ValuationCompletion w)
    (hz : ∀ y, ∀ δ : ℝ≥0, 0 < δ → ∃ x : Ω, ‖jH y - toCompletion w x‖₊ ≤ δ) :
    ∃ jO : H →+* Ω, ∀ y, toCompletion w (jO y) = jH y := by
  choose f hf using fun y => exists_toCompletion_eq hc (jH y) (hz y)
  have hinj : Function.Injective (toCompletion w) := (toCompletion w).injective
  refine ⟨⟨⟨⟨f, ?_⟩, ?_⟩, ?_, ?_⟩, hf⟩
  · exact hinj (by rw [hf, map_one, map_one])
  · intro a b
    exact hinj (by simp only [hf, map_mul])
  · exact hinj (by rw [hf, map_zero, map_zero])
  · intro a b
    exact hinj (by simp only [hf, map_add])

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.CoefficientFields

end CompletionFactorization

section CoefficientFieldApproximation

open scoped NNReal IntermediateField
open Filter Topology

universe u
namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.CoefficientFields
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.LogResolution.AlgClosedValuedFields.GaussNorm

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem exists_coefficientField_approx_of_essFiniteType (hc : ThickLocalUniformization.IsCompleteValuation w) (κ : Subfield Ω) (L : IntermediateField κ Ω) (hL : Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w L))
    {θ : L →+* PowerSeries L} {ρ c : ℝ≥0} {A : Subalgebra κ L} {W : L}
    (hS : IsAlmostIterativeAtRadius (Desingularization.restrict w L) θ ρ A.toSubring c) (hDv : DividesUpToIndexZero (Desingularization.restrict w L) θ ρ A.toSubring W)
    (hm : ∃ c' : ℝ≥0, c' < 1 ∧ ∀ a : κ, a ≠ 0 → ∀ m, 0 < m → Desingularization.restrict w L (powerSeriesCoeff θ m (algebraMap κ L a)) * ρ ^ m ≤ c')
    (hO : letI := fieldQuotient (weierstrassDivisionData_primeFieldAlgHom_of_dividesUpToIndexZero hS hDv); HasBoundedPBasisDecomposition (p := p) (residueValuation (weierstrassDivisionData_primeFieldAlgHom_of_dividesUpToIndexZero hS hDv))) (hA : Algebra.EssFiniteType κ A) :
    ∃ (κ' : Subfield Ω) (ι : κ ≃+* κ') (ρ' : ℝ≥0) (l : IntermediateField κ' Ω),
      ρ' < 1 ∧ (∀ a : κ, w (((ι a : κ') : Ω) - a) ≤ ρ') ∧ IsTriviallyValued w κ' ∧ Algebra.EssFiniteType κ' l ∧
      (∀ (n : ℕ) (x : Fin n → l), AlgebraicIndependent κ' x → ∃ y : Option (Fin n) → L, AlgebraicIndependent κ y) ∧
      ThickLocalUniformization.InValuationClosure w (l : Set Ω) (L : Set Ω) ∧
      (∀ s ∈ A, IsConstantTermDominant (Desingularization.restrict w L) θ ρ s → ∃ t ∈ l, w (t - (s : Ω)) < w (s : Ω)) ∧
      (∀ g ∈ A, ∀ ε : ℝ≥0, 0 < ε → ∃ f ∈ (l ⊔ κ'⟮(W : Ω)⟯ : IntermediateField κ' Ω), w ((g : Ω) - f) < ε) ∧
      (letI := fieldQuotient (weierstrassDivisionData_primeFieldAlgHom_of_dividesUpToIndexZero hS hDv); ThickLocalUniformization.IsThick p (residueValuation (weierstrassDivisionData_primeFieldAlgHom_of_dividesUpToIndexZero hS hDv)) → ThickLocalUniformization.IsThick p (Desingularization.restrict w l)) ∧
      ∃ (n : ℕ) (u : Fin n → l), ThickLocalUniformization.IsPBasis p u ∧ ∀ i, ((u i : l) : Ω) ∈ L := by
  classical
  haveI : CharP L p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 (Subtype.ext (by simp))
  set σ0 : L →+* Desingularization.LogResolution.Henselization.SpectralValuation.ValuationCompletion w := (toCompletion w).comp (algebraMap L Ω) with hσ0def
  have hσ0 : ∀ x, ‖σ0 x‖₊ = Desingularization.restrict w L x := fun x => nnnorm_toCompletion w (x : Ω)
  haveI : CharP (Desingularization.LogResolution.Henselization.SpectralValuation.ValuationCompletion w) p := charP_of_injective_ringHom (toCompletion w).injective p
  obtain ⟨ρ', t, jH, ht, O, closeLe, hU⟩ := exists_isResidueLift hS hDv σ0 hσ0 hO
  let h := weierstrassDivisionData_primeFieldAlgHom_of_dividesUpToIndexZero hS hDv
  letI := fieldQuotient h
  obtain ⟨jO, hjO⟩ := exists_ringHom_factor_toCompletion (H := subalgebraOfSubring p A.toSubring ⧸ residueZeroIdeal h) hc jH (fun y δ hδ => by
    obtain ⟨a, -, ha, -⟩ := O.seq y δ hδ
    exact ⟨((a : L) : Ω), ha⟩)
  let gκ : κ →+* subalgebraOfSubring p A.toSubring :=
    (algebraMap κ L).codRestrict (subalgebraOfSubring p A.toSubring) (fun a => A.algebraMap_mem a)
  let φ : κ →+* Ω := jO.comp ((Ideal.Quotient.mk (residueZeroIdeal h)).comp gκ)
  have hv1 : ∀ a : κ, a ≠ 0 → Desingularization.restrict w L (algebraMap κ L a) = 1 := hL.2.1
  have hidx : ∀ a : κ, a ≠ 0 → IsConstantTermDominant (Desingularization.restrict w L) θ ρ ((gκ a : subalgebraOfSubring p A.toSubring) : L) := by
    intro a ha
    obtain ⟨c', hc', hcm⟩ := hm
    refine ⟨fun h0 => ?_, fun m hm0 => ?_⟩
    · have := hv1 a ha; change Desingularization.restrict w L (algebraMap κ L a) = 1 at this
      change algebraMap κ L a = 0 at h0
      rw [h0, map_zero] at this; exact zero_ne_one this
    · change _ < Desingularization.restrict w L (algebraMap κ L a)
      rw [hv1 a ha]; exact lt_of_le_of_lt (hcm a ha m hm0) hc'
  have hφ : ∀ a : κ, toCompletion w (φ a) = jH (Ideal.Quotient.mk (residueZeroIdeal h) (gκ a)) := fun a => hjO _
  have hmarg : ∀ a : κ, w (φ a - a) ≤ t := by
    intro a
    by_cases ha : a = 0
    · subst ha; simp
    have h1 := closeLe (gκ a) (hidx a ha)
    have h2 : Desingularization.restrict w L ((gκ a : subalgebraOfSubring p A.toSubring) : L) = 1 := hv1 a ha
    rw [h2, mul_one] at h1
    rw [← nnnorm_toCompletion w, map_sub, hφ]
    exact h1
  let ι : κ ≃+* φ.fieldRange := RingEquiv.ofBijective φ.rangeRestrictField
    ⟨fun x y hxy => φ.injective (congrArg Subtype.val hxy), fun ⟨_, ⟨a, rfl⟩⟩ => ⟨a, rfl⟩⟩
  have hι : ∀ a : κ, ((ι a : φ.fieldRange) : Ω) = φ a := fun a => rfl
  have htriv : IsTriviallyValued w φ.fieldRange := by
    rintro ⟨_, ⟨a, rfl⟩⟩ hb
    have ha : a ≠ 0 := by rintro rfl; exact hb (map_zero φ)
    show w (φ a) = 1
    rw [← nnnorm_toCompletion w, hφ, O.iso, residueValuation_mk, residueSeminorm_eq_valuation_of_isIndexZero h (gκ a).2 (hidx a ha)]
    exact hv1 a ha
  have hsub : ∀ x : φ.fieldRange, algebraMap φ.fieldRange Ω x ∈ jO.fieldRange := by
    rintro ⟨_, ⟨a, rfl⟩⟩
    exact ⟨_, rfl⟩
  let l : IntermediateField φ.fieldRange Ω := jO.fieldRange.toIntermediateField hsub
  let e0 : A →+* subalgebraOfSubring p A.toSubring :=
    { toFun := fun x => ⟨x, x.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }
  let ψ0 : A →+* l := (jO.comp ((Ideal.Quotient.mk (residueZeroIdeal h)).comp e0)).codRestrict l (fun x => ⟨_, rfl⟩)
  have hsurj : Function.Surjective ψ0 := by
    rintro ⟨_, ⟨z, rfl⟩⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨⟨a, a.2⟩, rfl⟩
  have hK1 : ∀ (n : ℕ) (x : Fin n → l), AlgebraicIndependent φ.fieldRange x →
      ∃ y : Option (Fin n) → L, AlgebraicIndependent κ y := by
    intro n x hx
    letI : Algebra κ l := ((algebraMap φ.fieldRange l).comp ι.toRingHom).toAlgebra
    letI : Algebra κ φ.fieldRange := ι.toRingHom.toAlgebra
    haveI : IsScalarTower κ φ.fieldRange l := IsScalarTower.of_algebraMap_eq' rfl
    have hxκ : AlgebraicIndependent κ x := hx.restrictScalars (K := φ.fieldRange) ι.injective
    choose a ha using fun i => hsurj (x i)
    let ψ : A →ₐ[κ] l := { ψ0 with commutes' := fun a => rfl }
    have hI : AlgebraicIndependent κ (fun i => Ideal.Quotient.mk (RingHom.ker ψ) (a i)) := by
      apply AlgebraicIndependent.of_comp (Ideal.kerLiftAlg ψ)
      convert hxκ using 1
      funext i
      simp only [Function.comp_apply, Ideal.kerLiftAlg_mk]
      exact ha i
    have hWA : (W : L) ∈ A := hDv.1
    have hW0 : (W : L) ≠ 0 := by
      intro h0; have := h.Wlt; rw [h0, map_zero, gaussNorm_zero] at this; exact lt_irrefl _ this
    have hWI : ∀ x : A, (⟨W * x, A.mul_mem hWA x.2⟩ : A) ∈ RingHom.ker ψ := by
      intro x
      rw [RingHom.mem_ker]
      apply Subtype.ext
      have hQ : residueSeminorm (Desingularization.restrict w L) (primeFieldAlgHom p θ) ρ (subalgebraOfSubring p A.toSubring) W (W * (x : L)) = 0 :=
        residueSeminorm_W_mul_eq_zero (A := subalgebraOfSubring p A.toSubring) (W := W) (v := Desingularization.restrict w L) (θ := primeFieldAlgHom p θ) (ρ := ρ) (x := (x : L)) x.2
      have hz : Ideal.Quotient.mk (residueZeroIdeal h) (e0 ⟨W * x, A.mul_mem hWA x.2⟩) = 0 :=
        (mk_eq_zero_iff_residueSeminorm_eq_zero h (e0 ⟨W * x, A.mul_mem hWA x.2⟩)).2 hQ
      show jO (Ideal.Quotient.mk (residueZeroIdeal h) (e0 ⟨W * x, A.mul_mem hWA x.2⟩)) = 0
      rw [hz, map_zero]
    exact ⟨_, algebraicIndependent_option_of_mul_mem A (RingHom.ker ψ) a hWA hW0 hWI hI⟩
  have hEssFiniteType : Algebra.EssFiniteType φ.fieldRange l := by
    letI : Algebra κ l := ((algebraMap φ.fieldRange l).comp ι.toRingHom).toAlgebra
    let ψ : A →ₐ[κ] l := { ψ0 with commutes' := fun a => rfl }
    haveI : Algebra.EssFiniteType κ l := Algebra.EssFiniteType.of_surjective ψ hsurj
    letI : Algebra κ φ.fieldRange := ι.toRingHom.toAlgebra
    haveI : IsScalarTower κ φ.fieldRange l := IsScalarTower.of_algebraMap_eq' rfl
    exact Algebra.EssFiniteType.of_comp κ φ.fieldRange l
  let ψH : (subalgebraOfSubring p A.toSubring ⧸ residueZeroIdeal h) →+* l := jO.codRestrict l (fun y => ⟨y, rfl⟩)
  have hψH : Function.Bijective ψH :=
    ⟨fun x y hxy => jO.injective (congrArg Subtype.val hxy), by rintro ⟨_, ⟨y, rfl⟩⟩; exact ⟨y, rfl⟩⟩
  let eH := RingEquiv.ofBijective ψH hψH
  have heH : ∀ y, Desingularization.restrict w l (eH y) = residueValuation h y := fun y => by
    show w (jO y) = _
    rw [← nnnorm_toCompletion w, hjO, O.iso]
  have hThick : ThickLocalUniformization.IsThick p (residueValuation h) → ThickLocalUniformization.IsThick p (Desingularization.restrict w l) := isThick_of_ringEquiv_isometry eH heH
  have hPBl : ∃ (n : ℕ) (u : Fin n → l), ThickLocalUniformization.IsPBasis p u ∧ ∀ i, ((u i : l) : Ω) ∈ L := by
    obtain ⟨n, u, hPB, hlift⟩ := hU
    refine ⟨n, fun i => eH (u i), isPBasis_map_ringEquiv eH hPB, fun i => ?_⟩
    obtain ⟨a, -, ha⟩ := hlift i
    have : jO (u i) = ((a : L) : Ω) := (toCompletion w).injective (by rw [hjO, ha]; rfl)
    show jO (u i) ∈ L
    rw [this]; exact (a : L).2
  refine ⟨φ.fieldRange, ι, t, l, ht, fun a => by rw [hι]; exact hmarg a, htriv, hEssFiniteType, hK1, ?_, ?_, ?_, hThick, hPBl⟩
  · rintro _ ⟨y, rfl⟩ ε hε
    obtain ⟨b, -, hb2, -⟩ := O.seq y (ε / 2) (half_pos hε)
    refine ⟨((b : L) : Ω), (b : L).2, ?_⟩
    rw [← nnnorm_toCompletion w, map_sub, hjO]
    exact lt_of_le_of_lt hb2 (half_lt_self hε)
  · intro s hs hs0
    refine ⟨jO (Ideal.Quotient.mk (residueZeroIdeal h) ⟨s, hs⟩), ⟨_, rfl⟩, ?_⟩
    rw [← nnnorm_toCompletion w, map_sub, hjO]
    exact O.close ⟨s, hs⟩ hs0
  · intro g hg ε hε
    obtain ⟨M, ys, hM⟩ := exists_nnnorm_sub_sum_pow_mul_lt hσ0 O ⟨g, hg⟩ hε
    refine ⟨∑ i ∈ Finset.range M, (W : Ω) ^ i * jO (ys i), ?_, ?_⟩
    · refine sum_mem fun i _ => mul_mem (pow_mem ?_ _) ?_
      · exact le_sup_right (a := l) (IntermediateField.mem_adjoin_simple_self φ.fieldRange (W : Ω))
      · exact le_sup_left (b := φ.fieldRange⟮(W : Ω)⟯) (show jO (ys i) ∈ jO.fieldRange from ⟨ys i, rfl⟩)
    · rw [← nnnorm_toCompletion w, map_sub, map_sum]
      simp only [map_mul, map_pow, hjO]
      exact hM

theorem isFFinite_of_ringEquiv {κ κ' : Type u} [Field κ] [Field κ'] [CharP κ p] [CharP κ' p] (ι : κ ≃+* κ')
    (h : ThickLocalUniformization.IsFFinite κ p) : ThickLocalUniformization.IsFFinite κ' p := by
  have e : frobenius κ' p = ι.toRingHom.comp ((frobenius κ p).comp ι.symm.toRingHom) := by
    ext x; simp [frobenius_def, map_pow]
  unfold ThickLocalUniformization.IsFFinite
  rw [e]
  exact (RingHom.Finite.of_surjective _ ι.surjective).comp
    (h.comp (RingHom.Finite.of_surjective _ ι.symm.surjective))

theorem restrict_algebraMap_eq_one_and_exists_ne_one {κ' : Subfield Ω} (l : IntermediateField κ' Ω) (ht : IsTriviallyValued w κ')
    {s : Ω} (hs0 : s ≠ 0) (hs1 : w s ≠ 1) {t : Ω} (htl : t ∈ l) (hts : w (t - s) < w s) :
    (∀ c : κ', c ≠ 0 → Desingularization.restrict w l (algebraMap κ' l c) = 1) ∧ ∃ x : l, Desingularization.restrict w l x ≠ 0 ∧ Desingularization.restrict w l x ≠ 1 := by
  refine ⟨fun c hc => ht c (by simpa using hc), ⟨t, htl⟩, ?_⟩
  have e : w t = w s := by
    have := Valuation.map_add_eq_of_lt_left w (x := s) (y := t - s) hts
    simpa using this
  change w t ≠ 0 ∧ w t ≠ 1
  rw [e]; exact ⟨(Valuation.ne_zero_iff w).2 hs0, hs1⟩

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.CoefficientFields

end CoefficientFieldApproximation

section TranscendenceDegreeBound

open scoped Cardinal

universe u
namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.CoefficientFields

theorem trdeg_lt_alephZero_of_essFiniteType (k K : Type u) [Field k] [Field K] [Algebra k K] [Algebra.EssFiniteType k K] :
    Algebra.trdeg k K < ℵ₀ := by
  haveI : Algebra.IsAlgebraic (Algebra.EssFiniteType.subalgebra k K) K :=
    IsLocalization.isAlgebraic K (Algebra.EssFiniteType.submonoid k K)
  refine lt_of_le_of_lt (Algebra.IsAlgebraic.trdeg_le_cardinalMk k
    ((Algebra.EssFiniteType.finset k K : Finset K) : Set K) (alg := this)) ?_
  exact Cardinal.lt_aleph0_of_finite _

theorem trdeg_lt_of_algebraicIndependent_lift {k K k' K' : Type u} [Field k] [Field K] [Algebra k K] [Field k'] [Field K'] [Algebra k' K']
    [Algebra.EssFiniteType k K]
    (hK1 : ∀ (n : ℕ) (x : Fin n → K'), AlgebraicIndependent k' x → ∃ y : Option (Fin n) → K, AlgebraicIndependent k y) :
    Algebra.trdeg k' K' < Algebra.trdeg k K := by
  obtain ⟨N, hN⟩ := Cardinal.lt_aleph0.1 (trdeg_lt_alephZero_of_essFiniteType k K)
  by_contra hge
  rw [not_lt, hN] at hge
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis k' K'
  rw [← ht.cardinalMk_eq_trdeg] at hge
  obtain ⟨f⟩ : Nonempty (Fin N ↪ t) := by
    rw [← Cardinal.lift_mk_le']
    simpa using hge
  obtain ⟨y, hy⟩ := hK1 N (fun i => (f i : K')) (ht.1.comp _ f.injective)
  have h1 := hy.lift_cardinalMk_le_trdeg
  rw [hN] at h1
  simp at h1

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.CoefficientFields

end TranscendenceDegreeBound

open scoped NNReal IntermediateField

universe u
namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.CoefficientFields
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.LogResolution.AlgClosedValuedFields.GaussNorm

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}

theorem exists_coefficientField_trdeg_lt_of_isFFinite (hc : ThickLocalUniformization.IsCompleteValuation w) (κ : Subfield Ω) (L : IntermediateField κ Ω) (hκ : ThickLocalUniformization.IsFFinite κ p)
    (hL : Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w L)) {θ : L →+* PowerSeries L} {ρ c : ℝ≥0} {A : Subalgebra κ L} {W : L}
    (hS : IsAlmostIterativeAtRadius (Desingularization.restrict w L) θ ρ A.toSubring c) (hD : HasBoundedDualDerivations (Desingularization.restrict w L) θ ρ A)
    (hDv : DividesUpToIndexZero (Desingularization.restrict w L) θ ρ A.toSubring W)
    (hs : ∃ s ∈ A, IsConstantTermDominant (Desingularization.restrict w L) θ ρ s ∧ w (s : Ω) ≠ 1)
    (hm : ∃ c' : ℝ≥0, c' < 1 ∧ ∀ a : κ, a ≠ 0 → ∀ m, 0 < m → Desingularization.restrict w L (powerSeriesCoeff θ m (algebraMap κ L a)) * ρ ^ m ≤ c')
    (hO : letI := fieldQuotient (weierstrassDivisionData_primeFieldAlgHom_of_dividesUpToIndexZero hS hDv); HasBoundedPBasisDecomposition (p := p) (residueValuation (weierstrassDivisionData_primeFieldAlgHom_of_dividesUpToIndexZero hS hDv))) :
    ∃ (κ' : Subfield Ω) (ι : κ ≃+* κ') (ρ' : ℝ≥0) (l : IntermediateField κ' Ω),
      ρ' < 1 ∧ (∀ a : κ, w (((ι a : κ') : Ω) - a) ≤ ρ') ∧ IsTriviallyValued w κ' ∧ ThickLocalUniformization.IsFFinite κ' p ∧ Algebra.EssFiniteType κ' l ∧ Algebra.trdeg κ' l < Algebra.trdeg κ L ∧
      ((∀ c : κ', c ≠ 0 → Desingularization.restrict w l (algebraMap κ' l c) = 1) ∧ ∃ x : l, Desingularization.restrict w l x ≠ 0 ∧ Desingularization.restrict w l x ≠ 1) ∧
      ThickLocalUniformization.InValuationClosure w ((l ⊔ κ'⟮(W : Ω)⟯ : IntermediateField κ' Ω) : Set Ω) (L : Set Ω) ∧
      ThickLocalUniformization.InValuationClosure w (L : Set Ω) ((l ⊔ κ'⟮(W : Ω)⟯ : IntermediateField κ' Ω) : Set Ω) ∧
      (∀ s ∈ A, IsConstantTermDominant (Desingularization.restrict w L) θ ρ s → ∃ t ∈ l, w (t - (s : Ω)) < w (s : Ω)) ∧
      (letI := fieldQuotient (weierstrassDivisionData_primeFieldAlgHom_of_dividesUpToIndexZero hS hDv); ThickLocalUniformization.IsThick p (residueValuation (weierstrassDivisionData_primeFieldAlgHom_of_dividesUpToIndexZero hS hDv)) → ThickLocalUniformization.IsThick p (Desingularization.restrict w l)) ∧
      ∃ (n : ℕ) (u : Fin n → l), ThickLocalUniformization.IsPBasis p u ∧ ∀ i, ((u i : l) : Ω) ∈ L := by
  obtain ⟨κ', ι, ρ', l, h1, h2, h3, hE, hK1, h4, h5, h6, hTh, hPBl⟩ := exists_coefficientField_approx_of_essFiniteType hc κ L hL hS hDv hm hO hD.1
  obtain ⟨s, hsA, hs0, hs1⟩ := hs
  obtain ⟨t, htl, hts⟩ := h5 s hsA hs0
  have hs0' : (s : Ω) ≠ 0 := fun h => hs0.1 (Subtype.ext h)
  exact ⟨κ', ι, ρ', l, h1, h2, h3, isFFinite_of_ringEquiv ι hκ, hE, (haveI := hL.1; trdeg_lt_of_algebraicIndependent_lift hK1), restrict_algebraMap_eq_one_and_exists_ne_one l h3 hs0' hs1 htl hts,
    inValuationClosure_sup_adjoin L l W.2 h4, inValuationClosure_of_fraction_subalgebra L A _ hD.2.1 h6, h5, hTh, hPBl⟩

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.CoefficientFields
