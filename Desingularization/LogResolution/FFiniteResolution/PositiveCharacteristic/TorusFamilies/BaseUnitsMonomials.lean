module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.WordExpansionCoeff
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.PDegreeTrdegFormula

@[expose] public section

section BaseUnitsPDegree

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.RestrictionPreservesUnit
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
universe u

section
variable {k : Type u} [Field k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem isUnitIn_one (R : Subalgebra k K) : IsUnitIn R 1 := ⟨R.one_mem, one_ne_zero, by simpa using R.one_mem⟩

theorem isUnitIn_pow {R : Subalgebra k K} {x : K} (hx : IsUnitIn R x) (n : ℕ) : IsUnitIn R (x ^ n) := by
  induction n with
  | zero => simpa using isUnitIn_one R
  | succ n ih =>
    rw [pow_succ]
    exact isUnitIn_mul ih hx

theorem mem_spanIn_nonUnitsIn_baseUnits (hRegularParameterProperties : RegularParameterProperties k) {R ξ : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR)
    (hE : IsEssentiallyFiniteType R) (hS : IsSimpleNormalCrossings C) (hRξ : R ≤ ξ) {m : K} (hm : m ∈ R) (hm0 : m ≠ 0) (hmπ : πR ⊆ radicalIn R {m})
    (hmξ : m ∈ nonUnitsIn ξ) : m ∈ spanIn R (nonUnitsIn ξ ∩ Set.range fun i => (C.e i : K)) := by
  classical
  obtain ⟨a, hu⟩ := hRegularParameterProperties.mono C hE hS m hm hm0 hmπ
  have hmem := (hRegularParameterProperties.mem C hE hS).1
  have hP0 : (∏ i, (C.e i : K) ^ a i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (C.e i).ne_zero)
  have hm_eq : m = (m / ∏ i, (C.e i : K) ^ a i) * ∏ i, (C.e i : K) ^ a i := by field_simp
  set u := m / ∏ i, (C.e i : K) ^ a i with hudef
  clear_value u
  by_cases hex : ∃ i, 0 < a i ∧ (C.e i : K) ∈ nonUnitsIn ξ
  · obtain ⟨i, hai, hei⟩ := hex
    have hsplit : (∏ j, (C.e j : K) ^ a j) =
        ((C.e i : K) ^ (a i - 1) * ∏ j ∈ Finset.univ.erase i, (C.e j : K) ^ a j) * (C.e i : K) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      conv_lhs => rw [show a i = (a i - 1) + 1 by omega, pow_succ]
      ring
    rw [hm_eq, hsplit, ← mul_assoc]
    apply mul_mem_spanIn
    · exact R.mul_mem hu.1
        (R.mul_mem (R.pow_mem (hmem i).1 _) (R.prod_mem fun j _ => R.pow_mem (hmem j).1 _))
    · exact mem_spanIn_of_mem R ⟨hei, i, rfl⟩
  · exfalso
    push Not at hex
    have hPu : IsUnitIn ξ (∏ i, (C.e i : K) ^ a i) := by
      apply Finset.prod_induction _ (fun x => IsUnitIn ξ x) (fun _ _ hx hy => isUnitIn_mul hx hy) (isUnitIn_one ξ)
      intro i _
      by_cases hai : a i = 0
      · rw [hai, pow_zero]
        exact isUnitIn_one ξ
      · have : IsUnitIn ξ (C.e i : K) := by
          by_contra hn
          exact hex i (Nat.pos_of_ne_zero hai) ⟨hRξ (hmem i).1, hn⟩
        exact isUnitIn_pow this _
    have : IsUnitIn ξ m := by
      rw [hm_eq]
      exact isUnitIn_mul (isUnitIn_mono hRξ hu) hPu
    exact hmξ.2 this

theorem nonUnitsIn_eq_spanIn_baseUnits (hBase : SubalgebraSpecProperties k) (hRegularParameterProperties : RegularParameterProperties k) {R ξ : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR)
    (hE : IsEssentiallyFiniteType R) (hS : IsSimpleNormalCrossings C) (hξ : ξ ∈ spec R) {MM : Set K} (hMM : ∀ m ∈ MM, m ∈ R ∧ m ≠ 0 ∧ πR ⊆ radicalIn R {m})
    (hmono : closureIdeal ξ R ⊆ spanIn R (closureIdeal ξ R ∩ MM)) :
    nonUnitsIn ξ = spanIn ξ (nonUnitsIn ξ ∩ Set.range fun i => (C.e i : K)) := by
  obtain ⟨hL, hRξ, hloc⟩ := (hBase.spec_iff.mp hξ)
  apply Set.Subset.antisymm
  · intro f hf
    obtain ⟨a, ha, b, hb, hbu, rfl⟩ := hloc f hf.1
    have haξ : a ∈ nonUnitsIn ξ := by
      refine ⟨hRξ ha, fun hau => hf.2 ?_⟩
      rw [div_eq_mul_inv]
      exact isUnitIn_mul hau (isUnitIn_inv hbu)
    have hacl : a ∈ closureIdeal ξ R := ⟨ha, fun _ => haξ⟩
    have h1 : closureIdeal ξ R ∩ MM ⊆ spanIn R (nonUnitsIn ξ ∩ Set.range fun i => (C.e i : K)) := by
      rintro m ⟨hmc, hmM⟩
      obtain ⟨hmR, hm0, hmπ⟩ := hMM m hmM
      exact mem_spanIn_nonUnitsIn_baseUnits hRegularParameterProperties C hE hS hRξ hmR hm0 hmπ (hmc.2 hRξ)
    have h2 := spanIn_mono_subalgebra hRξ _ (spanIn_subset_spanIn h1 (hmono hacl))
    rw [div_eq_mul_inv, mul_comm]
    exact mul_mem_spanIn hbu.2.2 h2
  · intro x hx
    have := spanIn_mono (R := ξ) (Set.inter_subset_left (t := Set.range fun i => (C.e i : K))) hx
    rwa [hBase.nonU_add hL] at this
end

section
variable {k : Type u} [Field k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem spec_eq_of_closureIdeal_eq (hBase : SubalgebraSpecProperties k) {R ξ ξ₁ : Subalgebra k K} (hξ : ξ ∈ spec R) (hξ₁ : ξ₁ ∈ spec R)
    (h : closureIdeal ξ R = closureIdeal ξ₁ R) : ξ = ξ₁ := by
  have hle := (hBase.spec_iff.mp hξ).2.1
  have hle₁ := (hBase.spec_iff.mp hξ₁).2.1
  obtain ⟨p, _, hp, hξp, -⟩ := hBase.atPrime hle hξ
  obtain ⟨p₁, _, hp₁, hξp₁, -⟩ := hBase.atPrime hle₁ hξ₁
  have hpp : p = p₁ := by
    ext a
    rw [hp, hp₁]
    have e1 : ¬ IsUnitIn ξ (a : K) ↔ (a : K) ∈ closureIdeal ξ R :=
      ⟨fun h => ⟨a.2, fun _ => ⟨hle a.2, h⟩⟩, fun h => (h.2 hle).2⟩
    have e2 : ¬ IsUnitIn ξ₁ (a : K) ↔ (a : K) ∈ closureIdeal ξ₁ R :=
      ⟨fun h => ⟨a.2, fun _ => ⟨hle₁ a.2, h⟩⟩, fun h => (h.2 hle₁).2⟩
    rw [e1, e2, h]
  rw [hξp, hξp₁, hpp]

theorem hasPDegree_residue_of_closureIdeal_eq [Desingularization.LogResolution.FFiniteCharPos k] [Algebra.EssFiniteType k K] [Algebra.EssFiniteType k K'] (hBase : SubalgebraSpecProperties k)
    (hRegularParameterProperties : RegularParameterProperties k) {R ξ : Subalgebra k K} {πR : Set K} (C : LogCoordinates R πR)
    (hE : IsEssentiallyFiniteType R) (hS : IsSimpleNormalCrossings C) (hξ : ξ ∈ spec R)
    (hcl : closureIdeal ξ R = spanIn R (nonUnitsIn ξ ∩ Set.range fun i => (C.e i : K))) (ρ : ξ →ₐ[k] K') (hρ : IsResidueMap ξ ρ) :
    HasPDegree (ringExpChar K') K' (Nat.card {i // IsUnitIn ξ (C.e i : K)} + C.c + C.d) := by
  classical
  have hRξ := (hBase.spec_iff.mp hξ).2.1
  have hmem := (hRegularParameterProperties.mem C hE hS).1
  let A : Finset (Fin C.r) := Finset.univ.filter fun i => ¬ IsUnitIn ξ (C.e i : K)
  obtain ⟨ξ₁, hξ₁, hcl₁, -, -, htr⟩ := hRegularParameterProperties.face C hE hS A ∅
  have hseq : ((fun i => (C.e i : K)) '' (A : Set (Fin C.r)) ∪ C.y '' ((∅ : Finset (Fin C.c)) : Set (Fin C.c))) =
      (nonUnitsIn ξ ∩ Set.range fun i => (C.e i : K)) := by
    ext x
    simp only [Finset.coe_empty, Set.image_empty, Set.union_empty, Set.mem_image, Finset.coe_filter,
      Finset.mem_univ, true_and, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_range, A]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨hRξ (hmem i).1, hi⟩, i, rfl⟩
    · rintro ⟨hx, i, rfl⟩
      exact ⟨i, hx.2, rfl⟩
  have hcleq : closureIdeal ξ R = closureIdeal ξ₁ R := by rw [hcl, hcl₁, hseq]
  have := spec_eq_of_closureIdeal_eq hBase hξ hξ₁ hcleq
  subst this
  have h1 := htr K' ρ hρ
  simp only [Finset.card_empty, add_zero] at h1
  have hc : (Finset.univ.filter fun i => IsUnitIn ξ (C.e i : K)).card + A.card = C.r := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => IsUnitIn ξ (C.e i : K))
    simpa [A] using this
  refine ((pDegreeEqTrdegAddPDegree k).hasPDegree_add_iff_of_trdeg_eq_add (K := K) (K' := K') (m := A.card) h1).1 ?_
  have e : A.card + (Nat.card {i // IsUnitIn ξ (C.e i : K)} + C.c + C.d) = C.r + C.c + C.d := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    omega
  rw [e]
  exact C.dim
end

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.RestrictionPreservesUnit

end BaseUnitsPDegree

section LogJacobianRows

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.RestrictionPreservesUnit
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
universe u

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem coeff_single_C_mul_one_add_X {N : Type} [DecidableEq N] (a : K) (j₀ n : N) :
    coeff (Finsupp.single n 1) (C a * (1 + C 1 * X j₀) : MvPowerSeries N K) = if n = j₀ then a else 0 := by
  rw [coeff_C_mul, map_one, one_mul, map_add, coeff_X, coeff_one]
  have h1 : Finsupp.single n 1 ≠ (0 : N →₀ ℕ) := Finsupp.single_ne_zero.mpr one_ne_zero
  simp only [h1, if_false, zero_add, Finsupp.single_left_inj one_ne_zero]
  split_ifs <;> simp

theorem coeff_single_C_add_X {N : Type} [DecidableEq N] (a : K) (j₀ n : N) :
    coeff (Finsupp.single n 1) (C a + C 1 * X j₀ : MvPowerSeries N K) = if n = j₀ then 1 else 0 := by
  rw [map_one, one_mul, map_add, coeff_X, coeff_C]
  have h1 : Finsupp.single n 1 ≠ (0 : N →₀ ℕ) := Finsupp.single_ne_zero.mpr one_ne_zero
  simp only [h1, if_false, zero_add, Finsupp.single_left_inj one_ne_zero]

noncomputable def logJacobianRows {R : Subalgebra k K} {πR : Set K} (C' : LogCoordinates R πR) {σ : Type} (τ : K → MvPowerSeries σ K) :
    (Fin C'.r ⊕ Fin C'.c ⊕ Fin C'.d) → MvPowerSeries σ K :=
  Sum.elim (fun i => C ((C'.e i : K)⁻¹) * τ (C'.e i)) (Sum.elim (fun i => τ (C'.y i)) (fun i => τ (C'.W i)))

theorem logJacobianRows_mul_jacobian_eq_ite (hPowerSeriesMapProperties : PowerSeriesMapProperties k) {R : Subalgebra k K} {πR : Set K} (C' : LogCoordinates R πR) {σ : Type} [Fintype σ]
    (τ : K → MvPowerSeries σ K) (τ₀ : K → MvPowerSeries (Fin C'.r ⊕ Fin C'.c ⊕ Fin C'.d) K) (hT : IsLogTaylorTranslation C' 1 τ₀)
    (g : σ → MvPowerSeries (Fin C'.r ⊕ Fin C'.c ⊕ Fin C'.d) K) (hg0 : ∀ j, constantCoeff (g j) = 0)
    (hsub : ∀ f, τ₀ f = subst g (τ f)) (n n' : Fin C'.r ⊕ Fin C'.c ⊕ Fin C'.d) :
    ∑ j, coeff (Finsupp.single j 1) (logJacobianRows C' τ n) * coeff (Finsupp.single n' 1) (g j) = if n = n' then 1 else 0 := by
  have key : ∀ f, ∑ j, coeff (Finsupp.single j 1) (τ f) * coeff (Finsupp.single n' 1) (g j) =
      coeff (Finsupp.single n' 1) (τ₀ f) := by
    intro f; rw [hsub, (hPowerSeriesMapProperties.subst_lin (τ f) n' hg0).2]
  rcases n with i | i | i
  · have : ∑ j, coeff (Finsupp.single j 1) (logJacobianRows C' τ (Sum.inl i)) * coeff (Finsupp.single n' 1) (g j) =
        (C'.e i : K)⁻¹ * coeff (Finsupp.single n' 1) (τ₀ (C'.e i)) := by
      simp only [logJacobianRows, Sum.elim_inl, coeff_C_mul, mul_assoc, ← Finset.mul_sum, key]
    rw [this, hT.1 i, coeff_single_C_mul_one_add_X]
    have he := (C'.e i).ne_zero
    by_cases h : n' = Sum.inl i
    · subst h; simp [he]
    · have h' : ¬ (Sum.inl i = n') := fun h' => h h'.symm
      simp [h, h']
  · have : ∑ j, coeff (Finsupp.single j 1) (logJacobianRows C' τ (Sum.inr (Sum.inl i))) * coeff (Finsupp.single n' 1) (g j) =
        coeff (Finsupp.single n' 1) (τ₀ (C'.y i)) := by
      simp only [logJacobianRows, Sum.elim_inr, Sum.elim_inl, key]
    rw [this, hT.2.1 i, coeff_single_C_add_X]
    by_cases h : n' = Sum.inr (Sum.inl i)
    · subst h; simp
    · have h' : ¬ (Sum.inr (Sum.inl i) = n') := fun h' => h h'.symm
      simp [h, h']
  · have : ∑ j, coeff (Finsupp.single j 1) (logJacobianRows C' τ (Sum.inr (Sum.inr i))) * coeff (Finsupp.single n' 1) (g j) =
        coeff (Finsupp.single n' 1) (τ₀ (C'.W i)) := by
      simp only [logJacobianRows, Sum.elim_inr, key]
    rw [this, hT.2.2 i, coeff_single_C_add_X]
    by_cases h : n' = Sum.inr (Sum.inr i)
    · subst h; simp
    · have h' : ¬ (Sum.inr (Sum.inr i) = n') := fun h' => h h'.symm
      simp [h, h']
end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem exists_isUnitIn_det_logJacobianRows (hBase : SubalgebraSpecProperties k) (hPowerSeriesMapProperties : PowerSeriesMapProperties k) {R : Subalgebra k K} (hL : IsLocalSubalgebra R) {πR : Set K}
    (C' : LogCoordinates R πR) {σ : Type} [Fintype σ]
    (τ : K → MvPowerSeries σ K) (τ₀ : K → MvPowerSeries (Fin C'.r ⊕ Fin C'.c ⊕ Fin C'.d) K) (hT : IsLogTaylorTranslation C' 1 τ₀)
    (g : σ → MvPowerSeries (Fin C'.r ⊕ Fin C'.c ⊕ Fin C'.d) K) (hg : HasZeroConstantCoeffIn R g)
    (hsub : ∀ f, τ₀ f = subst g (τ f)) (hrow : ∀ n, HasCoeffsIn R (logJacobianRows C' τ n))
    {ι : Type} [Fintype ι] [DecidableEq ι] (s : ι → Fin C'.r ⊕ Fin C'.c ⊕ Fin C'.d) (hs : Function.Injective s) :
    ∃ a : ι → σ, IsUnitIn R (Matrix.det (Matrix.of fun i l => coeff (Finsupp.single (a l) 1) (logJacobianRows C' τ (s i)))) := by
  have := hBase.loc_iff.mp hL
  let M : Matrix (Fin C'.r ⊕ Fin C'.c ⊕ Fin C'.d) σ R := Matrix.of fun n j => ⟨_, hrow n (Finsupp.single j 1)⟩
  let G : Matrix σ (Fin C'.r ⊕ Fin C'.c ⊕ Fin C'.d) R := Matrix.of fun j n => ⟨_, (hg j).1 (Finsupp.single n 1)⟩
  have hMG : M * G = 1 := by
    ext n n'
    have h := logJacobianRows_mul_jacobian_eq_ite hPowerSeriesMapProperties C' τ τ₀ hT g (fun j => (hg j).2) hsub n n'
    rw [Matrix.mul_apply, Matrix.one_apply]
    rw [AddSubmonoidClass.coe_finset_sum]
    simp only [Subalgebra.coe_mul, M, G, Matrix.of_apply]
    rw [h]; split_ifs <;> simp
  obtain ⟨a, ha⟩ := exists_isUnit_det_submatrix_of_mul_eq_one M G hMG s hs
  refine ⟨a, ?_⟩
  have h1 := (hBase.isU_iff _).mpr ha
  have h2 := RingHom.map_det R.val.toRingHom (Matrix.of fun i l => M (s i) (a l))
  convert h1 using 1
  rw [show ((Matrix.of fun i l => M (s i) (a l)).det : K) = R.val.toRingHom (Matrix.of fun i l => M (s i) (a l)).det
    from rfl, h2]
  rfl
end

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.RestrictionPreservesUnit

end LogJacobianRows

section RestrictedRows

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.RestrictionPreservesUnit
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
universe u

section
variable {k : Type u} [Field k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

noncomputable def extendByZero {ξ : Subalgebra k K} (ρ : ξ →ₐ[k] K') (f : K) : K' := by
  classical exact if h : f ∈ ξ then ρ ⟨f, h⟩ else 0

theorem extendByZero_coe {ξ : Subalgebra k K} (ρ : ξ →ₐ[k] K') (f : ξ) : extendByZero ρ (f : K) = ρ f := by
  unfold extendByZero
  rw [dif_pos f.2]

theorem residueMap_inv_of_isUnitIn {ξ : Subalgebra k K} (ρ : ξ →ₐ[k] K') (f : ξ) (hf : IsUnitIn ξ (f : K)) :
    (ρ f)⁻¹ = ρ ⟨(f : K)⁻¹, hf.2.2⟩ := by
  apply inv_eq_of_mul_eq_one_right
  rw [← map_mul]
  have hprod : f * ⟨(f : K)⁻¹, hf.2.2⟩ = 1 := Subtype.ext (by simp [mul_inv_cancel₀ hf.2.1])
  rw [hprod, map_one]

theorem coeff_C_inv_mul_residueMap {ξ : Subalgebra k K} (ρ : ξ →ₐ[k] K') {σ σ' : Type} (τ : K → MvPowerSeries σ K)
    (τ' : K' → MvPowerSeries σ' K') (E : σ' ≃ σ)
    (H : ∀ f : ξ, ∀ d, ∃ hf : coeff (Finsupp.equivMapDomain E d) (τ f) ∈ ξ, coeff d (τ' (ρ f)) = ρ ⟨_, hf⟩)
    (f : ξ) (hf : IsUnitIn ξ (f : K)) (d : σ' →₀ ℕ) (hm : coeff (Finsupp.equivMapDomain E d) (C ((f : K)⁻¹) * τ f) ∈ ξ) :
    coeff d (C (ρ f)⁻¹ * τ' (ρ f)) = ρ ⟨_, hm⟩ := by
  obtain ⟨h1, e1⟩ := H f d
  rw [coeff_C_mul, e1, residueMap_inv_of_isUnitIn ρ f hf, ← map_mul]
  congr 1
  apply Subtype.ext
  simp [coeff_C_mul]

theorem coeff_apply_residueMap {ξ : Subalgebra k K} (ρ : ξ →ₐ[k] K') {σ σ' : Type} (τ : K → MvPowerSeries σ K)
    (τ' : K' → MvPowerSeries σ' K') (E : σ' ≃ σ)
    (H : ∀ f : ξ, ∀ d, ∃ hf : coeff (Finsupp.equivMapDomain E d) (τ f) ∈ ξ, coeff d (τ' (ρ f)) = ρ ⟨_, hf⟩)
    (f : ξ) (d : σ' →₀ ℕ) (hm : coeff (Finsupp.equivMapDomain E d) (τ f) ∈ ξ) :
    coeff d (τ' (ρ f)) = ρ ⟨_, hm⟩ := by
  obtain ⟨h1, e1⟩ := H f d
  rw [e1]
end

section
variable {k : Type u} [Field k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

abbrev RestrictedRowIndex (ξ : Subalgebra k K) {R : Subalgebra k K} {πR : Set K} (C' : LogCoordinates R πR) : Type :=
  {i // IsUnitIn ξ (C'.e i : K)} ⊕ Fin C'.c ⊕ Fin C'.d

def restrictedRowInclusion (ξ : Subalgebra k K) {R : Subalgebra k K} {πR : Set K} (C' : LogCoordinates R πR) :
    RestrictedRowIndex ξ C' → Fin C'.r ⊕ Fin C'.c ⊕ Fin C'.d := Sum.map Subtype.val id

theorem restrictedRowInclusion_injective (ξ : Subalgebra k K) {R : Subalgebra k K} {πR : Set K} (C' : LogCoordinates R πR) :
    Function.Injective (restrictedRowInclusion ξ C') :=
  Sum.map_injective.mpr ⟨Subtype.val_injective, Function.injective_id⟩

noncomputable def restrictedCoords {ξ : Subalgebra k K} (ρ : ξ →ₐ[k] K') {R : Subalgebra k K} {πR : Set K} (C' : LogCoordinates R πR) :
    RestrictedRowIndex ξ C' → K' :=
  Sum.elim (fun i => extendByZero ρ (C'.e i.1 : K)) (Sum.elim (fun l => extendByZero ρ (C'.y l)) (fun l => extendByZero ρ (C'.W l)))

def restrictedRowIsBoundary (ξ : Subalgebra k K) {R : Subalgebra k K} {πR : Set K} (C' : LogCoordinates R πR) : RestrictedRowIndex ξ C' → Bool :=
  Sum.elim (fun _ => true) (fun _ => false)

theorem isUnitIn_residueImage_det_restrictedRows {ξ R : Subalgebra k K} (hRξ : R ≤ ξ) (ρ : ξ →ₐ[k] K') {πR : Set K} (C' : LogCoordinates R πR)
    [Fintype (RestrictedRowIndex ξ C')] [DecidableEq (RestrictedRowIndex ξ C')]
    (hmem : (∀ i, (C'.e i : K) ∈ R) ∧ (∀ l, C'.y l ∈ R) ∧ ∀ l, C'.W l ∈ R)
    {σ σ' : Type} (τ : K → MvPowerSeries σ K) (τ' : K' → MvPowerSeries σ' K') (E : σ' ≃ σ)
    (H : ∀ f : ξ, ∀ d, ∃ hf : coeff (Finsupp.equivMapDomain E d) (τ f) ∈ ξ, coeff d (τ' (ρ f)) = ρ ⟨_, hf⟩)
    (hrow : ∀ n, HasCoeffsIn R (logJacobianRows C' τ n)) (a : RestrictedRowIndex ξ C' → σ)
    (hdet : IsUnitIn R (Matrix.det (Matrix.of fun i l => coeff (Finsupp.single (a l) 1) (logJacobianRows C' τ (restrictedRowInclusion ξ C' i))))) :
    IsUnitIn (residueImage ρ R) (Matrix.det (Matrix.of fun (i : RestrictedRowIndex ξ C') l => coeff (Finsupp.single (E.symm (a l)) 1)
      (if restrictedRowIsBoundary ξ C' i then C (restrictedCoords ρ C' i)⁻¹ * τ' (restrictedCoords ρ C' i) else τ' (restrictedCoords ρ C' i)))) := by
  set U : Matrix (RestrictedRowIndex ξ C') (RestrictedRowIndex ξ C') K :=
    Matrix.of fun i l => coeff (Finsupp.single (a l) 1) (logJacobianRows C' τ (restrictedRowInclusion ξ C' i)) with hUdef
  have hUξ : ∀ i l, U i l ∈ ξ := fun i l => hRξ (hrow _ _)
  let Mξ : Matrix (RestrictedRowIndex ξ C') (RestrictedRowIndex ξ C') ξ := Matrix.of fun i l => ⟨U i l, hUξ i l⟩
  have hd : ∀ l, Finsupp.equivMapDomain E (Finsupp.single (E.symm (a l)) 1) = Finsupp.single (a l) 1 := by
    intro l
    rw [Finsupp.equivMapDomain_single, Equiv.apply_symm_apply]
  have hent : (Matrix.of fun (i : RestrictedRowIndex ξ C') l => coeff (Finsupp.single (E.symm (a l)) 1)
      (if restrictedRowIsBoundary ξ C' i then C (restrictedCoords ρ C' i)⁻¹ * τ' (restrictedCoords ρ C' i) else τ' (restrictedCoords ρ C' i))) = ρ.toRingHom.mapMatrix Mξ := by
    ext i l
    rcases i with ⟨j, hj⟩ | j | j
    · have hx : restrictedCoords ρ C' (Sum.inl ⟨j, hj⟩) = ρ ⟨C'.e j, hRξ (hmem.1 j)⟩ := extendByZero_coe ρ ⟨_, _⟩
      have hε : restrictedRowIsBoundary ξ C' (Sum.inl ⟨j, hj⟩) = true := rfl
      simp only [Matrix.of_apply, hε, if_true, hx, RingHom.mapMatrix_apply, Matrix.map_apply, AlgHom.coe_toRingHom]
      rw [coeff_C_inv_mul_residueMap ρ τ τ' E H ⟨_, hRξ (hmem.1 j)⟩ hj _ (by rw [hd]; exact hUξ (Sum.inl ⟨j, hj⟩) l)]
      refine congrArg ρ (Subtype.ext ?_)
      simp only [Mξ, Matrix.of_apply, hd, U]
      rfl
    · have hx : restrictedCoords ρ C' (Sum.inr (Sum.inl j)) = ρ ⟨C'.y j, hRξ (hmem.2.1 j)⟩ := extendByZero_coe ρ ⟨_, _⟩
      have hε : restrictedRowIsBoundary ξ C' (Sum.inr (Sum.inl j)) = false := rfl
      simp only [Matrix.of_apply, hε, Bool.false_eq_true, if_false, hx, RingHom.mapMatrix_apply, Matrix.map_apply, AlgHom.coe_toRingHom]
      rw [coeff_apply_residueMap ρ τ τ' E H ⟨_, hRξ (hmem.2.1 j)⟩ _ (by rw [hd]; exact hUξ (Sum.inr (Sum.inl j)) l)]
      refine congrArg ρ (Subtype.ext ?_)
      simp only [Mξ, Matrix.of_apply, hd, U]
      rfl
    · have hx : restrictedCoords ρ C' (Sum.inr (Sum.inr j)) = ρ ⟨C'.W j, hRξ (hmem.2.2 j)⟩ := extendByZero_coe ρ ⟨_, _⟩
      have hε : restrictedRowIsBoundary ξ C' (Sum.inr (Sum.inr j)) = false := rfl
      simp only [Matrix.of_apply, hε, Bool.false_eq_true, if_false, hx, RingHom.mapMatrix_apply, Matrix.map_apply, AlgHom.coe_toRingHom]
      rw [coeff_apply_residueMap ρ τ τ' E H ⟨_, hRξ (hmem.2.2 j)⟩ _ (by rw [hd]; exact hUξ (Sum.inr (Sum.inr j)) l)]
      refine congrArg ρ (Subtype.ext ?_)
      simp only [Mξ, Matrix.of_apply, hd, U]
      rfl
  rw [hent, ← RingHom.map_det]
  have hdetξ : ((Matrix.det Mξ : ξ) : K) = Matrix.det U := by
    have hmap := RingHom.map_det ξ.val.toRingHom Mξ
    rw [show ((Matrix.det Mξ : ξ) : K) = ξ.val.toRingHom (Matrix.det Mξ) from rfl, hmap]
    rfl
  have hu : IsUnitIn R ((Matrix.det Mξ : ξ) : K) := by
    rw [hdetξ]
    exact hdet
  exact isUnitIn_residueImage hRξ _ hu
end

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.RestrictionPreservesUnit

end RestrictedRows

section BaseUnitsMonomials

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.RestrictionPreservesUnit
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.GaussPointCharts
universe u

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem span_pow_succ_le_span {R : Subalgebra k K} {I : Set K} (hI : I ⊆ R) (n : ℕ) :
    ((Submodule.span R I) ^ (n + 1) : Submodule R K) ≤ Submodule.span R I := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    refine (mul_le_mul' ih le_rfl).trans ?_
    rw [Submodule.mul_le]
    intro s hs t ht
    have hsR : s ∈ R := spanIn_subset_of_subset hI hs
    exact mul_mem_spanIn hsR ht

theorem mem_radicalIn_of_mem_integralClosureIdeal {R : Subalgebra k K} {I : Set K} (hI : I ⊆ R) {f : K} (hf : f ∈ R) (h : f ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R I) :
    f ∈ radicalIn R I := by
  obtain ⟨n, c, hn, hc, he⟩ := h
  refine ⟨hf, n, ?_⟩
  have : f ^ n = - ∑ i ∈ Finset.range n, c (n - i) * f ^ i := by
    rw [eq_neg_iff_add_eq_zero]; exact he
  rw [this]
  refine Submodule.neg_mem _ (Submodule.sum_mem _ fun i hi => ?_)
  have hi' : n - i = (n - i - 1) + 1 := by have := Finset.mem_range.mp hi; omega
  have hci : c (n - i) ∈ spanIn R I := by
    have := hc (n - i)
    rw [show (Submodule.span R I) ^ (n - i) = (Submodule.span R I) ^ ((n - i - 1) + 1) by
      rw [← hi']] at this
    exact span_pow_succ_le_span hI _ this
  rw [mul_comm]
  exact mul_mem_spanIn (R.pow_mem hf _) hci

theorem preserves_of_forall_eq {σ : Type} {τ τ' : K → MvPowerSeries σ K} (h : ∀ f, τ f = τ' f) {S : Set K}
    (hk : Preserves τ' S) :
    Preserves τ S := fun f hf => by rw [h]; exact hk f hf

def logCoordOfRadEq {R : Subalgebra k K} {S S' : Set K} (C' : LogCoordinates R S) (h : radicalIn R S = radicalIn R S') : LogCoordinates R S' where
  r := C'.r
  c := C'.c
  d := C'.d
  e := C'.e
  Q := C'.Q
  y := C'.y
  W := C'.W
  fg := C'.fg
  sat := C'.sat
  gen := C'.gen
  maxl := C'.maxl
  res := C'.res
  dim := C'.dim
  bdry := by obtain ⟨a₀, h1, h2, h3⟩ := C'.bdry; exact ⟨a₀, h1, h2, h ▸ h3⟩

theorem baseUnits_mem_monomials (hRegularParameterProperties : RegularParameterProperties k) {R : Subalgebra k K} {π : IdealSheaf k K} (C' : LogCoordinates R (π R)) (hE : IsEssentiallyFiniteType R)
    (hS : IsSimpleNormalCrossings C')
    (hπR : π R ⊆ R) (j : Fin C'.r) : (C'.e j : K) ∈ monomials π R := by
  classical
  obtain ⟨hmem, -, -, -, hrad⟩ := hRegularParameterProperties.mem C' hE hS
  refine ⟨(hmem j).1, (C'.e j).ne_zero, ?_⟩
  have h1 : π R ⊆ radicalIn R {∏ i, (C'.e i : K)} := by rw [← hrad]; exact subset_radicalIn hπR
  refine h1.trans ?_
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  exact radicalIn_singleton_mul_subset (R.prod_mem fun i _ => (hmem i).1)
end

section
variable {k : Type u} [Field k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem not_isUnitIn_of_not_isUnitIn_monomial (hVar : VarietyProperties k) (hIdealSheafProperties : IdealSheafProperties k) (hCB : TransverseCutProperties k)
    {X : BirationalSpace k K} (hX : IsNormalSeparatedVariety X) (π₀ φ : IdealSheaf k K) (hπ : IsCoherentIdeal X π₀) (hφ : IsCoherentIdeal X φ)
    {ξ : Subalgebra k K} {ρ : ξ →ₐ[k] K'} (hξ : ξ ∈ X) (hρ : IsResidueMap ξ ρ) {r c : ℕ}
    (hcut : ∀ R ∈ X, R ≤ ξ → (1 : K) ∈ φ R → IsCutOutByBoundary π₀ ξ R r c)
    {R : Subalgebra k K} (hRX : R ∈ X) {g e : K} (hg : g ∈ φ R) (he : e ∈ monomials π₀ R) :
    IsUnitIn ξ e → ∀ ξ' ∈ spec R, ξ' ≤ ξ → ¬ IsUnitIn ξ' e → ¬ IsUnitIn ξ' g := by
  intro heu ξ' hξ' hle hne hgu
  have h' := (hVar.gen hX hRX).mp hξ'
  have hφ1 : (1 : K) ∈ φ ξ' := by
    rw [hIdealSheafProperties.gen hX hφ hRX h'.1 h'.2]
    exact one_mem_spanIn_of_isUnitIn (mem_spanIn_of_mem ξ' hg) hgu
  have hC := hCB π₀ ξ ξ' ρ r c (isEssentiallyFiniteType_of_mem hVar hX h'.1) ((hVar.gen hX h'.1).mpr ⟨hξ, hle⟩) hρ
    (hcut ξ' h'.1 hle hφ1)
  have hπ₁ : π₀ ξ' ⊆ radicalIn ξ' {e} := by
    rw [hIdealSheafProperties.gen hX hπ hRX h'.1 h'.2]
    exact spanIn_subset_radicalIn ((he.2.2).trans (radicalIn_mono_subalgebra h'.2 _))
  have hm1 : e ∈ monomials π₀ ξ' := ⟨h'.2 he.1, he.2.1, hπ₁⟩
  have hm2 : (1 : K) ∈ monomials π₀ ξ' :=
    ⟨ξ'.one_mem, one_ne_zero, by rw [radicalIn_singleton_one]; exact fun x hx => (hπ₁ hx).1⟩
  have := hC.2.2.2.2.1 _ hm1 _ hm2 (by rw [div_one]; exact heu)
  rw [div_one] at this
  exact hne this
end

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.RestrictionPreservesUnit

end BaseUnitsMonomials
