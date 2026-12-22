module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.CubeChart
public import Mathlib.RingTheory.Polynomial.IsIntegral

@[expose] public section

section IntegrallyClosedAdjoin

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ExistsUniqueCenterOfMemMonomialCube
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

variable {k L : Type u} [Field k] [Field L] [Algebra k L]

def ringEquivOfMemIff {S T : Type*} [SetLike S L] [SubringClass S L] [SetLike T L] [SubringClass T L] (P : S) (Q : T)
    (h : ∀ x, x ∈ P ↔ x ∈ Q) : P ≃+* Q where
  toFun x := ⟨x, (h x).1 x.2⟩
  invFun x := ⟨x, (h x).2 x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem isIntegrallyClosed_mvPolynomial_fin (A : Type u) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] (e : ℕ) :
    IsIntegrallyClosed (MvPolynomial (Fin e) A) := by
  induction e with
  | zero =>
    exact IsIntegrallyClosed.of_equiv (MvPolynomial.isEmptyAlgEquiv A (Fin 0)).symm.toRingEquiv
  | succ e ih =>
    haveI := ih
    exact IsIntegrallyClosed.of_equiv (MvPolynomial.finSuccEquiv A e).symm.toRingEquiv

theorem isIntegrallyClosed_mvPolynomial (A : Type u) [CommRing A] [IsDomain A] [IsIntegrallyClosed A] (ι : Type) [Fintype ι] :
    IsIntegrallyClosed (MvPolynomial ι A) := by
  haveI := isIntegrallyClosed_mvPolynomial_fin A (Fintype.card ι)
  exact IsIntegrallyClosed.of_equiv (MvPolynomial.renameEquiv A (Fintype.equivFin ι)).symm.toRingEquiv

theorem mem_adjoin_range_iff_mem_sup (R : Subalgebra k L) {ι : Type} (a : ι → L) (x : L) :
    x ∈ Algebra.adjoin R (Set.range a) ↔ x ∈ R ⊔ Algebra.adjoin k (Set.range a) := by
  constructor
  · intro hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx => exact (le_sup_right : _ ≤ R ⊔ _) (Algebra.subset_adjoin hx)
    | algebraMap r => exact (le_sup_left : R ≤ _) r.2
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  · intro hx
    refine (sup_le (fun y hy => ?_) ?_ : R ⊔ Algebra.adjoin k (Set.range a) ≤
      (Algebra.adjoin R (Set.range a)).restrictScalars k) hx
    · exact Subalgebra.algebraMap_mem _ (⟨y, hy⟩ : R)
    · refine Algebra.adjoin_le fun y hy => ?_
      rw [SetLike.mem_coe, Subalgebra.mem_restrictScalars]
      exact Algebra.subset_adjoin (R := R) hy

theorem isIntegrallyClosed_sup_adjoin_of_algebraicIndependent (S : Subalgebra k L) [IsIntegrallyClosed S] {ι : Type} [Fintype ι] (v : ι → L)
    (hv : AlgebraicIndependent S v) : IsIntegrallyClosed (S ⊔ Algebra.adjoin k (Set.range v) : Subalgebra k L) := by
  haveI := isIntegrallyClosed_mvPolynomial S ι
  haveI : IsIntegrallyClosed (Algebra.adjoin S (Set.range v)) :=
    IsIntegrallyClosed.of_equiv hv.aevalEquiv.toRingEquiv
  exact IsIntegrallyClosed.of_equiv (ringEquivOfMemIff _ _ (mem_adjoin_range_iff_mem_sup S v))

theorem isIntegrallyClosed_localizationAway (hB : SubalgebraSpecProperties k) (D : Subalgebra k L) [IsIntegrallyClosed D] {m : L} (hm : m ∈ D) (hm0 : m ≠ 0) :
    IsIntegrallyClosed (localizationAway D m) := by
  have hle : D ≤ localizationAway D m := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  letI : Algebra D (localizationAway D m) := (Subalgebra.inclusion hle).toRingHom.toAlgebra
  let M : Submonoid D := Submonoid.powers ⟨m, hm⟩
  have hM : M ≤ nonZeroDivisors D := by
    rintro _ ⟨n, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ (fun h => hm0 (congrArg Subtype.val h)))
  have hinv : m⁻¹ ∈ localizationAway D m := Algebra.subset_adjoin (Or.inr rfl)
  haveI : _root_.IsLocalization M (localizationAway D m) := by
    rw [isLocalization_iff]
    refine ⟨fun y => ?_, fun z => ?_, @fun x y hxy => ⟨1, ?_⟩⟩
    · obtain ⟨n, hn⟩ := y.2
      refine isUnit_iff_exists_inv.2 ⟨⟨(m⁻¹) ^ n, pow_mem hinv n⟩, Subtype.ext ?_⟩
      show (((y : D) : L)) * (m⁻¹) ^ n = 1
      rw [← hn]
      simp [hm0]
    · obtain ⟨n, hn⟩ := (hB.mem_away hm hm0).1 z.2
      refine ⟨(⟨m ^ n * z, hn⟩, ⟨⟨m, hm⟩ ^ n, n, rfl⟩), Subtype.ext ?_⟩
      show (z : L) * (((⟨m, hm⟩ : D) ^ n : D) : L) = m ^ n * z
      simp [mul_comm]
    · have : (x : L) = y := congrArg (fun t : localizationAway D m => (t : L)) hxy
      rw [Subtype.ext this]
  exact isIntegrallyClosed_of_isLocalization (localizationAway D m) M hM

theorem mem_of_isIntegral_of_forall_eq_div (A : Subalgebra k L) [IsIntegrallyClosed A]
    (hfrac : ∀ z : L, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ z = a / b) : ∀ x : L, IsIntegral A x → x ∈ A := by
  haveI : IsFractionRing A L := IsFractionRing.of_field A L fun z => by
    obtain ⟨a, ha, b, hb, -, hz⟩ := hfrac z
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, hz⟩
  intro x hx
  obtain ⟨y, rfl⟩ := (IsIntegrallyClosed.isIntegral_iff (R := A) (K := L)).1 hx
  exact y.2

theorem normalization_eq_self_of_forall_isIntegral_mem (A : Subalgebra k L) (h : ∀ x : L, IsIntegral A x → x ∈ A) : GlobalPresentations.normalization A = A :=
  le_antisymm (Algebra.adjoin_le fun x hx => h x hx) (le_normalization A)

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ExistsUniqueCenterOfMemMonomialCube

end IntegrallyClosedAdjoin

section FieldRangeInclusion

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ExistsUniqueCenterOfMemMonomialCube
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

def inclusionFieldRange (i : K →ₐ[k] L) (S : Subalgebra k L) (hS : ∀ x ∈ S, x ∈ i.fieldRange) : S →+* i.fieldRange where
  toFun x := ⟨x, hS x x.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem aeval_map_inclusionFieldRange (i : K →ₐ[k] L) (S : Subalgebra k L) (hS : ∀ x ∈ S, x ∈ i.fieldRange) {ι : Type} (v : ι → L)
    (p : MvPolynomial ι S) : MvPolynomial.aeval v (p.map (inclusionFieldRange i S hS)) = MvPolynomial.aeval v p := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.aeval_def]
  rfl

theorem algebraicIndependent_of_le_fieldRange (i : K →ₐ[k] L) (S : Subalgebra k L) (hS : ∀ x ∈ S, x ∈ i.fieldRange) {ι : Type} (v : ι → L)
    (hv : AlgebraicIndependent i.fieldRange v) : AlgebraicIndependent S v := by
  rw [algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero]
  intro p hp
  have h2 : p.map (inclusionFieldRange i S hS) = 0 := (injective_iff_map_eq_zero _).1
    (algebraicIndependent_iff_injective_aeval.1 hv) _ (by rw [aeval_map_inclusionFieldRange]; exact hp)
  ext d
  have := congrArg (fun q => ((AddMonoidAlgebra.coeff q d : i.fieldRange) : L)) h2
  simpa [MvPolynomial.coeff_map, inclusionFieldRange] using this

theorem mul_coeff_eq_of_mul_aeval_eq (i : K →ₐ[k] L) (S : Subalgebra k L) (hS : ∀ x ∈ S, x ∈ i.fieldRange) {ι : Type} (v : ι → L)
    (hv : AlgebraicIndependent i.fieldRange v) (x : L) (hx : x ∈ i.fieldRange) (P Q : MvPolynomial ι S)
    (h : x * MvPolynomial.aeval v P = MvPolynomial.aeval v Q) (d : ι →₀ ℕ) :
    x * ((AddMonoidAlgebra.coeff P d : S) : L) = ((AddMonoidAlgebra.coeff Q d : S) : L) := by
  have h2 := (algebraicIndependent_iff_injective_aeval.1 hv)
    (a₁ := MvPolynomial.C ⟨x, hx⟩ * P.map (inclusionFieldRange i S hS)) (a₂ := Q.map (inclusionFieldRange i S hS))
    (by rw [map_mul, MvPolynomial.aeval_C, aeval_map_inclusionFieldRange, aeval_map_inclusionFieldRange]; exact h)
  have := congrArg (fun q => ((AddMonoidAlgebra.coeff q d : i.fieldRange) : L)) h2
  simpa [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, inclusionFieldRange] using this

theorem aeval_mem_nonUnitsIn (hB : SubalgebraSpecProperties k) {R' : Subalgebra k L} (hl : BirationalSubalgebras.IsLocalSubalgebra R') (S : Subalgebra k L) {ι : Type}
    (v : ι → L) (hv : ∀ a, v a ∈ R') (P : MvPolynomial ι S) (hP : ∀ d, ((AddMonoidAlgebra.coeff P d : S) : L) ∈ nonUnitsIn R') :
    MvPolynomial.aeval v P ∈ nonUnitsIn R' := by
  rw [← hB.nonU_add hl, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  unfold spanIn
  rw [SetLike.mem_coe]
  refine Submodule.sum_mem _ fun d _ => ?_
  have hp : (∏ j ∈ d.support, v j ^ d j) ∈ R' := prod_mem fun j _ => pow_mem (hv j) _
  have := Submodule.smul_mem (Submodule.span R' (nonUnitsIn R')) (⟨_, hp⟩ : R') (Submodule.subset_span (hP d))
  rw [Subalgebra.smul_def, smul_eq_mul, mul_comm] at this
  exact this

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ExistsUniqueCenterOfMemMonomialCube

end FieldRangeInclusion

section AdjoinLocalizationAway

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ExistsUniqueCenterOfMemMonomialCube
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u

variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra k L]

theorem apply_mem_sup_adjoin_range (S : Subalgebra k L) {ι : Type} (v : ι → L) (a : ι) :
    v a ∈ S ⊔ Algebra.adjoin k (Set.range v) :=
  (le_sup_right : Algebra.adjoin k (Set.range v) ≤ S ⊔ Algebra.adjoin k (Set.range v))
    (Algebra.subset_adjoin ⟨a, rfl⟩)

theorem comap_mem_spec_of_mem_spec_localizationAway (hB : SubalgebraSpecProperties k) (i : K →ₐ[k] L) (R : Subalgebra k K) {ι : Type} [Fintype ι] (v : ι → L)
    (hv : AlgebraicIndependent i.fieldRange v) {R' : Subalgebra k L}
    (hR' : R' ∈ spec (localizationAway (R.map i ⊔ Algebra.adjoin k (Set.range v)) (∏ a, v a))) :
    R'.comap i ∈ spec R := by
  obtain ⟨D, hD⟩ : ∃ D, D = R.map i ⊔ Algebra.adjoin k (Set.range v) := ⟨_, rfl⟩
  obtain ⟨m, hmd⟩ : ∃ m, m = ∏ a, v a := ⟨_, rfl⟩
  rw [← hD, ← hmd] at hR'
  have hm : m ∈ D := by
    rw [hmd, hD]; exact prod_mem fun a _ => apply_mem_sup_adjoin_range (R.map i) v a
  have hm0 : m ≠ 0 := by rw [hmd]; exact Finset.prod_ne_zero_iff.2 fun a _ => hv.ne_zero a
  obtain ⟨hl', hle, hdiv⟩ := (hB.spec_iff).1 hR'
  have hDa : D ≤ localizationAway D m := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hinv : m⁻¹ ∈ R' := hle (Algebra.subset_adjoin (Or.inr rfl))
  have hS : ∀ x ∈ R.map i, x ∈ i.fieldRange := by
    rintro _ ⟨b, -, rfl⟩; exact ⟨b, rfl⟩
  have hSD : ∀ y ∈ R.map i, y ∈ D := fun y hy => by rw [hD]; exact (le_sup_left : R.map i ≤ _) hy
  have hSR : ∀ y ∈ R.map i, y ∈ R' := fun y hy => hle (hDa (hSD y hy))
  have hvR : ∀ a, v a ∈ R' := fun a => hle (hDa (by
    rw [hD]; exact apply_mem_sup_adjoin_range (R.map i) v a))
  rw [hB.spec_iff]
  refine ⟨isLocalRing_comap i hl', fun r hr => hSR _ ((apply_mem_map_iff i R r).2 hr), fun x hx => ?_⟩
  obtain ⟨c, hc, s, hs, hsu, hxe⟩ := hdiv (i x) hx
  obtain ⟨n1, hn1⟩ := (hB.mem_away hm hm0).1 hc
  obtain ⟨n2, hn2⟩ := (hB.mem_away hm hm0).1 hs
  have hcD : m ^ (n1 + n2) * c ∈ D := by
    rw [pow_add, mul_comm (m ^ n1), mul_assoc]; exact mul_mem (pow_mem hm _) hn1
  have hsD : m ^ (n1 + n2) * s ∈ D := by
    rw [pow_add, mul_assoc]; exact mul_mem (pow_mem hm _) hn2
  rw [hD, ← mem_adjoin_range_iff_mem_sup, Algebra.adjoin_range_eq_range_aeval] at hcD hsD
  obtain ⟨Q, hQ⟩ := (AlgHom.mem_range _).1 hcD
  obtain ⟨P, hP⟩ := (AlgHom.mem_range _).1 hsD
  have hs0 : s ≠ 0 := hsu.2.1
  have key : i x * MvPolynomial.aeval v P = MvPolynomial.aeval v Q := by
    rw [hP, hQ, hxe]; field_simp
  have hU : IsUnitIn R' (m ^ (n1 + n2) * s) := by
    refine ⟨mul_mem (pow_mem (hle (hDa hm)) _) hsu.1, mul_ne_zero (pow_ne_zero _ hm0) hs0, ?_⟩
    rw [mul_inv, ← inv_pow]; exact mul_mem (pow_mem hinv _) hsu.2.2
  obtain ⟨d, hd⟩ : ∃ d, IsUnitIn R' ((AddMonoidAlgebra.coeff P d : R.map i) : L) := by
    by_contra hall
    push Not at hall
    have := aeval_mem_nonUnitsIn hB hl' (R.map i) v hvR P fun d => ⟨hSR _ (AddMonoidAlgebra.coeff P d).2, hall d⟩
    rw [hP] at this
    exact this.2 hU
  have hce := mul_coeff_eq_of_mul_aeval_eq i (R.map i) hS v hv (i x) ⟨x, rfl⟩ P Q key d
  obtain ⟨b, hb, hbe⟩ := Subalgebra.mem_map.1 (AddMonoidAlgebra.coeff P d).2
  obtain ⟨a, ha, hae⟩ := Subalgebra.mem_map.1 (AddMonoidAlgebra.coeff Q d).2
  rw [← hbe, ← hae, ← map_mul] at hce
  rw [← hbe] at hd
  have hxb : x * b = a := i.toRingHom.injective hce
  have hb0 : b ≠ 0 := fun h => hd.2.1 (by rw [h, map_zero])
  exact ⟨a, ha, b, hb, (isUnitIn_comap_iff i R' b).2 hd, by rw [← hxb, mul_div_cancel_right₀ _ hb0]⟩

theorem exists_eq_div_of_mem_sup_adjoin (i : K →ₐ[k] L) (R : Subalgebra k K) (hR : IsFractionSubalgebra R) {ι : Type} (v : ι → L)
    (htop : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤) (z : L) :
    ∃ a ∈ (R.map i ⊔ Algebra.adjoin k (Set.range v)), ∃ b ∈ (R.map i ⊔ Algebra.adjoin k (Set.range v)),
      b ≠ 0 ∧ z = a / b := by
  obtain ⟨D, hD⟩ : ∃ D, D = R.map i ⊔ Algebra.adjoin k (Set.range v) := ⟨_, rfl⟩
  rw [← hD]
  let F : Subfield L := Subfield.closure (D : Set L)
  have hDF : ∀ y ∈ D, y ∈ F := fun y hy => Subfield.subset_closure hy
  have hSD : ∀ y ∈ R.map i, y ∈ D := fun y hy => by rw [hD]; exact (le_sup_left : R.map i ≤ _) hy
  have hk : ∀ c : k, algebraMap k L c ∈ F := fun c => hDF _ (Subalgebra.algebraMap_mem D c)
  have hle : IntermediateField.adjoin k (Set.range i ∪ Set.range v) ≤ F.toIntermediateField hk := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ (⟨f, rfl⟩ | ⟨a, rfl⟩)
    · obtain ⟨a, ha, b, hb, -, rfl⟩ := hR f
      show i (a / b) ∈ F
      rw [map_div₀]
      exact div_mem (hDF _ (hSD _ ((apply_mem_map_iff i R a).2 ha))) (hDF _ (hSD _ ((apply_mem_map_iff i R b).2 hb)))
    · exact hDF _ (by rw [hD]; exact apply_mem_sup_adjoin_range (R.map i) v a)
  have hz : z ∈ F := hle (by rw [htop]; exact IntermediateField.mem_top)
  obtain ⟨y, hy, w, hw, rfl⟩ := Subfield.mem_closure_iff.1 hz
  have hcl : Subring.closure (D : Set L) ≤ D.toSubring := Subring.closure_le.2 fun x hx => hx
  by_cases hw0 : w = 0
  · exact ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, by rw [hw0, div_zero, zero_div]⟩
  · exact ⟨y, hcl hy, w, hcl hw, hw0, rfl⟩

theorem adjoin_eq_localizationAway_of_inv_mem (i : K →ₐ[k] L) (R : Subalgebra k K) {ι : Type} [Fintype ι] (v : ι → L) (N : ι → ℕ) (g : K)
    (hg : g ∈ R) (hg0 : g ≠ 0) (hgi : g⁻¹ ∈ R) (hv0 : ∀ a, v a ≠ 0) :
    Algebra.adjoin k ((R.map i : Set L) ∪ Set.range v ∪ Set.range (fun a => i g ^ N a / v a)) =
      localizationAway (R.map i ⊔ Algebra.adjoin k (Set.range v)) (∏ a, v a) := by
  classical
  have hDa : (R.map i ⊔ Algebra.adjoin k (Set.range v)) ≤
      localizationAway (R.map i ⊔ Algebra.adjoin k (Set.range v)) (∏ a, v a) :=
    fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hmi : (∏ a, v a)⁻¹ ∈ localizationAway (R.map i ⊔ Algebra.adjoin k (Set.range v)) (∏ a, v a) :=
    Algebra.subset_adjoin (Or.inr rfl)
  have hvD : ∀ a, v a ∈ localizationAway (R.map i ⊔ Algebra.adjoin k (Set.range v)) (∏ a, v a) := fun a =>
    hDa (apply_mem_sup_adjoin_range (R.map i) v a)
  have hvinv : ∀ a, (v a)⁻¹ ∈ localizationAway (R.map i ⊔ Algebra.adjoin k (Set.range v)) (∏ a, v a) := by
    intro a
    have hP0 : (∏ b ∈ Finset.univ.erase a, v b) ≠ 0 := Finset.prod_ne_zero_iff.2 fun b _ => hv0 b
    have e : (v a)⁻¹ = (∏ a, v a)⁻¹ * ∏ b ∈ Finset.univ.erase a, v b := by
      rw [← Finset.mul_prod_erase Finset.univ v (Finset.mem_univ a), mul_inv, mul_assoc,
        inv_mul_cancel₀ hP0, mul_one]
    rw [e]
    exact mul_mem hmi (prod_mem fun b _ => hvD b)
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro x ((hx | ⟨a, rfl⟩) | ⟨a, rfl⟩)
    · exact hDa ((le_sup_left : R.map i ≤ _) hx)
    · exact hvD a
    · show i g ^ N a / v a ∈ _
      rw [div_eq_mul_inv]
      exact mul_mem (pow_mem (hDa ((le_sup_left : R.map i ≤ _) ((apply_mem_map_iff i R g).2 hg))) _) (hvinv a)
  · apply Algebra.adjoin_le
    rintro x (hx | hx)
    · refine (sup_le (fun y hy => Algebra.subset_adjoin (Or.inl (Or.inl hy))) (Algebra.adjoin_le ?_) :
        R.map i ⊔ Algebra.adjoin k (Set.range v) ≤ _) hx
      rintro _ ⟨a, rfl⟩
      exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨a, rfl⟩))
    · rw [Set.mem_singleton_iff] at hx
      rw [hx, ← Finset.prod_inv_distrib]
      refine prod_mem fun a _ => ?_
      have hig : i g ≠ 0 := (map_ne_zero i).2 hg0
      have e : (v a)⁻¹ = (i g ^ N a / v a) * (i g⁻¹) ^ N a := by
        rw [map_inv₀, inv_pow, div_eq_mul_inv, mul_comm (i g ^ N a), mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero _ hig), mul_one]
      have h1 : i g ^ N a / v a ∈ Algebra.adjoin k ((R.map i : Set L) ∪ Set.range v ∪
          Set.range (fun a => i g ^ N a / v a)) := Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩)
      have h2 : i g⁻¹ ∈ Algebra.adjoin k ((R.map i : Set L) ∪ Set.range v ∪
          Set.range (fun a => i g ^ N a / v a)) :=
        Algebra.subset_adjoin (Or.inl (Or.inl ((apply_mem_map_iff i R g⁻¹).2 hgi)))
      rw [e]
      exact mul_mem h1 (pow_mem h2 _)

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ExistsUniqueCenterOfMemMonomialCube

end AdjoinLocalizationAway

section CubeCenter

open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.ExistsUniqueCenterOfMemMonomialCube
universe u

variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem cubeCenter_of_subalgebraSpec_of_variety (hB : SubalgebraSpecProperties k) (hV : VarietyProperties k) : ExistsUniqueCenterOfMemMonomialCube k := by
  intro K K' _ _ _ _ i ι _ v N X π hQ hX hπ hP R' hR'
  obtain ⟨R, hRX, hdom, hspec⟩ := hR'
  have hspec' : R' ∈ spec (cubeChart i R π v N) := hspec
  have hl : BirationalSubalgebras.IsLocalSubalgebra R' := ((hB.spec_iff).1 hspec').1
  have hπR : π R ⊆ R := idealSheaf_subset hB hV hX hπ hRX
  refine ⟨R, hRX, hdom, hspec', fun R₁ h1 hd1 => eq_of_dominates_map hV i hX hRX h1 hl hdom hd1, isLocalRing_comap i hl,
    dominates_comap i hdom, fun J => pullbackIdeal_eq_spanIn_image_of_dominates hV i hX hRX hl hdom J, fun g hg => ?_, fun h1 => ?_⟩
  · have he := cubeChart_eq_cubeChartOfGenerator i R π v N g hg
    refine ⟨he, fun a => apply_mem_and_generator_mem_radicalIn_of_mem_spec hB i R v N g ?_ hQ.2.1 (he ▸ hspec') a⟩
    exact hπR (by rw [hg]; exact Submodule.subset_span (Set.mem_singleton g))
  · rw [pullbackIdeal_eq_spanIn_image_of_dominates hV i hX hRX hl hdom π] at h1
    obtain ⟨g, hg⟩ := hP R hRX
    have hgR : g ∈ R := hπR (by rw [hg]; exact Submodule.subset_span (Set.mem_singleton g))
    have hsub : spanIn R' (i '' π R) ⊆ spanIn R' {i g} := by
      unfold spanIn
      rw [SetLike.coe_subset_coe, Submodule.span_le]
      rintro _ ⟨f, hf, rfl⟩
      rw [hg] at hf
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hf
      refine Submodule.mem_span_singleton.2 ⟨⟨i r, hdom.1 ((apply_mem_map_iff i R r).2 r.2)⟩, ?_⟩
      change (i r : K') * i g = i (r • g)
      rw [Subalgebra.smul_def, smul_eq_mul, map_mul]
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (hsub h1)
    rw [Subalgebra.smul_def, smul_eq_mul] at hc
    have hig0 : i g ≠ 0 := right_ne_zero_of_mul_eq_one hc
    have huR' : IsUnitIn R' (i g) :=
      ⟨hdom.1 ((apply_mem_map_iff i R g).2 hgR), hig0, by rw [← eq_inv_of_mul_eq_one_left hc]; exact c.2⟩
    have huR : IsUnitIn R g := by
      by_contra hn
      exact ((dominates_comap i hdom).2 ⟨hgR, hn⟩).2 ((isUnitIn_comap_iff i R' g).2 huR')
    obtain ⟨-, hg0, hgi⟩ := huR
    refine ⟨by rw [hg]; exact Submodule.mem_span_singleton.2 ⟨⟨g⁻¹, hgi⟩, by
      rw [Subalgebra.smul_def, smul_eq_mul]; exact inv_mul_cancel₀ hg0⟩, ?_⟩
    have hptR : IsPoint R := by
      obtain ⟨A, hA, hRA, -⟩ := hV.pt hX hRX
      exact ⟨A, hA, hRA⟩
    have hpt := hB.pt hptR
    haveI : IsIntegrallyClosed R := hpt.2.2.2.2.2.1
    haveI : IsIntegrallyClosed (R.map i) :=
      IsIntegrallyClosed.of_equiv (Subalgebra.equivMapOfInjective R i i.toRingHom.injective).toRingEquiv
    have hS : ∀ x ∈ R.map i, x ∈ i.fieldRange := by
      rintro _ ⟨b, -, rfl⟩; exact ⟨b, rfl⟩
    haveI : IsIntegrallyClosed (R.map i ⊔ Algebra.adjoin k (Set.range v) : Subalgebra k K') :=
      isIntegrallyClosed_sup_adjoin_of_algebraicIndependent (R.map i) v (algebraicIndependent_of_le_fieldRange i (R.map i) hS v hQ.2.1)
    have hv0 : ∀ a, v a ≠ 0 := fun a => hQ.2.1.ne_zero a
    have hm : (∏ a, v a) ∈ (R.map i ⊔ Algebra.adjoin k (Set.range v) : Subalgebra k K') :=
      prod_mem fun a _ => apply_mem_sup_adjoin_range (R.map i) v a
    have hm0 : (∏ a, v a) ≠ 0 := Finset.prod_ne_zero_iff.2 fun a _ => hv0 a
    haveI := isIntegrallyClosed_localizationAway hB (R.map i ⊔ Algebra.adjoin k (Set.range v)) hm hm0
    have hDa : (R.map i ⊔ Algebra.adjoin k (Set.range v)) ≤
        localizationAway (R.map i ⊔ Algebra.adjoin k (Set.range v)) (∏ a, v a) :=
      fun x hx => Algebra.subset_adjoin (Or.inl hx)
    have hfr : ∀ z : K', ∃ a ∈ localizationAway (R.map i ⊔ Algebra.adjoin k (Set.range v)) (∏ a, v a),
        ∃ b ∈ localizationAway (R.map i ⊔ Algebra.adjoin k (Set.range v)) (∏ a, v a), b ≠ 0 ∧ z = a / b := fun z => by
      obtain ⟨a, ha, b, hb, hb0, hz⟩ := exists_eq_div_of_mem_sup_adjoin i R hpt.2.2.1 v hQ.2.2 z
      exact ⟨a, hDa ha, b, hDa hb, hb0, hz⟩
    have hch : cubeChartOfGenerator i R g v N = localizationAway (R.map i ⊔ Algebra.adjoin k (Set.range v)) (∏ a, v a) := by
      unfold cubeChartOfGenerator
      rw [adjoin_eq_localizationAway_of_inv_mem i R v N g hgR hg0 hgi hv0]
      exact normalization_eq_self_of_forall_isIntegral_mem _ (mem_of_isIntegral_of_forall_eq_div _ hfr)
    have hs2 : R' ∈ spec (localizationAway (R.map i ⊔ Algebra.adjoin k (Set.range v)) (∏ a, v a)) := by
      rw [← hch, ← cubeChart_eq_cubeChartOfGenerator i R π v N g hg]; exact hspec'
    exact comap_mem_spec_of_mem_spec_localizationAway hB i R v hQ.2.1 hs2

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies

end CubeCenter
