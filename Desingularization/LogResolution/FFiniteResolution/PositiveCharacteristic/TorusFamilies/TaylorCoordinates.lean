module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.ChainsAndGaussPoints

@[expose] public section

section ScaledUnitSubgroup

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TaylorSubstitutionOfLogSubmersive
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}

theorem hasCoeffsIn_one (R : Subalgebra k K) : HasCoeffsIn (R : Set K) (1 : MvPowerSeries σ K) := by
  classical
  intro d
  rw [coeff_one]
  split_ifs
  · exact R.one_mem
  · exact R.zero_mem

theorem hasCoeffsIn_C (R : Subalgebra k K) {x : K} (hx : x ∈ R) : HasCoeffsIn (R : Set K) (C x : MvPowerSeries σ K) := by
  classical
  intro d
  rw [coeff_C]
  split_ifs
  · exact hx
  · exact R.zero_mem

theorem hasCoeffsIn_mul (R : Subalgebra k K) {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (R : Set K) F)
    (hG : HasCoeffsIn (R : Set K) G) : HasCoeffsIn (R : Set K) (F * G) := by
  classical
  intro d
  rw [coeff_mul]
  exact R.sum_mem fun p _ => R.mul_mem (hF _) (hG _)

theorem hasCoeffsIn_sub (R : Subalgebra k K) {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (R : Set K) F)
    (hG : HasCoeffsIn (R : Set K) G) : HasCoeffsIn (R : Set K) (F - G) := by
  intro d
  rw [map_sub]
  exact R.sub_mem (hF _) (hG _)

theorem spanIn_self (R : Subalgebra k K) : spanIn R (R : Set K) = R := by
  apply Set.Subset.antisymm
  · intro x hx
    let S : Submodule R K :=
      { carrier := (R : Set K)
        add_mem' := fun ha hb => R.add_mem ha hb
        zero_mem' := R.zero_mem
        smul_mem' := fun r x hx => by
          rw [Algebra.smul_def]
          exact R.mul_mem r.2 hx }
    have : Submodule.span R (R : Set K) ≤ S := Submodule.span_le.mpr fun y hy => hy
    exact this hx
  · intro x hx
    exact Submodule.subset_span hx

def oneUnitsWithCoeffsIn (R : Subalgebra k K) : Subgroup (MvPowerSeries σ K)ˣ where
  carrier := {U | HasCoeffsIn (R : Set K) (U : MvPowerSeries σ K) ∧ HasCoeffsIn (R : Set K) ((U⁻¹ : (MvPowerSeries σ K)ˣ) : MvPowerSeries σ K) ∧
    constantCoeff (U : MvPowerSeries σ K) = 1}
  one_mem' := ⟨hasCoeffsIn_one R, by simpa using hasCoeffsIn_one R, by simp⟩
  mul_mem' := by
    rintro U V ⟨h1, h2, h3⟩ ⟨h1', h2', h3'⟩
    refine ⟨?_, ?_, ?_⟩
    · simpa using hasCoeffsIn_mul R h1 h1'
    · simpa [mul_inv_rev] using hasCoeffsIn_mul R h2' h2
    · simp [h3, h3']
  inv_mem' := by
    rintro U ⟨h1, h2, h3⟩
    refine ⟨h2, by simpa using h1, ?_⟩
    have := congrArg (fun F => constantCoeff F) U.inv_mul
    simp only [map_mul, map_one, h3, mul_one] at this
    exact this

theorem hasCoeffsIn_X (R : Subalgebra k K) (j : σ) : HasCoeffsIn (R : Set K) (X j : MvPowerSeries σ K) := by
  classical
  intro d
  rw [coeff_X]
  split_ifs
  · exact R.one_mem
  · exact R.zero_mem

theorem hasCoeffsIn_add (R : Subalgebra k K) {F G : MvPowerSeries σ K} (hF : HasCoeffsIn (R : Set K) F)
    (hG : HasCoeffsIn (R : Set K) G) : HasCoeffsIn (R : Set K) (F + G) := by
  intro d
  rw [map_add]
  exact R.add_mem (hF _) (hG _)

def scaledUnitSubgroup (τ : PowerSeriesHom k K σ) (R : Subalgebra k K) : Subgroup Kˣ where
  carrier := {x | ∃ U ∈ oneUnitsWithCoeffsIn (σ := σ) R, τ (x : K) = C (x : K) * (U : MvPowerSeries σ K)}
  one_mem' := ⟨1, (oneUnitsWithCoeffsIn R).one_mem, by simp⟩
  mul_mem' := by
    rintro x y ⟨U, hU, hx⟩ ⟨V, hV, hy⟩
    refine ⟨U * V, (oneUnitsWithCoeffsIn R).mul_mem hU hV, ?_⟩
    simp only [Units.val_mul, map_mul, hx, hy]
    ring
  inv_mem' := by
    rintro x ⟨U, hU, hx⟩
    refine ⟨U⁻¹, (oneUnitsWithCoeffsIn R).inv_mem hU, ?_⟩
    have h1 : τ ((x⁻¹ : Kˣ) : K) * τ (x : K) = 1 := by rw [← map_mul, Units.inv_mul, map_one]
    have h2 : (C (x : K) : MvPowerSeries σ K) * C ((x⁻¹ : Kˣ) : K) = 1 := by rw [← map_mul, Units.mul_inv, map_one]
    have h3 : (U : MvPowerSeries σ K) * ((U⁻¹ : (MvPowerSeries σ K)ˣ) : MvPowerSeries σ K) = 1 := U.mul_inv
    calc τ ((x⁻¹ : Kˣ) : K) = τ ((x⁻¹ : Kˣ) : K) * ((C (x : K) * C ((x⁻¹ : Kˣ) : K)) *
          ((U : MvPowerSeries σ K) * ((U⁻¹ : (MvPowerSeries σ K)ˣ) : MvPowerSeries σ K))) := by rw [h2, h3]; simp
      _ = (τ ((x⁻¹ : Kˣ) : K) * τ (x : K)) * (C ((x⁻¹ : Kˣ) : K) *
          ((U⁻¹ : (MvPowerSeries σ K)ˣ) : MvPowerSeries σ K)) := by rw [hx]; ring
      _ = _ := by rw [h1, one_mul]

theorem isUnitMultiple_of_mem_scaledUnitSubgroup {τ : PowerSeriesHom k K σ} {R : Subalgebra k K} {x : Kˣ} (h : x ∈ scaledUnitSubgroup τ R) : IsUnitMultiple (R : Set K) τ (x : K) := by
  obtain ⟨U, ⟨h1, -, h3⟩, hx⟩ := h
  exact ⟨U, h1, h3, hx⟩

theorem mem_scaledUnitSubgroup_of_isUnitMultiple (hA : PowerSeriesMapProperties k) {τ : PowerSeriesHom k K σ} {R : Subalgebra k K} {x : Kˣ} (h : IsUnitMultiple (R : Set K) τ (x : K)) :
    x ∈ scaledUnitSubgroup τ R := by
  obtain ⟨u, hu, hu1, hx⟩ := h
  have hU : IsUnitIn R (constantCoeff u) := by
    rw [hu1]; exact ⟨R.one_mem, one_ne_zero, by simpa using R.one_mem⟩
  obtain ⟨hi, hmi⟩ := hA.coefIn_inv hu hU
  refine ⟨⟨u, u⁻¹, hmi, by rw [mul_comm]; exact hmi⟩, ⟨hu, hi, hu1⟩, hx⟩

theorem prod_zpow_mem {r : ℕ} (e : Fin r → Kˣ) (H : Subgroup Kˣ) (h : ∀ i, e i ∈ H) (a : Fin r → ℤ) :
    (∏ i, e i ^ a i) ∈ H :=
  H.prod_mem fun i _ => H.zpow_mem (h i) _

theorem exists_sub_eq_of_closure_eq_top {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (hQ : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤)
    (z : Fin r → ℤ) : ∃ a ∈ Q, ∃ b ∈ Q, z = a - b := by
  let H : AddSubgroup (Fin r → ℤ) :=
    { carrier := {z | ∃ a ∈ Q, ∃ b ∈ Q, z = a - b}
      add_mem' := by
        rintro _ _ ⟨a, ha, b, hb, rfl⟩ ⟨a', ha', b', hb', rfl⟩
        exact ⟨a + a', Q.add_mem ha ha', b + b', Q.add_mem hb hb', by abel⟩
      zero_mem' := ⟨0, Q.zero_mem, 0, Q.zero_mem, by simp⟩
      neg_mem' := by
        rintro _ ⟨a, ha, b, hb, rfl⟩
        exact ⟨b, hb, a, ha, by abel⟩ }
  have hle : AddSubgroup.closure (Q : Set (Fin r → ℤ)) ≤ H :=
    (AddSubgroup.closure_le H).mpr fun a ha => ⟨a, ha, 0, Q.zero_mem, by simp⟩
  rw [hQ] at hle
  exact hle (AddSubgroup.mem_top z)

theorem mem_of_forall_prod_zpow_mem {r : ℕ} (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ))
    (hQ : AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤) (H : Subgroup Kˣ)
    (h : ∀ a ∈ Q, (∏ i, e i ^ a i) ∈ H) (i : Fin r) : e i ∈ H := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ := exists_sub_eq_of_closure_eq_top Q hQ (Pi.single i 1)
  have h1 : (∏ j, e j ^ (Pi.single i (1 : ℤ) : Fin r → ℤ) j) = e i := by
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hj; simp [Pi.single_apply, hj]
    · simp
  have h2 : (∏ j, e j ^ (a - b) j) = (∏ j, e j ^ a j) * (∏ j, e j ^ b j)⁻¹ := by
    simp [Pi.sub_apply, zpow_sub, Finset.prod_mul_distrib, Finset.prod_inv_distrib, div_eq_mul_inv]
  rw [← h1, hab, h2]
  exact H.mul_mem (h a ha) (H.inv_mem (h b hb))

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TaylorSubstitutionOfLogSubmersive

end ScaledUnitSubgroup

section LogTaylorTranslationUnits

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TaylorSubstitutionOfLogSubmersive
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}

theorem baseUnits_mem_scaledUnitSubgroup (hA : PowerSeriesMapProperties k) (hK : PreservationProperties k) (hMonomialsMemMono : MonomialsMemMono k) {π : IdealSheaf k K} {R : Subalgebra k K}
    (c : LogCoordinates R (π R)) (τ : PowerSeriesHom k K σ) (hPt : IsPoint R) (hπR : π R ⊆ R) (hne : ∃ f ∈ π R, f ≠ 0)
    (hm : IsConstantCoeffSection τ) (hk : Preserves τ R) (hπ : ∀ f ∈ π R, HasCoeffsIn (radicalIn R (π R)) (τ f)) (i : Fin c.r) :
    c.e i ∈ scaledUnitSubgroup τ R := by
  apply mem_of_forall_prod_zpow_mem c.e c.Q c.gen
  intro a ha
  obtain ⟨⟨h1, h2, h3⟩, -⟩ := hMonomialsMemMono K π R hPt hπR c a ha
  exact mem_scaledUnitSubgroup_of_isUnitMultiple hA (hK.kmono τ hm hPt hk hπR hne hπ h1 h2 h3)

theorem baseUnits_mem_scaledUnitSubgroup_of_isLogTaylorTranslation (hA : PowerSeriesMapProperties k) {πR : Set K} {R : Subalgebra k K} (c : LogCoordinates R πR)
    (τ₀ : PowerSeriesHom k K (Fin c.r ⊕ Fin c.c ⊕ Fin c.d)) (hT : IsLogTaylorTranslation c 1 τ₀) (i : Fin c.r) :
    c.e i ∈ scaledUnitSubgroup τ₀ R := by
  apply mem_scaledUnitSubgroup_of_isUnitMultiple hA
  refine ⟨1 + C 1 * X (Sum.inl i),
    hasCoeffsIn_add R (hasCoeffsIn_one R) (hasCoeffsIn_mul R (hasCoeffsIn_C R R.one_mem) (hasCoeffsIn_X R _)),
    by simp, hT.1 i⟩

theorem preserves_of_isLogTaylorTranslation (hTP : TaylorMapExistsUniqueAtPoint k) {π : IdealSheaf k K} {R : Subalgebra k K} (hPt : IsPoint R)
    (c : LogCoordinates R (π R))
    (τ₀ : PowerSeriesHom k K (Fin c.r ⊕ Fin c.c ⊕ Fin c.d)) (hm₀ : IsConstantCoeffSection τ₀) (hT : IsLogTaylorTranslation c 1 τ₀) :
    Preserves τ₀ R := by
  obtain ⟨τ₁, hm₁, hT₁, hk₁⟩ := (hTP K π R hPt c).1 1
  have he : τ₀ = τ₁ := (hTP K π R hPt c).2 τ₀ τ₁ hm₀ hm₁
    (fun i => (hT.1 i).trans (hT₁.1 i).symm)
    (fun i => (hT.2.1 i).trans (hT₁.2.1 i).symm)
    (fun i => (hT.2.2 i).trans (hT₁.2.2 i).symm)
  rw [he]
  exact hk₁ R.one_mem

theorem hasCoeffsIn_radicalIn_of_isLogTaylorTranslation (hA : PowerSeriesMapProperties k) (hK : PreservationProperties k) (hMonomialsMemMono : MonomialsMemMono k) (hTP : TaylorMapExistsUniqueAtPoint k) {π : IdealSheaf k K}
    {R : Subalgebra k K} (hPt : IsPoint R) (hπR : π R ⊆ R) (c : LogCoordinates R (π R))
    (τ₀ : PowerSeriesHom k K (Fin c.r ⊕ Fin c.c ⊕ Fin c.d)) (hm₀ : IsConstantCoeffSection τ₀) (hT : IsLogTaylorTranslation c 1 τ₀) :
    ∀ f ∈ π R, HasCoeffsIn (radicalIn R (π R)) (τ₀ f) := by
  have hk := preserves_of_isLogTaylorTranslation hTP hPt c τ₀ hm₀ hT
  obtain ⟨a₀, ha₀, -, hrad⟩ := c.bdry
  set x₀ : Kˣ := ∏ i, c.e i ^ a₀ i with hx₀
  have hm0R : (x₀ : K) ∈ R := (hMonomialsMemMono K π R hPt hπR c a₀ ha₀).1.1
  obtain ⟨U, ⟨hU1, -, -⟩, hU⟩ := prod_zpow_mem c.e (scaledUnitSubgroup τ₀ R) (baseUnits_mem_scaledUnitSubgroup_of_isLogTaylorTranslation hA c τ₀ hT) a₀
  have hc : ∀ f ∈ ({(x₀ : K)} : Set K), HasCoeffsIn (radicalIn R {(x₀ : K)}) (τ₀ f) := by
    intro f hf d
    rw [Set.mem_singleton_iff] at hf
    subst hf
    rw [← hx₀] at hU
    rw [hU, coeff_C_mul]
    refine ⟨R.mul_mem hm0R (hU1 d), 1, ?_⟩
    rw [pow_one]
    show _ ∈ Submodule.span R _
    rw [Submodule.mem_span_singleton]
    exact ⟨⟨_, hU1 d⟩, by rw [Algebra.smul_def, mul_comm]; rfl⟩
  have hkr := hK.krad τ₀ hk (Set.singleton_subset_iff.mpr hm0R) hc
  intro f hf
  have hfr : f ∈ radicalIn R (π R) := ⟨hπR hf, 1, by rw [pow_one]; exact Submodule.subset_span hf⟩
  rw [hrad] at hfr ⊢
  exact hkr f hfr

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TaylorSubstitutionOfLogSubmersive

end LogTaylorTranslationUnits

section TaylorCoordinates

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TaylorSubstitutionOfLogSubmersive
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}

noncomputable def coordinates {R : Subalgebra k K} {πR : Set K} (c : LogCoordinates R πR) : Fin c.r ⊕ Fin c.c ⊕ Fin c.d → K :=
  Sum.elim (fun i => (c.e i : K)) (Sum.elim c.y c.W)

def isMonomialCoordinate {R : Subalgebra k K} {πR : Set K} (c : LogCoordinates R πR) : Fin c.r ⊕ Fin c.c ⊕ Fin c.d → Bool :=
  Sum.elim (fun _ => true) (fun _ => false)

noncomputable def substitution {R : Subalgebra k K} {πR : Set K} (c : LogCoordinates R πR) (τ : PowerSeriesHom k K σ) :
    Fin c.r ⊕ Fin c.c ⊕ Fin c.d → MvPowerSeries σ K :=
  Sum.elim (fun i => C ((c.e i : K)⁻¹) * τ (c.e i) - 1)
    (Sum.elim (fun i => τ (c.y i) - C (c.y i)) (fun i => τ (c.W i) - C (c.W i)))

theorem y_mem {R : Subalgebra k K} {πR : Set K} (c : LogCoordinates R πR) (i : Fin c.c) : c.y i ∈ R := by
  have h : c.y i ∈ nonUnitsIn R := by
    rw [c.maxl]
    exact Submodule.subset_span (Or.inr ⟨i, rfl⟩)
  exact h.1

theorem residueBasisLift_mem {R : Subalgebra k K} {πR : Set K} (c : LogCoordinates R πR) (i : Fin c.d) : c.W i ∈ R :=
  c.res.1 i

theorem coordinates_separablyGenerate (hSep : LogCoordIsPBasis k) {π : IdealSheaf k K} {R : Subalgebra k K} (hPt : IsPoint R) (c : LogCoordinates R (π R)) :
    GeneratesOverPthPowers k (Sum.elim (coordinates c) (fun e : Empty => e.elim)) := by
  have h := (hSep K π R hPt c).2
  have hr : Set.range (Sum.elim (coordinates c) (fun e : Empty => e.elim)) = Set.range (coordinates c) := by
    rw [Set.Sum.elim_range, Set.range_eq_empty (fun e : Empty => e.elim), Set.union_empty]
  refine ⟨c.dim.1, fun _ _ => Algebra.mem_top, fun f _ => ?_⟩
  rw [hr]
  obtain ⟨a, ha, -⟩ := h f
  rw [ha]
  refine sum_mem fun I _ => ?_
  refine mul_mem (prod_mem fun i _ => ?_) ?_
  · apply pow_mem
    apply Subring.subset_closure
    exact Or.inr ⟨i, rfl⟩
  · apply Subring.subset_closure
    exact Or.inl ⟨a I, Algebra.mem_top, rfl⟩

theorem shiftsCoordinates_of_isLogTaylor {R : Subalgebra k K} {πR : Set K} (c : LogCoordinates R πR)
    (τ₀ : PowerSeriesHom k K (Fin c.r ⊕ Fin c.c ⊕ Fin c.d)) (hT : IsLogTaylorTranslation c 1 τ₀) : Translates τ₀ (coordinates c) (isMonomialCoordinate c) X 1 := by
  rintro (i | i | i)
  · simpa [coordinates, isMonomialCoordinate] using hT.1 i
  · simpa [coordinates, isMonomialCoordinate] using hT.2.1 i
  · simpa [coordinates, isMonomialCoordinate] using hT.2.2 i

theorem noConstantCoeff_coordinateIncrement (hA : PowerSeriesMapProperties k) (hK : PreservationProperties k) (hMonomialsMemMono : MonomialsMemMono k) {π : IdealSheaf k K} {R : Subalgebra k K}
    (c : LogCoordinates R (π R)) (τ : PowerSeriesHom k K σ) (hPt : IsPoint R) (hπR : π R ⊆ R) (hne : ∃ f ∈ π R, f ≠ 0)
    (hm : IsConstantCoeffSection τ) (hk : Preserves τ R) (hπ : ∀ f ∈ π R, HasCoeffsIn (radicalIn R (π R)) (τ f)) : HasZeroConstantCoeffIn R (substitution c τ) := by
  rintro (i | i | i)
  · obtain ⟨U, ⟨hU1, -, hU3⟩, hU⟩ := baseUnits_mem_scaledUnitSubgroup hA hK hMonomialsMemMono c τ hPt hπR hne hm hk hπ i
    have he : C ((c.e i : K)⁻¹) * τ (c.e i) = (U : MvPowerSeries σ K) := by
      rw [hU, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (Units.ne_zero _), map_one, one_mul]
    simp only [substitution, Sum.elim_inl]
    rw [he]
    exact ⟨hasCoeffsIn_sub R hU1 (hasCoeffsIn_one R), by simp [hU3]⟩
  · simp only [substitution, Sum.elim_inr, Sum.elim_inl]
    exact ⟨hasCoeffsIn_sub R (hk _ (y_mem c i)) (hasCoeffsIn_C R (y_mem c i)), by simp [hm (c.y i)]⟩
  · simp only [substitution, Sum.elim_inr]
    exact ⟨hasCoeffsIn_sub R (hk _ (residueBasisLift_mem c i)) (hasCoeffsIn_C R (residueBasisLift_mem c i)), by simp [hm (c.W i)]⟩

theorem apply_coordinates_eq {R : Subalgebra k K} {πR : Set K} (c : LogCoordinates R πR) (τ : PowerSeriesHom k K σ) (i) :
    τ (coordinates c i) = if isMonomialCoordinate c i then C (coordinates c i) * (1 + C 1 * substitution c τ i) else C (coordinates c i) + C 1 * substitution c τ i := by
  rcases i with i | i | i
  · simp only [coordinates, isMonomialCoordinate, substitution, Sum.elim_inl, if_true, map_one, one_mul, add_sub_cancel]
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ (Units.ne_zero _), map_one, one_mul]
  · simp [coordinates, isMonomialCoordinate, substitution]
  · simp [coordinates, isMonomialCoordinate, substitution]

theorem apply_eq_subst_coordinateIncrement (hA : PowerSeriesMapProperties k) (hB : PowerSeriesHomExtensionLaws k) (hK : PreservationProperties k) (hMonomialsMemMono : MonomialsMemMono k) (hSep : LogCoordIsPBasis k)
    {π : IdealSheaf k K} {R : Subalgebra k K} (c : LogCoordinates R (π R)) (τ₀ : PowerSeriesHom k K (Fin c.r ⊕ Fin c.c ⊕ Fin c.d))
    (hm₀ : IsConstantCoeffSection τ₀) (hT : IsLogTaylorTranslation c 1 τ₀) (τ : PowerSeriesHom k K σ) (hPt : IsPoint R) (hπR : π R ⊆ R)
    (hne : ∃ f ∈ π R, f ≠ 0) (hm : IsConstantCoeffSection τ) (hk : Preserves τ R) (hπ : ∀ f ∈ π R, HasCoeffsIn (radicalIn R (π R)) (τ f)) :
    ∀ f, τ f = subst (substitution c τ) (τ₀ f) :=
  hB.fac τ₀ τ (coordinates c) (isMonomialCoordinate c) (fun e : Empty => e.elim) 1 (substitution c τ) hm₀ hm (coordinates_separablyGenerate hSep hPt c)
    (shiftsCoordinates_of_isLogTaylor c τ₀ hT) (fun b => b.elim) (fun i => (noConstantCoeff_coordinateIncrement hA hK hMonomialsMemMono c τ hPt hπR hne hm hk hπ i).2)
    (apply_coordinates_eq c τ)

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.TaylorSubstitutionOfLogSubmersive

end TaylorCoordinates
