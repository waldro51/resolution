module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.RestrictionWords
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.RenameEquivAppend
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.BallLocalization

@[expose] public section

section CongruenceModNonUnits

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CongruenceModNonUnits
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

section
variable (hb : BirationalSubalgebras.SubalgebraSpecProperties k) {z : Subalgebra k K} (hz : BirationalSubalgebras.IsLocalSubalgebra z)
include hb hz

theorem mem_span_nonUnitsIn_iff {x : K} : x ∈ Submodule.span z (nonUnitsIn z) ↔ x ∈ nonUnitsIn z := by
  have h := hb.nonU_add hz
  constructor
  · intro hx
    rw [← h]
    exact hx
  · intro hx
    exact Submodule.subset_span hx

theorem add_mem_nonUnitsIn {x y : K} (hx : x ∈ nonUnitsIn z) (hy : y ∈ nonUnitsIn z) : x + y ∈ nonUnitsIn z :=
  (mem_span_nonUnitsIn_iff hb hz).1
    (Submodule.add_mem _ ((mem_span_nonUnitsIn_iff hb hz).2 hx) ((mem_span_nonUnitsIn_iff hb hz).2 hy))

theorem sub_mem_nonUnitsIn {x y : K} (hx : x ∈ nonUnitsIn z) (hy : y ∈ nonUnitsIn z) : x - y ∈ nonUnitsIn z :=
  (mem_span_nonUnitsIn_iff hb hz).1
    (Submodule.sub_mem _ ((mem_span_nonUnitsIn_iff hb hz).2 hx) ((mem_span_nonUnitsIn_iff hb hz).2 hy))

theorem mul_mem_nonUnitsIn {a x : K} (ha : a ∈ z) (hx : x ∈ nonUnitsIn z) : a * x ∈ nonUnitsIn z := by
  have := Submodule.smul_mem (Submodule.span z (nonUnitsIn z)) (⟨a, ha⟩ : z)
    ((mem_span_nonUnitsIn_iff hb hz).2 hx)
  exact (mem_span_nonUnitsIn_iff hb hz).1 (by simpa [Subalgebra.smul_def] using this)

theorem sum_mem_nonUnitsIn {ι : Type*} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, f i ∈ nonUnitsIn z) :
    ∑ i ∈ s, f i ∈ nonUnitsIn z :=
  (mem_span_nonUnitsIn_iff hb hz).1 (Submodule.sum_mem _ fun i hi => (mem_span_nonUnitsIn_iff hb hz).2 (h i hi))

theorem isUnitIn_add_of_mem_nonUnitsIn {a x : K} (ha : IsUnitIn z a) (hx : x ∈ nonUnitsIn z) : IsUnitIn z (a + x) := by
  by_contra hn
  have hmem : a + x ∈ nonUnitsIn z := ⟨z.add_mem ha.1 hx.1, hn⟩
  have : a + x - x ∈ nonUnitsIn z := sub_mem_nonUnitsIn hb hz hmem hx
  simp at this
  exact this.2 ha
end

def IsCongrModNonUnits {σ : Type} (z : Subalgebra k K) (F F' : MvPowerSeries σ K) : Prop :=
  HasCoeffsIn z F ∧ HasCoeffsIn z F' ∧ ∀ d, coeff d (F' - F) ∈ nonUnitsIn z

section
variable {σ : Type} (hb : BirationalSubalgebras.SubalgebraSpecProperties k) {z : Subalgebra k K} (hz : BirationalSubalgebras.IsLocalSubalgebra z)
include hb hz

theorem hasCoeffsIn_mul {F G : MvPowerSeries σ K} (hF : HasCoeffsIn z F) (hG : HasCoeffsIn z G) :
    HasCoeffsIn z (F * G) := by
  classical
  intro d
  rw [coeff_mul]
  exact z.sum_mem fun p _ => z.mul_mem (hF _) (hG _)

theorem coeff_mul_mem_nonUnitsIn {F G : MvPowerSeries σ K} (hF : HasCoeffsIn z F) (hG : ∀ d, coeff d G ∈ nonUnitsIn z) :
    ∀ d, coeff d (F * G) ∈ nonUnitsIn z := by
  classical
  intro d
  rw [coeff_mul]
  exact sum_mem_nonUnitsIn hb hz _ _ fun p _ => mul_mem_nonUnitsIn hb hz (hF _) (hG _)

theorem isCongrModNonUnits_refl {F : MvPowerSeries σ K} (hF : HasCoeffsIn z F) : IsCongrModNonUnits z F F :=
  ⟨hF, hF, fun d => by
    simp only [sub_self, map_zero]
    exact ⟨z.zero_mem, fun h => h.2.1 rfl⟩⟩

theorem isCongrModNonUnits_mul {F F' G G' : MvPowerSeries σ K} (hF : IsCongrModNonUnits z F F') (hG : IsCongrModNonUnits z G G') :
    IsCongrModNonUnits z (F * G) (F' * G') := by
  classical
  refine ⟨hasCoeffsIn_mul hb hz hF.1 hG.1, hasCoeffsIn_mul hb hz hF.2.1 hG.2.1, fun d => ?_⟩
  have : F' * G' - F * G = F' * (G' - G) + G * (F' - F) := by ring
  rw [this, map_add]
  exact add_mem_nonUnitsIn hb hz (coeff_mul_mem_nonUnitsIn hb hz hF.2.1 hG.2.2 d) (coeff_mul_mem_nonUnitsIn hb hz hG.1 hF.2.2 d)

theorem isCongrModNonUnits_add {F F' G G' : MvPowerSeries σ K} (hF : IsCongrModNonUnits z F F') (hG : IsCongrModNonUnits z G G') :
    IsCongrModNonUnits z (F + G) (F' + G') := by
  refine ⟨fun d => by rw [map_add]; exact z.add_mem (hF.1 d) (hG.1 d),
    fun d => by rw [map_add]; exact z.add_mem (hF.2.1 d) (hG.2.1 d), fun d => ?_⟩
  have : F' + G' - (F + G) = (F' - F) + (G' - G) := by ring
  rw [this, map_add]
  exact add_mem_nonUnitsIn hb hz (hF.2.2 d) (hG.2.2 d)

theorem isCongrModNonUnits_pow {F F' : MvPowerSeries σ K} (hF : IsCongrModNonUnits z F F') (n : ℕ) :
    IsCongrModNonUnits z (F ^ n) (F' ^ n) := by
  classical
  induction n with
  | zero =>
    simp only [pow_zero]
    exact isCongrModNonUnits_refl hb hz fun d => by
      rw [coeff_one]
      split_ifs
      · exact z.one_mem
      · exact z.zero_mem
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact isCongrModNonUnits_mul hb hz ih hF

theorem isCongrModNonUnits_prod {ι : Type*} (s : Finset ι) (F F' : ι → MvPowerSeries σ K)
    (h : ∀ i ∈ s, IsCongrModNonUnits z (F i) (F' i)) :
    IsCongrModNonUnits z (∏ i ∈ s, F i) (∏ i ∈ s, F' i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact isCongrModNonUnits_refl hb hz fun d => by
      rw [coeff_one]
      split_ifs
      · exact z.one_mem
      · exact z.zero_mem
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact isCongrModNonUnits_mul hb hz (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem isCongrModNonUnits_sum {ι : Type*} (s : Finset ι) (F F' : ι → MvPowerSeries σ K)
    (h : ∀ i ∈ s, IsCongrModNonUnits z (F i) (F' i)) :
    IsCongrModNonUnits z (∑ i ∈ s, F i) (∑ i ∈ s, F' i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact isCongrModNonUnits_refl hb hz fun d => by
      simp only [map_zero]
      exact z.zero_mem
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact isCongrModNonUnits_add hb hz (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem hasCoeffsIn_C {c : K} (hc : c ∈ z) : HasCoeffsIn z (C c : MvPowerSeries σ K) := by
  classical
  intro d
  rw [coeff_C]
  split_ifs
  · exact hc
  · exact z.zero_mem

theorem hasUnitCoeff_of_isCongrModNonUnits {F F' : MvPowerSeries σ K} (h : IsCongrModNonUnits z F F') (hU : HasUnitCoeff z F) :
    HasUnitCoeff z F' := by
  obtain ⟨d, hd⟩ := hU
  refine ⟨d, ?_⟩
  have : coeff d F' = coeff d F + coeff d (F' - F) := by rw [map_sub]; ring
  rw [this]
  exact isUnitIn_add_of_mem_nonUnitsIn hb hz hd (h.2.2 d)

theorem isCongrModNonUnits_homogenizedSum {ρ : ℕ} (q : MvPolynomial (Fin ρ) K) (hq : ∀ α, q.coeff α ∈ z) (D : ℕ)
    (F G F' G' : Fin ρ → MvPowerSeries σ K) (hF : ∀ i, IsCongrModNonUnits z (F i) (F' i))
    (hG : ∀ i, IsCongrModNonUnits z (G i) (G' i)) :
    IsCongrModNonUnits z (homogenizedSum q D F G) (homogenizedSum q D F' G') := by
  unfold homogenizedSum
  refine isCongrModNonUnits_sum hb hz _ _ _ fun α _ =>
    isCongrModNonUnits_mul hb hz (isCongrModNonUnits_refl hb hz (hasCoeffsIn_C hb hz (hq α))) ?_
  exact isCongrModNonUnits_prod hb hz _ _ _ fun i _ =>
    isCongrModNonUnits_mul hb hz (isCongrModNonUnits_pow hb hz (hF i) _) (isCongrModNonUnits_pow hb hz (hG i) _)

theorem ratiosAlgIndependent_of_coeff_sub_mem_nonUnitsIn {ρ : ℕ} (F G F' G' : Fin ρ → MvPowerSeries σ K) (h : RatiosAlgIndependent z F G)
    (hF : ∀ i d, coeff d (F' i - F i) ∈ nonUnitsIn z) (hG : ∀ i d, coeff d (G' i - G i) ∈ nonUnitsIn z) :
    RatiosAlgIndependent z F' G' := by
  have nF : ∀ i, IsCongrModNonUnits z (F i) (F' i) := fun i => ⟨(h.1 i).1, fun d => by
    have : coeff d (F' i) = coeff d (F i) + coeff d (F' i - F i) := by rw [map_sub]; ring
    rw [this]
    exact z.add_mem ((h.1 i).1 d) (hF i d).1, hF i⟩
  have nG : ∀ i, IsCongrModNonUnits z (G i) (G' i) := fun i => ⟨(h.1 i).2.1, fun d => by
    have : coeff d (G' i) = coeff d (G i) + coeff d (G' i - G i) := by rw [map_sub]; ring
    rw [this]
    exact z.add_mem ((h.1 i).2.1 d) (hG i d).1, hG i⟩
  refine ⟨fun i => ⟨(nF i).2.1, (nG i).2.1, hasUnitCoeff_of_isCongrModNonUnits hb hz (nG i) (h.1 i).2.2⟩, ?_⟩
  intro D q hq hu hdeg
  exact hasUnitCoeff_of_isCongrModNonUnits hb hz (isCongrModNonUnits_homogenizedSum hb hz q hq D F G F' G' nF nG) (h.2 D q hq hu hdeg)
end

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CongruenceModNonUnits

end CongruenceModNonUnits

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CongruenceModNonUnits
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem isLocalSubalgebra_of_mem (hb : BirationalSubalgebras.SubalgebraSpecProperties k) {V : BirationalSpace k K} (hv : IsNormalSeparatedVariety V) {z : Subalgebra k K} (hz : z ∈ V) :
    BirationalSubalgebras.IsLocalSubalgebra z := by
  obtain ⟨⟨s, -, -, -, hW⟩, -⟩ := hv
  rw [hW] at hz
  obtain ⟨A, -, hzA⟩ := Set.mem_iUnion₂.1 hz
  exact ((hb.spec_iff).1 hzA).1

theorem sumFinsuppEquivProdFinsupp_mapDomain_inl {σ β : Type} (d₀ : σ →₀ ℕ) :
    Finsupp.sumFinsuppEquivProdFinsupp (Finsupp.mapDomain (Sum.inl : σ → σ ⊕ β) d₀) = (d₀, 0) := by
  ext a
  · simp [Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
  · simp [Finsupp.mapDomain_of_notMem_range]

theorem eq_fst_and_snd_eq_zero_of_mapDomain_inl {σ β : Type} (d : σ ⊕ β →₀ ℕ) (d₀ : σ →₀ ℕ) (h : Finsupp.mapDomain Sum.inl d₀ = d) :
    d₀ = (Finsupp.sumFinsuppEquivProdFinsupp d).1 ∧ (Finsupp.sumFinsuppEquivProdFinsupp d).2 = 0 := by
  subst h
  rw [sumFinsuppEquivProdFinsupp_mapDomain_inl]
  exact ⟨rfl, rfl⟩

theorem coeff_renameVars_inl_of_snd_eq_zero {σ β : Type} (F : MvPowerSeries σ K) (d : σ ⊕ β →₀ ℕ)
    (h2 : (Finsupp.sumFinsuppEquivProdFinsupp d).2 = 0) :
    coeff d (renameVars (Sum.inl : σ → σ ⊕ β) F) = coeff (Finsupp.sumFinsuppEquivProdFinsupp d).1 F := by
  classical
  have hex : ∃ d₀ : σ →₀ ℕ, Finsupp.mapDomain Sum.inl d₀ = d := by
    refine ⟨(Finsupp.sumFinsuppEquivProdFinsupp d).1, ?_⟩
    apply Finsupp.sumFinsuppEquivProdFinsupp.injective
    rw [sumFinsuppEquivProdFinsupp_mapDomain_inl]
    ext a
    · rfl
    · rw [h2]
  show (if h : ∃ d₀ : σ →₀ ℕ, Finsupp.mapDomain Sum.inl d₀ = d then coeff h.choose F else 0) = _
  rw [dif_pos hex, (eq_fst_and_snd_eq_zero_of_mapDomain_inl d _ hex.choose_spec).1]

theorem coeff_renameVars_inl_eq_zero {σ β : Type} (F : MvPowerSeries σ K) (d : σ ⊕ β →₀ ℕ)
    (h2 : (Finsupp.sumFinsuppEquivProdFinsupp d).2 ≠ 0) : coeff d (renameVars (Sum.inl : σ → σ ⊕ β) F) = 0 := by
  classical
  have hex : ¬ ∃ d₀ : σ →₀ ℕ, Finsupp.mapDomain Sum.inl d₀ = d :=
    fun ⟨d₀, h⟩ => h2 (eq_fst_and_snd_eq_zero_of_mapDomain_inl d d₀ h).2
  show (if h : ∃ d₀ : σ →₀ ℕ, Finsupp.mapDomain Sum.inl d₀ = d then coeff h.choose F else 0) = _
  rw [dif_neg hex]

theorem coeff_compExpansion {σ β : Type} (τ₁ : K → MvPowerSeries σ K) (τ₂ : K → MvPowerSeries β K) (x : K) (d : σ ⊕ β →₀ ℕ) :
    coeff d (compExpansion τ₁ τ₂ x) = coeff (Finsupp.sumFinsuppEquivProdFinsupp d).1
      (τ₁ (coeff (Finsupp.sumFinsuppEquivProdFinsupp d).2 (τ₂ x))) := rfl

theorem coeff_compExpansion_sub_renameVars_mem_nonUnitsIn {σ β : Type} {z : Subalgebra k K} (τ₁ : K → MvPowerSeries σ K) (τ₂ : K → MvPowerSeries β K)
    (h0 : ∀ f, constantCoeff (τ₂ f) = f) (n x : K)
    (hsmall : ∀ d₁ (d₂ : β →₀ ℕ), d₂ ≠ 0 → n⁻¹ * coeff d₁ (τ₁ (coeff d₂ (τ₂ x))) ∈ nonUnitsIn z) :
    ∀ d, coeff d (C n⁻¹ * compExpansion τ₁ τ₂ x - renameVars Sum.inl (C n⁻¹ * τ₁ x)) ∈ nonUnitsIn z := by
  intro d
  by_cases h2 : (Finsupp.sumFinsuppEquivProdFinsupp d).2 = 0
  · rw [map_sub, coeff_renameVars_inl_of_snd_eq_zero _ d h2, coeff_C_mul, coeff_C_mul, coeff_compExpansion, h2,
      coeff_zero_eq_constantCoeff_apply, h0, sub_self]
    exact ⟨z.zero_mem, fun h => h.2.1 rfl⟩
  · rw [map_sub, coeff_renameVars_inl_eq_zero _ d h2, sub_zero, coeff_C_mul, coeff_compExpansion]
    exact hsmall _ _ h2

end Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies.CongruenceModNonUnits
