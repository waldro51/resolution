module

public import Desingularization.LogResolution.TorusFamilies.NonUnitsApproximation

@[expose] public section

section CharacterMonomial

open scoped BigOperators
namespace Desingularization.LogResolution.Torification.HomogeneousLogCoords
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.Torification.HomogeneousCoordinates Desingularization.LogResolution.FrameTowers
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {i : K →ₐ[k] K'} {μ : K'}

noncomputable def characterMonomial {r c : ℕ} (e : Fin r → K'ˣ) (y : Fin c → K') (ν : K') (x : ExponentLattice r c) : K' :=
  LogCharts.laurentMonomial e x.1 * (∏ j, y j ^ x.2.1 j) * ν ^ x.2.2

def linearWeight {r c : ℕ} (we : Fin r → ℤ) (wy : Fin c → ℤ) (lam : ℤ) : ExponentLattice r c →+ ℤ where
  toFun x := ∑ j, x.1 j * we j + ∑ j, x.2.1 j * wy j + x.2.2 * lam
  map_zero' := by simp
  map_add' x x' := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring

theorem linearWeight_apply {r c : ℕ} (we : Fin r → ℤ) (wy : Fin c → ℤ) (lam : ℤ) (x : ExponentLattice r c) :
    linearWeight we wy lam x = ∑ j, x.1 j * we j + ∑ j, x.2.1 j * wy j + x.2.2 * lam := rfl

section
variable {r c : ℕ} (e : Fin r → K'ˣ) (y : Fin c → K') (ν : K')

theorem characterMonomial_zero : characterMonomial e y ν 0 = 1 := by simp [characterMonomial, laurentMonomial_zero]

theorem characterMonomial_add (hy : ∀ j, y j ≠ 0) (hν : ν ≠ 0) (x x' : ExponentLattice r c) :
    characterMonomial e y ν (x + x') = characterMonomial e y ν x * characterMonomial e y ν x' := by
  simp only [characterMonomial, Prod.fst_add, Prod.snd_add, Pi.add_apply, laurentMonomial_add]
  rw [zpow_add₀ hν]
  have h : ∏ j, y j ^ (x.2.1 j + x'.2.1 j) = (∏ j, y j ^ x.2.1 j) * ∏ j, y j ^ x'.2.1 j := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => zpow_add₀ (hy j) _ _
  rw [h]
  ring

theorem laurentMonomial_eq_prod (a : Fin r → ℤ) : LogCharts.laurentMonomial e a = ∏ j, (e j : K') ^ a j := by
  simp [LogCharts.laurentMonomial, Units.coe_prod, Units.val_zpow_eq_zpow_val]

theorem hasPowerWeight_characterMonomial (hμ : μ ≠ 0) {we : Fin r → ℤ} {wy : Fin c → ℤ} {lam : ℤ}
    (hwe : ∀ j, HasPowerWeight i μ (we j) (e j : K')) (hwy : ∀ j, HasPowerWeight i μ (wy j) (y j)) (hνw : HasPowerWeight i μ lam ν)
    (x : ExponentLattice r c) : HasPowerWeight i μ (linearWeight we wy lam x) (characterMonomial e y ν x) := by
  rw [linearWeight_apply, characterMonomial, laurentMonomial_eq_prod]
  refine hasPowerWeight_mul i hμ (hasPowerWeight_mul i hμ ?_ ?_) ?_
  · exact hasPowerWeight_prod i hμ _ _ _ fun j _ => hasPowerWeight_zpow i hμ (hwe j) _
  · exact hasPowerWeight_prod i hμ _ _ _ fun j _ => hasPowerWeight_zpow i hμ (hwy j) _
  · exact hasPowerWeight_zpow i hμ hνw _
end

theorem add_mem_extendedMonoid {r c : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {x x' : ExponentLattice r c} (hx : x ∈ extendedMonoid Q c)
    (hx' : x' ∈ extendedMonoid Q c) : x + x' ∈ extendedMonoid Q c :=
  ⟨Q.add_mem hx.1 hx'.1, fun j => by
    have h1 := hx.2 j
    have h2 := hx'.2 j
    simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply]
    omega⟩

theorem zero_mem_extendedMonoid {r c : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) : (0 : ExponentLattice r c) ∈ extendedMonoid Q c :=
  ⟨Q.zero_mem, fun _ => le_refl _⟩

end Desingularization.LogResolution.Torification.HomogeneousLogCoords

end CharacterMonomial

section CharacterMonomialLocalization

open scoped BigOperators
namespace Desingularization.LogResolution.Torification.HomogeneousLogCoords
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.Torification.HomogeneousCoordinates Desingularization.LogResolution.FrameTowers
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {i : K →ₐ[k] K'} {μ : K'}

section
variable {r c : ℕ} (e : Fin r → K'ˣ) (y : Fin c → K') (ν : K')
theorem characterMonomial_eq_laurentMonomial (a : Fin r → ℤ) : characterMonomial e y ν (a, 0, 0) = LogCharts.laurentMonomial e a := by simp [characterMonomial]
theorem characterMonomial_single (j : Fin c) : characterMonomial e y ν (0, Pi.single j 1, 0) = y j := by
  simp only [characterMonomial, laurentMonomial_zero, one_mul, zpow_zero, mul_one]
  rw [Finset.prod_eq_single j]
  · simp
  · intro b _ hb; simp [Pi.single_apply, hb]
  · simp
theorem characterMonomial_nu (n : ℤ) : characterMonomial e y ν (0, 0, n) = ν ^ n := by simp [characterMonomial, laurentMonomial_zero]
end

variable {E : Subalgebra k K'} (ht : Transcendental i.fieldRange μ) (hinv : IsPowerInvariant i μ E)
  {p : Ideal E} (hp : p.IsPrime) (hE : Desingularization.LogRegularModels.IsAffineChart E)

include hp hE in
theorem isPoint_localizationMaxHomogeneousSubideal : IsPoint (localizationMaxHomogeneousSubideal ht hinv p) := ⟨E, hE, localizationMaxHomogeneousSubideal_mem_spec ht hinv hp⟩

end Desingularization.LogResolution.Torification.HomogeneousLogCoords

end CharacterMonomialLocalization

section NonunitsIdeal

open scoped BigOperators
namespace Desingularization.LogResolution.Torification.HomogeneousLogCoords
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.Torification.HomogeneousCoordinates Desingularization.LogResolution.FrameTowers
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {i : K →ₐ[k] K'}

def nonunitsIdeal (hb : LocalizationAxioms k) {R' : Subalgebra k K'} (hloc : IsLocalSubring R') : Ideal (weightZeroSubalgebra i R') where
  carrier := {a | (a : K') ∈ Desingularization.LogRegularModels.nonUnits R'}
  zero_mem' := zero_mem_nonUnits R'
  add_mem' := fun ha hb' => add_mem_nonUnits hb hloc ha hb'
  smul_mem' := fun c a ha => by
    show ((c * a : weightZeroSubalgebra i R') : K') ∈ Desingularization.LogRegularModels.nonUnits R'
    push_cast; exact mul_mem_nonUnits hb hloc (weightZeroSubalgebra_le R' c.2) ha

theorem nonunitsIdeal_le_jacobson_bot (hb : LocalizationAxioms k) {R' : Subalgebra k K'} (hloc : IsLocalSubring R') :
    nonunitsIdeal (i := i) hb hloc ≤ Ideal.jacobson ⊥ := by
  intro x hx
  rw [Ideal.mem_jacobson_bot]
  intro y
  have hxy : ((x * y : weightZeroSubalgebra i R') : K') ∈ Desingularization.LogRegularModels.nonUnits R' := by
    push_cast
    rw [mul_comm]
    exact mul_mem_nonUnits hb hloc (weightZeroSubalgebra_le R' y.2) hx
  have hU : Desingularization.LogRegularModels.IsUnitIn R' (((x * y + 1 : weightZeroSubalgebra i R') : K')) := by
    rcases hloc _ (R'.neg_mem hxy.1) with h | h
    · exfalso
      apply hxy.2
      have hm1 : Desingularization.LogRegularModels.IsUnitIn R' (-1 : K') :=
        ⟨R'.neg_mem R'.one_mem, by simp, by simpa using R'.neg_mem R'.one_mem⟩
      simpa using isUnitIn_mul h hm1
    · push_cast
      simpa [sub_neg_eq_add, add_comm] using h
  have hw0 : HasPowerWeight i (1 : K') 0 ((x * y + 1 : weightZeroSubalgebra i R') : K') :=
    ((mem_weightZeroSubalgebra_iff (μ := (1 : K'))).1 (x * y + 1).2).2
  have hinvA : ((x * y + 1 : weightZeroSubalgebra i R') : K')⁻¹ ∈ weightZeroSubalgebra i R' :=
    (mem_weightZeroSubalgebra_iff (μ := (1 : K'))).2 ⟨hU.2.2, by simpa using hasPowerWeight_inv i hw0⟩
  refine isUnit_iff_exists_inv.2 ⟨⟨_, hinvA⟩, Subtype.ext ?_⟩
  show ((x * y + 1 : weightZeroSubalgebra i R') : K') * ((x * y + 1 : weightZeroSubalgebra i R') : K')⁻¹ = 1
  exact mul_inv_cancel₀ hU.2.1

end Desingularization.LogResolution.Torification.HomogeneousLogCoords

end NonunitsIdeal

section CharacterSpan

open scoped BigOperators
namespace Desingularization.LogResolution.Torification.HomogeneousLogCoords
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.Torification.HomogeneousCoordinates Desingularization.LogResolution.FrameTowers
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {i : K →ₐ[k] K'} {μ : K'}

def characterSpan {r c : ℕ} (R' : Subalgebra k K') (Q : AddSubmonoid (Fin r → ℤ)) (χ : ExponentLattice r c → K') (wt : ExponentLattice r c →+ ℤ)
    (l : ℤ) : Submodule (weightZeroSubalgebra i R') K' :=
  Submodule.span (weightZeroSubalgebra i R') {h | ∃ x ∈ extendedMonoid Q c, wt x = l ∧ h = χ x}

end Desingularization.LogResolution.Torification.HomogeneousLogCoords

end CharacterSpan

section ExtendedMonoidSums

open scoped BigOperators
namespace Desingularization.LogResolution.Torification.HomogeneousLogCoords
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.Torification.HomogeneousCoordinates Desingularization.LogResolution.FrameTowers
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {i : K →ₐ[k] K'} {μ : K'}

section
variable {r c : ℕ} (e : Fin r → K'ˣ) (y : Fin c → K') (ν : K') (hy0 : ∀ j, y j ≠ 0) (hν0 : ν ≠ 0)
include hy0 hν0
theorem characterMonomial_nsmul (x : ExponentLattice r c) (n : ℕ) : characterMonomial e y ν (n • x) = characterMonomial e y ν x ^ n := by
  induction n with
  | zero => simp [characterMonomial_zero]
  | succ n ih => rw [succ_nsmul, characterMonomial_add e y ν hy0 hν0, ih, pow_succ]
theorem characterMonomial_sum {ι : Type*} (s : Finset ι) (f : ι → ExponentLattice r c) : characterMonomial e y ν (∑ j ∈ s, f j) = ∏ j ∈ s, characterMonomial e y ν (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [characterMonomial_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, characterMonomial_add e y ν hy0 hν0, ih]
end

theorem nsmul_mem_extendedMonoid {r c : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {x : ExponentLattice r c} (hx : x ∈ extendedMonoid Q c) (n : ℕ) :
    n • x ∈ extendedMonoid Q c := by
  induction n with
  | zero => simpa using zero_mem_extendedMonoid (c := c) Q
  | succ n ih =>
    rw [succ_nsmul]
    exact add_mem_extendedMonoid ih hx

theorem sum_mem_extendedMonoid {r c : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {ι : Type*} (s : Finset ι) (f : ι → ExponentLattice r c)
    (hf : ∀ j ∈ s, f j ∈ extendedMonoid Q c) : ∑ j ∈ s, f j ∈ extendedMonoid Q c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_mem_extendedMonoid (c := c) Q
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact add_mem_extendedMonoid (hf a (Finset.mem_insert_self a s))
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

variable {E : Subalgebra k K'} (hb : LocalizationAxioms k) {R' : Subalgebra k K'} (hloc : IsLocalSubring R') (hle : E ≤ R')
  (ht : Transcendental i.fieldRange μ) {M : ℕ} (hM : 0 < M) {c : K} (hu : Desingularization.LogRegularModels.IsUnitIn E (μ ^ M * i c))

include ht hle hu hM in
theorem pow_mul_mem_nonunitsIdeal_smul_weightSpace {z : K'} (hzR : z ∈ R') (hzU : ¬ Desingularization.LogRegularModels.IsUnitIn R' z) {w : ℤ} (hzw : HasPowerWeight i μ w z) {l : ℤ} {b : K'}
    (hbV : b ∈ weightSpace i μ R' l) : z ^ M * b ∈ nonunitsIdeal (i := i) hb hloc • weightSpace i μ R' (l + M * w) := by
  have hμ : μ ≠ 0 := WeightGrading.ne_zero_of_transcendental i μ ht
  set u := μ ^ M * i c with hu_def
  have hu' : Desingularization.LogRegularModels.IsUnitIn R' u := LaurentEvaluation.isUnitIn_mono hle hu
  have huw : HasPowerWeight i μ M u := ⟨c, by rw [hu_def, zpow_natCast]; ring⟩
  set t := z ^ M * u ^ (-w) with ht_def
  have htR : t ∈ R' := R'.mul_mem (R'.pow_mem hzR M) (LaurentEvaluation.zpow_mem_of_isUnitIn hu' _)
  have htw : HasPowerWeight i μ 0 t := by
    have := hasPowerWeight_mul i hμ (hasPowerWeight_pow i hμ hzw M) (hasPowerWeight_zpow i hμ huw (-w))
    convert this using 1
    ring
  have htA : t ∈ weightZeroSubalgebra i R' := (mem_weightZeroSubalgebra_iff (μ := μ)).2 ⟨htR, htw⟩
  have htI : ¬ Desingularization.LogRegularModels.IsUnitIn R' t := by
    intro h
    apply hzU
    have h2 : Desingularization.LogRegularModels.IsUnitIn R' (z ^ M) := by
      have := isUnitIn_mul h (isUnitIn_zpow hu' w)
      rwa [ht_def, mul_assoc, ← zpow_add₀ hu'.2.1, neg_add_cancel, zpow_zero, mul_one] at this
    have hz0 : z ≠ 0 := fun h0 => h2.2.1 (by rw [h0, zero_pow hM.ne'])
    refine ⟨hzR, hz0, ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
    have e : z⁻¹ = z ^ m * (z ^ (m + 1))⁻¹ := by field_simp; ring
    rw [e]
    exact R'.mul_mem (R'.pow_mem hzR m) h2.2.2
  have hn : u ^ w * b ∈ weightSpace i μ R' (l + M * w) :=
    ⟨R'.mul_mem (LaurentEvaluation.zpow_mem_of_isUnitIn hu' w) hbV.1, by
      have := hasPowerWeight_mul i hμ (hasPowerWeight_zpow i hμ huw w) hbV.2
      convert this using 1
      ring⟩
  have hI : (⟨t, htA⟩ : weightZeroSubalgebra i R') ∈ nonunitsIdeal (i := i) hb hloc := ⟨htR, htI⟩
  have := Submodule.smul_mem_smul hI hn
  rw [Subalgebra.smul_def] at this
  convert this using 1
  show z ^ M * b = t * (u ^ w * b)
  rw [ht_def, mul_assoc, ← mul_assoc (u ^ (-w)), ← zpow_add₀ hu'.2.1, neg_add_cancel, zpow_zero,
    one_mul]

end Desingularization.LogResolution.Torification.HomogeneousLogCoords

end ExtendedMonoidSums

section GeneratorProducts

open scoped BigOperators
namespace Desingularization.LogResolution.Torification.HomogeneousLogCoords
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.Torification.HomogeneousCoordinates Desingularization.LogResolution.FrameTowers
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {i : K →ₐ[k] K'} {μ : K'}

section
variable {r c : ℕ} (e : Fin r → K'ˣ) (y : Fin c → K') (ν : K') (Gs : Finset (ExponentLattice r c))

noncomputable def generatorProd (α : Gs → ℕ) : K' := ∏ x : Gs, characterMonomial e y ν x ^ α x

def generatorProdWeight (wt : ExponentLattice r c →+ ℤ) (α : Gs → ℕ) : ℤ := ∑ x : Gs, (α x : ℤ) * wt x

theorem generatorProd_add (α β : Gs → ℕ) : generatorProd e y ν Gs (α + β) = generatorProd e y ν Gs α * generatorProd e y ν Gs β := by
  simp [generatorProd, pow_add, Finset.prod_mul_distrib]

theorem generatorProd_zero : generatorProd e y ν Gs 0 = 1 := by simp [generatorProd]

theorem generatorProd_single (x : Gs) (m : ℕ) : generatorProd e y ν Gs (Pi.single x m) = characterMonomial e y ν x ^ m := by
  classical
  unfold generatorProd
  rw [Finset.prod_eq_single x]
  · simp
  · intro b _ hb; simp [Pi.single_apply, hb]
  · simp

theorem generatorProdWeight_add (wt : ExponentLattice r c →+ ℤ) (α β : Gs → ℕ) : generatorProdWeight Gs wt (α + β) = generatorProdWeight Gs wt α + generatorProdWeight Gs wt β := by
  simp [generatorProdWeight, add_mul, Finset.sum_add_distrib]

theorem generatorProdWeight_zero (wt : ExponentLattice r c →+ ℤ) : generatorProdWeight Gs wt 0 = 0 := by simp [generatorProdWeight]

theorem generatorProdWeight_single (wt : ExponentLattice r c →+ ℤ) (x : Gs) (m : ℕ) : generatorProdWeight Gs wt (Pi.single x m) = m * wt x := by
  classical
  unfold generatorProdWeight
  rw [Finset.sum_eq_single x]
  · simp
  · intro b _ hb; simp [Pi.single_apply, hb]
  · simp

theorem generatorProd_eq_characterMonomial_sum (hy0 : ∀ j, y j ≠ 0) (hν0 : ν ≠ 0) (α : Gs → ℕ) :
    generatorProd e y ν Gs α = characterMonomial e y ν (∑ x : Gs, α x • (x : ExponentLattice r c)) := by
  rw [characterMonomial_sum e y ν hy0 hν0, generatorProd]
  exact Finset.prod_congr rfl fun x _ => (characterMonomial_nsmul e y ν hy0 hν0 _ _).symm

theorem generatorProdWeight_eq_weight_sum (wt : ExponentLattice r c →+ ℤ) (α : Gs → ℕ) : generatorProdWeight Gs wt α = wt (∑ x : Gs, α x • (x : ExponentLattice r c)) := by
  unfold generatorProdWeight; rw [map_sum]
  exact Finset.sum_congr rfl fun x _ => by rw [map_nsmul, nsmul_eq_mul]
end

variable (i μ) in
def generatorPowerSpan {r c : ℕ} (R' : Subalgebra k K') (e : Fin r → K'ˣ) (y : Fin c → K') (ν : K') (wt : ExponentLattice r c →+ ℤ)
    (Gs : Finset (ExponentLattice r c)) (n : ℕ) (l : ℤ) : Submodule (weightZeroSubalgebra i R') K' :=
  Submodule.span (weightZeroSubalgebra i R') {z | ∃ α : Gs → ℕ, n ≤ ∑ x, α x ∧
    ∃ b ∈ weightSpace i μ R' (l - generatorProdWeight Gs wt α), z = generatorProd e y ν Gs α * b}

end Desingularization.LogResolution.Torification.HomogeneousLogCoords

end GeneratorProducts
