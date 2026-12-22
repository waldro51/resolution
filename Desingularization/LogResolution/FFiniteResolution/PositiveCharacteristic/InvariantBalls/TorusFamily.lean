module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.MultiplicativeGroupLaw
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.BallBoundProperties
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.PowerSeriesCoefficientSubalgebra

@[expose] public section

section PolydiscBoundedness

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.UnitPolydiscInvariance
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
universe u

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {σ : Type}

lemma toFun_zero (η : SeminormPoint k K) : η.v 0 = 0 :=
  (η.supp 0 (Subalgebra.zero_mem _)).2 (fun h => h.2.1 rfl)

lemma isBoundedOnPolydisc_zero (η : SeminormPoint k K) {ρ : σ → ℝ} {t : ℝ} (ht : 0 ≤ t) : IsBoundedOnPolydisc η ρ (0 : MvPowerSeries σ K) t :=
  ⟨fun d => by simp, fun d => by simp [toFun_zero, ht]⟩

lemma isBoundedOnPolydisc_C (hGaussBoundRules : GaussBoundRules k) (η : SeminormPoint k K) (c : K) (hc : c ∈ η.R) :
    IsBoundedOnPolydisc η (fun _ : σ => (1:ℝ)) (C c) (η.v c) :=
  (hGaussBoundRules.const (fun _ => zero_le_one)).1 c hc

lemma isBoundedOnPolydisc_one (hGaussBoundRules : GaussBoundRules k) (η : SeminormPoint k K) : IsBoundedOnPolydisc η (fun _ : σ => (1:ℝ)) (1 : MvPowerSeries σ K) 1 := by
  have := isBoundedOnPolydisc_C (σ := σ) hGaussBoundRules η 1 (Subalgebra.one_mem _)
  rwa [map_one, η.one] at this

lemma isBoundedOnPolydisc_X (hGaussBoundRules : GaussBoundRules k) (η : SeminormPoint k K) (i : σ) : IsBoundedOnPolydisc η (fun _ : σ => (1:ℝ)) (X i : MvPowerSeries σ K) 1 :=
  (hGaussBoundRules.const (fun _ => zero_le_one)).2 i

lemma isBoundedOnPolydisc_sum (hGaussBoundRules : GaussBoundRules k) (η : SeminormPoint k K) {ι : Type*} (s : Finset ι) (F : ι → MvPowerSeries σ K) {t : ℝ}
    (ht : 0 ≤ t) (h : ∀ i ∈ s, IsBoundedOnPolydisc η (fun _ => (1:ℝ)) (F i) t) : IsBoundedOnPolydisc η (fun _ => (1:ℝ)) (∑ i ∈ s, F i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isBoundedOnPolydisc_zero η ht
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hGaussBoundRules.add (fun _ => zero_le_one) (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))).1

lemma isBoundedOnPolydisc_prod (hGaussBoundRules : GaussBoundRules k) (η : SeminormPoint k K) {ι : Type*} (s : Finset ι) (F : ι → MvPowerSeries σ K)
    (h : ∀ i ∈ s, IsBoundedOnPolydisc η (fun _ => (1:ℝ)) (F i) 1) : IsBoundedOnPolydisc η (fun _ => (1:ℝ)) (∏ i ∈ s, F i) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isBoundedOnPolydisc_one (σ := σ) hGaussBoundRules η
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have := hGaussBoundRules.mul (fun _ => zero_le_one) (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    rwa [one_mul] at this

lemma isBoundedOnPolydisc_pow (hGaussBoundRules : GaussBoundRules k) (η : SeminormPoint k K) (F : MvPowerSeries σ K) (hF : IsBoundedOnPolydisc η (fun _ => (1:ℝ)) F 1) (n : ℕ) :
    IsBoundedOnPolydisc η (fun _ => (1:ℝ)) (F ^ n) 1 := by
  have := isBoundedOnPolydisc_prod hGaussBoundRules η (Finset.range n) (fun _ => F) (fun _ _ => hF)
  simpa using this

lemma isBoundedOnPolydisc_one_add_X (hGaussBoundRules : GaussBoundRules k) (η : SeminormPoint k K) (i : σ) :
    IsBoundedOnPolydisc η (fun _ : σ => (1:ℝ)) (1 + X i : MvPowerSeries σ K) 1 :=
  (hGaussBoundRules.add (fun _ => zero_le_one) (isBoundedOnPolydisc_one hGaussBoundRules η) (isBoundedOnPolydisc_X hGaussBoundRules η i)).1

lemma isBoundedOnPolydisc_X_sub_one (hGaussBoundRules : GaussBoundRules k) (η : SeminormPoint k K) (i : σ) :
    IsBoundedOnPolydisc η (fun _ : σ => (1:ℝ)) (X i - 1 : MvPowerSeries σ K) 1 :=
  (hGaussBoundRules.add (fun _ => zero_le_one) (isBoundedOnPolydisc_X hGaussBoundRules η i) (isBoundedOnPolydisc_one hGaussBoundRules η)).2

lemma coeff_le_of_isBoundedOnPolydisc (hGaussBoundRules : GaussBoundRules k) (η : SeminormPoint k K) {F : MvPowerSeries σ K} {t : ℝ} (h : IsBoundedOnPolydisc η (fun _ => (1:ℝ)) F t)
    (d : σ →₀ ℕ) : η.v (coeff d F) ≤ t := by
  have := h.2 d
  rwa [hGaussBoundRules.rp_const, one_pow, mul_one] at this

end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

lemma aeval_X_sub_one_aeval_one_add_X {σ : Type} (m : MvPolynomial σ K) :
    MvPolynomial.aeval (fun i => (MvPolynomial.X i - 1 : MvPolynomial σ K))
      (MvPolynomial.aeval (fun i => (1 + MvPolynomial.X i : MvPolynomial σ K)) m) = m := by
  have : (MvPolynomial.aeval (R := K) (fun i : σ => (MvPolynomial.X i - 1 : MvPolynomial σ K))).comp
      (MvPolynomial.aeval (fun i => (1 + MvPolynomial.X i : MvPolynomial σ K))) = AlgHom.id K _ := by
    ext i; simp
  exact AlgHom.congr_fun this m

lemma coeff_aeval_X_sub_one_le (hGaussBoundRules : GaussBoundRules k) (η : SeminormPoint k K) (hη : η.R = ⊤) {σ : Type} [Fintype σ] (p : MvPolynomial σ K) {t : ℝ}
    (ht : 0 ≤ t) (hp : ∀ d, η.v (p.coeff d) ≤ t) (e : σ →₀ ℕ) :
    η.v ((MvPolynomial.aeval (fun i => (MvPolynomial.X i - 1 : MvPolynomial σ K)) p).coeff e) ≤ t := by
  classical
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', ← MvPolynomial.coeff_coe]
  apply coeff_le_of_isBoundedOnPolydisc hGaussBoundRules η _ e
  rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply]
  simp only [map_sum, map_mul, map_prod, map_pow, map_sub, map_one, MvPolynomial.algebraMap_eq,
    MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_C, MvPolynomial.coe_X]
  apply isBoundedOnPolydisc_sum hGaussBoundRules η _ _ ht
  intro d _
  have h1 := isBoundedOnPolydisc_C (σ := σ) hGaussBoundRules η (p.coeff d) (by rw [hη]; trivial)
  have h1' := hGaussBoundRules.mono h1 (fun _ => ⟨zero_le_one, le_rfl⟩) (hp d)
  have h2 := isBoundedOnPolydisc_prod hGaussBoundRules η Finset.univ (fun i => (X i - 1 : MvPowerSeries σ K) ^ d i)
    (fun i _ => isBoundedOnPolydisc_pow hGaussBoundRules η _ (isBoundedOnPolydisc_X_sub_one hGaussBoundRules η i) _)
  have := hGaussBoundRules.mul (fun _ => zero_le_one) h1' h2
  rwa [mul_one] at this

lemma mul_prod_one_add_X_pow_eq_of_le {n : ℕ} (τg : MvPowerSeries (Fin n) K) (c : K) (a b : Fin n → ℕ) (M : ℕ) (hle : ∀ i, a i ≤ M)
    (H : τg * ∏ i, (1 + X i) ^ (a i) = C c * ∏ i, (1 + X i) ^ (b i)) :
    τg * ∏ i, (1 + X i : MvPowerSeries (Fin n) K) ^ M = C c * ∏ i, (1 + X i) ^ (b i + M - a i) := by
  have e1 : ∏ i, (1 + X i : MvPowerSeries (Fin n) K) ^ M =
      (∏ i, (1 + X i) ^ (a i)) * ∏ i, (1 + X i) ^ (M - a i) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [← pow_add, Nat.add_sub_cancel' (hle i)]
  have e2 : ∏ i, (1 + X i : MvPowerSeries (Fin n) K) ^ (b i + M - a i) =
      (∏ i, (1 + X i) ^ (b i)) * ∏ i, (1 + X i) ^ (M - a i) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [← pow_add, Nat.add_sub_assoc (hle i)]
  rw [e1, e2, ← mul_assoc, H, mul_assoc]

end

open MvPowerSeries in
theorem apply_le_apply_sum_of_isInvariantUnderUnitPolydisc {k : Type u} [Field k] (hGaussBoundRules : GaussBoundRules k) {K : Type u} [Field K] [Algebra k K] {j : ℕ}
    (G : TorusGrading k K j) (tor : LocalPresentation k K) (hT : IsTorusPresentation G tor) (η : SeminormPoint k K) (hη : η.R = ⊤)
    (hfix : IsInvariantUnderUnitPolydisc η tor.τ) (s : Finset (Fin j → ℤ)) (g : (Fin j → ℤ) → K) (hg : ∀ l ∈ s, g l ∈ G.pc l) :
    ∀ l ∈ s, η.v (g l) ≤ η.v (∑ l ∈ s, g l) := by
  classical
  intro l0 hl0
  obtain ⟨-, -, h, hT⟩ := hT
  set f := ∑ l ∈ s, g l with hf
  set M : ℕ := ∑ l ∈ s, ∑ i, (-l i).toNat with hMdef
  have hM : ∀ l ∈ s, ∀ i, (-l i).toNat ≤ M := fun l hl i =>
    le_trans (Finset.single_le_sum (f := fun i => (-l i).toNat) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
      (Finset.single_le_sum (f := fun l : Fin j → ℤ => ∑ i, (-l i).toNat) (fun _ _ => Nat.zero_le _) hl)
  let e : (Fin j → ℤ) → Fin tor.N → ℕ := fun l i => (l (Fin.cast h i) + M).toNat
  let E : (Fin j → ℤ) → (Fin tor.N →₀ ℕ) := fun l => Finsupp.equivFunOnFinite.symm (e l)
  let m : MvPolynomial (Fin tor.N) K := ∑ l ∈ s, MvPolynomial.monomial (E l) (g l)
  let P : MvPolynomial (Fin tor.N) K := MvPolynomial.aeval (fun i => (1 + MvPolynomial.X i : MvPolynomial (Fin tor.N) K)) m
  have key1 : (P : MvPowerSeries (Fin tor.N) K) = tor.τ f * ∏ i, (1 + X i) ^ M := by
    rw [hf, map_sum, Finset.sum_mul]
    simp only [P, m, map_sum, MvPolynomial.aeval_monomial]
    rw [← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sum]
    apply Finset.sum_congr rfl
    intro l hl
    rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    simp only [map_mul, map_prod, map_pow, map_add, map_one, MvPolynomial.algebraMap_eq,
      MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_C, MvPolynomial.coe_X]
    rw [mul_prod_one_add_X_pow_eq_of_le (tor.τ (g l)) (g l) (fun i => (-l (Fin.cast h i)).toNat) (fun i => (l (Fin.cast h i)).toNat) M
      (fun i => hM l hl _) (hT l (g l) (hg l hl))]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    congr 1
    have := hM l hl (Fin.cast h i)
    simp only [E, e, Finsupp.coe_equivFunOnFinite_symm]
    omega
  have key2 : ∀ d, η.v (P.coeff d) ≤ η.v f := by
    intro d
    have h1 : IsBoundedOnPolydisc η (fun _ => (1:ℝ)) (tor.τ f) (η.v f) := hfix f (by rw [hη]; trivial)
    have h2 := isBoundedOnPolydisc_prod hGaussBoundRules η Finset.univ (fun i => (1 + X i : MvPowerSeries (Fin tor.N) K) ^ M)
      (fun i _ => isBoundedOnPolydisc_pow hGaussBoundRules η _ (isBoundedOnPolydisc_one_add_X hGaussBoundRules η i) _)
    have h3 := hGaussBoundRules.mul (fun _ => zero_le_one) h1 h2
    rw [mul_one, ← key1] at h3
    have := coeff_le_of_isBoundedOnPolydisc hGaussBoundRules η h3 d
    rwa [MvPolynomial.coeff_coe] at this
  have key4 : m.coeff (E l0) = g l0 := by
    simp only [m, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single l0]
    · simp
    · intro l hl hne
      rw [if_neg]
      intro hE
      apply hne
      funext x
      have := congrArg (fun F => F (Fin.cast h.symm x)) hE
      simp only [E, e, Finsupp.coe_equivFunOnFinite_symm] at this
      simp only [Fin.cast_cast, Fin.cast_eq_self] at this
      have a1 := hM l hl x
      have a2 := hM l0 hl0 x
      omega
    · intro h'
      exact absurd hl0 h'
  have := coeff_aeval_X_sub_one_le hGaussBoundRules η hη P (η.nonneg f) key2 (E l0)
  rwa [aeval_X_sub_one_aeval_one_add_X, key4] at this

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.UnitPolydiscInvariance

end PolydiscBoundedness

section BasisTorusCoefficients

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.TorusCharacters
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k]

section
variable {K : Type u} [Field K] [Algebra k K] {j : ℕ} (G : TorusGrading k K j) (hA : PowerSeriesMapProperties k) (hB : PowerSeriesHomExtensionLaws k)

lemma exists_basisTorus_eq_C_mul_oneAddX_zpow (a : Fin (weightRank G)) {l : Fin j → ℤ} {f : K} (hf : f ∈ G.pc l) :
    ∃ n : ℤ, basisTorus G hB a f = C f * ((oneAddX 0 ^ n : (MvPowerSeries (Fin 1) K)ˣ) : MvPowerSeries (Fin 1) K) := by
  by_cases hf0 : f = 0
  · exact ⟨0, by simp [hf0]⟩
  · obtain ⟨n, -, h⟩ := basisTorus_apply_of_mem_component G hB a hf hf0
    exact ⟨n a, h⟩

omit [Algebra k K] in
lemma exists_oneAddX_zpow_eq_map_intCast {σ : Type} (i : σ) (n : ℤ) : ∃ F : MvPowerSeries σ ℤ,
    ((oneAddX i ^ n : (MvPowerSeries σ K)ˣ) : MvPowerSeries σ K) = MvPowerSeries.map (Int.castRingHom K) F := by
  have hu : IsUnit (1 + X i : MvPowerSeries σ ℤ) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff]; simp
  have e : Units.map (MvPowerSeries.map (σ := σ) (Int.castRingHom K)).toMonoidHom hu.unit = oneAddX i := by
    ext1; simp [oneAddX]
  refine ⟨((hu.unit ^ n : (MvPowerSeries σ ℤ)ˣ) : MvPowerSeries σ ℤ), ?_⟩
  rw [← e, ← map_zpow]; rfl

lemma oneAddX_zpow_hasCoeffsIn_bot {σ : Type} (i : σ) (n : ℤ) :
    HasCoeffsIn ((⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K) : Set K) ((oneAddX i ^ n : (MvPowerSeries σ K)ˣ) : MvPowerSeries σ K) := by
  obtain ⟨F, hF⟩ := exists_oneAddX_zpow_eq_map_intCast (K := K) i n
  intro d; rw [hF, coeff_map, eq_intCast]; exact intCast_mem _ _

omit hA in
lemma basisTorus_isUnitMultiple_of_isHomogeneous (a : Fin (weightRank G)) (f : K) (hf : Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous G f) : IsUnitMultiple ((⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K) : Set K) (basisTorus G hB a) f := by
  obtain ⟨l, hl⟩ := hf
  obtain ⟨n, h⟩ := exists_basisTorus_eq_C_mul_oneAddX_zpow G hB a hl
  exact ⟨_, oneAddX_zpow_hasCoeffsIn_bot 0 n, constantCoeff_oneAddX_zpow 0 n, h⟩

lemma exists_algebraMap_eq_coeff_of_hasCoeffsIn_bot {σ : Type} {U : MvPowerSeries σ K} (hU : HasCoeffsIn ((⊥ : Subalgebra k K) : Set K) U) (d : σ →₀ ℕ) :
    ∃ c : k, coeff d U = algebraMap k K c := by
  have := hU d
  rw [SetLike.mem_coe, Algebra.mem_bot (R := k) (A := K)] at this
  obtain ⟨c, hc⟩ := this
  exact ⟨c, hc.symm⟩

include hA in
lemma basisTorus_hasCoeffsIn_of_mem_component (a : Fin (weightRank G)) (S : Subalgebra k K) {l : Fin j → ℤ} {f : K} (hf : f ∈ G.pc l) (hfS : f ∈ S) :
    HasCoeffsIn (S : Set K) (basisTorus G hB a f) := by
  obtain ⟨n, h⟩ := exists_basisTorus_eq_C_mul_oneAddX_zpow G hB a hf
  intro d
  rw [h, coeff_C_mul]
  obtain ⟨c, hc⟩ := exists_algebraMap_eq_coeff_of_hasCoeffsIn_bot (hasCoeffsIn_oneAddX_zpow hA (⊥ : Subalgebra k K) (0 : Fin 1) n) d
  rw [hc]
  exact S.mul_mem hfS (S.algebraMap_mem c)

include hA in
lemma basisTorus_preserves_of_isGradedSubalgebra (a : Fin (weightRank G)) (S : Subalgebra k K) (hS : G.IsGradedSubalgebra S) : Preserves (basisTorus G hB a) (S : Set K) := by
  intro f hf
  have hf' : f ∈ ⨆ l, G.pc l ⊓ Subalgebra.toSubmodule S := hS hf
  refine Submodule.iSup_induction (fun l => G.pc l ⊓ Subalgebra.toSubmodule S)
    (motive := fun f => HasCoeffsIn (S : Set K) (basisTorus G hB a f)) hf' ?_ ?_ ?_
  · intro l x hx
    exact basisTorus_hasCoeffsIn_of_mem_component G hA hB a S hx.1 hx.2
  · intro d; simp [S.zero_mem]
  · intro x y hx hy d
    rw [map_add, map_add]; exact S.add_mem (hx d) (hy d)
end

section
variable {K : Type u} [Field K] [Algebra k K] {j : ℕ} (G : TorusGrading k K j) (hA : PowerSeriesMapProperties k) (hB : PowerSeriesHomExtensionLaws k)

lemma isRationalModulo_C_mul_oneAddX_zpow (A : Subalgebra k K) (t f : K) (hf : f ∈ A) (n : ℤ) :
    IsRationalModulo (A : Set K) t (C f * ((oneAddX (K := K) (0 : Fin 1) ^ n : (MvPowerSeries (Fin 1) K)ˣ) : MvPowerSeries (Fin 1) K)) := by
  classical
  have hX1 : ((1 + MvPolynomial.X 0 : MvPolynomial (Fin 1) K) : MvPowerSeries (Fin 1) K) = 1 + X 0 := by
    rw [MvPolynomial.coe_add, MvPolynomial.coe_one, MvPolynomial.coe_X]
  have hXA : (X 0 : MvPowerSeries (Fin 1) K) ∈ MoveAlgebraicity.mvPowerSeriesCoeffIn A (Fin 1) := fun d => by
    rw [coeff_X]; split_ifs
    · exact A.one_mem
    · exact A.zero_mem
  have hCA : (C f : MvPowerSeries (Fin 1) K) ∈ MoveAlgebraicity.mvPowerSeriesCoeffIn A (Fin 1) := fun d => by
    rw [coeff_C]; split_ifs
    · exact hf
    · exact A.zero_mem
  have hpowA : ∀ m : ℕ, ∀ d, ((1 + MvPolynomial.X 0 : MvPolynomial (Fin 1) K) ^ m).coeff d ∈ A := fun m =>
    MoveAlgebraicity.coeff_mem_of_coe_mem_mvPowerSeriesCoeffIn A (by
      rw [MvPolynomial.coe_pow, hX1]
      exact (MoveAlgebraicity.mvPowerSeriesCoeffIn A (Fin 1)).pow_mem ((MoveAlgebraicity.mvPowerSeriesCoeffIn A (Fin 1)).add_mem (MoveAlgebraicity.mvPowerSeriesCoeffIn A (Fin 1)).one_mem hXA) m)
  have hcc : ∀ m : ℕ, ((1 + MvPolynomial.X 0 : MvPolynomial (Fin 1) K) ^ m).coeff 0 = 1 := fun m => by
    rw [← MvPolynomial.coeff_coe, MvPolynomial.coe_pow, hX1, coeff_zero_eq_constantCoeff_apply, map_pow,
      constantCoeff_one_add_X, one_pow]
  have hone : ∀ d, (1 : MvPolynomial (Fin 1) K).coeff d ∈ A := fun d => by
    rw [MvPolynomial.coeff_one]; split_ifs
    · exact A.one_mem
    · exact A.zero_mem
  have hu : ∀ m : ℕ, ((oneAddX (K := K) (0 : Fin 1) ^ (m : ℤ) : (MvPowerSeries (Fin 1) K)ˣ) : MvPowerSeries (Fin 1) K) =
      (1 + X 0) ^ m := fun m => by rw [zpow_natCast, Units.val_pow_eq_pow_val]; rfl
  rcases le_or_gt 0 n with hn | hn
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
    refine ⟨1, MvPolynomial.C f * (1 + MvPolynomial.X 0) ^ m, 0, hone, MoveAlgebraicity.coeff_mem_of_coe_mem_mvPowerSeriesCoeffIn A ?_, by simp,
      fun d => by simp [A.zero_mem], ?_⟩
    · rw [MvPolynomial.coe_mul, MvPolynomial.coe_C, MvPolynomial.coe_pow, hX1]
      exact (MoveAlgebraicity.mvPowerSeriesCoeffIn A (Fin 1)).mul_mem hCA ((MoveAlgebraicity.mvPowerSeriesCoeffIn A (Fin 1)).pow_mem
        ((MoveAlgebraicity.mvPowerSeriesCoeffIn A (Fin 1)).add_mem (MoveAlgebraicity.mvPowerSeriesCoeffIn A (Fin 1)).one_mem hXA) m)
    · rw [hu, MvPolynomial.coe_one, MvPolynomial.coe_mul, MvPolynomial.coe_C, MvPolynomial.coe_pow, hX1]; ring
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, n = -(m : ℤ) := ⟨(-n).toNat, by omega⟩
    refine ⟨(1 + MvPolynomial.X 0) ^ m, MvPolynomial.C f, 0, hpowA m, fun d => ?_, hcc m,
      fun d => by simp [A.zero_mem], ?_⟩
    · rw [MvPolynomial.coeff_C]; split_ifs
      · exact hf
      · exact A.zero_mem
    · have e : ((1 + X 0) ^ m : MvPowerSeries (Fin 1) K) *
          ((oneAddX (K := K) (0 : Fin 1) ^ n : (MvPowerSeries (Fin 1) K)ˣ) : MvPowerSeries (Fin 1) K) = 1 := by
        rw [← hu, ← Units.val_mul, ← zpow_add, hm, add_neg_cancel, zpow_zero, Units.val_one]
      rw [MvPolynomial.coe_pow, hX1, MvPolynomial.coe_C, mul_zero]
      linear_combination (C f : MvPowerSeries (Fin 1) K) * e

lemma basisTorus_isRationalModulo (a : Fin (weightRank G)) (S : Subalgebra k K) (hS : G.IsGradedSubalgebra S) (t : K) :
    ∀ f ∈ S, IsRationalModulo (S : Set K) t (basisTorus G hB a f) := by
  intro f hf
  have hf' : f ∈ ⨆ l, G.pc l ⊓ Subalgebra.toSubmodule S := hS hf
  refine Submodule.iSup_induction (fun l => G.pc l ⊓ Subalgebra.toSubmodule S)
    (motive := fun f => IsRationalModulo (S : Set K) t (basisTorus G hB a f)) hf' ?_ ?_ ?_
  · intro l x hx
    obtain ⟨n, h⟩ := exists_basisTorus_eq_C_mul_oneAddX_zpow G hB a hx.1
    rw [h]; exact isRationalModulo_C_mul_oneAddX_zpow S t x hx.2 n
  · rw [map_zero]
    have := isRationalModulo_C_mul_oneAddX_zpow S t 0 S.zero_mem 0
    rwa [map_zero, zero_mul] at this
  · intro x y hx hy
    rw [map_add]; exact MoveAlgebraicity.isRationalModulo_add S hx hy

include hA in
lemma basisTorus_isCarriedBy [Desingularization.LogResolution.FFiniteCharPos k] (a : Fin (weightRank G)) (S R : Subalgebra k K) (hS : G.IsGradedSubalgebra S) (hSR : S ≤ R) :
    IsCarriedBy R S (basisTorus G hB a) := by
  refine ⟨hSR, basisTorus_preserves_of_isGradedSubalgebra G hA hB a S hS,
    ⟨0, S.zero_mem, ⟨R.zero_mem, fun h => h.2.1 rfl⟩, fun f hf n => basisTorus_isRationalModulo G hB a S hS _ f hf, fun c =>
      ⟨0, fun d => by simp [S.zero_mem], by rw [basisTorus_apply_of_mem_degreeZeroAdjoin G hB a _ ((degreeZeroAdjoin G).algebraMap_mem c)]; simp⟩⟩, ?_⟩
  have etop : ((⊤ : Subalgebra k K) : Set K) = Set.univ := Algebra.coe_top
  have hp : 1 < ringExpChar K := by rw [Desingularization.LogResolution.ringExpChar_eq_of_algebra k K]; exact Desingularization.LogResolution.FFiniteCharPos.pos
  refine ⟨⋃ l, (G.pc l : Set K), ⟨hp, fun _ _ => Algebra.mem_top, fun f _ => ?_⟩, ?_⟩
  · set T := Subring.closure ({x | ∃ g ∈ (⊤ : Subalgebra k K), x = g ^ ringExpChar K} ∪ ⋃ l, (G.pc l : Set K))
    have hsum : ∀ x ∈ ⨆ l, G.pc l, x ∈ T := fun x hx => by
      refine Submodule.iSup_induction G.pc (motive := fun x => x ∈ T) hx ?_ T.zero_mem ?_
      · intro l y hy; exact Subring.subset_closure (Or.inr (Set.mem_iUnion.2 ⟨l, hy⟩))
      · intro y z hy hz; exact T.add_mem hy hz
    obtain ⟨x, hx, y, hy, hy0, rfl⟩ := G.frac f
    obtain ⟨q, hq⟩ : ∃ q, ringExpChar K = q + 1 := ⟨ringExpChar K - 1, by omega⟩
    have e : x / y = x * y ^ q * y⁻¹ ^ ringExpChar K := by
      rw [hq, pow_succ, div_eq_mul_inv, mul_assoc, ← mul_assoc (y ^ q), ← mul_pow, mul_inv_cancel₀ hy0, one_pow,
        one_mul]
    rw [e]
    exact T.mul_mem (T.mul_mem (hsum x hx) (T.pow_mem (hsum y hy) _))
      (Subring.subset_closure (Or.inl ⟨y⁻¹, Algebra.mem_top, rfl⟩))
  · intro f hf
    obtain ⟨l, hl⟩ := Set.mem_iUnion.1 hf
    obtain ⟨n, h⟩ := exists_basisTorus_eq_C_mul_oneAddX_zpow G hB a hl
    rw [h]
    have := isRationalModulo_C_mul_oneAddX_zpow (⊤ : Subalgebra k K) 0 f Algebra.mem_top n
    rwa [etop] at this
end

section
variable {K : Type u} [Field K] [Algebra k K] {j : ℕ} (G : TorusGrading k K j) (hB : PowerSeriesHomExtensionLaws k)

lemma toFun_sum_le (η : SeminormPoint k K) (hη : η.R = ⊤) {ι : Type} (s : Finset ι) (x : ι → K) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ i ∈ s, η.v (x i) ≤ t) : η.v (∑ i ∈ s, x i) ≤ t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    have : η.v 0 = 0 := (η.supp 0 η.R.zero_mem).2 (fun h => h.2.1 rfl)
    rw [this]; exact ht
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    refine (η.add _ (by rw [hη]; trivial) _ (by rw [hη]; trivial)).trans (max_le ?_ ?_)
    · exact h i (Finset.mem_insert_self i s)
    · exact ih fun b hb => h b (Finset.mem_insert_of_mem hb)

lemma basisTorus_isInvariantUnderUnitPolydisc (hGaussBoundRules : GaussBoundRules k) (hA : PowerSeriesMapProperties k) (a : Fin (weightRank G)) (tor : LocalPresentation k K) (hT : IsTorusPresentation G tor) (η : SeminormPoint k K)
    (hη : η.R = ⊤) (hfix : IsInvariantUnderUnitPolydisc η tor.τ) : IsInvariantUnderUnitPolydisc η (basisTorus G hB a) := by
  classical
  let A : Subalgebra k K := Algebra.adjoin k (⋃ l, (G.pc l : Set K))
  have hle : (⨆ l, G.pc l) ≤ Subalgebra.toSubmodule A :=
    iSup_le fun l x hx => Algebra.subset_adjoin (Set.mem_iUnion.2 ⟨l, hx⟩)
  have hsup : ∀ f ∈ A, f ∈ ⨆ l, G.pc l := by
    intro f hf
    induction hf using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨l, hl⟩ := Set.mem_iUnion.1 hx
      exact (le_iSup G.pc l) hl
    | algebraMap c =>
      refine (le_iSup G.pc 0) ?_
      rw [Algebra.algebraMap_eq_smul_one]; exact (G.pc 0).smul_mem c G.one
    | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
    | mul x y _ _ hx hy =>
      refine Submodule.iSup_induction G.pc (motive := fun x => x * y ∈ ⨆ l, G.pc l) hx ?_ (by simp) ?_
      · intro l x' hx'
        refine Submodule.iSup_induction G.pc (motive := fun y => x' * y ∈ ⨆ l, G.pc l) hy ?_ (by simp) ?_
        · intro l' y' hy'; exact (le_iSup G.pc (l + l')) (G.mul _ _ _ _ hx' hy')
        · intro y₁ y₂ h₁ h₂; rw [mul_add]; exact Submodule.add_mem _ h₁ h₂
      · intro x₁ x₂ h₁ h₂; rw [add_mul]; exact Submodule.add_mem _ h₁ h₂
  have hloc : IsLocalizationOf A η.R := by
    rw [hη]
    refine ⟨le_top, fun x _ => ?_⟩
    obtain ⟨p, hp, q, hq, hq0, rfl⟩ := G.frac x
    exact ⟨p, hle hp, q, hle hq, ⟨trivial, hq0, trivial⟩, rfl⟩
  refine hGaussBoundRules.frac (basisTorus G hB a) (fun _ => zero_le_one) (isConstantCoeffSection_basisTorus G hB a) hloc fun f hf => ?_
  obtain ⟨g, hg, hgf⟩ := (Submodule.mem_iSup_iff_exists_finsupp G.pc f).1 (hsup f hf)
  have hf' : f = ∑ l ∈ g.support, g l := by rw [← hgf]; rfl
  refine ⟨fun d => by rw [hη]; trivial, fun d => ?_⟩
  rw [hGaussBoundRules.rp_const, one_pow, mul_one]
  have hcomp := UnitPolydiscInvariance.apply_le_apply_sum_of_isInvariantUnderUnitPolydisc hGaussBoundRules G tor hT η hη hfix g.support g (fun l _ => hg l)
  rw [← hf'] at hcomp
  rw [hf', map_sum, map_sum]
  refine toFun_sum_le η hη _ _ (η.nonneg _) fun l hl => ?_
  obtain ⟨n, h⟩ := exists_basisTorus_eq_C_mul_oneAddX_zpow G hB a (hg l)
  rw [h, coeff_C_mul]
  obtain ⟨c, hc⟩ := exists_algebraMap_eq_coeff_of_hasCoeffsIn_bot (hasCoeffsIn_oneAddX_zpow hA (⊥ : Subalgebra k K) (0 : Fin 1) n) d
  rw [hc, η.mul _ (by rw [hη]; trivial) _ (by rw [hη]; trivial)]
  calc η.v (g l) * η.v (algebraMap k K c) ≤ η.v (g l) * 1 :=
        mul_le_mul_of_nonneg_left (η.triv c) (η.nonneg _)
    _ = η.v (g l) := mul_one _
    _ ≤ η.v (∑ l ∈ g.support, g l) := by rw [← hf']; exact hcomp l hl
end

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.TorusCharacters

end BasisTorusCoefficients

section TorusFamily

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.TorusCharacters
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k]

theorem expansion_preserves_spanIn_of_forall_preserves (hA : PowerSeriesMapProperties k) (hB : PowerSeriesHomExtensionLaws k) {K : Type u} [Field K] [Algebra k K] {j r : ℕ} (G : TorusGrading k K j)
    (tor : LocalPresentation k K) (K₀ : IntermediateField k K) (χ : Fin r → K) {σ : Fin r → Type} [∀ a, Finite (σ a)]
    (t : ∀ a, PowerSeriesHom k K (σ a)) (x : ∀ a, σ a) (hT : IsTorusPresentation G tor) (hV : IsPureTranscendentalBy K₀.val χ)
    (hK₀ : ∀ f ∈ K₀, f ∈ G.pc 0) (hχ : ∀ a, Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous G (χ a))
    (ht : ∀ a, (∀ f ∈ K₀, t a f = C f) ∧ ∀ a', t a (χ a') = if a' = a then C (χ a') * (1 + X (x a)) else C (χ a')) :
    ∀ (R : Subalgebra k K) (I : Set K), (∀ a, Preserves (t a) (spanIn R I)) → Preserves tor.τ (spanIn R I) := by
  intro R I hk
  obtain ⟨E, c, hc, hcR, hsub, hkeep, -⟩ := exists_expansion_eq_compSubst_of_isTorusPresentation hA hB G tor K₀ χ t x hT hV hK₀ hχ ht
  intro f hf
  rw [hsub, LocalRingAtCenter.compSubst_apply]
  exact hA.coefIn_subst (R := R) (fun b => ⟨hcR R b, hc b⟩) (hkeep R I hk f hf)

theorem exists_torusFamily_of_isTorusPresentation [Desingularization.LogResolution.FFiniteCharPos k] (hGaussBoundRules : GaussBoundRules k) (hA : PowerSeriesMapProperties k) (hB : PowerSeriesHomExtensionLaws k) {K : Type u} [Field K] [Algebra k K] {j : ℕ}
    (G : TorusGrading k K j) (tor : LocalPresentation k K) (hT : IsTorusPresentation G tor) :
    ∃ (r : ℕ) (χ : Fin r → K) (t : Fin r → LocalPresentation k K), IsPureTranscendentalBy (IntermediateField.adjoin k (G.pc 0 : Set K)).val χ ∧
      (∀ a, Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous G (χ a)) ∧
      (∀ a, IsTorusFamily (IntermediateField.adjoin k (G.pc 0 : Set K)) χ a (t a) ∧ (t a).IsGroupLaw ∧ (t a).T = 1 ∧
        (∀ η : SeminormPoint k K, η.R = ⊤ → IsInvariantUnderUnitPolydisc η tor.τ → IsInvariantUnderUnitPolydisc η (t a).τ) ∧
        (∀ S R : Subalgebra k K, G.IsGradedSubalgebra S → S ≤ R → IsLocalSubalgebra R → IsCarriedBy R S (t a).τ) ∧
        ∀ f, Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous G f → IsUnitMultiple (⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K) (t a).τ f) ∧
      ∀ R : Subalgebra k K, (∀ a, Preserves (t a).τ R) → Preserves tor.τ R ∧
        (∀ I : Set K, (∀ a, Preserves (t a).τ (spanIn R I)) → Preserves tor.τ (spanIn R I)) ∧
        ∀ x, (∀ a, IsUnitMultiple R (t a).τ x) → IsUnitMultiple R tor.τ x := by
  have hK₀ : ∀ f ∈ degreeZeroAdjoin G, f ∈ G.pc 0 := fun f hf => mem_component_zero_of_mem_adjoin G f hf
  have hχ : ∀ a, Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IsHomogeneous G (basisCharacter G a) := fun a => ⟨basisWeight G a, basisCharacter_mem_component G a⟩
  have ht : ∀ a, (∀ f ∈ degreeZeroAdjoin G, basisTorus G hB a f = C f) ∧ ∀ a', basisTorus G hB a (basisCharacter G a') =
      if a' = a then C (basisCharacter G a') * (1 + X ((fun _ => (0 : Fin 1)) a)) else C (basisCharacter G a') :=
    fun a => ⟨basisTorus_apply_of_mem_degreeZeroAdjoin G hB a, basisTorus_basisCharacter G hB a⟩
  refine ⟨weightRank G, basisCharacter G, basisTorusPres G hB, isPureTranscendentalBy_basisCharacter G, hχ, fun a => ⟨⟨(0 : Fin 1), basisTorus_apply_of_mem_degreeZeroAdjoin G hB a, basisTorus_basisCharacter G hB a⟩, isGroupLaw_basisTorusPres hA hB G a, rfl,
    fun η hη hfix => basisTorus_isInvariantUnderUnitPolydisc G hB hGaussBoundRules hA a tor hT η hη hfix, fun S R hS hSR _ => basisTorus_isCarriedBy G hA hB a S R hS hSR,
    fun f hf => basisTorus_isUnitMultiple_of_isHomogeneous G hB a f hf⟩, fun R hk => ⟨?_, ?_, ?_⟩⟩
  · have := expansion_preserves_spanIn_of_forall_preserves hA hB G tor (degreeZeroAdjoin G) (basisCharacter G) (fun a => basisTorus G hB a) (fun _ => (0 : Fin 1)) hT (isPureTranscendentalBy_basisCharacter G) hK₀ hχ ht
      R {1} (fun a => by rw [spanIn_singleton_one]; exact hk a)
    rwa [spanIn_singleton_one] at this
  · intro I hI
    exact expansion_preserves_spanIn_of_forall_preserves hA hB G tor (degreeZeroAdjoin G) (basisCharacter G) (fun a => basisTorus G hB a) (fun _ => (0 : Fin 1)) hT (isPureTranscendentalBy_basisCharacter G) hK₀ hχ ht
      R I hI
  · intro x hx
    obtain ⟨E, c, hc, hcR, hsub, -, hsc⟩ :=
      exists_expansion_eq_compSubst_of_isTorusPresentation hA hB G tor (degreeZeroAdjoin G) (basisCharacter G) (fun a => basisTorus G hB a) (fun _ => (0 : Fin 1)) hT (isPureTranscendentalBy_basisCharacter G) hK₀ hχ ht
    have h1 := hsc R x hk hx
    obtain ⟨u, hu, hu1, hE⟩ := LocalRingAtCenter.isUnitMultiple_compSubst hA c hc (hcR R) E h1
    exact ⟨u, hu, hu1, by rw [hsub]; exact hE⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.TorusCharacters

end TorusFamily
