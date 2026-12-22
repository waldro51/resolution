module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.AdjoinImageVars
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.RankCodimension

@[expose] public section

section GaussNormBoundedOnPolydisc

section CubeChartGenerators

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussPointsOfCubes
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem apply_zero (w : SeminormPoint k K) : w.v 0 = 0 := (w.supp 0 w.R.zero_mem).2 (fun h => h.2.1 rfl)

theorem apply_inv_mul_apply_of_isUnitIn {w : SeminormPoint k K} {x : K} (hx : IsUnitIn w.R x) : w.v x⁻¹ * w.v x = 1 := by
  rw [← w.mul _ hx.2.2 _ hx.1, inv_mul_cancel₀ hx.2.1, w.one]

theorem apply_le_one_of_mem_adjoin (w : SeminormPoint k K) {S : Set K} (hS : ∀ x ∈ S, x ∈ w.R ∧ w.v x ≤ 1) :
    ∀ x ∈ Algebra.adjoin k S, x ∈ w.R ∧ w.v x ≤ 1 := by
  intro x hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap r => exact ⟨w.R.algebraMap_mem r, w.triv r⟩
  | add x y _ _ a b => exact ⟨w.R.add_mem a.1 b.1, (w.add x a.1 y b.1).trans (max_le a.2 b.2)⟩
  | mul x y _ _ a b =>
    refine ⟨w.R.mul_mem a.1 b.1, ?_⟩
    rw [w.mul x a.1 y b.1]
    exact mul_le_one₀ a.2 (w.nonneg y) b.2

theorem apply_le_one_of_isIntegral (hB : SubalgebraSpecProperties k) (hI : IntegralClosureProperties k) {w : SeminormPoint k K} {R : Subalgebra k K} (hc : w.HasCenterOn R) {x : K}
    (hxw : x ∈ w.R) (hx : IsIntegral R x) : w.v x ≤ 1 := by
  have h1 : x ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R {1} := by
    refine hI.val.2 fun O hO hRO => ?_
    have : x ∈ O := (hB.normal_val.1 hx) O hO hRO
    exact mem_spanIn_singleton_iff.2 ⟨x, this, (mul_one x).symm⟩
  refine hI.norm hc (Set.singleton_subset_iff.2 w.R.one_mem) hxw h1 zero_le_one ?_
  intro g hg; rw [Set.mem_singleton_iff.1 hg, w.one]
end

variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

def cubeChartGenerators (A : LocalizedFrame k) {B : LocalizedFrame k} (i : A.K →ₐ[k] B.K) {ι : Type} (v : ι → B.K) (N : ι → ℕ) (R : Subalgebra k A.K) :
    Set B.K :=
  (R.map i : Set B.K) ∪ Set.range v ∪ ⋃ a, (fun f => i f / v a) '' powIdeal A.F.π (N a) R

theorem mem_tube_and_exists_center_of_isGaussExtension (hL : BallAppending.CommutativeAlgebraHypotheses k) (hGE : GaussExtensionProperties k) (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι]
    (v : ι → B.K) (N : ι → ℕ) (hc : IsCube A B i v N) (η : A.Point) (ζ : B.Point) (c : ι → ℝ)
    (hη : η ∈ A.F.tube A.space) (hcb : ∀ a, A.idealNorm A.F.π η ^ N a ≤ c a ∧ c a ≤ 1) (hG : IsGaussExtension i v c η ζ) :
    ζ ∈ B.F.tube B.space ∧ ∀ R0 ∈ A.space, η.HasCenterOn R0 → ∃ R' ∈ B.space, ζ.HasCenterOn R' ∧ Dominates R' (R0.map i) ∧
      R' ∈ spec (cubeChart i R0 A.F.π v N) := by
  have hX : IsNormalSeparatedVariety A.space := A.F.var
  have hXo : IsOpenIn A.space A.space := isOpenIn_self hL.var hX
  have hV : IsPureTranscendentalBy i v := ⟨hc.indep, hc.gen⟩
  have hM : A.F.IsNormalizedBlowup A.space := (hL.model.self A.F).1
  have hqπ : A.F.IsAdmissibleIdeal A.space A.F.π := (hL.model.self A.F).2
  have hpos : 0 < A.idealNorm A.F.π η := hL.model.pos hM hXo hqπ.1 hqπ.2.2 hη
  have hc0 : ∀ a, 0 < c a := fun a => lt_of_lt_of_le (pow_pos hpos _) (hcb a).1
  have hvU : ∀ a, IsUnitIn ζ.R (v a) := (hGE.top hV hG fun a => hc0 a).2
  have hres : IsRestriction i ζ η := hG.1
  have hηR : η.R ∈ A.space := hη.1
  have hηpt : IsPoint η.R := by obtain ⟨affineChart, hA0, hRA0, -⟩ := hL.var.pt hX hηR; exact ⟨affineChart, hA0, hRA0⟩
  have hζpt : IsPoint ζ.R := isPoint_of_isLocalizationOf_adjoin i v hL.base hV hηpt (hL.valuation_point.loc ζ) hG.2.1
  have hζn : IsNormal ζ.R := (hL.base.pt hζpt).2.1
  have hiR : ∀ f ∈ η.R, i f ∈ ζ.R := fun f hf => by rw [hres.1] at hf; exact hf
  have hvinv : ∀ a, (v a)⁻¹ ∈ ζ.R := fun a => (hvU a).2.2
  have hpowsub : ∀ R : Subalgebra k A.K, R ∈ A.space → ∀ n, powIdeal A.F.π n R ⊆ R := fun R hR n =>
    (hL.idls.at_pt hXo ((hL.idls.ops hqπ.1 hqπ.1).2.2.1 n) hR).1
  have hgens : ∀ R0 ∈ A.space, R0 ≤ η.R → cubeChartGenerators A i v N R0 ⊆ ζ.R := by
    intro R0 hR0 hle x hx
    rcases hx with (hx | ⟨a, rfl⟩) | hx
    · obtain ⟨f, hf, rfl⟩ := Subalgebra.mem_map.1 hx; exact hiR f (hle hf)
    · exact (hvU a).1
    · obtain ⟨a, hx⟩ := Set.mem_iUnion.1 hx
      obtain ⟨f, hf, rfl⟩ := hx
      show i f / v a ∈ ζ.R
      rw [div_eq_mul_inv]
      exact ζ.R.mul_mem (hiR f (hle (hpowsub R0 hR0 _ hf))) (hvinv a)
  have hqle : ∀ R0 ∈ A.space, R0 ≤ η.R → cubeChart i R0 A.F.π v N ≤ ζ.R := fun R0 hR0 hle =>
    normalization_le_of_isNormal hζn (Algebra.adjoin_le (hgens R0 hR0 hle))
  have hadjle : Algebra.adjoin k (i '' (η.R : Set A.K) ∪ Set.range v) ≤ Algebra.adjoin k (cubeChartGenerators A i v N η.R) := by
    apply Algebra.adjoin_mono
    rintro x (h | h)
    · exact Or.inl (Or.inl (by rw [Subalgebra.coe_map]; exact h))
    · exact Or.inl (Or.inr h)
  have hζspecP : ζ.R ∈ spec (Algebra.adjoin k (i '' (η.R : Set A.K) ∪ Set.range v)) :=
    hL.base.spec_iff.2 ⟨hL.valuation_point.loc ζ, hG.2.1⟩
  have hζX : ζ.R ∈ spec (cubeChart i η.R A.F.π v N) :=
    hL.base.mid hζspecP (hadjle.trans (le_normalization _)) (hqle η.R hηR le_rfl)
  have hdomη : Dominates ζ.R (η.R.map i) := by
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨f, hf, rfl⟩ := Subalgebra.mem_map.1 hx; exact hiR f hf
    · obtain ⟨hx1, hx2⟩ := hx
      obtain ⟨f, hf, rfl⟩ := Subalgebra.mem_map.1 hx1
      refine ⟨hiR f hf, fun hu => hx2 ⟨hx1, hu.2.1, ?_⟩⟩
      have : f⁻¹ ∈ η.R := by
        rw [hres.1]; show i f⁻¹ ∈ ζ.R; rw [map_inv₀]; exact hu.2.2
      rw [← map_inv₀]; exact Subalgebra.mem_map.2 ⟨f⁻¹, this, rfl⟩
  have hζBX : ζ.R ∈ B.F.X := by
    rw [hc.X_eq]; exact ⟨η.R, hηR, hdomη, hζX⟩
  have hπ1 : (1 : B.K) ∈ B.F.π ζ.R := by
    rw [hc.π_eq _ hζBX]
    exact subset_spanIn _ _ ⟨η.R, hηR, hdomη, 1, hη.2.1, (map_one i).symm⟩
  have hcen : ∀ R0 ∈ A.space, η.HasCenterOn R0 → ∃ R' ∈ B.F.X, ζ.HasCenterOn R' ∧ Dominates R' (R0.map i) ∧
      R' ∈ spec (cubeChart i R0 A.F.π v N) := by
    intro R0 hR0 hηc
    have hgb : ∀ x ∈ cubeChartGenerators A i v N R0, x ∈ ζ.R ∧ ζ.v x ≤ 1 := by
      intro x hx
      refine ⟨hgens R0 hR0 hηc.1 hx, ?_⟩
      rcases hx with (hx | ⟨a, rfl⟩) | hx
      · obtain ⟨f, hf, rfl⟩ := Subalgebra.mem_map.1 hx
        rw [← hres.2 f]; exact (hηc.2 f hf).1
      · rw [hG.2.2.1 a]; exact (hcb a).2
      · obtain ⟨a, hx⟩ := Set.mem_iUnion.1 hx
        obtain ⟨f, hf, rfl⟩ := hx
        have hfb : η.v f ≤ A.idealNorm A.F.π η ^ N a := by
          obtain ⟨-, -, T, hT, hTne, hTe⟩ :=
            hL.idls.at_pt hXo ((hL.idls.ops hqπ.1 hqπ.1).2.2.1 (N a)) hR0
          have hTsub : T ⊆ R0 := fun t ht => hpowsub R0 hR0 _ (hTe ▸ subset_spanIn R0 T ht)
          have h1 := (hL.valuation_point.norm hX hR0 hηc hT (by obtain ⟨x, hx, -⟩ := hTne; exact ⟨x, hx⟩)
            hTsub hTe).2 f hf
          rwa [(hL.valuation_point.norm_ops (I := A.F.π) (J := A.F.π) hX hqπ.1 hqπ.1 ⟨R0, hR0, hηc⟩).2.2.1 (N a)] at h1
        have hvi : ζ.v (v a)⁻¹ = (c a)⁻¹ := by
          have := apply_inv_mul_apply_of_isUnitIn (hvU a); rw [hG.2.2.1 a] at this
          exact eq_inv_of_mul_eq_one_left this
        show ζ.v (i f / v a) ≤ 1
        rw [div_eq_mul_inv, ζ.mul _ (hiR f (hηc.1 (hpowsub R0 hR0 _ hf))) _ (hvinv a), hvi, ← hres.2 f,
          mul_inv_le_iff₀ (hc0 a), one_mul]
        exact hfb.trans (hcb a).1
    have hB0 := apply_le_one_of_mem_adjoin ζ hgb
    obtain ⟨R'', hR''spec, hR''c⟩ := hL.valuation_point.cen_ex (A := Algebra.adjoin k (cubeChartGenerators A i v N R0))
      (fun x hx => (hB0 x hx).1) (fun x hx => (hB0 x hx).2)
    have hqb : ∀ x ∈ cubeChart i R0 A.F.π v N, ζ.v x ≤ 1 := by
      intro x hx
      exact apply_le_one_of_isIntegral hL.base hL.icl hR''c (hqle R0 hR0 hηc.1 hx)
        (isIntegral_mono (hL.base.spec_iff.1 hR''spec).2.1 (mem_normalization_iff.1 hx))
    obtain ⟨R', hR'spec, hR'c⟩ := hL.valuation_point.cen_ex (A := cubeChart i R0 A.F.π v N) (hqle R0 hR0 hηc.1) hqb
    have hle : R0.map i ≤ R' := fun x hx => (hL.base.spec_iff.1 hR'spec).2.1
      (le_normalization _ (Algebra.subset_adjoin (Or.inl (Or.inl hx))))
    have hdom : Dominates R' (R0.map i) := by
      refine ⟨hle, fun x hx => ?_⟩
      obtain ⟨hx1, hx2⟩ := hx
      obtain ⟨f, hf, rfl⟩ := Subalgebra.mem_map.1 hx1
      refine ⟨hle hx1, fun hu => ?_⟩
      have hfU : ¬ IsUnitIn R0 f := fun hu' => hx2 ⟨hx1, (map_ne_zero i).2 hu'.2.1,
        by rw [← map_inv₀]; exact Subalgebra.mem_map.2 ⟨_, hu'.2.2, rfl⟩⟩
      have h1 : ζ.v (i f) < 1 := by rw [← hres.2 f]; exact ((hηc.2 f hf).2).2 hfU
      exact (((hR'c.2 _ (hle hx1)).2).1 h1) hu
    refine ⟨R', ?_, hR'c, hdom, hR'spec⟩
    rw [hc.X_eq]; exact ⟨R0, hR0, hdom, hR'spec⟩
  obtain ⟨R0, hR0, hηc⟩ := hη.2.2
  obtain ⟨R', hR', hR'c, -⟩ := hcen R0 hR0 hηc
  exact ⟨⟨hζBX, hπ1, R', hR', hR'c⟩, hcen⟩

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussPointsOfCubes

end CubeChartGenerators

section GaussNormBoundedOnPolydisc

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussPointsOfCubes
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ι : Type}

def CoeffsIn (S : Subalgebra k K) (P : MvPolynomial ι K) : Prop := ∀ d, P.coeff d ∈ S

theorem exists_coeffsIn_eval₂_eq_of_mem_adjoin (S : Subalgebra k K) (i : K →ₐ[k] K') (v : ι → K') {x : K'}
    (hx : x ∈ Algebra.adjoin k (i '' (S : Set K) ∪ Set.range v)) :
    ∃ P : MvPolynomial ι K, CoeffsIn S P ∧ MvPolynomial.eval₂ (i : K →+* K') v P = x := by
  classical
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨f, hf, rfl⟩ | ⟨a, rfl⟩
    · refine ⟨MvPolynomial.C f, fun d => ?_, by simp⟩
      rw [MvPolynomial.coeff_C]
      split_ifs
      · exact hf
      · exact S.zero_mem
    · refine ⟨MvPolynomial.X a, fun d => ?_, by simp⟩
      rw [MvPolynomial.coeff_X']
      split_ifs
      · exact S.one_mem
      · exact S.zero_mem
  | algebraMap c =>
    refine ⟨MvPolynomial.C (algebraMap k K c), fun d => ?_, by simp⟩
    rw [MvPolynomial.coeff_C]
    split_ifs
    · exact S.algebraMap_mem c
    · exact S.zero_mem
  | add x y _ _ hx hy =>
    obtain ⟨P, hP, rfl⟩ := hx
    obtain ⟨Q, hQ, rfl⟩ := hy
    exact ⟨P + Q, fun d => by rw [MvPolynomial.coeff_add]; exact S.add_mem (hP d) (hQ d), by simp⟩
  | mul x y _ _ hx hy =>
    obtain ⟨P, hP, rfl⟩ := hx
    obtain ⟨Q, hQ, rfl⟩ := hy
    exact ⟨P * Q, fun d => by
      rw [MvPolynomial.coeff_mul]; exact S.sum_mem fun x _ => S.mul_mem (hP _) (hQ _), by simp⟩
end

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

theorem isBoundedOnPolydisc_zero {σ : Type} (w : SeminormPoint k K) (ρ : σ → ℝ) {t : ℝ} (ht : 0 ≤ t) : IsBoundedOnPolydisc w ρ (0 : MvPowerSeries σ K) t :=
  ⟨fun d => by rw [map_zero]; exact w.R.zero_mem, fun d => by rw [map_zero, apply_zero, zero_mul]; exact ht⟩

theorem isBoundedOnPolydisc_one (hGaussBoundRules : GaussBoundRules k) {σ : Type} (w : SeminormPoint k K) {ρ : σ → ℝ} (hρ : ∀ s, 0 ≤ ρ s) :
    IsBoundedOnPolydisc w ρ (1 : MvPowerSeries σ K) 1 := by
  have h := (hGaussBoundRules.const hρ).1 1 w.R.one_mem
  rw [map_one, w.one] at h
  exact h

theorem isBoundedOnPolydisc_pow (hGaussBoundRules : GaussBoundRules k) {σ : Type} {w : SeminormPoint k K} {ρ : σ → ℝ} (hρ : ∀ s, 0 ≤ ρ s) {F : MvPowerSeries σ K}
    {t : ℝ} (hF : IsBoundedOnPolydisc w ρ F t) (n : ℕ) : IsBoundedOnPolydisc w ρ (F ^ n) (t ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact isBoundedOnPolydisc_one hGaussBoundRules w hρ
  | succ n ih => rw [pow_succ, pow_succ]; exact hGaussBoundRules.mul hρ ih hF

theorem isBoundedOnPolydisc_prod (hGaussBoundRules : GaussBoundRules k) {σ α : Type} {w : SeminormPoint k K} {ρ : σ → ℝ} (hρ : ∀ s, 0 ≤ ρ s)
    (s : Finset α) (F : α → MvPowerSeries σ K) (t : α → ℝ) (h : ∀ a ∈ s, IsBoundedOnPolydisc w ρ (F a) (t a)) :
    IsBoundedOnPolydisc w ρ (∏ a ∈ s, F a) (∏ a ∈ s, t a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty]; exact isBoundedOnPolydisc_one hGaussBoundRules w hρ
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact hGaussBoundRules.mul hρ (h a (Finset.mem_insert_self a s)) (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem isBoundedOnPolydisc_sum (hGaussBoundRules : GaussBoundRules k) {σ α : Type} {w : SeminormPoint k K} {ρ : σ → ℝ} (hρ : ∀ s, 0 ≤ ρ s)
    (s : Finset α) (F : α → MvPowerSeries σ K) {t : ℝ} (ht : 0 ≤ t) (h : ∀ a ∈ s, IsBoundedOnPolydisc w ρ (F a) t) :
    IsBoundedOnPolydisc w ρ (∑ a ∈ s, F a) t := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact isBoundedOnPolydisc_zero w ρ ht
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hGaussBoundRules.add hρ (h a (Finset.mem_insert_self a s)) (ih fun b hb => h b (Finset.mem_insert_of_mem hb))).1

theorem radiusPow_one {σ : Type} (hGaussBoundRules : GaussBoundRules k) (d : σ →₀ ℕ) : radiusPow (fun _ => (1 : ℝ)) d = 1 := by
  rw [hGaussBoundRules.rp_const, one_pow]

theorem gaussNorm_eq_of_isBoundedOnPolydisc (hGaussBoundRules : GaussBoundRules k) {σ : Type} {w : SeminormPoint k K} {F : MvPowerSeries σ K} {f : K}
    (hF : IsBoundedOnPolydisc w (fun _ => 1) F (w.v f)) (h0 : constantCoeff F = f) : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w F = w.v f := by
  have hle : ∀ d, w.v (coeff d F) ≤ w.v f := fun d => by
    have h := hF.2 d
    rwa [radiusPow_one hGaussBoundRules, mul_one] at h
  apply le_antisymm
  · exact ciSup_le hle
  · have h : w.v (coeff 0 F) ≤ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w F := le_ciSup (f := fun d => w.v (coeff d F)) ⟨w.v f, by
      rintro _ ⟨d, rfl⟩; exact hle d⟩ 0
    rwa [coeff_zero_eq_constantCoeff_apply, h0] at h

theorem isBoundedOnPolydisc_of_gaussNorm_eq (hGaussBoundRules : GaussBoundRules k) {σ : Type} {w : SeminormPoint k K} {R : Subalgebra k K} (hc : w.HasCenterOn R) {F : MvPowerSeries σ K}
    {f : K} (hF : HasCoeffsIn R F) (hg : w.v f = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm w F) : IsBoundedOnPolydisc w (fun _ => 1) F (w.v f) := by
  refine ⟨fun d => hc.1 (hF d), fun d => ?_⟩
  rw [radiusPow_one hGaussBoundRules, mul_one, hg]
  exact le_ciSup (f := fun d => w.v (coeff d F)) ⟨1, by rintro _ ⟨d, rfl⟩; exact (hc.2 _ (hF d)).1⟩ d
end

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussPointsOfCubes

end GaussNormBoundedOnPolydisc

end GaussNormBoundedOnPolydisc

section GaussPointOfGaussExtension

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussPointsOfCubes
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ι : Type}

theorem radiusPow_eq_prod (c : ι → ℝ) (d : ι →₀ ℕ) : radiusPow c d = ∏ a ∈ d.support, c a ^ d a := rfl

theorem isBoundedOnPolydisc_of_mem_adjoin (hGaussBoundRules : GaussBoundRules k) {i : K →ₐ[k] K'} {v : ι → K'} {c : ι → ℝ} {η : SeminormPoint k K} {ζ : SeminormPoint k K'}
    (hG : IsGaussExtension i v c η ζ) {σ : Type} (τ' : PowerSeriesHom k K' σ)
    (h1 : ∀ f ∈ η.R, IsBoundedOnPolydisc ζ (fun _ => 1) (τ' (i f)) (η.v f)) (h2 : ∀ a, IsBoundedOnPolydisc ζ (fun _ => 1) (τ' (v a)) (c a)) :
    ∀ x ∈ Algebra.adjoin k (i '' (η.R : Set K) ∪ Set.range v), IsBoundedOnPolydisc ζ (fun _ => 1) (τ' x) (ζ.v x) := by
  intro x hx
  obtain ⟨P, hP, rfl⟩ := exists_coeffsIn_eval₂_eq_of_mem_adjoin η.R i v hx
  have hρ : ∀ _ : σ, (0 : ℝ) ≤ 1 := fun _ => zero_le_one
  have hval := hG.2.2.2 P hP
  rw [MvPolynomial.eval₂_eq, map_sum]
  refine isBoundedOnPolydisc_sum hGaussBoundRules hρ _ _ (ζ.nonneg _) fun d _ => ?_
  rw [map_mul, map_prod]
  have hp : IsBoundedOnPolydisc ζ (fun _ => 1) (∏ a ∈ d.support, τ' (v a ^ d a)) (∏ a ∈ d.support, c a ^ d a) :=
    isBoundedOnPolydisc_prod hGaussBoundRules hρ _ _ _ fun a _ => by rw [map_pow]; exact isBoundedOnPolydisc_pow hGaussBoundRules hρ (h2 a) _
  have hm := hGaussBoundRules.mul hρ (h1 _ (hP d)) hp
  refine hGaussBoundRules.mono hm (fun s => ⟨hρ s, le_rfl⟩) ?_
  have h := hval d
  rw [radiusPow_eq_prod, MvPolynomial.eval₂_eq] at h
  exact h
end

variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem isInvariantUnderUnitPolydisc_of_gaussNorm_eq (hL : BallAppending.CommutativeAlgebraHypotheses k) (hFc : BallAppending.FamilyHypotheses k) (hGaussBoundRules : GaussBoundRules k) (A : LocalizedFrame k) (η : A.Point) (R : Subalgebra k A.K)
    (hR : R ∈ A.space) (hηc : η.HasCenterOn R) (hηX : η.R ∈ A.space) (l : List (LocalPresentation k A.K)) (hl : A.c.IsPresentationWordAt R l)
    (hg : ∀ f ∈ R, η.v f = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.gaussNorm η ((wordExpansion l).τ f)) (τh : PowerSeriesHom k A.K (wordExpansion l).σ) (hτ : ∀ f, τh f = (wordExpansion l).τ f)
    (hm : IsConstantCoeffSection τh) : IsInvariantUnderUnitPolydisc η τh := by
  have hX : IsNormalSeparatedVariety A.space := A.F.var
  have hkeep : Preserves (wordExpansion l).τ (R : Set A.K) := hFc.seriesExpansion_exists.word_keeps l R.zero_mem fun p hp =>
    (hFc.chainProperties.mapsCoeffsInto_of_isMember A.c hX A.F.inv hR ((hFc.chainProperties.word_ok A.c hR hl).1 p hp)).1
  have hloc : IsLocalizationOf R η.R :=
    (hL.base.spec_iff.1 ((hL.var.gen hX hR).2 ⟨hηX, hηc.1⟩)).2
  refine hGaussBoundRules.frac τh (fun _ => zero_le_one) hm hloc fun f hf => ?_
  rw [hτ]
  exact isBoundedOnPolydisc_of_gaussNorm_eq hGaussBoundRules hηc (hkeep f hf) (hg f hf)

theorem coeff_renameVars_eq_zero_or_exists {K : Type u} [Field K] {σ σ' : Type} (e : σ → σ') (F : MvPowerSeries σ K) (d' : σ' →₀ ℕ) :
    coeff d' (renameVars e F) = 0 ∨ ∃ d₀, coeff d' (renameVars e F) = coeff d₀ F := by
  unfold renameVars
  rw [show ∀ g : (σ' →₀ ℕ) → K, coeff d' (g : MvPowerSeries σ' K) = g d' from fun g => rfl]
  split_ifs with h
  · exact Or.inr ⟨_, rfl⟩
  · exact Or.inl rfl

theorem isGaussPoint_of_isGaussExtension (hL : BallAppending.CommutativeAlgebraHypotheses k) (hFc : BallAppending.FamilyHypotheses k) (hGaussBoundRules : GaussBoundRules k) (hGE : GaussExtensionProperties k) (hW : BallFamilies.CubeWordsExist k)
    (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ) (hc : IsCube A B i v N)
    (η : A.Point) (ζ : B.Point) (c : ι → ℝ) (hη : η ∈ A.F.tube A.space) (hcb : ∀ a, A.idealNorm A.F.π η ^ N a ≤ c a ∧ c a ≤ 1)
    (hG : IsGaussExtension i v c η ζ) (hisG : IsGaussPoint A η) : IsGaussPoint B ζ := by
  obtain ⟨htube, hcen⟩ := mem_tube_and_exists_center_of_isGaussExtension hL hGE A B i ι v N hc η ζ c hη hcb hG
  obtain ⟨-, R, hR, hηc, -, hηX, l, hl, hg⟩ := hisG
  obtain ⟨R', hR', hζc, hdom, -⟩ := hcen R hR hηc
  obtain ⟨l', hl', e, e', -, -, -, hτi, hτv⟩ := hW A B i ι v N hc R' hR' R hR hdom l hl
  obtain ⟨τh, hτh, hmh⟩ := hFc.seriesExpansion_exists.word_hom l
  obtain ⟨τh', hτh', hmh'⟩ := hFc.seriesExpansion_exists.word_hom l'
  have hfixA : IsInvariantUnderUnitPolydisc η τh := isInvariantUnderUnitPolydisc_of_gaussNorm_eq hL hFc hGaussBoundRules A η R hR hηc hηX l hl hg τh hτh hmh
  have hρ : ∀ _ : (wordExpansion l').σ, (0 : ℝ) ≤ 1 := fun _ => zero_le_one
  have hiR : ∀ f ∈ η.R, i f ∈ ζ.R := fun f hf => by rw [hG.1.1] at hf; exact hf
  have h1 : ∀ f ∈ η.R, IsBoundedOnPolydisc ζ (fun _ => 1) (τh' (i f)) (η.v f) := by
    intro f hf
    rw [hτh', hτi, ← hτh]
    have hb := hfixA f hf
    refine ⟨fun d' => ?_, fun d' => ?_⟩
    · rcases coeff_renameVars_eq_zero_or_exists e (MvPowerSeries.map i.toRingHom (τh f)) d' with h | ⟨d₀, h⟩
      · rw [h]; exact ζ.R.zero_mem
      · rw [h, MvPowerSeries.coeff_map]; exact hiR _ (hb.1 d₀)
    · rw [radiusPow_one hGaussBoundRules, mul_one]
      rcases coeff_renameVars_eq_zero_or_exists e (MvPowerSeries.map i.toRingHom (τh f)) d' with h | ⟨d₀, h⟩
      · rw [h, apply_zero]; exact η.nonneg f
      · rw [h, MvPowerSeries.coeff_map]
        have h4 := hb.2 d₀
        rw [radiusPow_one hGaussBoundRules, mul_one] at h4
        show ζ.v (i _) ≤ _
        rw [← hG.1.2]; exact h4
  have h2 : ∀ a, IsBoundedOnPolydisc ζ (fun _ => 1) (τh' (v a)) (c a) := by
    intro a
    rw [hτh', hτv]
    have hva : v a ∈ ζ.R := hG.2.1.1 (Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩))
    have h3 := hGaussBoundRules.mul hρ ((hGaussBoundRules.const hρ).1 (v a) hva)
      (hGaussBoundRules.add hρ (isBoundedOnPolydisc_one hGaussBoundRules ζ hρ) ((hGaussBoundRules.const hρ).2 (e' a))).1
    rwa [hG.2.2.1 a, mul_one] at h3
  have hfix : IsInvariantUnderUnitPolydisc ζ τh' := hGaussBoundRules.frac τh' hρ hmh' hG.2.1 (isBoundedOnPolydisc_of_mem_adjoin hGaussBoundRules hG τh' h1 h2)
  refine ⟨htube, R', hR', hζc, hζc.1, htube.1, l', hl', fun f hf => ?_⟩
  rw [← hτh']
  exact (gaussNorm_eq_of_isBoundedOnPolydisc hGaussBoundRules (hfix f (hζc.1 hf)) (hmh' f)).symm

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussPointsOfCubes

end GaussPointOfGaussExtension

section EmptyChain

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussPointsOfCubes
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem pullback_congr {W : BirationalSpace k K} {I J : IdealSheaf k K} (h : ∀ R ∈ W, I R = J R) : pullback W I = pullback W J := by
  funext S
  unfold pullback
  congr 1
  ext f
  constructor
  · rintro ⟨R, hR, hd, hf⟩
    exact ⟨R, hR, hd, h R hR ▸ hf⟩
  · rintro ⟨R, hR, hd, hf⟩
    exact ⟨R, hR, hd, (h R hR).symm ▸ hf⟩

theorem idealNorm_congr {W : BirationalSpace k K} {I J : IdealSheaf k K} (h : ∀ R ∈ W, I R = J R) (w : SeminormPoint k K) :
    idealNorm W I w = idealNorm W J w := by
  unfold idealNorm
  congr 1
  ext t
  constructor
  · rintro ⟨R, hR, hc, f, hf, rfl⟩
    exact ⟨R, hR, hc, f, h R hR ▸ hf, rfl⟩
  · rintro ⟨R, hR, hc, f, hf, rfl⟩
    exact ⟨R, hR, hc, f, (h R hR).symm ▸ hf, rfl⟩

theorem isAdmissibleIdeal_congr {j : ℕ} {F : TorusVarietyWithBoundary k K j} {W : BirationalSpace k K} {I J : IdealSheaf k K} (hI : F.IsAdmissibleIdeal W I)
    (h : ∀ R ∈ W, I R = J R) : F.IsAdmissibleIdeal W J := by
  refine ⟨fun A hA hAW => ?_, fun A hA hAi hAW => ?_, fun R hR => ?_⟩
  · obtain ⟨S, hS, hSA, hne, hJ⟩ := hI.1 A hA hAW
    exact ⟨S, hS, hSA, hne, fun R hR => (h R (hAW hR)).symm.trans (hJ R hR)⟩
  · obtain ⟨S, hSA, hhom, hJ⟩ := hI.2.1 A hA hAi hAW
    exact ⟨S, hSA, hhom, fun R hR => (h R (hAW hR)).symm.trans (hJ R hR)⟩
  · rw [← h R hR]
    exact hI.2.2 R hR

theorem modelControlsIdealAt_congr [Desingularization.LogResolution.FFiniteCharPos k] {j : ℕ} {F : TorusVarietyWithBoundary k K j} {s I J : IdealSheaf k K} (h : ∀ R ∈ F.X, I R = J R)
    (w : SeminormPoint k K) : ModelControlsIdealAt F s I w ↔ ModelControlsIdealAt F s J w := by
  unfold ModelControlsIdealAt
  rw [pullback_congr h, idealNorm_congr h]

theorem mul_mem_spanIn {R : Subalgebra k K} {S : Set K} {r x : K} (hr : r ∈ R) (hx : x ∈ spanIn R S) :
    r * x ∈ spanIn R S := by
  have hm : (⟨r, hr⟩ : R) • x ∈ Submodule.span R S := Submodule.smul_mem _ _ hx
  exact hm

theorem mulIdeal_principalIdeal (R : Subalgebra k K) (a b : K) : mulIdeal (principalIdeal a) (principalIdeal b) R = principalIdeal (a * b) R := by
  apply Set.Subset.antisymm
  · apply spanIn_subset_of_subset_spanIn
    rintro x ⟨x1, hx1, x2, hx2, rfl⟩
    obtain ⟨r1, hr1, rfl⟩ := mem_spanIn_singleton_iff.1 hx1
    obtain ⟨r2, hr2, rfl⟩ := mem_spanIn_singleton_iff.1 hx2
    exact mem_spanIn_singleton_iff.2 ⟨r1 * r2, R.mul_mem hr1 hr2, by ring⟩
  · apply spanIn_subset_of_subset_spanIn
    rintro x rfl
    exact subset_spanIn R _ ⟨a, subset_spanIn R _ rfl, b, subset_spanIn R _ rfl, rfl⟩

theorem principalIdeal_one (R : Subalgebra k K) : principalIdeal (1 : K) R = (R : Set K) := by
  ext x
  constructor
  · intro hx
    obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton_iff.1 hx
    rw [mul_one]
    exact hr
  · intro hx
    exact mem_spanIn_singleton_iff.2 ⟨x, hx, (mul_one x).symm⟩
end

section
variable {k : Type u} [Field k]

def emptyChain {K : Type u} [Field K] [Algebra k K] {j : ℕ} (F : TorusVarietyWithBoundary k K j) (c : PresentationChain F F.X) : PresentationChain F F.X where
  tor := c.tor
  isTor := c.isTor
  M := []
  πst := fun m hm => absurd hm (by simp)
  rad := fun m hm => absurd hm (by simp)
  commT := fun m hm => absurd hm (by simp)
  comm := List.Pairwise.nil
  unit := fun m hm => absurd hm (by simp)
  rat := fun m hm => absurd hm (by simp)

def withEmptyChain (A : LocalizedFrame k) : LocalizedFrame k := { K := A.K, j := A.j, F := A.F, c := emptyChain A.F A.c, pp := A.pp }

theorem withEmptyChain_isStable_iff (A : LocalizedFrame k) (J : IdealSheaf k A.K) : (withEmptyChain A).IsStable J ↔ A.F.IsAdmissibleIdeal A.space J :=
  ⟨fun h => h.1, fun h => ⟨h, fun m hm => absurd hm (List.not_mem_nil (a := m))⟩⟩

theorem isCube_withEmptyChain {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι] {v : ι → B.K} {N : ι → ℕ}
    (hc : IsCube A B i v N) : IsCube (withEmptyChain A) (withEmptyChain B) i v N :=
  ⟨hc.pos, hc.indep, hc.gen, hc.X_eq, hc.π_eq, hc.wt, List.Forall₂.nil⟩
end

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussPointsOfCubes

end EmptyChain

section MonomialIdealSum

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussPointsOfCubes
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u

variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

section
variable {A B : LocalizedFrame k} (i : A.K →ₐ[k] B.K) {ι : Type} [Fintype ι] (v : ι → B.K) (J : (ι → ℕ) → IdealSheaf k A.K)

def monomial (d : ι → ℕ) : B.K := ∏ b, v b ^ d b

theorem spanIn_image_mul_monomial_eq_mulIdeal (R : Subalgebra k B.K) (a : ι → ℕ) :
    spanIn R ((fun g => g * monomial v a) '' pullbackIdeal i A.space (J a) R) = mulIdeal (pullbackIdeal i A.space (J a)) (principalIdeal (monomial v a)) R := by
  apply Set.Subset.antisymm
  · apply spanIn_subset_of_subset_spanIn
    rintro x ⟨g, hg, rfl⟩
    exact subset_spanIn R _ ⟨g, hg, monomial v a, subset_spanIn R _ rfl, rfl⟩
  · apply spanIn_subset_of_subset_spanIn
    rintro x ⟨x1, hx1, x2, hx2, rfl⟩
    obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton_iff.1 hx2
    have : x1 * (r * monomial v a) = (r * x1) * monomial v a := by ring
    rw [this]
    exact subset_spanIn R _ ⟨r * x1, mul_mem_spanIn hr hx1, rfl⟩

theorem monomialIdealSum_singleton (R : Subalgebra k B.K) (a : ι → ℕ) :
    monomialIdealSum A B i v {a} J R = mulIdeal (pullbackIdeal i A.space (J a)) (principalIdeal (monomial v a)) R := by
  unfold monomialIdealSum
  rw [← spanIn_image_mul_monomial_eq_mulIdeal]
  congr 1
  ext x; simp [monomial]

theorem monomialIdealSum_cons (R : Subalgebra k B.K) (a : ι → ℕ) (D : Finset (ι → ℕ)) (h : a ∉ D) :
    monomialIdealSum A B i v (Finset.cons a D h) J R = addIdeal (mulIdeal (pullbackIdeal i A.space (J a)) (principalIdeal (monomial v a))) (monomialIdealSum A B i v D J) R := by
  show spanIn R _ = spanIn R (_ ∪ _)
  rw [← spanIn_image_mul_monomial_eq_mulIdeal]
  apply Set.Subset.antisymm
  · apply spanIn_subset_of_subset_spanIn
    intro x hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨d, hd, hxd⟩ := hx
    rcases Finset.mem_cons.1 hd with rfl | hd
    · exact subset_spanIn R _ (Or.inl (subset_spanIn R _ hxd))
    · exact subset_spanIn R _ (Or.inr (subset_spanIn R _ (Set.mem_biUnion hd hxd)))
  · apply spanIn_subset_of_subset_spanIn
    rintro x (hx | hx)
    · refine spanIn_subset_of_subset_spanIn (fun y hy => subset_spanIn R _ ?_) hx
      exact Set.mem_biUnion (Finset.mem_cons_self a D) hy
    · refine spanIn_subset_of_subset_spanIn (fun y hy => subset_spanIn R _ ?_) hx
      simp only [Set.mem_iUnion] at hy ⊢
      obtain ⟨d, hd, hyd⟩ := hy
      exact ⟨d, Finset.mem_cons.2 (Or.inr hd), hyd⟩
end

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussPointsOfCubes

end MonomialIdealSum

section IdealNormIntegralClosure

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussPointsOfCubes
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates
universe u

variable {k : Type u} [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem idealNorm_eq_of_integralClosure_eq (hL : BallAppending.CommutativeAlgebraHypotheses k) {K : Type u} [Field K] [Algebra k K] {W : BirationalSpace k K} (hW : IsNormalSeparatedVariety W)
    {I J : IdealSheaf k K} (hI : IsCoherentIdeal W I) (hJ : IsCoherentIdeal W J) (h : ∀ R ∈ W, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (I R) = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (J R)) (w : SeminormPoint k K)
    (hw : ∃ R ∈ W, w.HasCenterOn R) : idealNorm W I w = idealNorm W J w := by
  rw [← (hL.valuation_point.norm_ops (I := I) (J := I) hW hI hI hw).2.2.2.1,
    ← (hL.valuation_point.norm_ops (I := J) (J := J) hW hJ hJ hw).2.2.2.1]
  exact idealNorm_congr (fun R hR => h R hR) w

theorem controlsIdeal_iff_of_integralClosure_eq (hL : BallAppending.CommutativeAlgebraHypotheses k) (hC : BallAppending.OrderCalculus k) (A : LocalizedFrame k) {s I J : IdealSheaf k A.K} (hs : A.F.IsAdmissibleIdeal A.space s)
    (hI : A.F.IsAdmissibleIdeal A.space I) (hJ : A.F.IsAdmissibleIdeal A.space J) (h : ∀ R ∈ A.space, Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (I R) = Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.integralClosureIdeal R (J R)) {w : A.Point}
    (hw : w ∈ A.F.tube A.space) (hGd : IsLogRegularAtCenter A.F s w) : A.IsDominatedAt s I w ↔ A.IsDominatedAt s J w := by
  have hX : IsNormalSeparatedVariety A.space := A.F.var
  obtain ⟨R, hCn, hgood⟩ := hGd
  obtain ⟨η₁, hη₁, -, -, -, -, -, -, hB⟩ :=
    hC.ballPt A.K A.j A.F s A.pp hs w hw R hCn hgood 1 zero_le_one le_rfl
  have e1 : idealNorm A.F.X I w = idealNorm A.F.X J w := idealNorm_eq_of_integralClosure_eq hL hX hI.1 hJ.1 h w hw.2.2
  have e2 : ballSup A.F s I 1 w = ballSup A.F s J 1 w := by
    rw [← (hB I hI).1, ← (hB J hJ).1]
    exact idealNorm_eq_of_integralClosure_eq hL hX hI.1 hJ.1 h η₁ hη₁.2.2
  show ModelControlsIdealAt A.F s I w ↔ ModelControlsIdealAt A.F s J w
  rw [(hC.num A.K A.j A.F s I hs hI w hw).1, (hC.num A.K A.j A.F s J hs hJ w hw).1, e2]
  rw [e1]

theorem isAdmissibleIdeal_principalIdeal_monomial (hF : BallAppending.FamilyProperties k) (hC : BallAppending.OrderCalculus k) {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι]
    {v : ι → B.K} {N : ι → ℕ} (hc : IsCube A B i v N) (d : ι → ℕ) : B.F.IsAdmissibleIdeal B.space (principalIdeal (monomial v d)) := by
  have hc0 := isCube_withEmptyChain hc
  have hst := hC.see.st (withEmptyChain B)
  have hva : ∀ a, (withEmptyChain B).IsStable (principalIdeal (v a)) := fun a =>
    ((hF.cubeProperties (withEmptyChain A) (withEmptyChain B) i ι v N hc0).2.2.2.2.2.1 a).1
  have hone : B.F.IsAdmissibleIdeal B.space (principalIdeal (1 : B.K)) :=
    isAdmissibleIdeal_congr ((withEmptyChain_isStable_iff B _).1 hst.1) fun R _ => (principalIdeal_one R).symm
  have hpow : ∀ a (n : ℕ), B.F.IsAdmissibleIdeal B.space (principalIdeal (v a ^ n)) := by
    intro a n
    induction n with
    | zero => rw [pow_zero]; exact hone
    | succ n ih =>
      exact isAdmissibleIdeal_congr ((withEmptyChain_isStable_iff B _).1 ((hst.2.2 _ _ ((withEmptyChain_isStable_iff B _).2 ih) (hva a)).1))
        fun R _ => by rw [pow_succ]; exact mulIdeal_principalIdeal R _ _
  have hprod : ∀ s : Finset ι, B.F.IsAdmissibleIdeal B.space (principalIdeal (∏ b ∈ s, v b ^ d b)) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => rw [Finset.prod_empty]; exact hone
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact isAdmissibleIdeal_congr ((withEmptyChain_isStable_iff B _).1 ((hst.2.2 _ _ ((withEmptyChain_isStable_iff B _).2 (hpow a (d a))) ((withEmptyChain_isStable_iff B _).2 ih)).1))
        fun R _ => mulIdeal_principalIdeal R _ _
  exact hprod Finset.univ

theorem isInvariantUnderUnitBall_pullbackIdeal_of_isCube (hL : BallAppending.CommutativeAlgebraHypotheses k) (hF : BallAppending.FamilyProperties k) (hC : BallAppending.OrderCalculus k) (hH : HomogeneousComponentsOfStableIdeal k)
    (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι] (v : ι → B.K) (N : ι → ℕ) (hc : IsCube A B i v N)
    (s : IdealSheaf k A.K) (hs : A.F.IsAdmissibleIdeal A.space s) (η : A.Point) (ζ : B.Point) (hζt : ζ ∈ B.F.tube B.space)
    (hres : IsRestriction i ζ η) (hSA : IsInvariantUnderUnitBall A s η) : IsInvariantUnderUnitBall B (pullbackIdeal i A.space s) ζ := by
  have hc0 := isCube_withEmptyChain hc
  have hcf0 := hF.cubeProperties (withEmptyChain A) (withEmptyChain B) i ι v N hc0
  have hpullq : ∀ I : IdealSheaf k A.K, A.F.IsAdmissibleIdeal A.space I → B.F.IsAdmissibleIdeal B.space (pullbackIdeal i A.space I) := fun I hI =>
    (withEmptyChain_isStable_iff B _).1 (hcf0.2.2.2.1 I ((withEmptyChain_isStable_iff A I).2 hI))
  have hs' : B.F.IsAdmissibleIdeal B.space (pullbackIdeal i A.space s) := hpullq s hs
  have hGd : IsLogRegularAtCenter B.F (pullbackIdeal i A.space s) ζ := (hF.cubeGood A B i ι v N hc s hs ζ hζt η hres hSA.1).1
  refine ⟨hGd, fun J hJ => ?_⟩
  have hXB : IsNormalSeparatedVariety B.space := B.F.var
  have hXBo := isOpenIn_self hL.var hXB
  have hMB : B.F.IsNormalizedBlowup B.space := (hL.model.self B.F).1
  have hsee_pull : ∀ I : IdealSheaf k A.K, A.F.IsAdmissibleIdeal A.space I → B.IsDominatedAt (pullbackIdeal i A.space s) (pullbackIdeal i A.space I) ζ := fun I hI =>
    (hC.see.up (withEmptyChain A) (withEmptyChain B) i ι v N hc0 s I hs hI ζ hζt η hres hSA.1).2 (hSA.2 I hI)
  have hsee_mon : ∀ d : ι → ℕ, B.IsDominatedAt (pullbackIdeal i A.space s) (principalIdeal (monomial v d)) ζ := by
    intro d
    obtain ⟨R, hCn, -⟩ := id hGd
    refine hC.cn.pr_see B.pp hs' (isAdmissibleIdeal_principalIdeal_monomial hF hC hc d) hζt hGd ⟨R, hCn, monomial v d, ?_⟩
    obtain ⟨R0, hR0, -, -, -, -, -, -, hdom0⟩ := hCn.1
    apply Set.Subset.antisymm
    · apply spanIn_subset_of_subset_spanIn
      rintro x ⟨R1, -, hd1, hx⟩
      obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton_iff.1 hx
      exact mem_spanIn_singleton_iff.2 ⟨r, hd1.1 hr, rfl⟩
    · apply spanIn_subset_of_subset_spanIn
      rintro x rfl
      exact subset_spanIn R _ ⟨R0, hR0, hdom0, subset_spanIn R0 _ rfl⟩
  obtain ⟨D, Jd, n, hDne, hJd, hicl⟩ := hH (withEmptyChain A) (withEmptyChain B) i ι v N hc0 J ((withEmptyChain_isStable_iff B J).2 hJ)
  have hJdq : ∀ d, A.F.IsAdmissibleIdeal A.space (Jd d) := fun d => (withEmptyChain_isStable_iff A _).1 (hJd d)
  have hpiece : ∀ d, B.F.IsAdmissibleIdeal B.space (mulIdeal (pullbackIdeal i A.space (Jd d)) (principalIdeal (monomial v d))) ∧
      B.IsDominatedAt (pullbackIdeal i A.space s) (mulIdeal (pullbackIdeal i A.space (Jd d)) (principalIdeal (monomial v d))) ζ := fun d =>
    ⟨(hL.model.qops hMB hXBo (hpullq _ (hJdq d)) (isAdmissibleIdeal_principalIdeal_monomial hF hC hc d)).1,
     ((hC.see.ops B _ _ _ hs' (hpullq _ (hJdq d)) (isAdmissibleIdeal_principalIdeal_monomial hF hC hc d) ζ hζt).1).2
      ⟨hsee_pull _ (hJdq d), hsee_mon d⟩⟩
  have hind : ∀ D' : Finset (ι → ℕ), D'.Nonempty → B.F.IsAdmissibleIdeal B.space (monomialIdealSum (withEmptyChain A) (withEmptyChain B) i v D' Jd) ∧
      B.IsDominatedAt (pullbackIdeal i A.space s) (monomialIdealSum (withEmptyChain A) (withEmptyChain B) i v D' Jd) ζ := by
    intro D' hD'
    induction hD' using Finset.Nonempty.cons_induction with
    | singleton a =>
      have e : ∀ R ∈ B.F.X, mulIdeal (pullbackIdeal i A.space (Jd a)) (principalIdeal (monomial v a)) R = monomialIdealSum (withEmptyChain A) (withEmptyChain B) i v {a} Jd R :=
        fun R _ => (monomialIdealSum_singleton (A := withEmptyChain A) (B := withEmptyChain B) i v Jd R a).symm
      exact ⟨isAdmissibleIdeal_congr (hpiece a).1 e, (modelControlsIdealAt_congr e ζ).1 (hpiece a).2⟩
    | cons a D' h hne ih =>
      have e : ∀ R ∈ B.F.X, addIdeal (mulIdeal (pullbackIdeal i A.space (Jd a)) (principalIdeal (monomial v a))) (monomialIdealSum (withEmptyChain A) (withEmptyChain B) i v D' Jd) R =
          monomialIdealSum (withEmptyChain A) (withEmptyChain B) i v (Finset.cons a D' h) Jd R :=
        fun R _ => (monomialIdealSum_cons (A := withEmptyChain A) (B := withEmptyChain B) i v Jd R a D' h).symm
      have hq := (hL.model.qops hMB hXBo (hpiece a).1 ih.1).2.1
      have hse := ((hC.see.ops B _ _ _ hs' (hpiece a).1 ih.1 ζ hζt).2.1) (hpiece a).2 ih.2
      exact ⟨isAdmissibleIdeal_congr hq e, (modelControlsIdealAt_congr e ζ).1 hse⟩
  obtain ⟨hHq, hHs⟩ := hind D hDne
  have hmq : B.F.IsAdmissibleIdeal B.space (principalIdeal ((∏ b, v b) ^ n)) := by
    have := isAdmissibleIdeal_principalIdeal_monomial hF hC hc (fun _ => n)
    unfold monomial at this
    rwa [Finset.prod_pow] at this
  have hJm := (hL.model.qops hMB hXBo hJ hmq).1
  have hse2 : B.IsDominatedAt (pullbackIdeal i A.space s) (mulIdeal J (principalIdeal ((∏ b, v b) ^ n))) ζ :=
    (controlsIdeal_iff_of_integralClosure_eq hL hC B hs' hHq hJm hicl hζt hGd).1 hHs
  exact (((hC.see.ops B _ _ _ hs' hJ hmq ζ hζt).1).1 hse2).1

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussPointsOfCubes

end IdealNormIntegralClosure
