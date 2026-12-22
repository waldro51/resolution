module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.AlgHomExt
public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.GaussLocalization

@[expose] public section

section GaussExtensionOfInvariance

section GaussExtensionInvariance

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem radiusPow_one {σ : Type} (d : σ →₀ ℕ) : radiusPow (fun _ => (1 : ℝ)) d = 1 := by
  unfold radiusPow Finsupp.prod
  simp

theorem radiusPow_pos {ι : Type} {c : ι → ℝ} (hc : ∀ a, 0 < c a) (d : ι →₀ ℕ) : 0 < radiusPow c d := by
  unfold radiusPow Finsupp.prod
  exact Finset.prod_pos fun a _ => pow_pos (hc a) _

theorem isConstantCoeffSection_of_constantCoeff_eq (hB : PowerSeriesHomExtensionLaws k) {ι σ : Type} {i : K →ₐ[k] K'} {v : ι → K'} (hV : IsPureTranscendentalBy i v) (τ' : PowerSeriesHom k K' σ)
    (h1 : ∀ f, constantCoeff (τ' (i f)) = i f) (h2 : ∀ a, constantCoeff (τ' (v a)) = v a) : IsConstantCoeffSection τ' := by
  let φ : K' →ₐ[k] K' :=
    { (constantCoeff : MvPowerSeries σ K' →+* K').comp τ'.toRingHom with
      commutes' := fun r => by
        show constantCoeff (τ' (algebraMap k K' r)) = algebraMap k K' r
        rw [← i.commutes r]
        exact h1 _ }
  have hext := hB.hom_ext (Set.range i ∪ Set.range v) φ (AlgHom.id k K') hV.2 (by
    rintro _ (⟨f, rfl⟩ | ⟨a, rfl⟩)
    · exact h1 f
    · exact h2 a)
  intro f
  exact congrArg (fun g : K' →ₐ[k] K' => g f) hext

section
variable {ι : Type} {i : K →ₐ[k] K'} {v : ι → K'} {c : ι → ℝ} {η : SeminormPoint k K} {η' : SeminormPoint k K'}

theorem isBoundedOnPolydisc_zero {σ : Type} (w : SeminormPoint k K') (ρ : σ → ℝ) {t : ℝ} (ht : 0 ≤ t) : IsBoundedOnPolydisc w ρ (0 : MvPowerSeries σ K') t :=
  ⟨fun d => by rw [map_zero]; exact w.R.zero_mem, fun d => by rw [map_zero, toFun_zero, zero_mul]; exact ht⟩

theorem isBoundedOnPolydisc_pow (hGaussBoundRules : GaussBoundRules k) {σ : Type} {w : SeminormPoint k K'} {ρ : σ → ℝ} (hρ : ∀ s, 0 ≤ ρ s) {F : MvPowerSeries σ K'}
    {t : ℝ} (hF : IsBoundedOnPolydisc w ρ F t) (n : ℕ) : IsBoundedOnPolydisc w ρ (F ^ n) (t ^ n) := by
  induction n with
  | zero =>
    have h0 := (hGaussBoundRules.const hρ).1 1 w.R.one_mem
    rw [map_one, w.one] at h0
    rw [pow_zero, pow_zero]
    exact h0
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact hGaussBoundRules.mul hρ ih hF

theorem isBoundedOnPolydisc_prod (hGaussBoundRules : GaussBoundRules k) {σ α : Type} {w : SeminormPoint k K'} {ρ : σ → ℝ} (hρ : ∀ s, 0 ≤ ρ s)
    (s : Finset α) (F : α → MvPowerSeries σ K') (t : α → ℝ) (h : ∀ a ∈ s, IsBoundedOnPolydisc w ρ (F a) (t a)) :
    IsBoundedOnPolydisc w ρ (∏ a ∈ s, F a) (∏ a ∈ s, t a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 := (hGaussBoundRules.const hρ).1 1 w.R.one_mem
    rw [map_one, w.one] at h0
    rw [Finset.prod_empty, Finset.prod_empty]
    exact h0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact hGaussBoundRules.mul hρ (h a (Finset.mem_insert_self a s)) (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem isBoundedOnPolydisc_of_mem_adjoin (hGaussBoundRules : GaussBoundRules k) {σ : Type} {ρ : σ → ℝ} (hρ : ∀ s, 0 ≤ ρ s) (hG : IsGaussExtension i v c η η') (τ' : PowerSeriesHom k K' σ)
    (h1 : ∀ f ∈ η.R, IsBoundedOnPolydisc η' ρ (τ' (i f)) (η.v f)) (h2 : ∀ a, IsBoundedOnPolydisc η' ρ (τ' (v a)) (c a)) :
    ∀ x ∈ Algebra.adjoin k (i '' (η.R : Set K) ∪ Set.range v), IsBoundedOnPolydisc η' ρ (τ' x) (η'.v x) := by
  intro x hx
  obtain ⟨P, hP, rfl, -, hval⟩ := exists_eval₂_eq_and_toFun_eq_gaussNorm hG hx
  rw [hval, MvPolynomial.eval₂_eq, map_sum]
  have hsum : ∀ s : Finset (ι →₀ ℕ), IsBoundedOnPolydisc η' ρ (∑ d ∈ s,
      τ' ((i : K →+* K') (P.coeff d) * ∏ a ∈ d.support, v a ^ d a)) (gaussNorm c η P) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      exact isBoundedOnPolydisc_zero η' ρ (gaussNorm_nonneg c η P)
    | insert d s hd ih =>
      rw [Finset.sum_insert hd]
      refine (hGaussBoundRules.add hρ ?_ ih).1
      rw [map_mul, map_prod]
      have hp : IsBoundedOnPolydisc η' ρ (∏ a ∈ d.support, τ' (v a ^ d a)) (∏ a ∈ d.support, c a ^ d a) :=
        isBoundedOnPolydisc_prod hGaussBoundRules hρ _ _ _ fun a _ => by rw [map_pow]; exact isBoundedOnPolydisc_pow hGaussBoundRules hρ (h2 a) _
      have hm := hGaussBoundRules.mul hρ (h1 _ (hP d)) hp
      refine hGaussBoundRules.mono hm (fun s => ⟨hρ s, le_rfl⟩) ?_
      exact le_gaussNorm c η P d
  exact hsum _

theorem support_eq_top_iff_and_isUnitIn_vars (hV : IsPureTranscendentalBy i v) (hG : IsGaussExtension i v c η η') (hc : ∀ a, 0 < c a) :
    (η'.R = ⊤ ↔ η.R = ⊤) ∧ ∀ a, IsUnitIn η'.R (v a) := by
  have hva : ∀ a, v a ∈ η'.R := fun a => hG.2.1.1 (Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩))
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun a => isUnitIn_of_toFun_ne_zero η' (hva a) (by rw [hG.2.2.1 a]; exact (hc a).ne')⟩
  · exact eq_top_iff.2 fun x _ => by rw [hG.1.1, Subalgebra.mem_comap, h]; trivial
  · rw [eq_top_iff]
    intro x _
    obtain ⟨P, Q, hQ, rfl⟩ := exists_eq_eval₂_div_eval₂ i v hV x
    have hP : CoeffsIn η.R P := fun d => by rw [h]; trivial
    have hQ' : CoeffsIn η.R Q := fun d => by rw [h]; trivial
    obtain ⟨d, hd⟩ : ∃ d, Q.coeff d ≠ 0 := MvPolynomial.ne_zero_iff.mp hQ
    have hu0 : IsUnitIn η.R (Q.coeff d) := ⟨hQ' d, hd, by rw [h]; trivial⟩
    have hpos0 : 0 < η.v (Q.coeff d) := lt_of_le_of_ne (η.nonneg _) (Ne.symm (toFun_ne_zero_of_isUnitIn η hu0))
    have hpos : η'.v (MvPolynomial.eval₂ (i : K →+* K') v Q) ≠ 0 := by
      rw [(toFun_eval₂_eq_gaussNorm_of_isGaussExtension hG hQ').2]
      exact ne_of_gt (lt_of_lt_of_le (mul_pos hpos0 (radiusPow_pos hc d)) (le_gaussNorm c η Q d))
    have hu := isUnitIn_of_toFun_ne_zero η' (toFun_eval₂_eq_gaussNorm_of_isGaussExtension hG hQ').1 hpos
    rw [div_eq_mul_inv]
    exact η'.R.mul_mem (toFun_eval₂_eq_gaussNorm_of_isGaussExtension hG hP).1 hu.2.2

theorem isInvariantUnderPolydisc_iff_of_isExtensionFixing (hGaussBoundRules : GaussBoundRules k) (hB : PowerSeriesHomExtensionLaws k) {σ : Type} (hV : IsPureTranscendentalBy i v) (hG : IsGaussExtension i v c η η')
    (τ : PowerSeriesHom k K σ) (τ' : PowerSeriesHom k K' σ) {ρ : σ → ℝ} (hρ : ∀ s, 0 ≤ ρ s) (hτ : IsConstantCoeffSection τ) (hE : IsExtensionFixing i v τ τ') :
    IsInvariantUnderPolydisc η' ρ τ' ↔ IsInvariantUnderPolydisc η ρ τ := by
  have hif : ∀ f, f ∈ η.R ↔ i f ∈ η'.R := fun f => by rw [hG.1.1]; rfl
  have hv : ∀ f, η.v f = η'.v (i f) := hG.1.2
  have hva : ∀ a, v a ∈ η'.R := fun a => hG.2.1.1 (Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩))
  constructor
  · intro hF f hf
    have hb := hF (i f) ((hif f).1 hf)
    refine ⟨fun d => ?_, fun d => ?_⟩
    · have h := hb.1 d
      rw [hE.1] at h
      exact (hif _).2 h
    · have h := hb.2 d
      rw [hE.1] at h
      simp only [← hv] at h
      exact h
  · intro hF
    have hmv : IsConstantCoeffSection τ' := isConstantCoeffSection_of_constantCoeff_eq hB hV τ' (fun f => by
        rw [← coeff_zero_eq_constantCoeff_apply, hE.1, coeff_zero_eq_constantCoeff_apply, hτ f])
      (fun a => by rw [hE.2 a, constantCoeff_C])
    refine hGaussBoundRules.frac τ' hρ hmv hG.2.1 (isBoundedOnPolydisc_of_mem_adjoin hGaussBoundRules hρ hG τ' ?_ ?_)
    · intro f hf
      refine ⟨fun d => ?_, fun d => ?_⟩
      · rw [hE.1]
        exact (hif _).1 ((hF f hf).1 d)
      · rw [hE.1]
        simp only [← hv]
        exact (hF f hf).2 d
    · intro a
      rw [hE.2 a, ← hG.2.2.1 a]
      exact (hGaussBoundRules.const hρ).1 _ (hva a)

theorem isInvariantUnderUnitPolydisc_of_isGaussExtension (hGaussBoundRules : GaussBoundRules k) (hB : PowerSeriesHomExtensionLaws k) {σ : Type} (hV : IsPureTranscendentalBy i v) (hG : IsGaussExtension i v c η η')
    (τ' : PowerSeriesHom k K' σ) (h1 : ∀ f, τ' (i f) = C (i f)) (h2 : ∀ a, IsUnitMultiple (⊥ : Subalgebra (Desingularization.LogResolution.primeSubfield k) K') τ' (v a)) :
    IsInvariantUnderUnitPolydisc η' τ' := by
  have hρ : ∀ s : σ, (0 : ℝ) ≤ (fun _ => (1 : ℝ)) s := fun _ => zero_le_one
  have hif : ∀ f, f ∈ η.R ↔ i f ∈ η'.R := fun f => by rw [hG.1.1]; rfl
  have hva : ∀ a, v a ∈ η'.R := fun a => hG.2.1.1 (Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩))
  have hmv : IsConstantCoeffSection τ' := isConstantCoeffSection_of_constantCoeff_eq hB hV τ' (fun f => by rw [h1, constantCoeff_C])
    (fun a => by
      obtain ⟨u, -, hu0, he⟩ := h2 a
      rw [he, map_mul, hu0, mul_one, constantCoeff_C])
  refine hGaussBoundRules.frac τ' hρ hmv hG.2.1 (isBoundedOnPolydisc_of_mem_adjoin hGaussBoundRules hρ hG τ' ?_ ?_)
  · intro f hf
    rw [h1, hG.1.2 f]
    exact (hGaussBoundRules.const hρ).1 _ ((hif f).1 hf)
  · intro a
    obtain ⟨u, hu, hu0, he⟩ := h2 a
    rw [he]
    have hb1 : IsBoundedOnPolydisc η' (fun _ : σ => (1 : ℝ)) (C (v a) : MvPowerSeries σ K') (c a) := by
      rw [← hG.2.2.1 a]
      exact (hGaussBoundRules.const hρ).1 _ (hva a)
    have hb2 : IsBoundedOnPolydisc η' (fun _ : σ => (1 : ℝ)) u 1 :=
      ⟨fun d => (mem_support_and_toFun_le_one_of_mem_bot η' (mem_of_mem_primeSubfield_bot ⊥ (hu d))).1,
        fun d => by rw [radiusPow_one, mul_one]; exact (mem_support_and_toFun_le_one_of_mem_bot η' (mem_of_mem_primeSubfield_bot ⊥ (hu d))).2⟩
    have hm := hGaussBoundRules.mul hρ hb1 hb2
    rwa [mul_one] at hm

end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionProperties

end GaussExtensionInvariance

section MonicBoundedBy

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

section
variable {ι : Type} [DecidableEq ι]

def IsMonicBoundedBy (k : Type u) [Field k] {K' : Type u} [Field K'] [Algebra k K'] (F : MvPowerSeries ι K') (e : ι →₀ ℕ) : Prop :=
  (∀ m, coeff m F ≠ 0 → m ≤ e) ∧ coeff e F = 1 ∧ ∀ m, coeff m F ∈ (⊥ : Subalgebra k K')

theorem isMonicBoundedBy_one : IsMonicBoundedBy k (1 : MvPowerSeries ι K') 0 := by
  refine ⟨fun m h => ?_, by rw [coeff_one, if_pos rfl], fun m => ?_⟩
  · rw [coeff_one] at h
    split_ifs at h with h0
    · rw [h0]
    · exact absurd rfl h
  · rw [coeff_one]
    split_ifs
    · exact Subalgebra.one_mem _
    · exact Subalgebra.zero_mem _

theorem isMonicBoundedBy_mul {F G : MvPowerSeries ι K'} {e e' : ι →₀ ℕ} (hF : IsMonicBoundedBy k F e) (hG : IsMonicBoundedBy k G e') :
    IsMonicBoundedBy k (F * G) (e + e') := by
  refine ⟨fun m h => ?_, ?_, fun m => ?_⟩
  · rw [coeff_mul] at h
    obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [← hp]
    exact add_le_add (hF.1 _ (left_ne_zero_of_mul hne)) (hG.1 _ (right_ne_zero_of_mul hne))
  · rw [coeff_mul, Finset.sum_eq_single (e, e')]
    · rw [hF.2.1, hG.2.1, one_mul]
    · rintro ⟨a, b⟩ hp hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
      by_contra h
      have ha := hF.1 a (left_ne_zero_of_mul h)
      have hb := hG.1 b (right_ne_zero_of_mul h)
      have hp' : a + b = e + e' := hp
      have h1 : e ≤ a := by
        have : e + e' ≤ a + e' := by rw [← hp']; exact add_le_add le_rfl hb
        exact le_of_add_le_add_right this
      have h2 : e' ≤ b := by
        have : e + e' ≤ e + b := by rw [← hp']; exact add_le_add ha le_rfl
        exact le_of_add_le_add_left this
      exact hne (Prod.ext (le_antisymm ha h1) (le_antisymm hb h2))
    · intro h
      exfalso
      apply h
      simp
  · rw [coeff_mul]
    exact Subalgebra.sum_mem _ fun p _ => Subalgebra.mul_mem _ (hF.2.2 _) (hG.2.2 _)

theorem isMonicBoundedBy_one_add_X (a : ι) : IsMonicBoundedBy k (1 + X a : MvPowerSeries ι K') (Finsupp.single a 1) := by
  have hs : (Finsupp.single a 1 : ι →₀ ℕ) ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
  refine ⟨fun m h => ?_, ?_, fun m => ?_⟩
  · by_cases h1 : m = 0
    · rw [h1]; exact zero_le
    by_cases h2 : m = Finsupp.single a 1
    · rw [h2]
    rw [map_add, coeff_one, coeff_X, if_neg h1, if_neg h2, add_zero] at h
    exact absurd rfl h
  · rw [map_add, coeff_one, coeff_X, if_neg hs, if_pos rfl, zero_add]
  · rw [map_add, coeff_one, coeff_X]
    exact Subalgebra.add_mem _ (by split_ifs <;> simp) (by split_ifs <;> simp)

theorem isMonicBoundedBy_pow {F : MvPowerSeries ι K'} {e : ι →₀ ℕ} (hF : IsMonicBoundedBy k F e) (n : ℕ) : IsMonicBoundedBy k (F ^ n) (n • e) := by
  induction n with
  | zero => rw [pow_zero, zero_smul]; exact isMonicBoundedBy_one
  | succ n ih => rw [pow_succ, succ_nsmul]; exact isMonicBoundedBy_mul ih hF

theorem isMonicBoundedBy_prod {α : Type} (s : Finset α) (F : α → MvPowerSeries ι K') (e : α → ι →₀ ℕ)
    (h : ∀ a ∈ s, IsMonicBoundedBy k (F a) (e a)) : IsMonicBoundedBy k (∏ a ∈ s, F a) (∑ a ∈ s, e a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact isMonicBoundedBy_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact isMonicBoundedBy_mul (h a (Finset.mem_insert_self a s)) (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

noncomputable def onePlusXPow (K' : Type u) [Field K'] (d : ι →₀ ℕ) : MvPowerSeries ι K' :=
  ∏ a ∈ d.support, (1 + X a) ^ d a

theorem isMonicBoundedBy_onePlusXPow (d : ι →₀ ℕ) : IsMonicBoundedBy k (onePlusXPow K' d) d := by
  have key := isMonicBoundedBy_prod (k := k) d.support (fun a => (1 + X a : MvPowerSeries ι K') ^ d a)
    (fun a => d a • Finsupp.single a 1) (fun a _ => isMonicBoundedBy_pow (isMonicBoundedBy_one_add_X (k := k) a) _)
  have e : ∑ a ∈ d.support, d a • Finsupp.single a 1 = d := by
    conv_rhs => rw [← Finsupp.sum_single d]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [e] at key
  exact key

end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionProperties

end MonicBoundedBy

section GaussExtensionOfInvariance

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {i : K →ₐ[k] K'} {v : ι → K'} {η : SeminormPoint k K} {η' : SeminormPoint k K'}

theorem apply_eval₂_eq_sum_onePlusXPow (τ' : PowerSeriesHom k K' ι) (h1 : ∀ f, τ' (i f) = C (i f))
    (h2 : ∀ a, τ' (v a) = C (v a) * (1 + X a)) (P : MvPolynomial ι K) :
    τ' (MvPolynomial.eval₂ (i : K →+* K') v P) =
      ∑ d ∈ P.support, C ((i : K →+* K') (P.coeff d) * ∏ a ∈ d.support, v a ^ d a) * onePlusXPow K' d := by
  have h1' : ∀ f, τ' ((i : K →+* K') f) = C ((i : K →+* K') f) := h1
  rw [MvPolynomial.eval₂_eq, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [map_mul, map_prod, h1', map_mul, map_prod, onePlusXPow, mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [map_pow, h2, mul_pow, map_pow]

theorem isGaussExtension_of_isInvariantUnderUnitPolydisc (τ' : PowerSeriesHom k K' ι) (S : Subalgebra k K) (hR : IsRestriction i η' η) (hS : IsLocalizationOf S η.R)
    (hS' : IsLocalizationOf (Algebra.adjoin k (i '' (S : Set K) ∪ Set.range v)) η'.R)
    (h1 : ∀ f, τ' (i f) = C (i f)) (h2 : ∀ a, τ' (v a) = C (v a) * (1 + X a)) (hF : IsInvariantUnderUnitPolydisc η' τ') :
    IsGaussExtension i v (fun a => η'.v (v a)) η η' := by
  have hva : ∀ a, v a ∈ η'.R := fun a => hS'.1 (Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩))
  have hif : ∀ f ∈ η.R, (i : K →+* K') f ∈ η'.R := fun f hf => by rw [hR.1] at hf; exact hf
  have hle : Algebra.adjoin k (i '' (S : Set K) ∪ Set.range v) ≤
      Algebra.adjoin k (i '' (η.R : Set K) ∪ Set.range v) :=
    Algebra.adjoin_mono (Set.union_subset_union_left _ (Set.image_mono hS.1))
  have hA : Algebra.adjoin k (i '' (η.R : Set K) ∪ Set.range v) ≤ η'.R := by
    refine Algebra.adjoin_le ?_
    rintro _ (⟨f, hf, rfl⟩ | ⟨a, rfl⟩)
    · exact hif f hf
    · exact hva a
  refine ⟨hR, ⟨hA, fun x hx => ?_⟩, fun a => rfl, ?_⟩
  · obtain ⟨a, ha, b, hb, hu, rfl⟩ := hS'.2 x hx
    exact ⟨a, hle ha, b, hle hb, hu, rfl⟩
  intro P hP
  obtain ⟨T, hT⟩ : ∃ T : (ι →₀ ℕ) → K', ∀ d, T d = (i : K →+* K') (P.coeff d) * ∏ a ∈ d.support, v a ^ d a :=
    ⟨_, fun _ => rfl⟩
  have hTm : ∀ d, T d ∈ η'.R := fun d => by
    rw [hT]; exact η'.R.mul_mem (hif _ (hP d)) (Subalgebra.prod_mem _ fun a _ => η'.R.pow_mem (hva a) _)
  have hTv : ∀ d, η'.v (T d) = η.v (P.coeff d) * radiusPow (fun a => η'.v (v a)) d := by
    intro d
    have hpr := toFun_prod η' d.support (fun a => v a ^ d a) (fun a _ => η'.R.pow_mem (hva a) _)
    have hvi : η'.v ((i : K →+* K') (P.coeff d)) = η.v (P.coeff d) := (hR.2 _).symm
    rw [hT, η'.mul _ (hif _ (hP d)) _ hpr.1, hpr.2, hvi]
    congr 1; unfold radiusPow Finsupp.prod; refine Finset.prod_congr rfl fun a _ => ?_; rw [toFun_pow η' (hva a)]
  obtain ⟨x, hxd⟩ : ∃ x, x = MvPolynomial.eval₂ (i : K →+* K') v P := ⟨_, rfl⟩
  rw [← hxd]
  have hx : x ∈ η'.R := by rw [hxd]; exact hA (eval₂_mem_adjoin_of_coeffsIn i v hP)
  have hy : ∀ m, coeff m (τ' x) = ∑ d ∈ P.support, T d * coeff m (onePlusXPow K' d) := by
    intro m; rw [hxd, apply_eval₂_eq_sum_onePlusXPow τ' h1 h2 P, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_; rw [coeff_C_mul, hT]
  have hyb : ∀ m, coeff m (τ' x) ∈ η'.R ∧ η'.v (coeff m (τ' x)) ≤ η'.v x := by
    intro m; have := hF x hx; refine ⟨this.1 m, ?_⟩; have h := this.2 m; rwa [radiusPow_one, mul_one] at h
  have hV0 : 0 ≤ η'.v x := η'.nonneg x
  have step : ∀ m, (∀ d ∈ P.support, m ≤ d → m ≠ d → η'.v (T d) ≤ η'.v x) → η'.v (T m) ≤ η'.v x := by
    intro m ih
    by_cases hm : m ∈ P.support
    · have e := hy m
      rw [← Finset.add_sum_erase P.support (fun d => T d * coeff m (onePlusXPow K' d)) hm] at e
      rw [(isMonicBoundedBy_onePlusXPow (k := k) m).2.1, mul_one] at e
      have hT' : T m = coeff m (τ' x) - ∑ d ∈ P.support.erase m, T d * coeff m (onePlusXPow K' d) := by
        rw [e]; ring
      have hs := toFun_sum_le η' (P.support.erase m) (fun d => T d * coeff m (onePlusXPow K' d)) hV0 (fun d hd => by
        have hb := mem_support_and_toFun_le_one_of_mem_bot η' ((isMonicBoundedBy_onePlusXPow (k := k) d).2.2 m)
        refine ⟨η'.R.mul_mem (hTm d) hb.1, ?_⟩
        rw [η'.mul _ (hTm d) _ hb.1]
        by_cases hu : coeff m (onePlusXPow K' d) = 0
        · rw [hu, toFun_zero, mul_zero]; exact hV0
        · have hmd := (isMonicBoundedBy_onePlusXPow (k := k) d).1 m hu
          have hd' := Finset.mem_erase.mp hd
          have := ih d hd'.2 hmd (Ne.symm hd'.1)
          calc η'.v (T d) * η'.v (coeff m (onePlusXPow K' d)) ≤ η'.v x * 1 :=
                mul_le_mul this hb.2 (η'.nonneg _) hV0
            _ = η'.v x := mul_one _)
      rw [hT']
      exact (toFun_sub_le_max η' (hyb m).1 hs.1).trans (max_le (hyb m).2 hs.2)
    · have : T m = 0 := by rw [hT, coeff_eq_zero_of_not_mem_support hm, map_zero, zero_mul]
      rw [this, toFun_zero]; exact hV0
  obtain ⟨deg, hdg⟩ : ∃ deg : (ι →₀ ℕ) → ℕ, ∀ m, deg m = ∑ a, m a := ⟨_, fun _ => rfl⟩
  have hdeg : ∀ m d, m ≤ d → m ≠ d → deg m < deg d := by
    intro m d hle hne
    rw [hdg, hdg]
    refine Finset.sum_lt_sum (fun a _ => hle a) ?_
    by_contra hc
    have hc' : ∀ a, d a ≤ m a := fun a => not_lt.mp (fun h => hc ⟨a, Finset.mem_univ a, h⟩)
    exact hne (Finsupp.ext fun a => le_antisymm (hle a) (hc' a))
  have main : ∀ n m, P.support.sup deg ≤ deg m + n → η'.v (T m) ≤ η'.v x := by
    intro n
    induction n with
    | zero =>
      intro m hm; refine step m fun d hd hle hne => absurd (Finset.le_sup (f := deg) hd) ?_
      have := hdeg m d hle hne; omega
    | succ n ih =>
      intro m hm; refine step m fun d hd hle hne => ih d ?_
      have := hdeg m d hle hne; omega
  intro d
  rw [← hTv d]
  exact main _ d (Nat.le_add_left _ _)

end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionProperties

end GaussExtensionOfInvariance

end GaussExtensionOfInvariance

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionProperties
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ι : Type}

noncomputable def groupLaw {L : Type u} [Field L] (n : ℕ) (T : L) (ε : Fin n → Bool) :
    Fin n → MvPowerSeries (Fin n ⊕ Fin n) L :=
  fun j => X (Sum.inl j) + X (Sum.inr j) + (if ε j then C T * X (Sum.inl j) * X (Sum.inr j) else 0)

theorem groupLaw_hasSubst {L : Type u} [Field L] (n : ℕ) (T : L) (ε : Fin n → Bool) :
    HasSubst (groupLaw n T ε) :=
  hasSubst_of_constantCoeff_zero (fun j => by unfold groupLaw; split_ifs <;> simp)

theorem groupLaw_map (i : K →ₐ[k] K') (n : ℕ) (T : K) (ε : Fin n → Bool) (j : Fin n) :
    (groupLaw n T ε j).map (i : K →+* K') = groupLaw n (i T) ε j := by
  unfold groupLaw
  split_ifs <;> simp

theorem coeff_compExpansion {σ₁ σ₂ : Type} (τ₁ : K → MvPowerSeries σ₁ K) (τ₂ : K → MvPowerSeries σ₂ K) (f : K)
    (d : (σ₁ ⊕ σ₂) →₀ ℕ) : coeff d (compExpansion τ₁ τ₂ f) =
      coeff (Finsupp.sumFinsuppEquivProdFinsupp d).1
        (τ₁ (coeff (Finsupp.sumFinsuppEquivProdFinsupp d).2 (τ₂ f))) :=
  rfl

theorem compExpansion_map {σ : Type} (i : K →ₐ[k] K') (τ' : K' → MvPowerSeries σ K') (τ : K → MvPowerSeries σ K)
    (h : ∀ f, τ' (i f) = (τ f).map (i : K →+* K')) (f : K) :
    compExpansion τ' τ' (i f) = (compExpansion τ τ f).map (i : K →+* K') := by
  ext d
  rw [coeff_compExpansion, h, coeff_map, coeff_map, coeff_compExpansion]
  show coeff _ (τ' (i _)) = _
  rw [h, coeff_map]

theorem eq_zero_iff_sumFinsuppEquivProdFinsupp_eq_zero {α β : Type} (d : (α ⊕ β) →₀ ℕ) :
    d = 0 ↔ (Finsupp.sumFinsuppEquivProdFinsupp d).1 = 0 ∧
      (Finsupp.sumFinsuppEquivProdFinsupp d).2 = 0 := by
  constructor
  · rintro rfl
    constructor <;> ext x <;> simp
  · rintro ⟨h1, h2⟩
    ext (x | x)
    · have := DFunLike.congr_fun h1 x
      simpa [Finsupp.fst_sumFinsuppEquivProdFinsupp] using this
    · have := DFunLike.congr_fun h2 x
      simpa [Finsupp.snd_sumFinsuppEquivProdFinsupp] using this

theorem compExpansion_C {σ₁ σ₂ : Type} (τ₁ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ₁ K)
    (τ₂ : K → MvPowerSeries σ₂ K) (x : K)
    (h₁ : τ₁ x = C x) (h₂ : τ₂ x = C x) : compExpansion τ₁ τ₂ x = C x := by
  classical
  ext d
  rw [coeff_compExpansion, h₂, coeff_C, coeff_C]
  by_cases hd2 : (Finsupp.sumFinsuppEquivProdFinsupp d).2 = 0
  · rw [if_pos hd2, h₁, coeff_C]
    by_cases hd1 : (Finsupp.sumFinsuppEquivProdFinsupp d).1 = 0
    · rw [if_pos hd1, if_pos ((eq_zero_iff_sumFinsuppEquivProdFinsupp_eq_zero d).2 ⟨hd1, hd2⟩)]
    · rw [if_neg hd1, if_neg (fun h => hd1 ((eq_zero_iff_sumFinsuppEquivProdFinsupp_eq_zero d).1 h).1)]
  · rw [if_neg hd2, map_zero, map_zero, if_neg (fun h => hd2 ((eq_zero_iff_sumFinsuppEquivProdFinsupp_eq_zero d).1 h).2)]

theorem compExpansion_eq_subst_groupLaw_of_extension (hSA : PowerSeriesMapProperties k) (hPowerSeriesHomExtensionLaws : PowerSeriesHomExtensionLaws k) (i : K →ₐ[k] K') (v : ι → K')
    (hQ2 : IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤)
    (n : ℕ) (τ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin n) K)
    (τ' : K' →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin n) K') (T : K)
    (ε : Fin n → Bool) (hp : ∀ f, compExpansion τ τ f = subst (groupLaw n T ε) (τ f))
    (hi : ∀ f, τ' (i f) = (τ f).map (i : K →+* K'))
    (hv : ∀ a, τ' (v a) = C (v a)) : ∀ f, compExpansion τ' τ' f = subst (groupLaw n (i T) ε) (τ' f) := by
  classical
  haveI : IsDomain (MvPowerSeries (Fin n ⊕ Fin n) K') := NoZeroDivisors.to_isDomain _
  obtain ⟨φ, hφ⟩ := hSA.exists_powerSeriesHom_compose τ' τ'
  let ψ : K' →ₐ[(⊥ : Subfield k)] MvPowerSeries (Fin n ⊕ Fin n) K' :=
    ((substAlgHom (groupLaw_hasSubst n (i T) ε)).restrictScalars (⊥ : Subfield k)).comp τ'
  have hψ : ∀ f, ψ f = subst (groupLaw n (i T) ε) (τ' f) := fun f => by
    simp [ψ]
  have key := hPowerSeriesHomExtensionLaws.algHom_ext_of_range_algebraMap_subset (Set.range i ∪ Set.range v) φ ψ hQ2 (by
    rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · rw [hφ, hψ, compExpansion_map i τ' τ hi a, hp a, hi, map_subst (groupLaw_hasSubst _ _ _)]
      congr 1
      funext j
      exact groupLaw_map i n T ε j
    · rw [hφ, hψ, hv, compExpansion_C τ' τ' (v a) (hv a) (hv a)]
      have e : (C (v a) : MvPowerSeries (Fin n) K') = algebraMap K' _ (v a) := by
        rw [MvPowerSeries.algebraMap_apply]; simp
      rw [e, ← coe_substAlgHom (groupLaw_hasSubst n (i T) ε), AlgHom.commutes,
        MvPowerSeries.algebraMap_apply]
      simp)
  intro f
  rw [← hφ, key, hψ]

theorem exists_isConstantCoeffSection_extension (hPowerSeriesHomExtensionLaws : PowerSeriesHomExtensionLaws k) {i : K →ₐ[k] K'} {v : ι → K'} (hV : IsPureTranscendentalBy i v) {σ : Type}
    (τ : PowerSeriesHom k K σ)
    (hτ : IsConstantCoeffSection τ) : ∃ τ' : PowerSeriesHom k K' σ, IsConstantCoeffSection τ' ∧ (∀ f, τ' (i f) = (τ f).map (i : K →+* K')) ∧
      ∀ a, τ' (v a) = C (v a) := by
  let ψ : K →ₐ[(⊥ : Subfield k)] MvPowerSeries σ K' :=
    { (MvPowerSeries.map (i : K →+* K')).comp τ.toRingHom with
      commutes' := fun r => by simp [MvPowerSeries.algebraMap_apply] }
  have hψ : ∀ f, ψ f = (τ f).map (i : K →+* K') := fun _ => rfl
  obtain ⟨τ', h1, h2, h3⟩ := hPowerSeriesHomExtensionLaws.ext i v ψ (fun a => C (v a)) hV.1 hV.2
    (fun f => by rw [hψ, constantCoeff_map, hτ f]; rfl) (fun a => by simp)
  exact ⟨τ', h1, fun f => by rw [h2, hψ], h3⟩

theorem exists_isExtensionFixing_and_localPresentation (hSA : PowerSeriesMapProperties k) (hPowerSeriesHomExtensionLaws : PowerSeriesHomExtensionLaws k) {i : K →ₐ[k] K'} {v : ι → K'} (hV : IsPureTranscendentalBy i v) :
    (∀ {σ : Type} (τ : PowerSeriesHom k K σ), IsConstantCoeffSection τ → ∃ τ' : PowerSeriesHom k K' σ, IsConstantCoeffSection τ' ∧ IsExtensionFixing i v τ τ') ∧
    ∀ p : LocalPresentation k K, ∃ p' : LocalPresentation k K', InducesFixingVariables i v p p' ∧ (p.IsGroupLaw → p'.IsGroupLaw) := by
  refine ⟨fun τ hτ => ?_, fun p => ?_⟩
  · obtain ⟨τ', h1, h2, h3⟩ := exists_isConstantCoeffSection_extension hPowerSeriesHomExtensionLaws hV τ hτ
    exact ⟨τ', h1, fun f d => by rw [h2, coeff_map]; rfl, h3⟩
  · obtain ⟨N, τ, id0, T, ε, fixT⟩ := p
    obtain ⟨τ', h1, h2, h3⟩ := exists_isConstantCoeffSection_extension hPowerSeriesHomExtensionLaws hV τ id0
    have fixT' : τ' (i T) = C (i T) := by rw [h2, fixT, map_C]; rfl
    refine ⟨⟨N, τ', h1, i T, ε, fixT'⟩,
      ⟨⟨rfl, fun a => rfl, ⟨Algebra.mem_top, rfl⟩, fun f d => ⟨Algebra.mem_top, ?_⟩⟩, h3⟩, ?_⟩
    · show coeff d (τ' (i (f : K))) =
        i (coeff (Finsupp.equivMapDomain (finCongr rfl) d) (τ (f : K)))
      have e : Finsupp.equivMapDomain (finCongr rfl) d = d := by ext x; simp
      rw [h2, coeff_map, e]; rfl
    · intro hg
      exact compExpansion_eq_subst_groupLaw_of_extension hSA hPowerSeriesHomExtensionLaws i v hV.2 N τ τ' T ε hg h2 h3
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.GaussExtensionProperties
