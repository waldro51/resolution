module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.BallBoundProperties

@[expose] public section

section PolydiscGaussNorm

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.PushedValuationIsInvariant
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}

noncomputable def gaussNormTerm (w : SeminormPoint k K) (ρ : σ → ℝ) (F : MvPowerSeries σ K) (d : σ →₀ ℕ) : ℝ := w.v (coeff d F) * radiusPow ρ d

noncomputable def gaussNorm (w : SeminormPoint k K) (ρ : σ → ℝ) (F : MvPowerSeries σ K) : ℝ := ⨆ d, gaussNormTerm w ρ F d

lemma radiusPow_nonneg {ρ : σ → ℝ} (hρ : ∀ i, 0 ≤ ρ i) (d : σ →₀ ℕ) : 0 ≤ radiusPow ρ d := by
  unfold radiusPow
  exact Finset.prod_nonneg fun i _ => pow_nonneg (hρ i) _

lemma radiusPow_zero (ρ : σ → ℝ) : radiusPow ρ 0 = 1 := by simp [radiusPow]

lemma gaussNormTerm_nonneg {w : SeminormPoint k K} {ρ : σ → ℝ} (hρ : ∀ i, 0 ≤ ρ i) (F : MvPowerSeries σ K) (d : σ →₀ ℕ) :
    0 ≤ gaussNormTerm w ρ F d := mul_nonneg (w.nonneg _) (radiusPow_nonneg hρ d)

lemma toFun_zero (w : SeminormPoint k K) : w.v 0 = 0 := by
  have h := w.supp 0 (Subalgebra.zero_mem _)
  exact h.2 (fun h' => h'.2.1 rfl)

lemma gaussNorm_le_of_isBoundedOnPolydisc {w : SeminormPoint k K} {ρ : σ → ℝ} {F : MvPowerSeries σ K} {t : ℝ} (h : IsBoundedOnPolydisc w ρ F t) : gaussNorm w ρ F ≤ t :=
  ciSup_le h.2

lemma bddAbove_range_gaussNormTerm {w : SeminormPoint k K} {ρ : σ → ℝ} {F : MvPowerSeries σ K} {t : ℝ} (h : IsBoundedOnPolydisc w ρ F t) :
    BddAbove (Set.range (gaussNormTerm w ρ F)) := ⟨t, by rintro _ ⟨d, rfl⟩; exact h.2 d⟩

lemma gaussNormTerm_le_gaussNorm {w : SeminormPoint k K} {ρ : σ → ℝ} {F : MvPowerSeries σ K} (hb : BddAbove (Set.range (gaussNormTerm w ρ F))) (d : σ →₀ ℕ) :
    gaussNormTerm w ρ F d ≤ gaussNorm w ρ F := le_ciSup hb d

lemma isBoundedOnPolydisc_gaussNorm {w : SeminormPoint k K} {ρ : σ → ℝ} {F : MvPowerSeries σ K} {t : ℝ} (h : IsBoundedOnPolydisc w ρ F t) : IsBoundedOnPolydisc w ρ F (gaussNorm w ρ F) :=
  ⟨h.1, fun d => gaussNormTerm_le_gaussNorm (bddAbove_range_gaussNormTerm h) d⟩

lemma gaussNorm_nonneg {w : SeminormPoint k K} {ρ : σ → ℝ} (hρ : ∀ i, 0 ≤ ρ i) {F : MvPowerSeries σ K} {t : ℝ} (h : IsBoundedOnPolydisc w ρ F t) :
    0 ≤ gaussNorm w ρ F := le_trans (gaussNormTerm_nonneg hρ F 0) (gaussNormTerm_le_gaussNorm (bddAbove_range_gaussNormTerm h) 0)

lemma iSup_mul_iSup_le {f g : (σ →₀ ℕ) → ℝ} (hf : ∀ d, 0 ≤ f d) (hg : ∀ d, 0 ≤ g d) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ d e, f d * g e ≤ t) : (⨆ d, f d) * (⨆ e, g e) ≤ t := by
  rcases (Real.iSup_nonneg hg).lt_or_eq with hG | hG
  · rw [← le_div_iff₀ hG]
    refine ciSup_le fun d => ?_
    rw [le_div_iff₀ hG]
    rcases (hf d).lt_or_eq with hd | hd
    · rw [mul_comm, ← le_div_iff₀ hd]
      exact ciSup_le fun e => by rw [le_div_iff₀ hd, mul_comm]; exact h d e
    · rw [← hd, zero_mul]; exact ht
  · rw [← hG, mul_zero]; exact ht

lemma gaussNorm_mul (hGaussBoundRules : GaussBoundRules k) [Finite σ] {w : SeminormPoint k K} {ρ : σ → ℝ} (hρ : ∀ i, 0 ≤ ρ i) {F G : MvPowerSeries σ K} {s s' : ℝ}
    (hF : IsBoundedOnPolydisc w ρ F s) (hG : IsBoundedOnPolydisc w ρ G s') : gaussNorm w ρ (F * G) = gaussNorm w ρ F * gaussNorm w ρ G := by
  have h1 := hGaussBoundRules.mul hρ (isBoundedOnPolydisc_gaussNorm hF) (isBoundedOnPolydisc_gaussNorm hG)
  refine le_antisymm (gaussNorm_le_of_isBoundedOnPolydisc h1) ?_
  have h2 := hGaussBoundRules.cancel hρ (isBoundedOnPolydisc_gaussNorm hF) (isBoundedOnPolydisc_gaussNorm hG) (isBoundedOnPolydisc_gaussNorm h1)
  exact iSup_mul_iSup_le (gaussNormTerm_nonneg hρ F) (gaussNormTerm_nonneg hρ G) (gaussNorm_nonneg hρ h1) h2

lemma gaussNorm_add_le (hGaussBoundRules : GaussBoundRules k) {w : SeminormPoint k K} {ρ : σ → ℝ} (hρ : ∀ i, 0 ≤ ρ i) {F G : MvPowerSeries σ K} {s s' : ℝ}
    (hF : IsBoundedOnPolydisc w ρ F s) (hG : IsBoundedOnPolydisc w ρ G s') : gaussNorm w ρ (F + G) ≤ max (gaussNorm w ρ F) (gaussNorm w ρ G) := by
  have a := hGaussBoundRules.mono (isBoundedOnPolydisc_gaussNorm hF) (fun i => ⟨hρ i, le_rfl⟩) (le_max_left (gaussNorm w ρ F) (gaussNorm w ρ G))
  have b := hGaussBoundRules.mono (isBoundedOnPolydisc_gaussNorm hG) (fun i => ⟨hρ i, le_rfl⟩) (le_max_right (gaussNorm w ρ F) (gaussNorm w ρ G))
  exact gaussNorm_le_of_isBoundedOnPolydisc (hGaussBoundRules.add hρ a b).1

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.PushedValuationIsInvariant

end PolydiscGaussNorm

section MoveGaussNorm

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.PushedValuationIsInvariant
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}

lemma prod_pow_eq_pow_degree {M : Type*} [CommMonoid M] (a : M) (d : σ →₀ ℕ) :
    (d.prod fun _ n => a ^ n) = a ^ Finsupp.degree d := by
  rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]

lemma radiusPow_const (r : ℝ) (d : σ →₀ ℕ) : radiusPow (fun _ => r) d = r ^ Finsupp.degree d := prod_pow_eq_pow_degree r d

lemma isUnitIn_top_iff (x : K) : IsUnitIn (⊤ : Subalgebra k K) x ↔ x ≠ 0 := by
  simp [IsUnitIn]

lemma toFun_mul_of_support_eq_top {w : SeminormPoint k K} (ht : w.R = ⊤) (x y : K) : w.v (x * y) = w.v x * w.v y :=
  w.mul x (by rw [ht]; trivial) y (by rw [ht]; trivial)

lemma toFun_pow_of_support_eq_top {w : SeminormPoint k K} (ht : w.R = ⊤) (x : K) (n : ℕ) : w.v (x ^ n) = w.v x ^ n := by
  induction n with
  | zero => simp [w.one]
  | succ n ih => rw [pow_succ, toFun_mul_of_support_eq_top ht, ih, pow_succ]

lemma toFun_pos_of_support_eq_top {w : SeminormPoint k K} (ht : w.R = ⊤) {x : K} (hx : x ≠ 0) : 0 < w.v x := by
  rcases (w.nonneg x).lt_or_eq with h | h
  · exact h
  · exfalso
    have := (w.supp x (by rw [ht]; trivial)).1 h.symm
    rw [ht, isUnitIn_top_iff] at this
    exact this hx

structure PushSetting (q : PowerSeriesHom k K σ) (η : SeminormPoint k K) (A : Subalgebra k K) (h : K) (m : ℝ) : Prop where
  mv : IsConstantCoeffSection q
  top : η.R = ⊤
  le1 : ∀ f ∈ A, η.v f ≤ 1
  hA : h ∈ A
  keep : Preserves (rescaleFamily (fun _ => h) q) A
  m0 : 0 < m
  mh : m < η.v h ^ 2

noncomputable def moveGaussNorm (q : PowerSeriesHom k K σ) (η : SeminormPoint k K) (m : ℝ) (f : K) : ℝ := gaussNorm η (fun _ => m) (q f)

namespace PushSetting
variable {q : PowerSeriesHom k K σ} {η : SeminormPoint k K} {A : Subalgebra k K} {h : K} {m : ℝ} (P : PushSetting q η A h m)
include P

lemma toFun_h_pos : 0 < η.v h := by
  have h2 : 0 < η.v h ^ 2 := lt_trans P.m0 P.mh
  rcases (η.nonneg h).lt_or_eq with h1 | h1
  · exact h1
  · rw [← h1] at h2; norm_num at h2

lemma toFun_h_le_one : η.v h ≤ 1 := P.le1 h P.hA

lemma radius_div_pos : 0 < m / η.v h := div_pos P.m0 P.toFun_h_pos

lemma radius_div_lt_toFun_h : m / η.v h < η.v h := by
  rw [div_lt_iff₀ P.toFun_h_pos, ← pow_two]; exact P.mh

lemma radius_div_lt_one : m / η.v h < 1 := lt_of_lt_of_le P.radius_div_lt_toFun_h P.toFun_h_le_one

lemma toFun_coeff_mul_pow_degree_le_one (f : K) (hf : f ∈ A) (d : σ →₀ ℕ) : η.v (coeff d (q f)) * η.v h ^ Finsupp.degree d ≤ 1 := by
  have := P.keep f hf d
  simp only [rescaleFamily, coeff_rescale, prod_pow_eq_pow_degree] at this
  have e := P.le1 _ this
  rwa [toFun_mul_of_support_eq_top P.top, toFun_pow_of_support_eq_top P.top, mul_comm] at e

lemma gaussNormTerm_le_pow_degree (f : K) (hf : f ∈ A) (d : σ →₀ ℕ) :
    gaussNormTerm η (fun _ => m) (q f) d ≤ (m / η.v h) ^ Finsupp.degree d := by
  have c := P.toFun_coeff_mul_pow_degree_le_one f hf d
  have hm : m = m / η.v h * η.v h := by field_simp [P.toFun_h_pos.ne']
  unfold gaussNormTerm; rw [radiusPow_const]
  conv_lhs => rw [hm, mul_pow, ← mul_assoc]
  calc η.v (coeff d (q f)) * (m / η.v h) ^ Finsupp.degree d * η.v h ^ Finsupp.degree d
      = η.v (coeff d (q f)) * η.v h ^ Finsupp.degree d * (m / η.v h) ^ Finsupp.degree d := by ring
    _ ≤ 1 * (m / η.v h) ^ Finsupp.degree d := by
        gcongr
        exact pow_nonneg P.radius_div_pos.le _
    _ = _ := one_mul _

lemma radius_nonneg : ∀ _ : σ, (0 : ℝ) ≤ m := fun _ => P.m0.le

lemma isBoundedOnPolydisc_one (f : K) (hf : f ∈ A) : IsBoundedOnPolydisc η (fun _ => m) (q f) 1 :=
  ⟨fun d => by rw [P.top]; trivial, fun d => le_trans (P.gaussNormTerm_le_pow_degree f hf d) (pow_le_one₀ P.radius_div_pos.le P.radius_div_lt_one.le)⟩

lemma gaussNormTerm_zero (f : K) : gaussNormTerm η (fun _ => m) (q f) 0 = η.v f := by
  unfold gaussNormTerm; rw [radiusPow_zero, mul_one, coeff_zero_eq_constantCoeff_apply, P.mv f]

end PushSetting

namespace PushSetting
variable {q : PowerSeriesHom k K σ} {η : SeminormPoint k K} {A : Subalgebra k K} {h : K} {m : ℝ} (P : PushSetting q η A h m)
include P

lemma toFun_le_moveGaussNorm (f : K) (hf : f ∈ A) : η.v f ≤ moveGaussNorm q η m f := by
  rw [← P.gaussNormTerm_zero f]; exact gaussNormTerm_le_gaussNorm (bddAbove_range_gaussNormTerm (P.isBoundedOnPolydisc_one f hf)) 0

lemma moveGaussNorm_le_one (f : K) (hf : f ∈ A) : moveGaussNorm q η m f ≤ 1 := gaussNorm_le_of_isBoundedOnPolydisc (P.isBoundedOnPolydisc_one f hf)

lemma moveGaussNorm_pos (f : K) (hf : f ∈ A) (h0 : f ≠ 0) : 0 < moveGaussNorm q η m f :=
  lt_of_lt_of_le (toFun_pos_of_support_eq_top P.top h0) (P.toFun_le_moveGaussNorm f hf)

lemma moveGaussNorm_mul (hGaussBoundRules : GaussBoundRules k) [Finite σ] (f g : K) (hf : f ∈ A) (hg : g ∈ A) :
    moveGaussNorm q η m (f * g) = moveGaussNorm q η m f * moveGaussNorm q η m g := by
  unfold moveGaussNorm; rw [map_mul]; exact gaussNorm_mul hGaussBoundRules P.radius_nonneg (P.isBoundedOnPolydisc_one f hf) (P.isBoundedOnPolydisc_one g hg)

lemma moveGaussNorm_add_le (hGaussBoundRules : GaussBoundRules k) (f g : K) (hf : f ∈ A) (hg : g ∈ A) :
    moveGaussNorm q η m (f + g) ≤ max (moveGaussNorm q η m f) (moveGaussNorm q η m g) := by
  unfold moveGaussNorm; rw [map_add]; exact gaussNorm_add_le hGaussBoundRules P.radius_nonneg (P.isBoundedOnPolydisc_one f hf) (P.isBoundedOnPolydisc_one g hg)

lemma moveGaussNorm_one : moveGaussNorm q η m 1 = 1 :=
  le_antisymm (P.moveGaussNorm_le_one 1 (Subalgebra.one_mem _)) (by rw [← η.one]; exact P.toFun_le_moveGaussNorm 1 (Subalgebra.one_mem _))

end PushSetting
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.PushedValuationIsInvariant

end MoveGaussNorm

section PushedPoint

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.PushedValuationIsInvariant
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ : Type}

noncomputable def valueOfFraction (q : PowerSeriesHom k K σ) (η : SeminormPoint k K) (m : ℝ) {A : Subalgebra k K} (hfr : IsFractionSubalgebra A) (x : K) : ℝ :=
  moveGaussNorm q η m (Classical.choose (hfr x)) / moveGaussNorm q η m (Classical.choose (Classical.choose_spec (hfr x)).2)

lemma exists_valueOfFraction_eq_div (q : PowerSeriesHom k K σ) (η : SeminormPoint k K) (m : ℝ) {A : Subalgebra k K} (hfr : IsFractionSubalgebra A) (x : K) :
    ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b ∧ valueOfFraction q η m hfr x = moveGaussNorm q η m a / moveGaussNorm q η m b := by
  obtain ⟨ha, hb⟩ := Classical.choose_spec (hfr x)
  obtain ⟨hb1, hb2, hb3⟩ := Classical.choose_spec hb
  exact ⟨_, ha, _, hb1, hb2, hb3, rfl⟩

lemma moveGaussNorm_zero (q : PowerSeriesHom k K σ) (η : SeminormPoint k K) (m : ℝ) : moveGaussNorm q η m 0 = 0 := by
  unfold moveGaussNorm gaussNorm gaussNormTerm; simp [map_zero, toFun_zero]

namespace PushSetting
variable {q : PowerSeriesHom k K σ} {η : SeminormPoint k K} {A : Subalgebra k K} {h : K} {m : ℝ} (P : PushSetting q η A h m)
include P

lemma valueOfFraction_eq_div (hGaussBoundRules : GaussBoundRules k) [Finite σ] (hfr : IsFractionSubalgebra A) {x a b : K} (ha : a ∈ A) (hb : b ∈ A) (hb0 : b ≠ 0)
    (hx : x = a / b) : valueOfFraction q η m hfr x = moveGaussNorm q η m a / moveGaussNorm q η m b := by
  obtain ⟨a', ha', b', hb', hb0', hx', he⟩ := exists_valueOfFraction_eq_div q η m hfr x
  rw [he]
  have key := (div_eq_div_iff hb0 hb0').1 (hx.symm.trans hx')
  have e := congrArg (moveGaussNorm q η m) key
  rw [P.moveGaussNorm_mul hGaussBoundRules _ _ ha hb', P.moveGaussNorm_mul hGaussBoundRules _ _ ha' hb] at e
  rw [div_eq_div_iff (P.moveGaussNorm_pos b' hb' hb0').ne' (P.moveGaussNorm_pos b hb hb0).ne']
  linarith

lemma valueOfFraction_of_mem (hGaussBoundRules : GaussBoundRules k) [Finite σ] (hfr : IsFractionSubalgebra A) {f : K} (hf : f ∈ A) : valueOfFraction q η m hfr f = moveGaussNorm q η m f := by
  rw [P.valueOfFraction_eq_div hGaussBoundRules hfr hf (Subalgebra.one_mem _) one_ne_zero (div_one f).symm, P.moveGaussNorm_one, div_one]

lemma valueOfFraction_nonneg (hfr : IsFractionSubalgebra A) (x : K) : 0 ≤ valueOfFraction q η m hfr x := by
  obtain ⟨a, ha, b, hb, -, -, he⟩ := exists_valueOfFraction_eq_div q η m hfr x
  rw [he]; exact div_nonneg (le_trans (η.nonneg a) (P.toFun_le_moveGaussNorm a ha)) (le_trans (η.nonneg b) (P.toFun_le_moveGaussNorm b hb))

noncomputable def pushedPoint (hGaussBoundRules : GaussBoundRules k) [Finite σ] (hfr : IsFractionSubalgebra A) : SeminormPoint k K where
  R := ⊤
  v := valueOfFraction q η m hfr
  junk := fun x hx => absurd trivial hx
  nonneg := P.valueOfFraction_nonneg hfr
  one := by rw [P.valueOfFraction_of_mem hGaussBoundRules hfr (Subalgebra.one_mem _), P.moveGaussNorm_one]
  mul := by
    intro x _ y _
    obtain ⟨a, ha, b, hb, hb0, hx, ex⟩ := exists_valueOfFraction_eq_div q η m hfr x
    obtain ⟨a', ha', b', hb', hb0', hy, ey⟩ := exists_valueOfFraction_eq_div q η m hfr y
    rw [ex, ey, P.valueOfFraction_eq_div hGaussBoundRules hfr (A.mul_mem ha ha') (A.mul_mem hb hb') (mul_ne_zero hb0 hb0')
      (by rw [hx, hy]; field_simp), P.moveGaussNorm_mul hGaussBoundRules _ _ ha ha', P.moveGaussNorm_mul hGaussBoundRules _ _ hb hb']
    field_simp
  add := by
    intro x _ y _
    obtain ⟨a, ha, b, hb, hb0, hx, ex⟩ := exists_valueOfFraction_eq_div q η m hfr x
    obtain ⟨a', ha', b', hb', hb0', hy, ey⟩ := exists_valueOfFraction_eq_div q η m hfr y
    have pb := P.moveGaussNorm_pos b hb hb0
    have pb' := P.moveGaussNorm_pos b' hb' hb0'
    rw [ex, ey, P.valueOfFraction_eq_div hGaussBoundRules hfr (A.add_mem (A.mul_mem ha hb') (A.mul_mem ha' hb)) (A.mul_mem hb hb')
      (mul_ne_zero hb0 hb0') (by rw [hx, hy]; field_simp), P.moveGaussNorm_mul hGaussBoundRules _ _ hb hb', div_le_iff₀ (mul_pos pb pb')]
    refine le_trans (P.moveGaussNorm_add_le hGaussBoundRules _ _ (A.mul_mem ha hb') (A.mul_mem ha' hb)) (max_le ?_ ?_)
    · rw [P.moveGaussNorm_mul hGaussBoundRules _ _ ha hb']
      calc moveGaussNorm q η m a * moveGaussNorm q η m b' = moveGaussNorm q η m a / moveGaussNorm q η m b * (moveGaussNorm q η m b * moveGaussNorm q η m b') := by field_simp
        _ ≤ _ := by gcongr; exact le_max_left _ _
    · rw [P.moveGaussNorm_mul hGaussBoundRules _ _ ha' hb]
      calc moveGaussNorm q η m a' * moveGaussNorm q η m b = moveGaussNorm q η m a' / moveGaussNorm q η m b' * (moveGaussNorm q η m b * moveGaussNorm q η m b') := by field_simp
        _ ≤ _ := by gcongr; exact le_max_right _ _
  triv := by
    intro c
    rw [P.valueOfFraction_of_mem hGaussBoundRules hfr (A.algebraMap_mem c)]
    exact P.moveGaussNorm_le_one _ (A.algebraMap_mem c)
  supp := by
    intro x _
    rw [isUnitIn_top_iff, not_not]
    obtain ⟨a, ha, b, hb, hb0, hx, ex⟩ := exists_valueOfFraction_eq_div q η m hfr x
    rw [ex, div_eq_zero_iff, hx, div_eq_zero_iff]
    constructor
    · rintro (e | e)
      · left; by_contra hne; exact (P.moveGaussNorm_pos a ha hne).ne' e
      · exact absurd e (P.moveGaussNorm_pos b hb hb0).ne'
    · rintro (e | e)
      · left; rw [e, moveGaussNorm_zero]
      · exact absurd e hb0

end PushSetting
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.PushedValuationIsInvariant

end PushedPoint

section GroupLawSeries

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.PushedValuationIsInvariant
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {σ σ' : Type}

lemma coeff_compExpansion (τ₁ : K → MvPowerSeries σ K) (τ₂ : K → MvPowerSeries σ' K) (f : K) (a : σ →₀ ℕ) (b : σ' →₀ ℕ) :
    coeff (Finsupp.sumFinsuppEquivProdFinsupp.symm (a, b)) (compExpansion τ₁ τ₂ f) = coeff a (τ₁ (coeff b (τ₂ f))) := by
  simp [compExpansion, coeff_apply]

lemma sumFinsuppEquivProdFinsupp_symm_eq_zero_iff (a : σ →₀ ℕ) (b : σ' →₀ ℕ) : Finsupp.sumFinsuppEquivProdFinsupp.symm (a, b) = 0 ↔ a = 0 ∧ b = 0 := by
  have h : (0 : σ ⊕ σ' →₀ ℕ) = Finsupp.sumFinsuppEquivProdFinsupp.symm (0, 0) := by
    ext (j | j) <;> simp
  rw [h, Equiv.apply_eq_iff_eq, Prod.mk.injEq]

lemma sumFinsuppEquivProdFinsupp_symm_eq_single_inl_iff (a : σ →₀ ℕ) (b : σ' →₀ ℕ) (i : σ) :
    Finsupp.sumFinsuppEquivProdFinsupp.symm (a, b) = Finsupp.single (Sum.inl i) 1 ↔ a = Finsupp.single i 1 ∧ b = 0 := by
  have h : (Finsupp.single (Sum.inl i) 1 : σ ⊕ σ' →₀ ℕ) =
      Finsupp.sumFinsuppEquivProdFinsupp.symm (Finsupp.single i 1, 0) := by
    ext (j | j) <;> simp [Finsupp.single_apply]
  rw [h, Equiv.apply_eq_iff_eq, Prod.mk.injEq]

lemma sumFinsuppEquivProdFinsupp_symm_eq_single_inr_iff (a : σ →₀ ℕ) (b : σ' →₀ ℕ) (i : σ') :
    Finsupp.sumFinsuppEquivProdFinsupp.symm (a, b) = Finsupp.single (Sum.inr i) 1 ↔ a = 0 ∧ b = Finsupp.single i 1 := by
  have h : (Finsupp.single (Sum.inr i) 1 : σ ⊕ σ' →₀ ℕ) =
      Finsupp.sumFinsuppEquivProdFinsupp.symm (0, Finsupp.single i 1) := by
    ext (j | j) <;> simp [Finsupp.single_apply]
  rw [h, Equiv.apply_eq_iff_eq, Prod.mk.injEq]

lemma constantCoeff_subst_of_constantCoeff_eq_zero {τ' : Type} {c : σ → MvPowerSeries τ' K} (ha : HasSubst c) (hc : ∀ i, constantCoeff (c i) = 0)
    (F : MvPowerSeries σ K) : constantCoeff (subst c F) = constantCoeff F := by
  have e : F = C (constantCoeff F) + (F - C (constantCoeff F)) := by ring
  rw [e, subst_add ha, subst_C, map_add, constantCoeff_subst_eq_zero ha hc (by simp)]
  simp

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.PushedValuationIsInvariant

end GroupLawSeries
