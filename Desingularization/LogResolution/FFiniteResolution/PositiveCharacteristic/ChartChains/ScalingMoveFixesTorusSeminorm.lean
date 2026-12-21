module

public import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.ChartChains.CubeCoordinateDataConditions

@[expose] public section

section SupportedBelowLeadingOne

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ScalingMoveFixesTorusSeminorm
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

section
variable (w : SeminormPoint k K)

theorem toFun_zero : w.v 0 = 0 := (w.supp 0 w.R.zero_mem).2 (fun h => h.2.1 rfl)

theorem toFun_neg_one : w.v (-1) = 1 := by
  have h1 := w.mul (-1) (w.R.neg_mem w.R.one_mem) (-1) (w.R.neg_mem w.R.one_mem)
  rw [neg_one_mul, neg_neg, w.one] at h1
  rcases mul_self_eq_one_iff.mp h1.symm with h | h
  · exact h
  · linarith [w.nonneg (-1)]

theorem toFun_neg {x : K} (hx : x ∈ w.R) : w.v (-x) = w.v x := by
  rw [← neg_one_mul, w.mul _ (w.R.neg_mem w.R.one_mem) _ hx, toFun_neg_one, one_mul]

theorem toFun_sub_le_max {x y : K} (hx : x ∈ w.R) (hy : y ∈ w.R) : w.v (x - y) ≤ max (w.v x) (w.v y) := by
  rw [sub_eq_add_neg]
  have := w.add x hx (-y) (w.R.neg_mem hy)
  rwa [toFun_neg w hy] at this

theorem sum_mem_support_and_toFun_sum_le {α : Type*} (s : Finset α) (f : α → K) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ j ∈ s, f j ∈ w.R ∧ w.v (f j) ≤ t) : (∑ j ∈ s, f j) ∈ w.R ∧ w.v (∑ j ∈ s, f j) ≤ t := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact ⟨w.R.zero_mem, by rw [toFun_zero]; exact ht⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    exact ⟨w.R.add_mem h1.1 h2.1, (w.add _ h1.1 _ h2.1).trans (max_le h1.2 h2.2)⟩

theorem mem_support_and_toFun_le_one_of_mem_bot {x : K} (hx : x ∈ (⊥ : Subalgebra k K)) : x ∈ w.R ∧ w.v x ≤ 1 := by
  obtain ⟨c, rfl⟩ := Algebra.mem_bot.mp hx
  exact ⟨w.R.algebraMap_mem c, w.triv c⟩

end

theorem radiusPow_one {σ : Type} (d : σ →₀ ℕ) : radiusPow (fun _ => (1 : ℝ)) d = 1 := by
  unfold radiusPow; simp [Finsupp.prod]

section
variable {ι : Type} [DecidableEq ι]

def IsSupportedBelowWithLeadingOne (k : Type u) [Field k] {K : Type u} [Field K] [Algebra k K] (F : MvPowerSeries ι K) (e : ι →₀ ℕ) : Prop :=
  (∀ m, coeff m F ≠ 0 → m ≤ e) ∧ coeff e F = 1 ∧ ∀ m, coeff m F ∈ (⊥ : Subalgebra k K)

theorem isSupportedBelowWithLeadingOne_one : IsSupportedBelowWithLeadingOne k (1 : MvPowerSeries ι K) 0 := by
  refine ⟨fun m h => ?_, by rw [coeff_one, if_pos rfl], fun m => ?_⟩
  · rw [coeff_one] at h
    split_ifs at h with h0
    · rw [h0]
    · exact absurd rfl h
  · rw [coeff_one]
    split_ifs
    · exact Subalgebra.one_mem _
    · exact Subalgebra.zero_mem _

theorem isSupportedBelowWithLeadingOne_mul {F G : MvPowerSeries ι K} {e e' : ι →₀ ℕ} (hF : IsSupportedBelowWithLeadingOne k F e) (hG : IsSupportedBelowWithLeadingOne k G e') :
    IsSupportedBelowWithLeadingOne k (F * G) (e + e') := by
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
    · intro h; exfalso; apply h; simp
  · rw [coeff_mul]
    exact Subalgebra.sum_mem _ fun p _ => Subalgebra.mul_mem _ (hF.2.2 _) (hG.2.2 _)

theorem isSupportedBelowWithLeadingOne_one_add_X (a : ι) : IsSupportedBelowWithLeadingOne k (1 + X a : MvPowerSeries ι K) (Finsupp.single a 1) := by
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

theorem isSupportedBelowWithLeadingOne_pow {F : MvPowerSeries ι K} {e : ι →₀ ℕ} (hF : IsSupportedBelowWithLeadingOne k F e) (n : ℕ) : IsSupportedBelowWithLeadingOne k (F ^ n) (n • e) := by
  induction n with
  | zero => rw [pow_zero, zero_smul]; exact isSupportedBelowWithLeadingOne_one
  | succ n ih => rw [pow_succ, succ_nsmul]; exact isSupportedBelowWithLeadingOne_mul ih hF

theorem isSupportedBelowWithLeadingOne_prod {α : Type} (s : Finset α) (F : α → MvPowerSeries ι K) (e : α → ι →₀ ℕ)
    (h : ∀ a ∈ s, IsSupportedBelowWithLeadingOne k (F a) (e a)) : IsSupportedBelowWithLeadingOne k (∏ a ∈ s, F a) (∑ a ∈ s, e a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact isSupportedBelowWithLeadingOne_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact isSupportedBelowWithLeadingOne_mul (h a (Finset.mem_insert_self a s)) (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

variable [Fintype ι]

noncomputable def onePlusXPow (K : Type u) [Field K] (e : ι →₀ ℕ) : MvPowerSeries ι K :=
  ∏ a : ι, (1 + X a) ^ e a

theorem isSupportedBelowWithLeadingOne_onePlusXPow (e : ι →₀ ℕ) : IsSupportedBelowWithLeadingOne k (onePlusXPow K e) e := by
  have := isSupportedBelowWithLeadingOne_prod (k := k) Finset.univ (fun a => (1 + X a : MvPowerSeries ι K) ^ e a)
    (fun a => e a • Finsupp.single a 1) (fun a _ => isSupportedBelowWithLeadingOne_pow (isSupportedBelowWithLeadingOne_one_add_X (k := k) a) _)
  have h : ∑ a : ι, e a • Finsupp.single a 1 = e := by
    conv_rhs => rw [← Finsupp.univ_sum_single e]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [h] at this
  exact this

end
end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ScalingMoveFixesTorusSeminorm

end SupportedBelowLeadingOne

section OnePlusXPowBound

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ScalingMoveFixesTorusSeminorm
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem sum_lt_sum_of_le_of_ne {ι : Type} [Fintype ι] {m d : ι →₀ ℕ} (hle : m ≤ d) (hne : m ≠ d) :
    ∑ a, m a < ∑ a, d a := by
  refine Finset.sum_lt_sum (fun a _ => hle a) ?_
  by_contra hc
  have hc' : ∀ a, d a ≤ m a := fun a => not_lt.mp (fun h => hc ⟨a, Finset.mem_univ a, h⟩)
  exact hne (Finsupp.ext fun a => le_antisymm (hle a) (hc' a))

theorem toFun_le_of_toFun_sum_mul_coeff_onePlusXPow_le {ι : Type} [Fintype ι] [DecidableEq ι] (w : SeminormPoint k K) {α : Type} (s : Finset α)
    (E : α → ι →₀ ℕ) (hE : Set.InjOn E s) (T : α → K) (hT : ∀ a ∈ s, T a ∈ w.R) {B : ℝ} (hB : 0 ≤ B)
    (hy : ∀ m, (∑ a ∈ s, T a * coeff m (onePlusXPow K (E a))) ∈ w.R ∧ w.v (∑ a ∈ s, T a * coeff m (onePlusXPow K (E a))) ≤ B) :
    ∀ a ∈ s, w.v (T a) ≤ B := by
  classical
  have step : ∀ a ∈ s, (∀ b ∈ s, E a ≤ E b → b ≠ a → w.v (T b) ≤ B) → w.v (T a) ≤ B := by
    intro a ha ih
    have e := (Finset.add_sum_erase s (fun b => T b * coeff (E a) (onePlusXPow K (E b))) ha).symm
    rw [(isSupportedBelowWithLeadingOne_onePlusXPow (k := k) (K := K) (E a)).2.1, mul_one] at e
    have hT' : T a = (∑ b ∈ s, T b * coeff (E a) (onePlusXPow K (E b))) -
        ∑ b ∈ s.erase a, T b * coeff (E a) (onePlusXPow K (E b)) := by
      rw [e]; ring
    have hs := sum_mem_support_and_toFun_sum_le w (s.erase a) (fun b => T b * coeff (E a) (onePlusXPow K (E b))) hB (fun b hb => by
      have hb' := Finset.mem_erase.mp hb
      have hc := mem_support_and_toFun_le_one_of_mem_bot w ((isSupportedBelowWithLeadingOne_onePlusXPow (k := k) (K := K) (E b)).2.2 (E a))
      refine ⟨w.R.mul_mem (hT b hb'.2) hc.1, ?_⟩
      rw [w.mul _ (hT b hb'.2) _ hc.1]
      by_cases hu : coeff (E a) (onePlusXPow K (E b)) = 0
      · rw [hu, toFun_zero, mul_zero]; exact hB
      · have hle := (isSupportedBelowWithLeadingOne_onePlusXPow (k := k) (K := K) (E b)).1 (E a) hu
        have := ih b hb'.2 hle hb'.1
        calc w.v (T b) * w.v (coeff (E a) (onePlusXPow K (E b))) ≤ B * 1 :=
              mul_le_mul this hc.2 (w.nonneg _) hB
          _ = B := mul_one _)
    rw [hT']
    exact (toFun_sub_le_max w (hy (E a)).1 hs.1).trans (max_le (hy (E a)).2 hs.2)
  have main : ∀ n, ∀ a ∈ s, s.sup (fun b => ∑ i, E b i) ≤ (∑ i, E a i) + n → w.v (T a) ≤ B := by
    intro n
    induction n with
    | zero =>
      intro a ha hm
      refine step a ha fun b hb hle hne => ?_
      exfalso
      have h1 := Finset.le_sup (f := fun b => ∑ i, E b i) hb
      have := sum_lt_sum_of_le_of_ne hle (fun h => hne (hE hb ha h.symm)); omega
    | succ n ih =>
      intro a ha hm
      refine step a ha fun b hb hle hne => ih b hb ?_
      have := sum_lt_sum_of_le_of_ne hle (fun h => hne (hE hb ha h.symm)); omega
  intro a ha
  exact main _ a ha (Nat.le_add_left _ _)

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ScalingMoveFixesTorusSeminorm

end OnePlusXPowBound

section ShiftedExponent

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ScalingMoveFixesTorusSeminorm
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

noncomputable def shiftedExponent {N j : ℕ} (h : N = j) (M : ℕ) (l : Fin j → ℤ) : Fin N →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (l (Fin.cast h i) + M).toNat

theorem shiftedExponent_apply {N j : ℕ} (h : N = j) (M : ℕ) (l : Fin j → ℤ) (i : Fin N) :
    shiftedExponent h M l i = (l (Fin.cast h i) + M).toNat := by
  simp [shiftedExponent]

theorem expansion_mul_onePlusXPow_eq_C_mul {j : ℕ} (G : TorusGrading k K j) (tor : LocalPresentation k K) (h : tor.N = j)
    (ht : ∀ l : Fin j → ℤ, ∀ f ∈ G.pc l, tor.τ f * ∏ i : Fin tor.N, (1 + X i) ^ (-l (Fin.cast h i)).toNat =
      C f * ∏ i : Fin tor.N, (1 + X i) ^ (l (Fin.cast h i)).toNat)
    (M : ℕ) (l : Fin j → ℤ) (hM : ∀ i, (-l i).toNat ≤ M) (f : K) (hf : f ∈ G.pc l) :
    tor.τ f * onePlusXPow K (Finsupp.equivFunOnFinite.symm (fun _ : Fin tor.N => M)) = C f * onePlusXPow K (shiftedExponent h M l) := by
  have e1 : onePlusXPow K (Finsupp.equivFunOnFinite.symm (fun _ : Fin tor.N => M)) =
      (∏ i : Fin tor.N, (1 + X i) ^ (-l (Fin.cast h i)).toNat) *
        ∏ i : Fin tor.N, (1 + X i) ^ (M - (-l (Fin.cast h i)).toNat) := by
    rw [onePlusXPow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_add]
    congr 1
    have := hM (Fin.cast h i)
    simp
    omega
  have e2 : onePlusXPow K (shiftedExponent h M l) = (∏ i : Fin tor.N, (1 + X i) ^ (l (Fin.cast h i)).toNat) *
      ∏ i : Fin tor.N, (1 + X i) ^ (M - (-l (Fin.cast h i)).toNat) := by
    rw [onePlusXPow, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_add, shiftedExponent_apply]
    congr 1
    have := hM (Fin.cast h i)
    omega
  rw [e1, e2, ← mul_assoc, ht l f hf, mul_assoc]

theorem toFun_component_le_toFun_sum {j : ℕ} (G : TorusGrading k K j) (tor : LocalPresentation k K) (htor : IsTorusPresentation G tor) (η : SeminormPoint k K)
    (hfix : IsInvariantUnderUnitPolydisc η tor.τ) (s : Finset (Fin j → ℤ)) (g : (Fin j → ℤ) → K)
    (hg : ∀ l ∈ s, g l ∈ G.pc l ∧ g l ∈ η.R) :
    ∀ l ∈ s, η.v (g l) ≤ η.v (∑ l ∈ s, g l) := by
  classical
  obtain ⟨-, -, h, ht⟩ := htor
  have hf : (∑ l ∈ s, g l) ∈ η.R := Subalgebra.sum_mem _ fun l hl => (hg l hl).2
  obtain ⟨M, hM⟩ : ∃ M : ℕ, ∀ l ∈ s, ∀ i, (-l i).toNat ≤ M :=
    ⟨s.sup (fun l => Finset.univ.sup (fun i => (-l i).toNat)), fun l hl i =>
      (Finset.le_sup (f := fun i => (-l i).toNat) (Finset.mem_univ i)).trans
        (Finset.le_sup (f := fun l => Finset.univ.sup (fun i => (-l i).toNat)) hl)⟩
  have hsum : tor.τ (∑ l ∈ s, g l) * onePlusXPow K (Finsupp.equivFunOnFinite.symm (fun _ : Fin tor.N => M)) =
      ∑ l ∈ s, C (g l) * onePlusXPow K (shiftedExponent h M l) := by
    rw [map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun l hl => expansion_mul_onePlusXPow_eq_C_mul G tor h ht M l (hM l hl) _ (hg l hl).1
  have hE : Set.InjOn (shiftedExponent h M) s := by
    intro l hl l' hl' he
    funext i
    have := congrArg (fun e : Fin tor.N →₀ ℕ => e (Fin.cast h.symm i)) he
    simp only [shiftedExponent_apply, Fin.cast_cast, Fin.cast_eq_self] at this
    have h1 := hM l hl i
    have h2 := hM l' hl' i
    omega
  have hfx := hfix _ hf
  refine toFun_le_of_toFun_sum_mul_coeff_onePlusXPow_le η s (shiftedExponent h M) hE g (fun l hl => (hg l hl).2) (η.nonneg _) fun m => ?_
  have e : (∑ l ∈ s, g l * coeff m (onePlusXPow K (shiftedExponent h M l))) =
      coeff m (tor.τ (∑ l ∈ s, g l) * onePlusXPow K (Finsupp.equivFunOnFinite.symm (fun _ : Fin tor.N => M))) := by
    rw [hsum, map_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [coeff_C_mul]
  rw [e, coeff_mul]
  refine sum_mem_support_and_toFun_sum_le η _ _ (η.nonneg _) fun p _ => ?_
  have h1 := hfx.1 p.1
  have h2 := hfx.2 p.1
  rw [radiusPow_one, mul_one] at h2
  have hc := mem_support_and_toFun_le_one_of_mem_bot η ((isSupportedBelowWithLeadingOne_onePlusXPow (k := k) (K := K) (Finsupp.equivFunOnFinite.symm (fun _ : Fin tor.N => M))).2.2 p.2)
  refine ⟨η.R.mul_mem h1 hc.1, ?_⟩
  rw [η.mul _ h1 _ hc.1]
  calc _ ≤ η.v (∑ l ∈ s, g l) * 1 := mul_le_mul h2 hc.2 (η.nonneg _) (η.nonneg _)
    _ = _ := mul_one _

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.ScalingMoveFixesTorusSeminorm

end ShiftedExponent

open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies
universe u

namespace ScalingMoveFixesTorusSeminorm
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isUnitIn_mul {R : Subalgebra k K} {a b : K} (ha : IsUnitIn R a) (hb : IsUnitIn R b) : IsUnitIn R (a * b) :=
  ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact R.mul_mem ha.2.2 hb.2.2⟩

theorem isLocalizationOf_trans {A R S : Subalgebra k K} (h1 : IsLocalizationOf A R) (h2 : IsLocalizationOf R S) : IsLocalizationOf A S := by
  refine ⟨h1.1.trans h2.1, fun x hx => ?_⟩
  obtain ⟨a, ha, b, hb, hbu, rfl⟩ := h2.2 x hx
  obtain ⟨a1, ha1, a2, ha2, ha2u, rfl⟩ := h1.2 a ha
  obtain ⟨b1, hb1, b2, hb2, hb2u, rfl⟩ := h1.2 b hb
  have ua2 : IsUnitIn S a2 := ⟨h2.1 ha2u.1, ha2u.2.1, h2.1 ha2u.2.2⟩
  have ub2 : IsUnitIn S b2 := ⟨h2.1 hb2u.1, hb2u.2.1, h2.1 hb2u.2.2⟩
  have hb1e : b1 = b1 / b2 * b2 := (div_mul_cancel₀ b1 ub2.2.1).symm
  have ub1 : IsUnitIn S b1 := by rw [hb1e]; exact isUnitIn_mul hbu ub2
  refine ⟨a1 * b2, A.mul_mem ha1 hb2, a2 * b1, A.mul_mem ha2 hb1, isUnitIn_mul ua2 ub1, ?_⟩
  have := ua2.2.1; have := ub1.2.1; have := ub2.2.1
  field_simp

theorem isBoundedOnPolydisc_sum (k : Type u) [Field k] [Algebra k K] (hGaussBoundRules : GaussBoundRules k) {σ : Type} {w : SeminormPoint k K} {α : Type}
    (s : Finset α) (F : α → MvPowerSeries σ K) {t : ℝ} (ht : 0 ≤ t)
    (h : ∀ a ∈ s, IsBoundedOnPolydisc w (fun _ => 1) (F a) t) : IsBoundedOnPolydisc w (fun _ => 1) (∑ a ∈ s, F a) t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    refine ⟨fun d => by rw [map_zero]; exact w.R.zero_mem, fun d => ?_⟩
    rw [map_zero, toFun_zero, zero_mul]; exact ht
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hGaussBoundRules.add (fun _ => zero_le_one) (h a (Finset.mem_insert_self a s))
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))).1

end ScalingMoveFixesTorusSeminorm

variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem scalingMoveFixesTorusSeminorm_of_gaussBoundRules (hGaussBoundRules : GaussBoundRules k) (hB : SubalgebraSpecProperties k) : ScalingMoveFixesTorusSeminorm k := by
  intro K _ _ j σ _ G tor t η A R htor hmove hsc hfix hA hRA _ hloc
  classical
  have hAR : IsLocalizationOf A η.R := ScalingMoveFixesTorusSeminorm.isLocalizationOf_trans ((hB.spec_iff).1 hRA).2 hloc
  refine hGaussBoundRules.frac t (fun _ => zero_le_one) hmove hAR fun f hf => ?_
  have hf' : f ∈ ⨆ l, G.pc l ⊓ Subalgebra.toSubmodule A := hA ((Subalgebra.mem_toSubmodule A).2 hf)
  rw [Submodule.mem_iSup_iff_exists_dfinsupp'] at hf'
  obtain ⟨F, hF⟩ := hf'
  have hg : ∀ l, (F l : K) ∈ G.pc l ∧
      (F l : K) ∈ A := fun l => (F l).2
  have hfs : f = ∑ l ∈ F.support, (F l : K) := by rw [← hF]; rfl
  have hgR : ∀ l, (F l : K) ∈ η.R := fun l => hAR.1 (hg l).2
  have hle := ScalingMoveFixesTorusSeminorm.toFun_component_le_toFun_sum G tor htor η hfix F.support (fun l => (F l : K))
    (fun l _ => ⟨(hg l).1, hgR l⟩)
  rw [← hfs] at hle
  have htf : t f = ∑ l ∈ F.support, t (F l : K) := by
    rw [hfs, map_sum]
  rw [htf]
  refine ScalingMoveFixesTorusSeminorm.isBoundedOnPolydisc_sum k hGaussBoundRules _ _ (η.nonneg f) fun l hl => ?_
  obtain ⟨u, hu, -, htu⟩ := hsc _ ⟨l, (hg l).1⟩
  rw [htu]
  refine ⟨fun d => ?_, fun d => ?_⟩
  · rw [coeff_C_mul]; exact η.R.mul_mem (hgR l) (ScalingMoveFixesTorusSeminorm.mem_support_and_toFun_le_one_of_mem_bot η (GlobalPresentations.mem_of_mem_primeSubfield_bot ⊥ (hu d))).1
  · rw [coeff_C_mul, ScalingMoveFixesTorusSeminorm.radiusPow_one, mul_one, η.mul _ (hgR l) _ (ScalingMoveFixesTorusSeminorm.mem_support_and_toFun_le_one_of_mem_bot η (GlobalPresentations.mem_of_mem_primeSubfield_bot ⊥ (hu d))).1]
    calc _ ≤ η.v f * 1 := mul_le_mul (hle l hl) (ScalingMoveFixesTorusSeminorm.mem_support_and_toFun_le_one_of_mem_bot η (GlobalPresentations.mem_of_mem_primeSubfield_bot ⊥ (hu d))).2 (η.nonneg _) (η.nonneg _)
      _ = η.v f := mul_one _

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts
