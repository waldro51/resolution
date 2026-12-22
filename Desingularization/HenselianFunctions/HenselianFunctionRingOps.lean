module

public import Desingularization.HenselianFunctions.HenselianFunction
public import Desingularization.HenselianFunctions.MultivariateNewtonIteration
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.RingTheory.MvPolynomial.Tower

@[expose] public section

section HenselLemmaForSystems

open MvPolynomial
universe u
namespace Desingularization.HenselianFunctions
namespace HenselLemma

theorem isUnit_of_sub_mem {C : Type*} [CommRing C] {I : Ideal C} (hI : I ≤ Ideal.jacobson ⊥) {a b : C}
    (ha : IsUnit a) (h : b - a ∈ I) : IsUnit b := by
  obtain ⟨u, hu⟩ := ha.exists_left_inv
  have h1 := Ideal.mem_jacobson_bot.1 (hI h) u
  have : (b - a) * u + 1 = b * u := by linear_combination -hu
  rw [this] at h1
  exact isUnit_of_mul_isUnit_left h1

end HenselLemma
open Desingularization.HenselianFunctions.HenselLemma

theorem henselLiftUnique : HenselLiftUnique := by
  intro A C _ _ _ I m G y y' hI hs h0 hy
  choose n hn e using fun i => exists_aeval_add_eq_sum_pderiv_mul I y (y' - y) hy (G i)
  let M : Matrix (Fin m) (Fin m) C := fun i j => aeval y (pderiv j (G i)) + n i j
  have hM : IsUnit M.det :=
    isUnit_of_sub_mem hI hs.2 (det_sub_det_mem I _ _ fun i j => by simpa [M, jacobian] using hn i j)
  have h1 : M.mulVec (y' - y) = 0 := by
    funext i
    have := e i
    rw [add_sub_cancel, h0 i, hs.1 i, zero_add] at this
    exact this.symm
  have h2 : M.det • (y' - y) = 0 := by
    have := congrArg M.adjugate.mulVec h1
    rwa [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_zero] at this
  exact sub_eq_zero.1 (hM.smul_eq_zero.1 h2)

theorem henselLemmaForSystems : HenselLemmaForSystems := by
  intro A C _ _ _ I _ m G y₀ h0 hd
  obtain ⟨y, hy⟩ := exists_newton_sequence I G _ hd y₀ (by simp) h0
  have hc : ∀ i {a b : ℕ}, a ≤ b → y b i - y a i ∈ I ^ a := by
    intro i a b hab
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ b hab ih =>
      have := add_mem (Ideal.pow_le_pow_right (show a ≤ b + 1 by omega) ((hy b).2.2 i)) ih
      simpa using this
  have hL : ∀ i, ∃ L : C, ∀ n, L - y n i ∈ I ^ n := by
    intro i
    obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := I) (M := C) inferInstance (f := fun n => y n i)
      (fun {a b} hab => by
        refine SModEq.symm (SModEq.sub_mem.2 ?_)
        simpa using hc i hab)
    refine ⟨L, fun n => ?_⟩
    have := SModEq.sub_mem.1 (hL n).symm
    simpa using this
  choose L hL using hL
  have hL0 : ∀ i, L i - y₀ i ∈ I := fun i => by
    have := add_mem (show L i - y 1 i ∈ I by simpa using hL i 1) ((hy 1).2.1 i)
    simpa using this
  refine ⟨L, ⟨fun i => ?_, ?_⟩, hL0⟩
  · refine IsHausdorff.haus (I := I) (M := C) inferInstance _ fun n => ?_
    have h1 := add_mem (aeval_sub_aeval_mem (I ^ n) (y n) L (fun j => hL j n) (G i))
      (Ideal.pow_le_pow_right (Nat.le_succ n) ((hy n).1 i))
    refine SModEq.sub_mem.2 ?_
    simpa using h1
  · exact isUnit_of_sub_mem (IsAdicComplete.le_jacobson_bot I) hd (det_jacobian_sub_mem I G y₀ L hL0)

end Desingularization.HenselianFunctions

end HenselLemmaForSystems

section UnitBallHenselSolution

open MvPolynomial
universe u
namespace Desingularization.HenselianFunctions
namespace IsHenselianFunction

variable {F : Type u} [NormedField F] [IsUltrametricDist F]

def unitBall (F : Type u) [NormedField F] [IsUltrametricDist F] : Subring F where
  carrier := {z | ‖z‖ ≤ 1}
  mul_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq, norm_mul] at *
    exact mul_le_one₀ ha (norm_nonneg _) hb
  one_mem' := by simp
  add_mem' := fun {a b} ha hb => (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' := fun {a} ha => by simpa using ha

theorem mem_unitBall {z : F} : z ∈ unitBall F ↔ ‖z‖ ≤ 1 := Iff.rfl

theorem isUnit_of_norm_eq_one (x : unitBall F) (h : ‖(x : F)‖ = 1) : IsUnit x := by
  have hx : (x : F) ≠ 0 := fun e => by simp [e] at h
  have hi : (x : F)⁻¹ ∈ unitBall F := by rw [mem_unitBall, norm_inv, h]; simp
  exact IsUnit.of_mul_eq_one ⟨_, hi⟩ (Subtype.ext (mul_inv_cancel₀ hx))

theorem norm_eq_one_of_norm_sub_one_lt_one {a : F} (h : ‖a - 1‖ < 1) : ‖a‖ = 1 := by
  have h1 : ‖a‖ ≤ 1 := by
    have := IsUltrametricDist.norm_add_le_max (a - 1) 1
    simp only [sub_add_cancel, norm_one] at this
    exact this.trans (max_le h.le le_rfl)
  have h2 : (1 : ℝ) ≤ ‖a‖ := by
    by_contra hc
    push Not at hc
    have := IsUltrametricDist.norm_add_le_max a (-(a - 1))
    have e : a + (-(a - 1)) = 1 := by ring
    rw [e, norm_neg, norm_one] at this
    rcases le_max_iff.1 this with h3 | h3 <;> linarith
  exact le_antisymm h1 h2

theorem mem_jacobson_bot_of_norm_lt_one (x : unitBall F) (h : ‖(x : F)‖ < 1) : x ∈ Ideal.jacobson (⊥ : Ideal (unitBall F)) := by
  refine Ideal.mem_jacobson_bot.2 fun y => isUnit_of_norm_eq_one _ (norm_eq_one_of_norm_sub_one_lt_one ?_)
  have : (((x * y + 1 : unitBall F)) : F) - 1 = x * y := by simp
  rw [this, norm_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) y.2) h

theorem mem_span_pow_iff_norm_le (ϖ : unitBall F) (h0 : ϖ ≠ 0) (x : unitBall F) (n : ℕ) :
    x ∈ Ideal.span {ϖ} ^ n ↔ ‖(x : F)‖ ≤ ‖(ϖ : F)‖ ^ n := by
  have h0' : (ϖ : F) ≠ 0 := fun e => h0 (Subtype.ext e)
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    simp only [Subring.coe_mul, Subring.coe_pow, norm_mul, norm_pow]
    exact mul_le_of_le_one_right (by positivity) c.2
  · intro h
    have hp : (0 : ℝ) < ‖(ϖ : F)‖ ^ n := pow_pos (norm_pos_iff.2 h0') n
    have hc : (x : F) / (ϖ : F) ^ n ∈ unitBall F := by
      rw [mem_unitBall, norm_div, norm_pow]
      exact (div_le_one hp).2 h
    refine ⟨⟨_, hc⟩, Subtype.ext ?_⟩
    simp only [Subring.coe_mul, Subring.coe_pow]
    field_simp

theorem isAdicComplete_unitBall [CompleteSpace F] (ϖ : unitBall F) (h0 : ϖ ≠ 0) (h1 : ‖(ϖ : F)‖ < 1) :
    IsAdicComplete (Ideal.span {ϖ}) (unitBall F) := by
  have hpow : Filter.Tendsto (fun n : ℕ => ‖(ϖ : F)‖ ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) h1
  have key : ∀ (x y : unitBall F) n, x ≡ y [SMOD (Ideal.span {ϖ} ^ n • ⊤ : Submodule (unitBall F) (unitBall F))] ↔
      ‖(x : F) - y‖ ≤ ‖(ϖ : F)‖ ^ n := fun x y n => by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, mem_span_pow_iff_norm_le ϖ h0]
    simp
  refine { haus' := fun x hx => ?_, prec' := fun f hf => ?_ }
  · refine Subtype.ext (norm_le_zero_iff.1 (ge_of_tendsto' hpow fun n => ?_))
    simpa using (key x 0 n).1 (hx n)
  · have hf' : ∀ {a b : ℕ}, a ≤ b → ‖(f a : F) - f b‖ ≤ ‖(ϖ : F)‖ ^ a := fun hab => (key _ _ _).1 (hf hab)
    have hC : CauchySeq fun n => (f n : F) := by
      refine cauchySeq_of_le_geometric (‖(ϖ : F)‖) 1 h1 fun n => ?_
      rw [dist_eq_norm, one_mul]
      exact hf' (Nat.le_succ n)
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hC
    have hb : ∀ a, ‖(f a : F) - L‖ ≤ ‖(ϖ : F)‖ ^ a := fun a => by
      have ht : Filter.Tendsto (fun n => ‖(f a : F) - f n‖) Filter.atTop (nhds ‖(f a : F) - L‖) :=
        (tendsto_const_nhds.sub hL).norm
      exact le_of_tendsto ht (Filter.eventually_atTop.2 ⟨a, fun b hb => hf' hb⟩)
    have hLb : L ∈ unitBall F := by
      have h3 := IsUltrametricDist.norm_add_le_max ((f 0 : F)) (L - f 0)
      simp only [add_sub_cancel] at h3
      refine h3.trans (max_le (f 0).2 ?_)
      rw [norm_sub_rev]
      simpa using hb 0
    exact ⟨⟨L, hLb⟩, fun n => (key _ _ _).2 (hb n)⟩

variable {A : Type u} [CommRing A]

theorem coe_aeval_eq_eval₂ [Algebra A (unitBall F)] (π : A →+* F)
    (h : ∀ a, ((algebraMap A (unitBall F) a : unitBall F) : F) = π a) {m : ℕ} (y : Fin m → unitBall F)
    (P : MvPolynomial (Fin m) A) : ((aeval y P : unitBall F) : F) = eval₂ π (fun i => (y i : F)) P := by
  have e : π = ((unitBall F).subtype).comp (algebraMap A (unitBall F)) := RingHom.ext fun a => (h a).symm
  rw [e, aeval_def]
  exact eval₂_comp_left (unitBall F).subtype _ _ _

def codRestrictUnitBall (π : A →+* F) (h : ∀ a, ‖π a‖ ≤ 1) : A →+* unitBall F := π.codRestrict (unitBall F) h

theorem existsUnique_isHenselSolution [CompleteSpace F] {I : Ideal A} (p : SquareSystemWithApproxRoot A I) (π : A →+* F) (hπ : IsAdmissible I π) :
    ∃! y, p.IsHenselSolution π y := by
  let _ : Algebra A (unitBall F) := (codRestrictUnitBall π hπ.1).toAlgebra
  have hal : ∀ a, ((algebraMap A (unitBall F) a : unitBall F) : F) = π a := fun _ => rfl
  let y₀ : Fin p.m → unitBall F := fun i => algebraMap A _ (p.y₀ i)
  have hmap : ∀ P : MvPolynomial (Fin p.m) A, aeval y₀ P = algebraMap A (unitBall F) (aeval p.y₀ P) :=
    fun P => aeval_algebraMap_apply (unitBall F) p.y₀ P
  have hdet : (jacobian p.G y₀).det = algebraMap A (unitBall F) (jacobian p.G p.y₀).det := by
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp only [jacobian, RingHom.mapMatrix_apply, Matrix.map_apply, hmap]
  have hu₀ : IsUnit (jacobian p.G y₀).det := by
    obtain ⟨u, hu⟩ := p.hJ
    have h1 := hπ.2 _ hu
    have h2 : ‖π u * π (jacobian p.G p.y₀).det‖ = 1 := norm_eq_one_of_norm_sub_one_lt_one (by simpa using h1)
    refine isUnit_of_norm_eq_one _ ?_
    rw [hdet, hal]
    rw [norm_mul] at h2
    refine le_antisymm (hπ.1 _) ?_
    calc (1 : ℝ) = ‖π u‖ * ‖π (jacobian p.G p.y₀).det‖ := h2.symm
      _ ≤ 1 * ‖π (jacobian p.G p.y₀).det‖ := mul_le_mul_of_nonneg_right (hπ.1 _) (norm_nonneg _)
      _ = _ := one_mul _
  have hG0 : ∀ i, ‖((aeval y₀ (p.G i) : unitBall F) : F)‖ < 1 := fun i => by
    rw [hmap, hal]
    exact hπ.2 _ (p.hG i)
  have toB : ∀ y, p.IsHenselSolution π y → ∃ y' : Fin p.m → unitBall F, (∀ i, (y' i : F) = y i) ∧
      (∀ i, aeval y' (p.G i) = 0) ∧ ∀ i, ‖((y' i - y₀ i : unitBall F) : F)‖ < 1 := by
    intro y hy
    have hb : ∀ i, y i ∈ unitBall F := fun i => by
      have h3 := IsUltrametricDist.norm_add_le_max (y i - π (p.y₀ i)) (π (p.y₀ i))
      rw [sub_add_cancel] at h3
      exact h3.trans (max_le (hy.2 i).le (hπ.1 _))
    refine ⟨fun i => ⟨y i, hb i⟩, fun _ => rfl, fun i => Subtype.ext ?_, fun i => hy.2 i⟩
    rw [coe_aeval_eq_eval₂ π hal]
    exact hy.1 i
  have uniq : ∀ y y', p.IsHenselSolution π y → p.IsHenselSolution π y' → y = y' := by
    intro y y' hy hy'
    obtain ⟨a, ha, ha0, ha1⟩ := toB y hy
    obtain ⟨b, hb, hb0, hb1⟩ := toB y' hy'
    have hsa : IsSimpleSolution p.G a := ⟨ha0, HenselLemma.isUnit_of_sub_mem le_rfl hu₀
      (HenselLemma.det_jacobian_sub_mem _ _ _ _ fun i => mem_jacobson_bot_of_norm_lt_one _ (ha1 i))⟩
    have hd : ∀ i, b i - a i ∈ Ideal.jacobson (⊥ : Ideal (unitBall F)) := fun i => by
      have : b i - a i = (b i - y₀ i) - (a i - y₀ i) := by ring
      rw [this]
      exact sub_mem (mem_jacobson_bot_of_norm_lt_one _ (hb1 i)) (mem_jacobson_bot_of_norm_lt_one _ (ha1 i))
    have := henselLiftUnique A (unitBall F) _ p.m p.G a b le_rfl hsa hb0 hd
    funext i
    rw [← ha, ← hb, this]
  by_cases hz : ∀ i, aeval y₀ (p.G i) = 0
  · refine ⟨fun i => π (p.y₀ i), ⟨fun i => ?_, fun i => by simp⟩, fun y' hy' => uniq _ _ hy' ?_⟩
    · have := congrArg (Subtype.val) (hz i)
      rw [coe_aeval_eq_eval₂ π hal] at this
      exact this
    · refine ⟨fun i => ?_, fun i => by simp⟩
      have := congrArg (Subtype.val) (hz i)
      rw [coe_aeval_eq_eval₂ π hal] at this
      exact this
  · push Not at hz
    obtain ⟨i₁, hi₁⟩ := hz
    obtain ⟨i₀, -, hmax⟩ := Finset.exists_max_image Finset.univ
      (fun i => ‖((aeval y₀ (p.G i) : unitBall F) : F)‖) ⟨i₁, Finset.mem_univ _⟩
    set ϖ : unitBall F := aeval y₀ (p.G i₀) with hϖ
    have hϖ0 : ϖ ≠ 0 := by
      intro e
      have := hmax i₁ (Finset.mem_univ _)
      rw [e] at this
      simp only [ZeroMemClass.coe_zero, norm_zero] at this
      exact hi₁ (Subtype.ext (norm_le_zero_iff.1 this))
    have hϖ1 : ‖(ϖ : F)‖ < 1 := hG0 i₀
    have := isAdicComplete_unitBall ϖ hϖ0 hϖ1
    obtain ⟨y, ⟨hy0, -⟩, hy1⟩ := henselLemmaForSystems A (unitBall F) (Ideal.span {ϖ}) p.m p.G y₀
      (fun i => by
        have := (mem_span_pow_iff_norm_le ϖ hϖ0 (aeval y₀ (p.G i)) 1).2 (by simpa using hmax i (Finset.mem_univ _))
        simpa using this) hu₀
    have hsol : p.IsHenselSolution π (fun i => (y i : F)) := by
      refine ⟨fun i => ?_, fun i => ?_⟩
      · have := congrArg (Subtype.val) (hy0 i)
        rw [coe_aeval_eq_eval₂ π hal] at this
        exact this
      · have h3 := (mem_span_pow_iff_norm_le ϖ hϖ0 _ 1).1 (by simpa using hy1 i)
        exact lt_of_le_of_lt (by simpa [y₀, hal] using h3) hϖ1
    exact ⟨_, hsol, fun y' hy' => uniq _ _ hy' hsol⟩

end IsHenselianFunction
end Desingularization.HenselianFunctions

end UnitBallHenselSolution

section HenselianFunctionPresentation

open MvPolynomial
universe u
namespace Desingularization.HenselianFunctions
namespace IsHenselianFunction

variable {A : Type u} [CommRing A] {F : Type u} [NormedField F] {I : Ideal A}

theorem exists_of_fintype_of_jacobian_unit {κ : Type*} [Fintype κ] [DecidableEq κ] (G : κ → MvPolynomial κ A) (y₀ : κ → A)
    (hG : ∀ k, aeval y₀ (G k) ∈ I)
    (hJ : ∃ u : A, u * (Matrix.of fun i j => aeval y₀ (pderiv j (G i))).det - 1 ∈ I) :
    ∃ (q : SquareSystemWithApproxRoot A I) (e : κ ≃ Fin q.m), (∀ k, q.y₀ (e k) = y₀ k) ∧
      ∀ (π : A →+* F) (y : Fin q.m → F), q.IsHenselSolution π y ↔
        (∀ k, eval₂ π (y ∘ e) (G k) = 0) ∧ ∀ k, ‖y (e k) - π (y₀ k)‖ < 1 := by
  let e := Fintype.equivFin κ
  have hy₀ : (fun i => y₀ (e.symm i)) ∘ e = y₀ := by funext k; simp
  let q : SquareSystemWithApproxRoot A I :=
    { m := Fintype.card κ
      G := fun i => rename e (G (e.symm i))
      y₀ := fun i => y₀ (e.symm i)
      hG := fun i => by
        rw [aeval_rename, hy₀]
        exact hG _
      hJ := by
        obtain ⟨u, hu⟩ := hJ
        refine ⟨u, ?_⟩
        have : jacobian (fun i => rename e (G (e.symm i))) (fun i => y₀ (e.symm i)) =
            (Matrix.of fun i j => aeval y₀ (pderiv j (G i))).submatrix e.symm e.symm := by
          ext i j
          simp only [jacobian, Matrix.submatrix_apply, Matrix.of_apply]
          have h1 : pderiv j (rename e (G (e.symm i))) = rename e (pderiv (e.symm j) (G (e.symm i))) := by
            have := pderiv_rename (R := A) e.injective (e.symm j) (G (e.symm i))
            simpa using this
          rw [h1, aeval_rename, hy₀]
        rw [this, Matrix.det_submatrix_equiv_self]
        exact hu }
  refine ⟨q, e, fun k => by simp [q], fun π y => ?_⟩
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun k => ?_, fun k => ?_⟩
    · have := h1 (e k)
      simpa [q, eval₂_rename] using this
    · have := h2 (e k)
      simpa [q] using this
  · rintro ⟨h1, h2⟩
    refine ⟨fun i => ?_, fun i => ?_⟩
    · show eval₂ π y (rename e (G (e.symm i))) = 0
      rw [eval₂_rename]
      exact h1 _
    · have := h2 (e.symm i)
      simpa [q] using this

theorem pderiv_inr_rename_inl {α β : Type*} (j : β) (P : MvPolynomial α A) :
    pderiv (Sum.inr j) (rename (Sum.inl : α → α ⊕ β) P) = 0 := by
  classical
  apply pderiv_eq_zero_of_notMem_vars
  intro h
  have := vars_rename (Sum.inl : α → α ⊕ β) P h
  simp at this

theorem exists_extension_of_jacobian_unit (p : SquareSystemWithApproxRoot A I) (k : ℕ) (H : Fin k → MvPolynomial (Fin p.m ⊕ Fin k) A) (w₀ : Fin k → A)
    (hH : ∀ i, aeval (Sum.elim p.y₀ w₀) (H i) ∈ I)
    (hJ : ∃ u : A, u * (Matrix.of fun i j =>
      aeval (Sum.elim p.y₀ w₀) (pderiv (Sum.inr j) (H i))).det - 1 ∈ I) :
    ∃ (q : SquareSystemWithApproxRoot A I) (ρ : Fin p.m → Fin q.m) (σ : Fin k → Fin q.m),
      (∀ i, q.y₀ (ρ i) = p.y₀ i) ∧ (∀ i, q.y₀ (σ i) = w₀ i) ∧
      ∀ (π : A →+* F) (y : Fin q.m → F), q.IsHenselSolution π y ↔ p.IsHenselSolution π (y ∘ ρ) ∧
        (∀ i, eval₂ π (Sum.elim (y ∘ ρ) (y ∘ σ)) (H i) = 0) ∧ ∀ i, ‖y (σ i) - π (w₀ i)‖ < 1 := by
  classical
  let G : Fin p.m ⊕ Fin k → MvPolynomial (Fin p.m ⊕ Fin k) A :=
    Sum.elim (fun i => rename Sum.inl (p.G i)) H
  have hG : ∀ k, aeval (Sum.elim p.y₀ w₀) (G k) ∈ I := by
    rintro (i | i)
    · simp only [G, Sum.elim_inl, aeval_rename, Sum.elim_comp_inl]
      exact p.hG i
    · exact hH i
  have hJ' : ∃ u : A, u * (Matrix.of fun i j => aeval (Sum.elim p.y₀ w₀) (pderiv j (G i))).det - 1 ∈ I := by
    obtain ⟨u₁, h₁⟩ := p.hJ
    obtain ⟨u₂, h₂⟩ := hJ
    set M : Matrix _ _ A := Matrix.of fun i j => aeval (Sum.elim p.y₀ w₀) (pderiv j (G i)) with hMdef
    set D : Matrix (Fin k) (Fin k) A := Matrix.of fun i j =>
      aeval (Sum.elim p.y₀ w₀) (pderiv (Sum.inr j) (H i)) with hD
    have hM : M = Matrix.fromBlocks (jacobian p.G p.y₀) 0 M.toBlocks₂₁ D := by
      ext (i | i) (j | j)
      · simp only [hMdef, Matrix.of_apply, G, Sum.elim_inl, Matrix.fromBlocks_apply₁₁, jacobian]
        rw [pderiv_rename Sum.inl_injective, aeval_rename, Sum.elim_comp_inl]
      · simp [hMdef, G, pderiv_inr_rename_inl]
      · simp [Matrix.toBlocks₂₁]
      · simp [hMdef, hD, G]
    rw [hM, Matrix.det_fromBlocks_zero₁₂]
    refine ⟨u₁ * u₂, ?_⟩
    have := add_mem (I.mul_mem_right (u₂ * D.det) h₁) h₂
    convert this using 1
    ring
  obtain ⟨q, e, h0, hs⟩ := exists_of_fintype_of_jacobian_unit (I := I) (F := F) G (Sum.elim p.y₀ w₀) hG hJ'
  refine ⟨q, e ∘ Sum.inl, e ∘ Sum.inr, fun i => by simpa using h0 (Sum.inl i),
    fun i => by simpa using h0 (Sum.inr i), fun π y => ?_⟩
  have hy : y ∘ e = Sum.elim (y ∘ e ∘ Sum.inl) (y ∘ e ∘ Sum.inr) := by
    funext i
    rcases i with i | i <;> rfl
  rw [hs, hy]
  simp only [Sum.forall, G, Sum.elim_inl, Sum.elim_inr, eval₂_rename, Sum.elim_comp_inl, SquareSystemWithApproxRoot.IsHenselSolution,
    Function.comp]
  tauto

def IsFinerThan (F : Type u) [NormedField F] (p q : SquareSystemWithApproxRoot A I) : Prop :=
  ∃ ρ : Fin p.m → Fin q.m, (∀ i, q.y₀ (ρ i) = p.y₀ i) ∧
    ∀ (π : A →+* F) (y : Fin q.m → F), q.IsHenselSolution π y → p.IsHenselSolution π (y ∘ ρ)

theorem exists_common_isFinerThan (p p' : SquareSystemWithApproxRoot A I) : ∃ q : SquareSystemWithApproxRoot A I, IsFinerThan F p q ∧ IsFinerThan F p' q := by
  obtain ⟨q, ρ, σ, h1, h2, hs⟩ := exists_extension_of_jacobian_unit (F := F) p p'.m (fun i => rename Sum.inr (p'.G i)) p'.y₀
    (fun i => by simpa [aeval_rename] using p'.hG i)
    (by
      obtain ⟨u, hu⟩ := p'.hJ
      refine ⟨u, ?_⟩
      convert hu using 4
      ext i j
      simp only [Matrix.of_apply, jacobian]
      rw [pderiv_rename Sum.inr_injective, aeval_rename, Sum.elim_comp_inr])
  refine ⟨q, ⟨ρ, h1, fun π y hy => ((hs π y).1 hy).1⟩, ⟨σ, h2, fun π y hy => ?_⟩⟩
  obtain ⟨-, h3, h4⟩ := (hs π y).1 hy
  refine ⟨fun i => ?_, h4⟩
  have := h3 i
  simpa [eval₂_rename] using this

def Presentations.empty (I : Ideal A) : SquareSystemWithApproxRoot A I where
  m := 0
  G := Fin.elim0
  y₀ := Fin.elim0
  hG := fun i => i.elim0
  hJ := ⟨1, by simp⟩

def RepresentsHenselianFunction (F : Type u) [NormedField F] (p : SquareSystemWithApproxRoot A I) (z : MvPolynomial (Fin p.m) A) (f : (A →+* F) → F)
    (a : A) : Prop :=
  aeval p.y₀ z - a ∈ I ∧ ∀ π, IsAdmissible I π → ∀ y, p.IsHenselSolution π y → f π = eval₂ π y z

theorem RepresentsHenselianFunction.exists_of_isFinerThan {p q : SquareSystemWithApproxRoot A I} (h : IsFinerThan F p q) {z : MvPolynomial (Fin p.m) A} {f : (A →+* F) → F} {a : A}
    (hf : RepresentsHenselianFunction F p z f a) : ∃ z', RepresentsHenselianFunction F q z' f a := by
  obtain ⟨ρ, h1, h2⟩ := h
  refine ⟨rename ρ z, ?_, fun π hπ y hy => ?_⟩
  · rw [aeval_rename]
    have : q.y₀ ∘ ρ = p.y₀ := funext h1
    rw [this]
    exact hf.1
  · rw [eval₂_rename]
    exact hf.2 π hπ _ (h2 π y hy)

theorem exists_representsHenselianFunction_finset {ι : Type*} (s : Finset ι) (f : ι → (A →+* F) → F) (a : ι → A)
    (h : ∀ i ∈ s, IsHenselianFunctionWithResidue I (f i) (a i)) :
    ∃ (q : SquareSystemWithApproxRoot A I) (z : ι → MvPolynomial (Fin q.m) A), ∀ i ∈ s, RepresentsHenselianFunction F q (z i) (f i) (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨Presentations.empty I, fun _ => 0, by simp⟩
  | insert i s _ ih =>
    obtain ⟨q, z, hz⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    obtain ⟨p, w, hw⟩ := h i (Finset.mem_insert_self _ _)
    obtain ⟨r, h1, h2⟩ := exists_common_isFinerThan (F := F) q p
    obtain ⟨w', hw'⟩ := RepresentsHenselianFunction.exists_of_isFinerThan h2 (show RepresentsHenselianFunction F p w (f i) (a i) from hw)
    have hz' : ∀ j, ∃ z' : MvPolynomial (Fin r.m) A, j ∈ s → RepresentsHenselianFunction F r z' (f j) (a j) := fun j => by
      by_cases hj : j ∈ s
      · obtain ⟨z', h3⟩ := RepresentsHenselianFunction.exists_of_isFinerThan h1 (hz j hj)
        exact ⟨z', fun _ => h3⟩
      · exact ⟨0, fun h3 => absurd h3 hj⟩
    choose z' hz'' using hz'
    refine ⟨r, fun j => if j = i then w' else z' j, fun j hj => ?_⟩
    by_cases hji : j = i
    · subst hji
      simpa using hw'
    · simp only [hji, if_false]
      exact hz'' j ((Finset.mem_insert.1 hj).resolve_left hji)

theorem exists_representsHenselianFunction_pair {f g : (A →+* F) → F} {a b : A} (hf : IsHenselianFunctionWithResidue I f a) (hg : IsHenselianFunctionWithResidue I g b) :
    ∃ (q : SquareSystemWithApproxRoot A I) (z w : MvPolynomial (Fin q.m) A), RepresentsHenselianFunction F q z f a ∧ RepresentsHenselianFunction F q w g b := by
  obtain ⟨p, z, hz⟩ := hf
  obtain ⟨p', w, hw⟩ := hg
  obtain ⟨q, h1, h2⟩ := exists_common_isFinerThan (F := F) p p'
  obtain ⟨z', hz'⟩ := RepresentsHenselianFunction.exists_of_isFinerThan h1 (show RepresentsHenselianFunction F p z f a from hz)
  obtain ⟨w', hw'⟩ := RepresentsHenselianFunction.exists_of_isFinerThan h2 (show RepresentsHenselianFunction F p' w g b from hw)
  exact ⟨q, z', w', hz', hw'⟩

end IsHenselianFunction
end Desingularization.HenselianFunctions

end HenselianFunctionPresentation

section HenselianFunctionRingOps

open MvPolynomial
universe u
namespace Desingularization.HenselianFunctions
namespace IsHenselianFunction

variable {A : Type u} [CommRing A] {F : Type u} [NormedField F] {I : Ideal A}

theorem isHenselianFunctionWithResidue_apply (a : A) : IsHenselianFunctionWithResidue I (fun π : A →+* F => π a) a :=
  ⟨Presentations.empty I, C a, by simp, fun π _ y _ => by simp⟩

theorem isHenselianFunctionWithResidue_add {f g : (A →+* F) → F} {a b : A} (hf : IsHenselianFunctionWithResidue I f a) (hg : IsHenselianFunctionWithResidue I g b) :
    IsHenselianFunctionWithResidue I (fun π => f π + g π) (a + b) := by
  obtain ⟨q, z, w, hz, hw⟩ := exists_representsHenselianFunction_pair (F := F) hf hg
  refine ⟨q, z + w, ?_, fun π hπ y hy => ?_⟩
  · have := add_mem hz.1 hw.1
    convert this using 1
    simp only [map_add]
    ring
  · show f π + g π = _
    rw [hz.2 π hπ y hy, hw.2 π hπ y hy, eval₂_add]

theorem isHenselianFunctionWithResidue_mul {f g : (A →+* F) → F} {a b : A} (hf : IsHenselianFunctionWithResidue I f a) (hg : IsHenselianFunctionWithResidue I g b) :
    IsHenselianFunctionWithResidue I (fun π => f π * g π) (a * b) := by
  obtain ⟨q, z, w, hz, hw⟩ := exists_representsHenselianFunction_pair (F := F) hf hg
  refine ⟨q, z * w, ?_, fun π hπ y hy => ?_⟩
  · have := add_mem (I.mul_mem_right (aeval q.y₀ w) hz.1) (I.mul_mem_left a hw.1)
    convert this using 1
    simp only [map_mul]
    ring
  · show f π * g π = _
    rw [hz.2 π hπ y hy, hw.2 π hπ y hy, eval₂_mul]

theorem isHenselianFunctionWithResidue_neg {f : (A →+* F) → F} {a : A} (hf : IsHenselianFunctionWithResidue I f a) : IsHenselianFunctionWithResidue I (fun π => - f π) (- a) := by
  obtain ⟨p, z, h1, h2⟩ := hf
  refine ⟨p, -z, ?_, fun π hπ y hy => ?_⟩
  · have := I.neg_mem h1
    convert this using 1
    simp only [map_neg]
    ring
  · show - f π = _
    rw [h2 π hπ y hy, eval₂_neg]

theorem isHenselianFunctionWithResidue_of_sub_mem {f : (A →+* F) → F} {a b : A} (hf : IsHenselianFunctionWithResidue I f a) (h : a - b ∈ I) : IsHenselianFunctionWithResidue I f b := by
  obtain ⟨p, z, h1, h2⟩ := hf
  refine ⟨p, z, ?_, h2⟩
  have := add_mem h1 h
  simpa using this

theorem isHenselianFunctionWithResidue_congr {f g : (A →+* F) → F} {a : A} (hf : IsHenselianFunctionWithResidue I f a) (h : ∀ π, IsAdmissible I π → g π = f π) :
    IsHenselianFunctionWithResidue I g a := by
  obtain ⟨p, z, h1, h2⟩ := hf
  exact ⟨p, z, h1, fun π hπ y hy => (h π hπ).trans (h2 π hπ y hy)⟩

theorem isHenselianFunctionWithResidue_inv {f : (A →+* F) → F} {a u : A} (hf : IsHenselianFunctionWithResidue I f a) (hu : u * a - 1 ∈ I) :
    IsHenselianFunctionWithResidue I (fun π => (f π)⁻¹) u := by
  obtain ⟨p, z, h1, h2⟩ := hf
  have hu' : u * aeval p.y₀ z - 1 ∈ I := by
    have := add_mem (I.mul_mem_left u h1) hu
    convert this using 1
    ring
  obtain ⟨q, ρ, σ, -, hσ, hs⟩ := exists_extension_of_jacobian_unit (F := F) p 1
    (fun _ => rename Sum.inl z * X (Sum.inr 0) - 1) (fun _ => u)
    (fun _ => by
      simp only [map_sub, map_mul, aeval_rename, Sum.elim_comp_inl, aeval_X, Sum.elim_inr, map_one]
      convert hu' using 2
      ring)
    ⟨u, by
      convert hu' using 3
      simp [pderiv_inr_rename_inl, eval_rename, Sum.elim_comp_inl]⟩
  refine ⟨q, X (σ 0), by simp [hσ], fun π hπ y hy => ?_⟩
  obtain ⟨h3, h4, -⟩ := (hs π y).1 hy
  show (f π)⁻¹ = _
  rw [h2 π hπ _ h3, eval₂_X]
  have := h4 0
  simp only [eval₂_sub, eval₂_mul, eval₂_rename, Sum.elim_comp_inl, eval₂_X, Sum.elim_inr, eval₂_one,
    sub_eq_zero] at this
  exact inv_eq_of_mul_eq_one_right this

variable [IsUltrametricDist F]

theorem norm_eval₂_le_one_and_sub_lt_one {σ : Type*} (π : A →+* F) (hπ : ∀ a, ‖π a‖ ≤ 1) (t t' : σ → F) (ht : ∀ i, ‖t i‖ ≤ 1)
    (ht' : ∀ i, ‖t' i‖ ≤ 1) (h : ∀ i, ‖t i - t' i‖ < 1) (z : MvPolynomial σ A) :
    ‖eval₂ π t z‖ ≤ 1 ∧ ‖eval₂ π t z - eval₂ π t' z‖ < 1 := by
  induction z using MvPolynomial.induction_on with
  | C a => simp [hπ]
  | add p q hp hq =>
    simp only [eval₂_add]
    refine ⟨(IsUltrametricDist.norm_add_le_max _ _).trans (max_le hp.1 hq.1), ?_⟩
    have e : eval₂ π t p + eval₂ π t q - (eval₂ π t' p + eval₂ π t' q) =
      (eval₂ π t p - eval₂ π t' p) + (eval₂ π t q - eval₂ π t' q) := by ring
    rw [e]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hp.2 hq.2)
  | mul_X p i hp =>
    simp only [eval₂_mul, eval₂_X]
    refine ⟨by rw [norm_mul]; exact mul_le_one₀ hp.1 (norm_nonneg _) (ht i), ?_⟩
    have e : eval₂ π t p * t i - eval₂ π t' p * t' i =
      (eval₂ π t p - eval₂ π t' p) * t' i + eval₂ π t p * (t i - t' i) := by ring
    rw [e]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
    · rw [norm_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (ht' i)) hp.2
    · rw [norm_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hp.1) (h i)

theorem eval₂_map_eq_aeval {σ : Type*} (π : A →+* F) (y₀ : σ → A) (z : MvPolynomial σ A) :
    eval₂ π (fun i => π (y₀ i)) z = π (aeval y₀ z) := by
  rw [aeval_def, eval₂_comp_left π (algebraMap A A) y₀ z]
  simp [Function.comp_def]

theorem norm_le_one_of_isHenselSolution {p : SquareSystemWithApproxRoot A I} {π : A →+* F} (hπ : IsAdmissible I π) {y} (hy : p.IsHenselSolution π y) (i) : ‖y i‖ ≤ 1 := by
  have h3 := IsUltrametricDist.norm_add_le_max (y i - π (p.y₀ i)) (π (p.y₀ i))
  rw [sub_add_cancel] at h3
  exact h3.trans (max_le (hy.2 i).le (hπ.1 _))

theorem norm_sub_lt_one_and_norm_le_one [CompleteSpace F] {f : (A →+* F) → F} {a : A} (hf : IsHenselianFunctionWithResidue I f a) (π : A →+* F)
    (hπ : IsAdmissible I π) : ‖f π - π a‖ < 1 ∧ ‖f π‖ ≤ 1 := by
  obtain ⟨p, z, h1, h2⟩ := hf
  obtain ⟨y, hy, -⟩ := existsUnique_isHenselSolution p π hπ
  obtain ⟨h3, h4⟩ := norm_eval₂_le_one_and_sub_lt_one π hπ.1 y (fun i => π (p.y₀ i)) (norm_le_one_of_isHenselSolution hπ hy) (fun _ => hπ.1 _) hy.2 z
  rw [h2 π hπ y hy]
  refine ⟨?_, h3⟩
  rw [eval₂_map_eq_aeval] at h4
  have e : eval₂ π y z - π a = (eval₂ π y z - π (aeval p.y₀ z)) + π (aeval p.y₀ z - a) := by simp
  rw [e]
  exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt h4 (hπ.2 _ h1))

theorem henselianFunctionRingOps_of_completeSpace [CompleteSpace F] : HenselianFunctionRingOps A F I :=
  ⟨isHenselianFunctionWithResidue_apply, fun _ _ _ _ hf hg => ⟨isHenselianFunctionWithResidue_add hf hg, isHenselianFunctionWithResidue_mul hf hg, isHenselianFunctionWithResidue_neg hf⟩, fun _ _ _ hf h => isHenselianFunctionWithResidue_of_sub_mem hf h,
    fun _ _ _ hf h => isHenselianFunctionWithResidue_congr hf h, fun _ _ hf π hπ => norm_sub_lt_one_and_norm_le_one hf π hπ, fun _ _ _ hf hu => isHenselianFunctionWithResidue_inv hf hu⟩

theorem isHenselianFunctionWithResidue_eval₂ {B : Type u} [CommRing B] (T : (A →+* F) → (B →+* F)) (τ : B →+* A ⧸ I)
    (hT : ∀ b a, Ideal.Quotient.mk I a = τ b → IsHenselianFunctionWithResidue I (fun π => T π b) a)
    {σ : Type*} (y : (A →+* F) → σ → F) (y₀ : σ → A) (hy : ∀ l, IsHenselianFunctionWithResidue I (fun π => y π l) (y₀ l))
    (P : MvPolynomial σ B) (a : A)
    (ha : Ideal.Quotient.mk I a = eval₂ τ (fun l => Ideal.Quotient.mk I (y₀ l)) P) :
    IsHenselianFunctionWithResidue I (fun π => eval₂ (T π) (y π) P) a := by
  induction P using MvPolynomial.induction_on generalizing a with
  | C b =>
    simp only [eval₂_C] at ha ⊢
    exact hT b a ha
  | add p q hp hq =>
    obtain ⟨a₁, h₁⟩ := Ideal.Quotient.mk_surjective (eval₂ τ (fun l => Ideal.Quotient.mk I (y₀ l)) p)
    obtain ⟨a₂, h₂⟩ := Ideal.Quotient.mk_surjective (eval₂ τ (fun l => Ideal.Quotient.mk I (y₀ l)) q)
    have := isHenselianFunctionWithResidue_add (hp a₁ h₁) (hq a₂ h₂)
    simp only [eval₂_add]
    refine isHenselianFunctionWithResidue_of_sub_mem this (Ideal.Quotient.eq.1 ?_)
    rw [map_add, h₁, h₂, ha, eval₂_add]
  | mul_X p n hp =>
    obtain ⟨a₁, h₁⟩ := Ideal.Quotient.mk_surjective (eval₂ τ (fun l => Ideal.Quotient.mk I (y₀ l)) p)
    have := isHenselianFunctionWithResidue_mul (hp a₁ h₁) (hy n)
    simp only [eval₂_mul, eval₂_X]
    refine isHenselianFunctionWithResidue_of_sub_mem this (Ideal.Quotient.eq.1 ?_)
    rw [map_mul, h₁, ha, eval₂_mul, eval₂_X]

end IsHenselianFunction
end Desingularization.HenselianFunctions

end HenselianFunctionRingOps
