module

public import Desingularization.LogResolution.OrthonormalPBasis.UnipotentCoordinateTower

@[expose] public section

section UltrametricAbsValue

open Finset

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.AnisotropicDescent

structure IsUltrametricAbsValue {E : Type u} [Field E] (N : E → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ N x
  zero : N 0 = 0
  one : N 1 = 1
  add : ∀ x y, N (x + y) ≤ max (N x) (N y)
  mul : ∀ x y, N (x * y) = N x * N y

lemma IsUltrametricAbsValue.map_pow {E : Type u} [Field E] {N : E → ℝ} (h : IsUltrametricAbsValue N) (x : E) (k : ℕ) :
    N (x ^ k) = N x ^ k := by
  induction k with
  | zero => simp [h.one]
  | succ k ih => rw [pow_succ, h.mul, ih, pow_succ]

lemma IsUltrametricAbsValue.sum_le_of_forall_le {E : Type u} [Field E] {N : E → ℝ} (h : IsUltrametricAbsValue N) {ι : Type} (s : Finset ι)
    (f : ι → E) (M : ℝ) (hM : 0 ≤ M) (hf : ∀ i ∈ s, N (f i) ≤ M) : N (∑ i ∈ s, f i) ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [h.zero, hM]
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (h.add _ _).trans (max_le (hf a (mem_insert_self a s))
      (ih fun i hi => hf i (mem_insert_of_mem hi)))

lemma IsUltrametricAbsValue.mul_le_of_le_one_of_le {E : Type u} [Field E] {N : E → ℝ} (h : IsUltrametricAbsValue N) (x y : E) (M : ℝ)
    (hx : N x ≤ 1) (hy : N y ≤ M) : N (x * y) ≤ M := by
  rw [h.mul]
  calc N x * N y ≤ 1 * N y := mul_le_mul_of_nonneg_right hx (h.nonneg y)
    _ ≤ M := by linarith

lemma apply_le_of_injective_of_linear_combination_le {κ E : Type u} [Field κ] [Field E] (φ : κ →+* E) {N : E → ℝ} (hN : IsUltrametricAbsValue N)
    (hφ : ∀ c, N (φ c) ≤ 1) {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β]
    [DecidableEq β] (α : ι → β → κ) (hinj : ∀ x : ι → κ, (∀ b, ∑ l, α l b * x l = 0) → x = 0)
    (y : ι → E) (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ b, N (∑ l, φ (α l b) * y l) ≤ M) (l₀ : ι) :
    N (y l₀) ≤ M := by
  let A : Matrix β ι κ := fun b l => α l b
  have hker : LinearMap.ker (Matrix.mulVecLin A) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    apply hinj
    intro b
    have := congrFun hx b
    change (Matrix.mulVec A x) b = 0 at this
    simpa [Matrix.mulVec, dotProduct, A, mul_comm] using this
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ hker
  let L : ι → β → κ := fun l b => g (fun j => if b = j then 1 else 0) l
  have hid : ∀ l, ∑ b, L l₀ b * α l b = if l = l₀ then 1 else 0 := by
    intro l
    have h1 := congrArg (fun x => x l₀) (LinearMap.congr_fun hg (fun j => if l = j then 1 else 0))
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h1
    rw [LinearMap.pi_apply_eq_sum_univ g] at h1
    have h2 : Matrix.mulVecLin A (fun j => if l = j then 1 else 0) = fun b => α l b := by
      funext b
      change (Matrix.mulVec A _) b = _
      simp [Matrix.mulVec, dotProduct, A]
    rw [h2] at h1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [L]; ring
  have hy : y l₀ = ∑ b, φ (L l₀ b) * ∑ l, φ (α l b) * y l := by
    simp_rw [mul_sum]
    rw [sum_comm]
    have : ∀ l, ∑ b, φ (L l₀ b) * (φ (α l b) * y l) = φ (∑ b, L l₀ b * α l b) * y l := by
      intro l; rw [map_sum, sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_mul]; ring
    simp_rw [this, hid]
    simp
  rw [hy]
  exact hN.sum_le_of_forall_le _ _ M hM0 fun b _ => hN.mul_le_of_le_one_of_le _ _ M (hφ _) (hM b)

end Desingularization.LogResolution.AdditivePolynomials.AnisotropicDescent

end UltrametricAbsValue

section AnisotropicSystemDescent

open Finset Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.AnisotropicDescent

def pBasisMonomial {p : ℕ} {σ : Type} [Fintype σ] {R : Type u} [CommRing R] (w : σ → R) (I : σ → Fin p) : R :=
  ∏ s, w s ^ (I s : ℕ)

def IsAnisotropicSystem (p : ℕ) {κ : Type u} [Field κ] {ι β : Type} [Fintype ι] (d : ι → ℕ)
    (α : ι → β → κ) : Prop :=
  ∀ x : ι → κ, (∀ b, ∑ l, α l b * x l ^ p ^ d l = 0) → x = 0

section
variable {p : ℕ} {κ : Type u} [Field κ] {j : ℕ} {u : Fin j → κ}

noncomputable def pBasisCoeffsFin (hu : IsPBasis p u) (x : κ) : (Fin j → Fin p) → κ := (hu x).exists.choose

lemma eq_sum_pBasisMonomial_mul_pBasisCoeffsFin_pow (hu : IsPBasis p u) (x : κ) : x = ∑ K, pBasisMonomial u K * pBasisCoeffsFin hu x K ^ p :=
  (hu x).exists.choose_spec

lemma eq_zero_of_isPBasis_of_sum_pBasisMonomial_mul_pow_eq_zero [NeZero p] (hu : IsPBasis p u) (a : (Fin j → Fin p) → κ)
    (h : ∑ K, pBasisMonomial u K * a K ^ p = 0) : a = 0 := by
  obtain ⟨c, -, hc⟩ := hu 0
  have h1 : a = c := hc a h.symm
  have h2 : (0 : (Fin j → Fin p) → κ) = c := hc 0 (by simp [zero_pow (NeZero.ne p)])
  rw [h1, ← h2]

abbrev DescentVars (ι : Type) (d : ι → ℕ) (j p : ℕ) : Type :=
  ({l : ι // d l = 0} × (Fin j → Fin p)) ⊕ {l : ι // d l ≠ 0}

variable {ι β : Type} (d : ι → ℕ)

def descentDegrees : DescentVars ι d j p → ℕ := Sum.elim (fun _ => 0) (fun l => d l.1 - 1)

noncomputable def descentCoeffs (hu : IsPBasis p u) (α : ι → β → κ) :
    DescentVars ι d j p → (Fin j → Fin p) × β → κ :=
  fun q kb => Sum.elim (fun lI => pBasisCoeffsFin hu (α lI.1.1 kb.2 * pBasisMonomial u lI.2) kb.1)
    (fun l => pBasisCoeffsFin hu (α l.1 kb.2) kb.1) q

lemma sum_pBasisMonomial_mul_descentCoeffs_pow (hu : IsPBasis p u) (α : ι → β → κ) (q : DescentVars ι d j p) (b : β) :
    ∑ K, pBasisMonomial u K * descentCoeffs d hu α q (K, b) ^ p =
      Sum.elim (fun lI => α lI.1.1 b * pBasisMonomial u lI.2) (fun l => α l.1 b) q := by
  cases q with
  | inl lI => simp only [descentCoeffs, Sum.elim_inl]; exact (eq_sum_pBasisMonomial_mul_pBasisCoeffsFin_pow hu _).symm
  | inr l => simp only [descentCoeffs, Sum.elim_inr]; exact (eq_sum_pBasisMonomial_mul_pBasisCoeffsFin_pow hu _).symm

lemma isAnisotropicSystem_descent [Fact p.Prime] [CharP κ p] [Fintype ι] (hu : IsPBasis p u) (α : ι → β → κ)
    (h : IsAnisotropicSystem p d α) : IsAnisotropicSystem p (descentDegrees (j := j) (p := p) d) (descentCoeffs d hu α) := by
  classical
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have : NeZero p := ⟨hp⟩
  intro x hx
  let X : ι → κ := fun l => if h : d l = 0 then ∑ I, pBasisMonomial u I * x (Sum.inl (⟨l, h⟩, I)) ^ p
    else x (Sum.inr ⟨l, h⟩)
  have hX : ∀ b, ∑ l, α l b * X l ^ p ^ d l = 0 := by
    intro b
    have e2 : ∑ K, pBasisMonomial u K * (∑ q, descentCoeffs d hu α q (K, b) * x q ^ p ^ descentDegrees d q) ^ p = 0 := by
      simp [hx (_, b), zero_pow hp]
    rw [← e2]
    have e3 : ∑ K, pBasisMonomial u K * (∑ q, descentCoeffs d hu α q (K, b) * x q ^ p ^ descentDegrees d q) ^ p =
        ∑ q, (∑ K, pBasisMonomial u K * descentCoeffs d hu α q (K, b) ^ p) * (x q ^ p ^ descentDegrees d q) ^ p := by
      simp_rw [sum_pow_char, mul_pow, mul_sum, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun q _ => sum_congr rfl fun K _ => by ring
    rw [e3]
    simp_rw [sum_pBasisMonomial_mul_descentCoeffs_pow]
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type,
      ← Fintype.sum_subtype_add_sum_subtype (fun l => d l = 0) (fun l => α l b * X l ^ p ^ d l)]
    congr 1
    · refine sum_congr rfl fun l _ => ?_
      simp only [X, dif_pos l.2, l.2, pow_zero, pow_one, descentDegrees, Sum.elim_inl, mul_sum]
      refine sum_congr rfl fun I _ => by ring
    · refine sum_congr rfl fun l _ => ?_
      simp only [X, dif_neg l.2, descentDegrees, Sum.elim_inr]
      rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr l.2)]
  have hX0 := h X hX
  funext q
  cases q with
  | inl lI =>
    obtain ⟨⟨l, hl⟩, I⟩ := lI
    have h1 : X l = 0 := congrFun hX0 l
    simp only [X, dif_pos hl] at h1
    exact congrFun (eq_zero_of_isPBasis_of_sum_pBasisMonomial_mul_pow_eq_zero hu (fun I => x (Sum.inl (⟨l, hl⟩, I))) h1) I
  | inr l =>
    obtain ⟨l, hl⟩ := l
    have h1 : X l = 0 := congrFun hX0 l
    simpa only [X, dif_neg hl, Pi.zero_apply] using h1
end

end Desingularization.LogResolution.AdditivePolynomials.AnisotropicDescent

end AnisotropicSystemDescent

section DescentComponentRoot

open Finset Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.AnisotropicDescent

lemma IsUltrametricAbsValue.pBasisMonomial_le_one {p : ℕ} {E : Type u} [Field E] {N : E → ℝ} (h : IsUltrametricAbsValue N) {σ : Type}
    [Fintype σ] (w : σ → E) (hw : ∀ s, N (w s) ≤ 1) (Q : σ → Fin p) : N (pBasisMonomial w Q) ≤ 1 := by
  unfold pBasisMonomial
  refine Finset.prod_induction _ (fun x => N x ≤ 1) (fun a b ha hb => ?_) (by simp [h.one])
    (fun s _ => ?_)
  · rw [h.mul]; exact mul_le_one₀ ha (h.nonneg b) hb
  · rw [h.map_pow]; exact pow_le_one₀ (h.nonneg _) (hw s)

lemma sum_eq_sum_sum_elim {R : Type u} [AddCommMonoid R] {p j e : ℕ} (F : (Fin j ⊕ Fin e → Fin p) → R) :
    ∑ Q, F Q = ∑ K, ∑ J, F (Sum.elim K J) := by
  rw [← (Equiv.sumArrowEquivProdArrow (Fin j) (Fin e) (Fin p)).symm.sum_comp,
    Fintype.sum_prod_type]
  rfl

lemma pBasisMonomial_sum_elim {p j e : ℕ} {κ E : Type u} [Field κ] [Field E] (φ : κ →+* E) (u : Fin j → κ)
    (v : Fin e → E) (K : Fin j → Fin p) (J : Fin e → Fin p) :
    pBasisMonomial (Sum.elim (fun s => φ (u s)) v) (Sum.elim K J) = φ (pBasisMonomial u K) * pBasisMonomial v J := by
  simp [pBasisMonomial, Fintype.prod_sum_type, map_prod, map_pow]

section
variable {p : ℕ} {κ E : Type u} [Field κ] [Field E] (φ : κ →+* E) {j e : ℕ} {u : Fin j → κ}
  (hu : IsPBasis p u) {ι β : Type} (d : ι → ℕ) (α : ι → β → κ)

def descentUnknowns [NeZero p] (y : ι → E) (z : ι → (Fin j ⊕ Fin e → Fin p) → E) (J : Fin e → Fin p) :
    DescentVars ι d j p → E :=
  Sum.elim (fun lI => z lI.1.1 (Sum.elim lI.2 J)) (fun l => if J = 0 then y l.1 else 0)

noncomputable def descentComponentRoot [Fintype ι] [NeZero p] (y : ι → E) (z : ι → (Fin j ⊕ Fin e → Fin p) → E)
    (K : Fin j → Fin p) (J : Fin e → Fin p) (b : β) : E :=
  ∑ q, φ (descentCoeffs d hu α q (K, b)) * descentUnknowns d y z J q ^ p ^ descentDegrees d q

lemma sum_mul_pow_pow_eq_sum_descentComponentRoot [Fact p.Prime] [CharP E p] [Fintype ι] [NeZero p] (v : Fin e → E) (y : ι → E)
    (z : ι → (Fin j ⊕ Fin e → Fin p) → E)
    (hz : ∀ l, y l = ∑ Q, pBasisMonomial (Sum.elim (fun s => φ (u s)) v) Q * z l Q ^ p) (b : β) :
    ∑ l, φ (α l b) * y l ^ p ^ d l = ∑ Q, pBasisMonomial (Sum.elim (fun s => φ (u s)) v) Q *
      descentComponentRoot φ hu d α y z (Q ∘ Sum.inl) (Q ∘ Sum.inr) b ^ p := by
  classical
  have hp : p ≠ 0 := NeZero.ne p
  rw [sum_eq_sum_sum_elim]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, pBasisMonomial_sum_elim, descentComponentRoot]
  let Y : (Fin e → Fin p) → DescentVars ι d j p → E := fun J q => (descentUnknowns d y z J q ^ p ^ descentDegrees d q) ^ p
  have e1 : ∀ K J, φ (pBasisMonomial u K) * pBasisMonomial v J *
      (∑ q, φ (descentCoeffs d hu α q (K, b)) * descentUnknowns d y z J q ^ p ^ descentDegrees d q) ^ p =
      ∑ q, pBasisMonomial v J * Y J q * φ (pBasisMonomial u K * descentCoeffs d hu α q (K, b) ^ p) := by
    intro K J
    rw [sum_pow_char, mul_sum]
    refine sum_congr rfl fun q _ => ?_
    simp only [Y, map_mul, map_pow, mul_pow]; ring
  simp_rw [e1]
  rw [show (∑ K, ∑ J, ∑ q, pBasisMonomial v J * Y J q * φ (pBasisMonomial u K * descentCoeffs d hu α q (K, b) ^ p)) =
      ∑ q, ∑ J, ∑ K, pBasisMonomial v J * Y J q * φ (pBasisMonomial u K * descentCoeffs d hu α q (K, b) ^ p) from by
    calc _ = ∑ K, ∑ q, ∑ J, pBasisMonomial v J * Y J q * φ (pBasisMonomial u K * descentCoeffs d hu α q (K, b) ^ p) :=
          sum_congr rfl fun K _ => sum_comm
      _ = ∑ q, ∑ K, ∑ J, pBasisMonomial v J * Y J q * φ (pBasisMonomial u K * descentCoeffs d hu α q (K, b) ^ p) := sum_comm
      _ = _ := sum_congr rfl fun q _ => sum_comm]
  simp_rw [← mul_sum, ← map_sum, sum_pBasisMonomial_mul_descentCoeffs_pow]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type,
    ← Fintype.sum_subtype_add_sum_subtype (fun l => d l = 0) (fun l => φ (α l b) * y l ^ p ^ d l)]
  congr 1
  · refine sum_congr rfl fun l _ => ?_
    rw [l.2, pow_zero, pow_one, hz l, sum_eq_sum_sum_elim, mul_sum]
    refine sum_congr rfl fun K _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun J _ => ?_
    simp only [Y, descentUnknowns, descentDegrees, Sum.elim_inl, pow_zero, pow_one, pBasisMonomial_sum_elim, map_mul]; ring
  · refine sum_congr rfl fun l _ => ?_
    rw [sum_eq_single (0 : Fin e → Fin p)]
    · have hd : p ^ (d l.1 - 1) * p = p ^ d l.1 := by
        rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr l.2)]
      simp only [Y, descentUnknowns, descentDegrees, Sum.elim_inr, if_pos rfl, ← pow_mul, hd]
      simp [pBasisMonomial]; ring
    · intro J _ hJ
      simp only [Y, descentUnknowns, descentDegrees, Sum.elim_inr, if_neg hJ]
      rw [zero_pow (pow_ne_zero _ hp), zero_pow hp]; ring
    · simp
end

end Desingularization.LogResolution.AdditivePolynomials.AnisotropicDescent

end DescentComponentRoot

section AnisotropicSystemBound

open Finset Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.AnisotropicDescent

theorem pow_pow_le_of_isAnisotropicSystem {p : ℕ} [Fact p.Prime] {κ E : Type u} [Field κ] [Field E] [CharP κ p] [CharP E p]
    (φ : κ →+* E) {N : E → ℝ} (hN : IsUltrametricAbsValue N) (hφ : ∀ c, N (φ c) ≤ 1) {j e : ℕ} {u : Fin j → κ}
    (hu : IsPBasis p u) (v : Fin e → E)
    (hexp : ∀ x : E, ∃ a : (Fin j ⊕ Fin e → Fin p) → E,
      x = ∑ Q, pBasisMonomial (Sum.elim (fun s => φ (u s)) v) Q * a Q ^ p)
    (hon : ∀ (a : (Fin j ⊕ Fin e → Fin p) → E) Q,
      N (a Q) ^ p ≤ N (∑ Q', pBasisMonomial (Sum.elim (fun s => φ (u s)) v) Q' * a Q' ^ p))
    (hw : ∀ s, N (Sum.elim (fun s => φ (u s)) v s) ≤ 1) :
    ∀ (n : ℕ) (ι β : Type) [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β] (d : ι → ℕ)
      (α : ι → β → κ), (∀ l, d l ≤ n) → IsAnisotropicSystem p d α → ∀ (y : ι → E) (M : ℝ), 0 ≤ M →
      (∀ b, N (∑ l, φ (α l b) * y l ^ p ^ d l) ≤ M) → ∀ l₀, N (y l₀) ^ p ^ d l₀ ≤ M := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have : NeZero p := ⟨hp⟩
  intro n
  induction n with
  | zero =>
    intro ι β _ _ _ _ d α hd ha y M hM hb l₀
    have hd0 : ∀ l, d l = 0 := fun l => Nat.le_zero.mp (hd l)
    simp only [hd0, pow_zero, pow_one] at hb ⊢
    refine apply_le_of_injective_of_linear_combination_le φ hN hφ α (fun x hx => ha x ?_) y M hM hb l₀
    intro b
    simpa [hd0] using hx b
  | succ n ih =>
    intro ι β _ _ _ _ d α hd ha y M hM hb l₀
    set M' := M ^ ((p : ℝ)⁻¹) with hM'def
    have hM' : 0 ≤ M' := Real.rpow_nonneg hM _
    have hM'p : M' ^ p = M := Real.rpow_inv_natCast_pow hM hp
    choose z hz using fun l => hexp (y l)
    have key : ∀ (J : Fin e → Fin p) (kb : (Fin j → Fin p) × β),
        N (descentComponentRoot φ hu d α y z kb.1 J kb.2) ≤ M' := by
      intro J kb
      have h1 := hon (fun Q => descentComponentRoot φ hu d α y z (Q ∘ Sum.inl) (Q ∘ Sum.inr) kb.2) (Sum.elim kb.1 J)
      rw [← sum_mul_pow_pow_eq_sum_descentComponentRoot φ hu d α v y z hz kb.2] at h1
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr] at h1
      rw [← pow_le_pow_iff_left₀ (hN.nonneg _) hM' hp, hM'p]
      exact h1.trans (hb kb.2)
    have hdn : ∀ q, descentDegrees (j := j) (p := p) d q ≤ n := by
      intro q
      cases q with
      | inl _ => simp [descentDegrees]
      | inr l =>
        simp only [descentDegrees, Sum.elim_inr]
        have := hd l.1
        omega
    have ih' : ∀ J q, N (descentUnknowns d y z J q) ^ p ^ descentDegrees d q ≤ M' := fun J =>
      ih (DescentVars ι d j p) ((Fin j → Fin p) × β) (descentDegrees d) (descentCoeffs d hu α) hdn (isAnisotropicSystem_descent d hu α ha)
        (descentUnknowns d y z J) M' hM' (key J)
    by_cases h0 : d l₀ = 0
    · rw [h0, pow_zero, pow_one, hz l₀]
      refine hN.sum_le_of_forall_le _ _ M hM fun Q _ => ?_
      have h2 := ih' (Q ∘ Sum.inr) (Sum.inl (⟨l₀, h0⟩, Q ∘ Sum.inl))
      simp only [descentUnknowns, descentDegrees, Sum.elim_inl, Sum.elim_comp_inl_inr, pow_zero, pow_one] at h2
      rw [hN.mul, hN.map_pow, ← hM'p]
      calc N (pBasisMonomial _ Q) * N (z l₀ Q) ^ p ≤ 1 * M' ^ p :=
            mul_le_mul (hN.pBasisMonomial_le_one _ hw Q) (pow_le_pow_left₀ (hN.nonneg _) h2 p)
              (pow_nonneg (hN.nonneg _) _) zero_le_one
        _ = M' ^ p := one_mul _
    · have h2 := ih' 0 (Sum.inr ⟨l₀, h0⟩)
      simp only [descentUnknowns, descentDegrees, Sum.elim_inr, if_pos rfl] at h2
      have hd : p ^ (d l₀ - 1) * p = p ^ d l₀ := by
        rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr h0)]
      rw [← hd, pow_mul, ← hM'p]
      exact pow_le_pow_left₀ (pow_nonneg (hN.nonneg _) _) h2 p

end Desingularization.LogResolution.AdditivePolynomials.AnisotropicDescent

end AnisotropicSystemBound
