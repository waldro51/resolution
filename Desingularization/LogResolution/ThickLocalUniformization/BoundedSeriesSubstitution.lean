module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import Mathlib.RingTheory.MvPowerSeries.Rename
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

section BoundedCoeffSeries

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.ThickLocalUniformization.SharpClosureRepresentation
variable {K Ω : Type u} [Field K] [NormedField Ω] [IsUltrametricDist Ω] (P : K →+* Ω) {σ τ : Type}

def CoeffsBoundedBy (F : MvPowerSeries σ K) (t : ℝ) : Prop := ∀ d, ‖P (coeff d F)‖ ≤ t
noncomputable def evalHom (b : σ → Ω) : MvPolynomial σ K →+* Ω := MvPolynomial.eval₂Hom P b
def IsGaussPoint (b : σ → Ω) : Prop := (∀ i, ‖b i‖ ≤ 1) ∧ ∀ (Q : MvPolynomial σ K) d, ‖P (Q.coeff d)‖ ≤ ‖evalHom P b Q‖
def HasValueAt (b : σ → Ω) (F : MvPowerSeries σ K) (z : Ω) : Prop := (∃ t, CoeffsBoundedBy P F t) ∧ ∀ ε : ℝ, 0 < ε →
  ∃ N Q : MvPolynomial σ K, Q.coeff 0 = 1 ∧ CoeffsBoundedBy P (Q : MvPowerSeries σ K) 1 ∧
    CoeffsBoundedBy P (F * (Q : MvPowerSeries σ K) - (N : MvPowerSeries σ K)) ε ∧ ‖z * evalHom P b Q - evalHom P b N‖ ≤ ε

variable {P}
theorem norm_add_le_of_le {x y : Ω} {t : ℝ} (hx : ‖x‖ ≤ t) (hy : ‖y‖ ≤ t) : ‖x + y‖ ≤ t :=
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)
theorem norm_sub_le_of_le {x y : Ω} {t : ℝ} (hx : ‖x‖ ≤ t) (hy : ‖y‖ ≤ t) : ‖x - y‖ ≤ t := by
  rw [sub_eq_add_neg]; exact norm_add_le_of_le hx (by rwa [norm_neg])
theorem norm_mul_le_mul_of_le {x y : Ω} {s t : ℝ} (hx : ‖x‖ ≤ s) (hy : ‖y‖ ≤ t) : ‖x * y‖ ≤ s * t := by
  rw [norm_mul]; exact mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx)

namespace CoeffsBoundedBy
variable {F G : MvPowerSeries σ K} {s t : ℝ}
omit [IsUltrametricDist Ω] in
theorem nonneg (h : CoeffsBoundedBy P F t) : 0 ≤ t := (norm_nonneg _).trans (h 0)
omit [IsUltrametricDist Ω] in
theorem mono (h : CoeffsBoundedBy P F s) (hst : s ≤ t) : CoeffsBoundedBy P F t := fun d => (h d).trans hst
theorem add (h : CoeffsBoundedBy P F t) (h' : CoeffsBoundedBy P G t) : CoeffsBoundedBy P (F + G) t := fun d => by
  rw [map_add, map_add]; exact norm_add_le_of_le (h d) (h' d)
omit [IsUltrametricDist Ω] in
theorem neg (h : CoeffsBoundedBy P F t) : CoeffsBoundedBy P (-F) t := fun d => by rw [map_neg, map_neg, norm_neg]; exact h d
theorem sub (h : CoeffsBoundedBy P F t) (h' : CoeffsBoundedBy P G t) : CoeffsBoundedBy P (F - G) t := by rw [sub_eq_add_neg]; exact h.add h'.neg
theorem mul (h : CoeffsBoundedBy P F s) (h' : CoeffsBoundedBy P G t) : CoeffsBoundedBy P (F * G) (s * t) := fun d => by
  classical
  rw [coeff_mul, map_sum]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg h.nonneg h'.nonneg) fun x _ => by
    rw [map_mul]; exact norm_mul_le_mul_of_le (h _) (h' _)
theorem mul_of_coeffsBoundedBy_one_right (h : CoeffsBoundedBy P F s) (h' : CoeffsBoundedBy P G 1) : CoeffsBoundedBy P (F * G) s := by simpa using h.mul h'
theorem mul_of_coeffsBoundedBy_one_left (h : CoeffsBoundedBy P F 1) (h' : CoeffsBoundedBy P G s) : CoeffsBoundedBy P (F * G) s := by simpa using h.mul h'
omit [IsUltrametricDist Ω] in
theorem of_norm_C_le (c : K) (h : ‖P c‖ ≤ t) : CoeffsBoundedBy P (C c : MvPowerSeries σ K) t := fun d => by
  classical
  rw [coeff_C]; split_ifs
  · exact h
  · rw [map_zero, norm_zero]; exact (norm_nonneg _).trans h
omit [IsUltrametricDist Ω] in
theorem one : CoeffsBoundedBy P (1 : MvPowerSeries σ K) 1 := by
  have := CoeffsBoundedBy.of_norm_C_le (P := P) (σ := σ) (1 : K) (t := 1) (by simp); simpa using this
omit [IsUltrametricDist Ω] in
theorem coeffsBoundedBy_one_X (i : σ) : CoeffsBoundedBy P (X i : MvPowerSeries σ K) 1 := fun d => by
  classical
  rw [coeff_X]; split_ifs <;> simp
omit [IsUltrametricDist Ω] in
theorem zero (ht : 0 ≤ t) : CoeffsBoundedBy P (0 : MvPowerSeries σ K) t := fun d => by simpa using ht
theorem pow (h : CoeffsBoundedBy P F 1) (n : ℕ) : CoeffsBoundedBy P (F ^ n) 1 := by
  induction n with
  | zero => simpa using one
  | succ n ih => rw [pow_succ]; exact ih.mul_of_coeffsBoundedBy_one_right h
theorem prod {α : Type*} (s : Finset α) (f : α → MvPowerSeries σ K) (h : ∀ a ∈ s, CoeffsBoundedBy P (f a) 1) :
    CoeffsBoundedBy P (∏ a ∈ s, f a) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).mul_of_coeffsBoundedBy_one_right (ih fun x hx => h x (Finset.mem_insert_of_mem hx))
theorem inv (h : CoeffsBoundedBy P F 1) (h1 : constantCoeff F = 1) : CoeffsBoundedBy P F⁻¹ 1 := by
  classical
  intro d
  induction d using WellFoundedLT.induction with
  | _ d ih =>
    rw [coeff_inv, h1, inv_one]
    split_ifs
    · simp
    · rw [map_mul, map_neg, map_one, neg_one_mul, norm_neg, map_sum]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun x _ => ?_
      split_ifs with hlt
      · rw [map_mul]; simpa using norm_mul_le_mul_of_le (h x.1) (ih _ hlt)
      · simp
theorem of_mul_of_constantCoeff_eq_one (hG : CoeffsBoundedBy P G 1) (h1 : constantCoeff G = 1) (h : CoeffsBoundedBy P (F * G) t) : CoeffsBoundedBy P F t := by
  have : F = F * G * G⁻¹ := by
    rw [mul_assoc, MvPowerSeries.mul_inv_cancel _ (by rw [h1]; exact one_ne_zero), mul_one]
  rw [this]; exact h.mul_of_coeffsBoundedBy_one_right (hG.inv h1)
theorem subst [Finite σ] {c : σ → MvPowerSeries τ K} (hc0 : ∀ i, constantCoeff (c i) = 0) (hcb : ∀ i, CoeffsBoundedBy P (c i) 1)
    (hF : CoeffsBoundedBy P F t) : CoeffsBoundedBy P (MvPowerSeries.subst c F) t := fun d => by
  have ha : HasSubst c := hasSubst_of_constantCoeff_zero hc0
  rw [coeff_subst ha, finsum_eq_sum _ (coeff_subst_finite ha F d), map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hF.nonneg fun e _ => ?_
  have h1 : CoeffsBoundedBy P (e.prod fun s n => c s ^ n) 1 := prod _ _ fun s _ => (hcb s).pow _
  rw [smul_eq_mul, map_mul]; simpa using norm_mul_le_mul_of_le (hF e) (h1 d)
omit [IsUltrametricDist Ω] in
theorem exists_coe_mvPolynomial (Q : MvPolynomial σ K) : ∃ t, CoeffsBoundedBy P (Q : MvPowerSeries σ K) t :=
  ⟨∑ d ∈ Q.support, ‖P (Q.coeff d)‖, fun d => by
    rw [MvPolynomial.coeff_coe]
    by_cases h : d ∈ Q.support
    · exact Finset.single_le_sum (f := fun d => ‖P (Q.coeff d)‖) (fun _ _ => norm_nonneg _) h
    · rw [MvPolynomial.notMem_support_iff.1 h, map_zero, norm_zero]
      exact Finset.sum_nonneg fun _ _ => norm_nonneg _⟩
end CoeffsBoundedBy

variable {b : σ → Ω}
theorem norm_evalHom_le_of_coeffsBoundedBy (hb : ∀ i, ‖b i‖ ≤ 1) {Q : MvPolynomial σ K} {t : ℝ} (h : CoeffsBoundedBy P (Q : MvPowerSeries σ K) t) :
    ‖evalHom P b Q‖ ≤ t := by
  rw [evalHom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg h.nonneg fun d _ => ?_
  have h1 : ‖∏ i ∈ d.support, b i ^ d i‖ ≤ 1 := by
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hb i)
  have := h d
  rw [MvPolynomial.coeff_coe] at this
  simpa using norm_mul_le_mul_of_le this h1

omit [IsUltrametricDist Ω] in
theorem IsGaussPoint.coeffsBoundedBy_norm_evalHom (h : IsGaussPoint P b) (Q : MvPolynomial σ K) : CoeffsBoundedBy P (Q : MvPowerSeries σ K) ‖evalHom P b Q‖ := fun d => by
  rw [MvPolynomial.coeff_coe]; exact h.2 Q d
omit [IsUltrametricDist Ω] in
theorem IsGaussPoint.one_le_norm_evalHom_of_coeff_zero_eq_one (h : IsGaussPoint P b) {Q : MvPolynomial σ K} (h1 : Q.coeff 0 = 1) : 1 ≤ ‖evalHom P b Q‖ := by
  simpa [h1] using h.2 Q 0
omit [IsUltrametricDist Ω] in
theorem IsGaussPoint.comp_embedding (h : IsGaussPoint P b) (e : τ ↪ σ) : IsGaussPoint P (fun i => b (e i)) := ⟨fun i => h.1 _, fun Q d => by
  have := h.2 (MvPolynomial.rename e Q) (d.mapDomain e)
  rwa [MvPolynomial.coeff_rename_mapDomain _ e.injective, evalHom, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_rename] at this⟩

theorem le_of_forall_pos_le_max {x t : ℝ} (h : ∀ ε, 0 < ε → x ≤ max t ε) (ht : 0 ≤ t) : x ≤ t := by
  refine le_of_forall_pos_le_add fun ε hε => (h ε hε).trans (max_le (by linarith) (by linarith))

namespace HasValueAt
variable {F G : MvPowerSeries σ K} {z w : Ω}
theorem coe_mvPolynomial (Q : MvPolynomial σ K) : HasValueAt P b (Q : MvPowerSeries σ K) (evalHom P b Q) :=
  ⟨CoeffsBoundedBy.exists_coe_mvPolynomial Q, fun ε hε => ⟨Q, 1, by simp, by simpa using CoeffsBoundedBy.one, by simpa using CoeffsBoundedBy.zero hε.le, by simpa using hε.le⟩⟩
theorem hasValueAt_C (c : K) : HasValueAt P b (C c : MvPowerSeries σ K) (P c) := by
  simpa [evalHom] using coe_mvPolynomial (P := P) (b := b) (MvPolynomial.C c)
theorem hasValueAt_X (i : σ) : HasValueAt P b (X i : MvPowerSeries σ K) (b i) := by
  simpa [evalHom] using coe_mvPolynomial (P := P) (b := b) (MvPolynomial.X i)
theorem neg (h : HasValueAt P b F z) : HasValueAt P b (-F) (-z) := ⟨h.1.imp fun _ ht => ht.neg, fun ε hε => by
  obtain ⟨N, Q, h1, h2, h3, h4⟩ := h.2 ε hε
  refine ⟨-N, Q, h1, h2, ?_, ?_⟩
  · have : -F * (Q : MvPowerSeries σ K) - ((-N : MvPolynomial σ K) : MvPowerSeries σ K) = -(F * (Q : MvPowerSeries σ K) - (N : MvPowerSeries σ K)) := by
      have : ((-N : MvPolynomial σ K) : MvPowerSeries σ K) = -(N : MvPowerSeries σ K) :=
        map_neg (MvPolynomial.coeToMvPowerSeries.ringHom) N
      rw [this]; ring
    rw [this]; exact h3.neg
  · rw [map_neg, show -z * evalHom P b Q - -evalHom P b N = -(z * evalHom P b Q - evalHom P b N) by ring, norm_neg]; exact h4⟩
theorem add (hb : ∀ i, ‖b i‖ ≤ 1) (h : HasValueAt P b F z) (h' : HasValueAt P b G w) : HasValueAt P b (F + G) (z + w) := by
  obtain ⟨s, hs⟩ := h.1
  obtain ⟨t, ht⟩ := h'.1
  refine ⟨⟨max s t, (hs.mono (le_max_left _ _)).add (ht.mono (le_max_right _ _))⟩, fun ε hε => ?_⟩
  obtain ⟨N, Q, h1, h2, h3, h4⟩ := h.2 ε hε
  obtain ⟨N', Q', h1', h2', h3', h4'⟩ := h'.2 ε hε
  refine ⟨N * Q' + N' * Q, Q * Q', ?_, ?_, ?_, ?_⟩
  · rw [← MvPolynomial.constantCoeff_eq] at *; rw [map_mul, h1, h1', mul_one]
  · rw [MvPolynomial.coe_mul]; exact h2.mul_of_coeffsBoundedBy_one_right h2'
  · rw [MvPolynomial.coe_add, MvPolynomial.coe_mul, MvPolynomial.coe_mul, MvPolynomial.coe_mul,
      show (F + G) * ((Q : MvPowerSeries σ K) * (Q' : MvPowerSeries σ K)) - ((N : MvPowerSeries σ K) * (Q' : MvPowerSeries σ K) + (N' : MvPowerSeries σ K) * (Q : MvPowerSeries σ K)) =
        (F * (Q : MvPowerSeries σ K) - (N : MvPowerSeries σ K)) * (Q' : MvPowerSeries σ K) +
        (G * (Q' : MvPowerSeries σ K) - (N' : MvPowerSeries σ K)) * (Q : MvPowerSeries σ K) by ring]
    exact (h3.mul_of_coeffsBoundedBy_one_right h2').add (h3'.mul_of_coeffsBoundedBy_one_right h2)
  · rw [map_add, map_mul, map_mul, map_mul, show (z + w) * (evalHom P b Q * evalHom P b Q') - (evalHom P b N * evalHom P b Q' + evalHom P b N' * evalHom P b Q) =
      (z * evalHom P b Q - evalHom P b N) * evalHom P b Q' + (w * evalHom P b Q' - evalHom P b N') * evalHom P b Q by ring]
    exact norm_add_le_of_le (by simpa using norm_mul_le_mul_of_le h4 (norm_evalHom_le_of_coeffsBoundedBy hb h2')) (by simpa using norm_mul_le_mul_of_le h4' (norm_evalHom_le_of_coeffsBoundedBy hb h2))
theorem sub (hb : ∀ i, ‖b i‖ ≤ 1) (h : HasValueAt P b F z) (h' : HasValueAt P b G w) : HasValueAt P b (F - G) (z - w) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]; exact h.add hb h'.neg
theorem mul (hb : ∀ i, ‖b i‖ ≤ 1) (h : HasValueAt P b F z) (h' : HasValueAt P b G w) : HasValueAt P b (F * G) (z * w) := by
  obtain ⟨s, hs⟩ := h.1
  obtain ⟨t, ht⟩ := h'.1
  refine ⟨⟨s * t, hs.mul ht⟩, fun ε hε => ?_⟩
  set M := s + t + ‖w‖ + 1 with hM
  have hM0 : 1 ≤ M := by have := hs.nonneg; have := ht.nonneg; have := norm_nonneg w; linarith
  set δ := min 1 (ε / M) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (div_pos hε (by linarith))
  have hδM : δ * M ≤ ε := by
    have := min_le_right 1 (ε / M)
    rwa [le_div_iff₀ (by linarith)] at this
  have hδ1 : δ ≤ 1 := min_le_left _ _
  obtain ⟨N, Q, h1, h2, h3, h4⟩ := h.2 δ hδ0
  obtain ⟨N', Q', h1', h2', h3', h4'⟩ := h'.2 δ hδ0
  have hN : CoeffsBoundedBy P (N : MvPowerSeries σ K) M := by
    rw [show (N : MvPowerSeries σ K) = F * (Q : MvPowerSeries σ K) - (F * (Q : MvPowerSeries σ K) - (N : MvPowerSeries σ K)) by ring]
    have := ht.nonneg; have := norm_nonneg w
    exact ((hs.mul_of_coeffsBoundedBy_one_right h2).mono (by linarith)).sub (h3.mono (by linarith))
  refine ⟨N * N', Q * Q', ?_, ?_, ?_, ?_⟩
  · rw [← MvPolynomial.constantCoeff_eq] at *; rw [map_mul, h1, h1', mul_one]
  · rw [MvPolynomial.coe_mul]; exact h2.mul_of_coeffsBoundedBy_one_right h2'
  · rw [MvPolynomial.coe_mul, MvPolynomial.coe_mul,
      show F * G * ((Q : MvPowerSeries σ K) * (Q' : MvPowerSeries σ K)) - (N : MvPowerSeries σ K) * (N' : MvPowerSeries σ K) =
        (F * (Q : MvPowerSeries σ K) - (N : MvPowerSeries σ K)) * (G * (Q' : MvPowerSeries σ K)) +
        (G * (Q' : MvPowerSeries σ K) - (N' : MvPowerSeries σ K)) * (N : MvPowerSeries σ K) by ring]
    have := hs.nonneg; have := norm_nonneg w
    exact ((h3.mul ((ht.mul_of_coeffsBoundedBy_one_right h2').mono (show t ≤ M by linarith))).mono hδM).add ((h3'.mul hN).mono hδM)
  · rw [map_mul, map_mul, show z * w * (evalHom P b Q * evalHom P b Q') - evalHom P b N * evalHom P b N' =
      (z * evalHom P b Q - evalHom P b N) * (w * evalHom P b Q') + (w * evalHom P b Q' - evalHom P b N') * evalHom P b N by ring]
    have := hs.nonneg; have := ht.nonneg
    have hw : ‖w * evalHom P b Q'‖ ≤ M := by
      have := norm_mul_le_mul_of_le (le_refl ‖w‖) (norm_evalHom_le_of_coeffsBoundedBy hb h2'); linarith
    exact norm_add_le_of_le ((norm_mul_le_mul_of_le h4 hw).trans hδM) ((norm_mul_le_mul_of_le h4' (norm_evalHom_le_of_coeffsBoundedBy hb hN)).trans hδM)
theorem norm_le (hg : IsGaussPoint P b) (h : HasValueAt P b F z) {t : ℝ} (ht : CoeffsBoundedBy P F t) : ‖z‖ ≤ t := by
  refine le_of_forall_pos_le_max (fun ε hε => ?_) ht.nonneg
  obtain ⟨N, Q, h1, h2, h3, h4⟩ := h.2 ε hε
  have hN : CoeffsBoundedBy P (N : MvPowerSeries σ K) (max t ε) := by
    rw [show (N : MvPowerSeries σ K) = F * (Q : MvPowerSeries σ K) - (F * (Q : MvPowerSeries σ K) - (N : MvPowerSeries σ K)) by ring]
    exact ((ht.mul_of_coeffsBoundedBy_one_right h2).mono (le_max_left _ _)).sub (h3.mono (le_max_right _ _))
  have : ‖z * evalHom P b Q‖ ≤ max t ε := by
    rw [show z * evalHom P b Q = (z * evalHom P b Q - evalHom P b N) + evalHom P b N by ring]
    exact norm_add_le_of_le (h4.trans (le_max_right _ _)) (norm_evalHom_le_of_coeffsBoundedBy hg.1 hN)
  rw [norm_mul] at this
  exact (le_mul_of_one_le_right (norm_nonneg _) (hg.one_le_norm_evalHom_of_coeff_zero_eq_one h1)).trans this
theorem coeffsBoundedBy_norm (hg : IsGaussPoint P b) (h : HasValueAt P b F z) : CoeffsBoundedBy P F ‖z‖ := fun d => by
  refine le_of_forall_pos_le_max (fun ε hε => ?_) (norm_nonneg _)
  obtain ⟨N, Q, h1, h2, h3, h4⟩ := h.2 ε hε
  have hN : ‖evalHom P b N‖ ≤ max ‖z‖ ε := by
    rw [show evalHom P b N = z * evalHom P b Q - (z * evalHom P b Q - evalHom P b N) by ring]
    exact norm_sub_le_of_le ((by simpa using norm_mul_le_mul_of_le (le_refl ‖z‖) (norm_evalHom_le_of_coeffsBoundedBy hg.1 h2) : ‖z * _root_.Desingularization.LogResolution.ThickLocalUniformization.SharpClosureRepresentation.evalHom P b Q‖ ≤ ‖z‖).trans (le_max_left _ _))
      (h4.trans (le_max_right _ _))
  have : CoeffsBoundedBy P (F * (Q : MvPowerSeries σ K)) (max ‖z‖ ε) := by
    rw [show F * (Q : MvPowerSeries σ K) = (F * (Q : MvPowerSeries σ K) - (N : MvPowerSeries σ K)) + (N : MvPowerSeries σ K) by ring]
    exact (h3.mono (le_max_right _ _)).add ((hg.coeffsBoundedBy_norm_evalHom N).mono hN)
  exact CoeffsBoundedBy.of_mul_of_constantCoeff_eq_one h2 (by rw [← coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe, h1]) this d
theorem unique (hg : IsGaussPoint P b) (h : HasValueAt P b F z) (h' : HasValueAt P b F w) : z = w := by
  have := (h.sub hg.1 h').norm_le hg (t := 0) (by rw [sub_self]; exact CoeffsBoundedBy.zero le_rfl)
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
theorem norm_eq_one (hg : IsGaussPoint P b) (h : HasValueAt P b F z) (hF : CoeffsBoundedBy P F 1) (h1 : constantCoeff F = 1) : ‖z‖ = 1 :=
  le_antisymm (h.norm_le hg hF) (by simpa [coeff_zero_eq_constantCoeff_apply, h1] using h.coeffsBoundedBy_norm hg 0)
theorem of_ringHom_mvPolynomial (hb : ∀ i, ‖b i‖ ≤ 1) (φ : MvPolynomial τ K →+* MvPowerSeries σ K) (ψ : MvPolynomial τ K →+* Ω)
    (hC : ∀ c, HasValueAt P b (φ (MvPolynomial.C c)) (ψ (MvPolynomial.C c)))
    (hX : ∀ i, HasValueAt P b (φ (MvPolynomial.X i)) (ψ (MvPolynomial.X i))) (Q : MvPolynomial τ K) : HasValueAt P b (φ Q) (ψ Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => exact hC a
  | add p q hp hq => rw [map_add, map_add]; exact hp.add hb hq
  | mul_X p i hp => rw [map_mul, map_mul]; exact hp.mul hb (hX i)
end HasValueAt
end Desingularization.LogResolution.ThickLocalUniformization.SharpClosureRepresentation

end BoundedCoeffSeries

section CoeffsToSumMap

open MvPowerSeries
namespace Desingularization.LogResolution.ThickLocalUniformization.SharpClosureRepresentation
universe u
variable {K : Type u} [Field K] {σ₁ σ₂ : Type}

noncomputable def sumFinsuppEquiv : (σ₁ ⊕ σ₂ →₀ ℕ) ≃ (σ₁ →₀ ℕ) × (σ₂ →₀ ℕ) := Finsupp.sumFinsuppEquivProdFinsupp

@[simp] theorem sumFinsuppEquiv_fst_apply (d : σ₁ ⊕ σ₂ →₀ ℕ) (x : σ₁) : (sumFinsuppEquiv d).1 x = d (Sum.inl x) := by simp [sumFinsuppEquiv]
@[simp] theorem sumFinsuppEquiv_snd_apply (d : σ₁ ⊕ σ₂ →₀ ℕ) (x : σ₂) : (sumFinsuppEquiv d).2 x = d (Sum.inr x) := by simp [sumFinsuppEquiv]

theorem sumFinsuppEquiv_add (a b : σ₁ ⊕ σ₂ →₀ ℕ) : sumFinsuppEquiv (a + b) = sumFinsuppEquiv a + sumFinsuppEquiv b := by
  ext x <;> simp

theorem sumFinsuppEquiv_symm_add (a b : (σ₁ →₀ ℕ) × (σ₂ →₀ ℕ)) : sumFinsuppEquiv.symm (a + b) = sumFinsuppEquiv.symm a + sumFinsuppEquiv.symm b := by
  apply sumFinsuppEquiv.injective; rw [sumFinsuppEquiv_add]; simp

theorem eq_zero_iff_sumFinsuppEquiv_fst_snd_eq_zero {d : σ₁ ⊕ σ₂ →₀ ℕ} : d = 0 ↔ (sumFinsuppEquiv d).1 = 0 ∧ (sumFinsuppEquiv d).2 = 0 := by
  constructor
  · rintro rfl; constructor <;> ext x <;> simp
  · rintro ⟨h1, h2⟩; ext (x | x)
    · have := congrArg (fun f => f x) h1; simpa using this
    · have := congrArg (fun f => f x) h2; simpa using this

noncomputable def mapCoeffsToSumFun (τ : K →+* MvPowerSeries σ₁ K) (F : MvPowerSeries σ₂ K) : MvPowerSeries (σ₁ ⊕ σ₂) K :=
  fun d => coeff (sumFinsuppEquiv d).1 (τ (coeff (sumFinsuppEquiv d).2 F))

theorem coeff_mapCoeffsToSumFun (τ : K →+* MvPowerSeries σ₁ K) (F : MvPowerSeries σ₂ K) (d : σ₁ ⊕ σ₂ →₀ ℕ) :
    coeff d (mapCoeffsToSumFun τ F) = coeff (sumFinsuppEquiv d).1 (τ (coeff (sumFinsuppEquiv d).2 F)) := rfl

theorem mapCoeffsToSumFun_add (τ : K →+* MvPowerSeries σ₁ K) (F G : MvPowerSeries σ₂ K) :
    mapCoeffsToSumFun τ (F + G) = mapCoeffsToSumFun τ F + mapCoeffsToSumFun τ G := by
  ext d; simp [coeff_mapCoeffsToSumFun]

theorem mapCoeffsToSumFun_zero (τ : K →+* MvPowerSeries σ₁ K) : mapCoeffsToSumFun τ (0 : MvPowerSeries σ₂ K) = 0 := by
  ext d; simp [coeff_mapCoeffsToSumFun]

open Classical in
theorem coeff_mapCoeffsToSumFun_C (τ : K →+* MvPowerSeries σ₁ K) (y : K) (d : σ₁ ⊕ σ₂ →₀ ℕ) :
    coeff d (mapCoeffsToSumFun τ (C y : MvPowerSeries σ₂ K)) = if (sumFinsuppEquiv d).2 = 0 then coeff (sumFinsuppEquiv d).1 (τ y) else 0 := by
  classical
  rw [coeff_mapCoeffsToSumFun, coeff_C]; split_ifs <;> simp

theorem mapCoeffsToSumFun_one (τ : K →+* MvPowerSeries σ₁ K) : mapCoeffsToSumFun τ (1 : MvPowerSeries σ₂ K) = 1 := by
  classical
  ext d
  have h1 : (1 : MvPowerSeries σ₂ K) = C 1 := by simp
  rw [h1, coeff_mapCoeffsToSumFun_C, map_one, coeff_one, coeff_one]
  by_cases ha : (sumFinsuppEquiv d).1 = 0 <;> by_cases hb : (sumFinsuppEquiv d).2 = 0 <;> simp [ha, hb, eq_zero_iff_sumFinsuppEquiv_fst_snd_eq_zero (d := d)]

theorem mapCoeffsToSumFun_mul (τ : K →+* MvPowerSeries σ₁ K) (F G : MvPowerSeries σ₂ K) :
    mapCoeffsToSumFun τ (F * G) = mapCoeffsToSumFun τ F * mapCoeffsToSumFun τ G := by
  classical
  ext d
  rw [coeff_mapCoeffsToSumFun, coeff_mul, map_sum, map_sum, coeff_mul]
  simp_rw [map_mul, coeff_mul]
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_nbij' (fun r => (((sumFinsuppEquiv r.1).2, (sumFinsuppEquiv r.2).2), ((sumFinsuppEquiv r.1).1, (sumFinsuppEquiv r.2).1)))
    (fun x => (sumFinsuppEquiv.symm (x.2.1, x.1.1), sumFinsuppEquiv.symm (x.2.2, x.1.2))) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨r1, r2⟩ hr
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hr
    rw [Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal,
      Finset.HasAntidiagonal.mem_antidiagonal]
    rw [← hr, sumFinsuppEquiv_add]; simp
  · rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ hx
    rw [Finset.mem_product, Finset.HasAntidiagonal.mem_antidiagonal,
      Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal, ← sumFinsuppEquiv_symm_add, Prod.mk_add_mk]
    simp only at hx
    rw [hx.1, hx.2]; simp
  · rintro ⟨r1, r2⟩ -; simp
  · rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ -; simp
  · rintro ⟨r1, r2⟩ -; simp [coeff_mapCoeffsToSumFun]

noncomputable def mapCoeffsToSumHom (τ : K →+* MvPowerSeries σ₁ K) : MvPowerSeries σ₂ K →+* MvPowerSeries (σ₁ ⊕ σ₂) K where
  toFun := mapCoeffsToSumFun τ
  map_one' := mapCoeffsToSumFun_one τ
  map_mul' := mapCoeffsToSumFun_mul τ
  map_zero' := mapCoeffsToSumFun_zero τ
  map_add' := mapCoeffsToSumFun_add τ

theorem mapCoeffsToSumHom_apply (τ : K →+* MvPowerSeries σ₁ K) (F : MvPowerSeries σ₂ K) : mapCoeffsToSumHom τ F = mapCoeffsToSumFun τ F := rfl

open Classical in
theorem coeff_rename_inl (G : MvPowerSeries σ₁ K) (d : σ₁ ⊕ σ₂ →₀ ℕ) :
    coeff d (rename (Function.Embedding.inl) G) = if (sumFinsuppEquiv d).2 = 0 then coeff (sumFinsuppEquiv d).1 G else 0 := by
  classical
  split_ifs with h
  · have hd : d = Finsupp.embDomain Function.Embedding.inl (sumFinsuppEquiv d).1 := by
      ext (x | x)
      · simp
      · have := congrArg (fun f => f x) h; simp at this; simp [this]
    conv_lhs => rw [hd]
    rw [coeff_embDomain_rename]
  · apply coeff_rename_eq_zero
    rintro ⟨a, rfl⟩
    apply h; ext x; simp [Finsupp.mapDomain_of_notMem_range]

theorem mapCoeffsToSumFun_C (τ : K →+* MvPowerSeries σ₁ K) (y : K) :
    mapCoeffsToSumFun τ (C y : MvPowerSeries σ₂ K) = rename Function.Embedding.inl (τ y) := by
  ext d; rw [coeff_mapCoeffsToSumFun_C, coeff_rename_inl]

theorem mapCoeffsToSumFun_X (τ : K →+* MvPowerSeries σ₁ K) (i : σ₂) :
    mapCoeffsToSumFun τ (X i : MvPowerSeries σ₂ K) = X (Sum.inr i) := by
  classical
  ext d
  have key : d = Finsupp.single (Sum.inr i) 1 ↔ (sumFinsuppEquiv d).1 = 0 ∧ (sumFinsuppEquiv d).2 = Finsupp.single i 1 := by
    constructor
    · rintro rfl; constructor <;> ext x <;> simp [Finsupp.single_apply]
    · rintro ⟨h1, h2⟩; ext (x | x)
      · have := congrArg (fun f => f x) h1; simpa using this
      · have := congrArg (fun f => f x) h2; simpa [Finsupp.single_apply] using this
  rw [coeff_mapCoeffsToSumFun, coeff_X, coeff_X]
  by_cases h2 : (sumFinsuppEquiv d).2 = Finsupp.single i 1 <;> by_cases h1 : (sumFinsuppEquiv d).1 = 0 <;> simp [h1, h2, key, coeff_one]

end Desingularization.LogResolution.ThickLocalUniformization.SharpClosureRepresentation

end CoeffsToSumMap

open MvPowerSeries Filter Topology
universe u
namespace Desingularization.LogResolution.ThickLocalUniformization.SharpClosureRepresentation
variable {K Ω : Type u} [Field K] [NormedField Ω] [IsUltrametricDist Ω] {P : K →+* Ω} {σ τ : Type} {b : σ → Ω}
  {F : MvPowerSeries σ K} {z : Ω}

noncomputable abbrev coeRingHom (σ : Type) (K : Type u) [Field K] : MvPolynomial σ K →+* MvPowerSeries σ K :=
  MvPolynomial.coeToMvPowerSeries.ringHom

theorem coeRingHom_apply (Q : MvPolynomial σ K) : coeRingHom σ K Q = (Q : MvPowerSeries σ K) := rfl

theorem constantCoeff_coe_mvPolynomial {Q : MvPolynomial σ K} : constantCoeff (Q : MvPowerSeries σ K) = Q.coeff 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe]

theorem hasValueAt_of_approx_quotients (hb : ∀ i, ‖b i‖ ≤ 1) (hF : ∃ t, CoeffsBoundedBy P F t)
    (h : ∀ ε : ℝ, 0 < ε → ∃ (G H : MvPowerSeries σ K) (γ η : Ω), HasValueAt P b G γ ∧ HasValueAt P b H η ∧ CoeffsBoundedBy P G 1 ∧
      constantCoeff G = 1 ∧ CoeffsBoundedBy P (F * G - H) ε ∧ ‖z * γ - η‖ ≤ ε) : HasValueAt P b F z := by
  refine ⟨hF, fun ε hε => ?_⟩
  obtain ⟨t, ht⟩ := hF
  set M := t + ‖z‖ + 1 with hM
  have ht0 := ht.nonneg
  have hz0 := norm_nonneg z
  have hM0 : 1 ≤ M := by linarith
  set δ := min 1 (ε / M) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (div_pos hε (by linarith))
  have hδM : δ * M ≤ ε := by
    have := min_le_right 1 (ε / M)
    rwa [le_div_iff₀ (by linarith)] at this
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδε : δ ≤ ε := by nlinarith
  obtain ⟨G, H, γ, η, hG, hH, hG1, hG0, hE, hv⟩ := h δ hδ0
  obtain ⟨N₁, Q₁, a1, a2, a3, a4⟩ := hG.2 δ hδ0
  obtain ⟨N₂, Q₂, b1, b2, b3, b4⟩ := hH.2 δ hδ0
  set c : K := 1 - N₁.coeff 0 with hc
  have hc' : ‖P c‖ ≤ δ := by
    have := a3 0
    rwa [coeff_zero_eq_constantCoeff_apply, map_sub, map_mul, hG0, constantCoeff_coe_mvPolynomial, constantCoeff_coe_mvPolynomial, a1, mul_one] at this
  set E : MvPowerSeries σ K := (G * (Q₁ : MvPowerSeries σ K) - (N₁ : MvPowerSeries σ K)) - C c with hEd
  have hE1 : CoeffsBoundedBy P E δ := a3.sub (CoeffsBoundedBy.of_norm_C_le c hc')
  have e1 : ((N₁ + MvPolynomial.C c : MvPolynomial σ K) : MvPowerSeries σ K) = G * (Q₁ : MvPowerSeries σ K) - E := by
    rw [MvPolynomial.coe_add, MvPolynomial.coe_C, hEd]; ring
  refine ⟨N₂ * Q₁, (N₁ + MvPolynomial.C c) * Q₂, ?_, ?_, ?_, ?_⟩
  · rw [← MvPolynomial.constantCoeff_eq] at *
    rw [map_mul, map_add, b1, MvPolynomial.constantCoeff_C, hc]; ring
  · rw [MvPolynomial.coe_mul, e1]; exact ((hG1.mul_of_coeffsBoundedBy_one_right a2).sub (hE1.mono hδ1)).mul_of_coeffsBoundedBy_one_right b2
  · rw [MvPolynomial.coe_mul, MvPolynomial.coe_mul, e1,
      show F * ((G * (Q₁ : MvPowerSeries σ K) - E) * (Q₂ : MvPowerSeries σ K)) - (N₂ : MvPowerSeries σ K) * (Q₁ : MvPowerSeries σ K) =
        (F * G - H) * ((Q₁ : MvPowerSeries σ K) * (Q₂ : MvPowerSeries σ K)) +
        (H * (Q₂ : MvPowerSeries σ K) - (N₂ : MvPowerSeries σ K)) * (Q₁ : MvPowerSeries σ K) -
        E * (F * (Q₂ : MvPowerSeries σ K)) by ring]
    exact (((hE.mul_of_coeffsBoundedBy_one_right (a2.mul_of_coeffsBoundedBy_one_right b2)).mono hδε).add ((b3.mul_of_coeffsBoundedBy_one_right a2).mono hδε)).sub
      ((hE1.mul ((ht.mul_of_coeffsBoundedBy_one_right b2).mono (show t ≤ M by linarith))).mono hδM)
  · have q1 := norm_evalHom_le_of_coeffsBoundedBy hb a2
    have q2 := norm_evalHom_le_of_coeffsBoundedBy hb b2
    have e2 : evalHom P b (MvPolynomial.C c : MvPolynomial σ K) = P c := by simp [evalHom]
    rw [map_mul, map_mul, map_add, e2,
      show z * ((evalHom P b N₁ + P c) * evalHom P b Q₂) - evalHom P b N₂ * evalHom P b Q₁ =
        (z * γ - η) * (evalHom P b Q₁ * evalHom P b Q₂) + (η * evalHom P b Q₂ - evalHom P b N₂) * evalHom P b Q₁ -
        ((γ * evalHom P b Q₁ - evalHom P b N₁) - P c) * (z * evalHom P b Q₂) by ring]
    have q3 : ‖evalHom P b Q₁ * evalHom P b Q₂‖ ≤ 1 := by simpa using norm_mul_le_mul_of_le q1 q2
    have q4 : ‖z * evalHom P b Q₂‖ ≤ M := by have := norm_mul_le_mul_of_le (le_refl ‖z‖) q2; linarith
    exact norm_sub_le_of_le (norm_add_le_of_le (by have := norm_mul_le_mul_of_le hv q3; linarith) (by have := norm_mul_le_mul_of_le b4 q1; linarith))
      ((norm_mul_le_mul_of_le (norm_sub_le_of_le a4 hc') q4).trans hδM)

theorem exists_hasValueAt_of_approx_quotients [CompleteSpace Ω] (hg : IsGaussPoint P b) (hF : ∃ t, CoeffsBoundedBy P F t)
    (h : ∀ ε : ℝ, 0 < ε → ∃ (G H : MvPowerSeries σ K) (γ η : Ω), HasValueAt P b G γ ∧ HasValueAt P b H η ∧ CoeffsBoundedBy P G 1 ∧
      constantCoeff G = 1 ∧ CoeffsBoundedBy P (F * G - H) ε) : ∃ z, HasValueAt P b F z := by
  choose G H γ η hG hH hG1 hG0 hE using fun n : ℕ => h (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  have hγ : ∀ n, ‖γ n‖ = 1 := fun n => (hG n).norm_eq_one hg (hG1 n) (hG0 n)
  have hγ0 : ∀ n, γ n ≠ 0 := fun n h0 => by have := hγ n; rw [h0, norm_zero] at this; exact zero_ne_one this
  have hmono : ∀ {N n : ℕ}, N ≤ n → 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := fun h => Nat.one_div_le_one_div h
  have hd : ∀ n m N : ℕ, N ≤ n → N ≤ m → dist (η n / γ n) (η m / γ m) ≤ 1 / ((N : ℝ) + 1) := by
    intro n m N hn hm
    have h1 := (((hH n).mul hg.1 (hG m)).sub hg.1 ((hH m).mul hg.1 (hG n))).norm_le hg (t := 1 / ((N : ℝ) + 1)) (by
      rw [show H n * G m - H m * G n = (F * G m - H m) * G n - (F * G n - H n) * G m by ring]
      exact (((hE m).mul_of_coeffsBoundedBy_one_right (hG1 n)).mono (hmono hm)).sub (((hE n).mul_of_coeffsBoundedBy_one_right (hG1 m)).mono (hmono hn)))
    rw [dist_eq_norm, div_sub_div _ _ (hγ0 n) (hγ0 m), norm_div, norm_mul, hγ, hγ, mul_one, div_one, mul_comm (γ n)]
    exact h1
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_tendsto_0 _ hd tendsto_one_div_add_atTop_nhds_zero_nat)
  refine ⟨z, hasValueAt_of_approx_quotients hg.1 hF fun ε hε => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  refine ⟨G n, H n, γ n, η n, hG n, hH n, hG1 n, hG0 n, (hE n).mono hn.le, ?_⟩
  have h2 : dist z (η n / γ n) ≤ 1 / ((n : ℝ) + 1) :=
    le_of_tendsto (hz.dist tendsto_const_nhds) (eventually_atTop.2 ⟨n, fun m hm => hd m n n hm le_rfl⟩)
  rw [show z * γ n - η n = (z - η n / γ n) * γ n by field_simp [hγ0 n], norm_mul, hγ, mul_one, ← dist_eq_norm]
  exact h2.trans hn.le

structure IsBoundedSeriesHomWithValues (P : K →+* Ω) (b' : τ → Ω) (Φ : MvPowerSeries σ K →+* MvPowerSeries τ K) (ψ : MvPolynomial σ K →+* Ω) : Prop where
  bd : ∀ F t, CoeffsBoundedBy P F t → CoeffsBoundedBy P (Φ F) t
  c0 : ∀ Q : MvPolynomial σ K, constantCoeff (Φ Q) = Q.coeff 0
  val : ∀ Q : MvPolynomial σ K, HasValueAt P b' (Φ Q) (ψ Q)

variable {b' : τ → Ω} {Φ : MvPowerSeries σ K →+* MvPowerSeries τ K} {ψ : MvPolynomial σ K →+* Ω}

theorem IsBoundedSeriesHomWithValues.of_coeffsBoundedBy_of_hasValueAt (hb : ∀ i, ‖b' i‖ ≤ 1) (bd : ∀ F t, CoeffsBoundedBy P F t → CoeffsBoundedBy P (Φ F) t) (cC : ∀ c, constantCoeff (Φ (C c)) = c)
    (cX : ∀ i, constantCoeff (Φ (X i)) = 0) (vC : ∀ c, HasValueAt P b' (Φ (C c)) (ψ (MvPolynomial.C c)))
    (vX : ∀ i, HasValueAt P b' (Φ (X i)) (ψ (MvPolynomial.X i))) : IsBoundedSeriesHomWithValues P b' Φ ψ := by
  refine ⟨bd, fun Q => ?_, fun Q => HasValueAt.of_ringHom_mvPolynomial hb (Φ.comp (coeRingHom σ K)) ψ (fun c => ?_) (fun i => ?_) Q⟩
  · have : (constantCoeff.comp (Φ.comp (coeRingHom σ K))) = MvPolynomial.constantCoeff :=
      MvPolynomial.ringHom_ext (fun c => by simp [coeRingHom_apply, cC]) (fun i => by simp [coeRingHom_apply, cX])
    exact RingHom.congr_fun this Q
  · rw [RingHom.comp_apply, coeRingHom_apply, MvPolynomial.coe_C]; exact vC c
  · rw [RingHom.comp_apply, coeRingHom_apply, MvPolynomial.coe_X]; exact vX i

theorem IsBoundedSeriesHomWithValues.hasValueAt_of_approx (T : IsBoundedSeriesHomWithValues P b' Φ ψ) (hb : ∀ i, ‖b' i‖ ≤ 1) (hF : ∃ t, CoeffsBoundedBy P F t)
    (h : ∀ ε : ℝ, 0 < ε → ∃ N Q : MvPolynomial σ K, Q.coeff 0 = 1 ∧ CoeffsBoundedBy P (Q : MvPowerSeries σ K) 1 ∧
      CoeffsBoundedBy P (F * (Q : MvPowerSeries σ K) - (N : MvPowerSeries σ K)) ε ∧ ‖z * ψ Q - ψ N‖ ≤ ε) : HasValueAt P b' (Φ F) z :=
  hasValueAt_of_approx_quotients hb (hF.imp fun t ht => T.bd F t ht) fun ε hε => by
    obtain ⟨N, Q, h1, h2, h3, h4⟩ := h ε hε
    exact ⟨Φ Q, Φ N, ψ Q, ψ N, T.val Q, T.val N, T.bd _ _ h2, by rw [T.c0, h1],
      by rw [← map_mul, ← map_sub]; exact T.bd _ _ h3, h4⟩

theorem IsBoundedSeriesHomWithValues.exists_hasValueAt [CompleteSpace Ω] (T : IsBoundedSeriesHomWithValues P b' Φ ψ) (hg : IsGaussPoint P b') (h : HasValueAt P b F z) : ∃ z', HasValueAt P b' (Φ F) z' :=
  exists_hasValueAt_of_approx_quotients hg (h.1.imp fun t ht => T.bd F t ht) fun ε hε => by
    obtain ⟨N, Q, h1, h2, h3, -⟩ := h.2 ε hε
    exact ⟨Φ Q, Φ N, ψ Q, ψ N, T.val Q, T.val N, T.bd _ _ h2, by rw [T.c0, h1],
      by rw [← map_mul, ← map_sub]; exact T.bd _ _ h3⟩

noncomputable def substRingHom [Finite σ] (c : σ → MvPowerSeries τ K) (hc0 : ∀ i, constantCoeff (c i) = 0) :
    MvPowerSeries σ K →+* MvPowerSeries τ K := (substAlgHom (R := K) (hasSubst_of_constantCoeff_zero hc0)).toRingHom

theorem substRingHom_apply [Finite σ] (c : σ → MvPowerSeries τ K) (hc0 : ∀ i, constantCoeff (c i) = 0) (F : MvPowerSeries σ K) :
    substRingHom c hc0 F = subst c F := by simp [substRingHom, coe_substAlgHom]

theorem substRingHom_C [Finite σ] (c : σ → MvPowerSeries τ K) (hc0 : ∀ i, constantCoeff (c i) = 0) (a : K) :
    substRingHom c hc0 (C a) = C a := (substAlgHom (R := K) (hasSubst_of_constantCoeff_zero hc0)).commutes a

theorem substRingHom_X [Finite σ] (c : σ → MvPowerSeries τ K) (hc0 : ∀ i, constantCoeff (c i) = 0) (i : σ) :
    substRingHom c hc0 (X i) = c i := by rw [substRingHom_apply, subst_X (hasSubst_of_constantCoeff_zero hc0)]

theorem isBoundedSeriesHomWithValues_substRingHom [Finite σ] (hb : ∀ i, ‖b' i‖ ≤ 1) {c : σ → MvPowerSeries τ K} (hc0 : ∀ i, constantCoeff (c i) = 0)
    (hcb : ∀ i, CoeffsBoundedBy P (c i) 1) {w : σ → Ω} (hw : ∀ i, HasValueAt P b' (c i) (w i)) : IsBoundedSeriesHomWithValues P b' (substRingHom c hc0) (evalHom P w) :=
  IsBoundedSeriesHomWithValues.of_coeffsBoundedBy_of_hasValueAt hb (fun F t h => by rw [substRingHom_apply]; exact h.subst hc0 hcb) (fun a => by rw [substRingHom_C, constantCoeff_C])
    (fun i => by rw [substRingHom_X, hc0]) (fun a => by rw [substRingHom_C]; simpa [evalHom] using HasValueAt.hasValueAt_C a)
    (fun i => by rw [substRingHom_X]; simpa [evalHom] using hw i)

theorem HasValueAt.subst [Finite σ] (hb : ∀ i, ‖b' i‖ ≤ 1) {c : σ → MvPowerSeries τ K} (hc0 : ∀ i, constantCoeff (c i) = 0)
    (hcb : ∀ i, CoeffsBoundedBy P (c i) 1) {w : σ → Ω} (hw : ∀ i, HasValueAt P b' (c i) (w i)) (h : HasValueAt P w F z) :
    HasValueAt P b' (MvPowerSeries.subst c F) z := by
  rw [← substRingHom_apply c hc0]; exact (isBoundedSeriesHomWithValues_substRingHom hb hc0 hcb hw).hasValueAt_of_approx hb h.1 h.2

theorem HasValueAt.map_isometry (j : Ω →+* Ω) (hj : ∀ x, ‖j x‖ = ‖x‖) (hP : ∀ f, j (P f) = P f) (h : HasValueAt P b F z) :
    HasValueAt P (fun i => j (b i)) F (j z) := ⟨h.1, fun ε hε => by
  obtain ⟨N, Q, h1, h2, h3, h4⟩ := h.2 ε hε
  have e : j.comp (evalHom P b) = evalHom P (fun i => j (b i)) :=
    MvPolynomial.ringHom_ext (fun c => by simp [evalHom, hP]) (fun i => by simp [evalHom])
  refine ⟨N, Q, h1, h2, h3, ?_⟩
  rw [← e, RingHom.comp_apply, RingHom.comp_apply, ← map_mul, ← map_sub, hj]; exact h4⟩

theorem HasValueAt.eq_of_approx (hg : IsGaussPoint P b) (h : HasValueAt P b F z) {z' : Ω}
    (h' : ∀ ε : ℝ, 0 < ε → ∃ N Q : MvPolynomial σ K, Q.coeff 0 = 1 ∧
      CoeffsBoundedBy P (F * (Q : MvPowerSeries σ K) - (N : MvPowerSeries σ K)) ε ∧ ‖z' * evalHom P b Q - evalHom P b N‖ ≤ ε) : z' = z := by
  refine sub_eq_zero.1 (norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_))
  obtain ⟨N, Q, h1, h3, h4⟩ := h' ε hε
  have h5 := ((h.mul hg.1 (HasValueAt.coe_mvPolynomial Q)).sub hg.1 (HasValueAt.coe_mvPolynomial N)).norm_le hg h3
  have h6 : ‖(z' - z) * evalHom P b Q‖ ≤ ε := by
    rw [show (z' - z) * evalHom P b Q = (z' * evalHom P b Q - evalHom P b N) - (z * evalHom P b Q - evalHom P b N) by ring]
    exact norm_sub_le_of_le h4 h5
  rw [norm_mul] at h6
  have := le_mul_of_one_le_right (norm_nonneg (z' - z)) (hg.one_le_norm_evalHom_of_coeff_zero_eq_one h1)
  linarith

theorem HasValueAt.mem_closure (hg : IsGaussPoint P b) (h : HasValueAt P b F z) (L : Subfield Ω) (hP : ∀ f, P f ∈ L) (hb : ∀ i, b i ∈ L) :
    z ∈ closure (L : Set Ω) := by
  have hL : ∀ Q : MvPolynomial σ K, evalHom P b Q ∈ L := fun Q => by
    induction Q using MvPolynomial.induction_on with
    | C a => simpa [evalHom] using hP a
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp => rw [map_mul]; exact mul_mem hp (by simpa [evalHom] using hb i)
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨N, Q, h1, h2, -, h4⟩ := h.2 (ε / 2) (by linarith)
  have hq : ‖evalHom P b Q‖ = 1 := le_antisymm (norm_evalHom_le_of_coeffsBoundedBy hg.1 h2) (hg.one_le_norm_evalHom_of_coeff_zero_eq_one h1)
  have hq0 : evalHom P b Q ≠ 0 := fun h0 => by rw [h0, norm_zero] at hq; exact zero_ne_one hq
  refine ⟨evalHom P b N / evalHom P b Q, div_mem (hL N) (hL Q), ?_⟩
  rw [dist_eq_norm, show z - evalHom P b N / evalHom P b Q = (z * evalHom P b Q - evalHom P b N) / evalHom P b Q by field_simp, norm_div, hq, div_one]
  linarith
end Desingularization.LogResolution.ThickLocalUniformization.SharpClosureRepresentation
