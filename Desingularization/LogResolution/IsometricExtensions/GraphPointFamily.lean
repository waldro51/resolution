module

public import Desingularization.LogResolution.IsometricExtensions.GaussPointTowerLevels
public import Desingularization.CompleteValuedFields.AmalgamationDefs
public import Desingularization.CompleteValuedFields.EvalTsum

@[expose] public section

section Ultralimit

open scoped Topology
open Filter

universe u
namespace Desingularization.LogResolution.FiberSystems.UltralimitOfGraphPoints

structure Ultralimit {ι : Type u} (H : ι → Type u) [∀ a, NormedField (H a)] (U : Ultrafilter ι) where
  S : Type u
  [instNormedFieldLimitField : NormedField S]
  [um : IsUltrametricDist S]
  [cs : CompleteSpace S]
  [ac : IsAlgClosed S]
  R : Subring (∀ a, H a)
  mem : ∀ x, x ∈ R ↔ ∃ C : ℝ, ∀ a, ‖x a‖ ≤ C
  φ : R →+* S
  lim : ∀ x : R, Tendsto (fun a => ‖(x : ∀ a, H a) a‖) (U : Filter ι) (𝓝 ‖φ x‖)
attribute [instance] Ultralimit.instNormedFieldLimitField Ultralimit.um Ultralimit.cs Ultralimit.ac

theorem nonempty_ultralimit (hU : ExistsUltralimit.{u}) (hA : Desingularization.NonarchimedeanAnalysis.ExistsIsometricCompleteAlgClosed.{u}) {ι : Type u} (H : ι → Type u)
    [∀ a, NormedField (H a)] [∀ a, IsUltrametricDist (H a)] (U : Ultrafilter ι) : Nonempty (Ultralimit H U) := by
  obtain ⟨K, _, _, R, pr, -, hmem, hlim⟩ := hU ι H U
  obtain ⟨S, _, _, _, _, f, hf⟩ := hA K
  refine ⟨{ S := S, R := R, mem := hmem, φ := f.comp pr, lim := fun x => ?_ }⟩
  simpa [RingHom.comp_apply, hf] using hlim x

variable {ι : Type u} {H : ι → Type u} [∀ a, NormedField (H a)] {U : Ultrafilter ι} (D : Ultralimit H U)

def Ultralimit.mkBounded (x : ∀ a, H a) (hx : ∃ C : ℝ, ∀ a, ‖x a‖ ≤ C) : D.R := ⟨x, (D.mem x).2 hx⟩

@[simp] lemma Ultralimit.coe_mkBounded (x : ∀ a, H a) (hx : ∃ C : ℝ, ∀ a, ‖x a‖ ≤ C) :
    ((D.mkBounded x hx : D.R) : ∀ a, H a) = x := rfl

lemma Ultralimit.norm_limitMap_eq_of_tendsto {x : D.R} {c : ℝ} (h : Tendsto (fun a => ‖(x : ∀ a, H a) a‖) (U : Filter ι) (𝓝 c)) :
    ‖D.φ x‖ = c := tendsto_nhds_unique (D.lim x) h

lemma Ultralimit.norm_limitMap_le_of_eventually {x : D.R} {c : ℝ} (h : ∀ᶠ a in (U : Filter ι), ‖(x : ∀ a, H a) a‖ ≤ c) :
    ‖D.φ x‖ ≤ c := le_of_tendsto (D.lim x) h

lemma Ultralimit.le_norm_limitMap_of_eventually {x : D.R} {c : ℝ} (h : ∀ᶠ a in (U : Filter ι), c ≤ ‖(x : ∀ a, H a) a‖) :
    c ≤ ‖D.φ x‖ := ge_of_tendsto (D.lim x) h

lemma Ultralimit.eventually_norm_lt_of_norm_limitMap_lt {x : D.R} {c : ℝ} (h : ‖D.φ x‖ < c) : ∀ᶠ a in (U : Filter ι), ‖(x : ∀ a, H a) a‖ < c :=
  (D.lim x).eventually (gt_mem_nhds h)

lemma Ultralimit.eventually_lt_norm_of_lt_norm_limitMap {x : D.R} {c : ℝ} (h : c < ‖D.φ x‖) : ∀ᶠ a in (U : Filter ι), c < ‖(x : ∀ a, H a) a‖ :=
  (D.lim x).eventually (lt_mem_nhds h)

lemma Ultralimit.limitMap_eq_of_eventually_eq {x y : D.R} (h : ∀ᶠ a in (U : Filter ι), (x : ∀ a, H a) a = (y : ∀ a, H a) a) :
    D.φ x = D.φ y := by
  have : ‖D.φ (x - y)‖ ≤ 0 := D.norm_limitMap_le_of_eventually (h.mono fun a ha => by simp [ha])
  rw [map_sub] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

lemma Ultralimit.norm_limitMap_of_forall_norm_eq {x : D.R} {c : ℝ} (h : ∀ a, ‖(x : ∀ a, H a) a‖ = c) : ‖D.φ x‖ = c :=
  D.norm_limitMap_eq_of_tendsto (by simp only [h]; exact tendsto_const_nhds)

lemma norm_le_of_hasSum {κ : Type*} {E : Type u} [NormedField E] [IsUltrametricDist E] {t : κ → E} {s : E}
    {C : ℝ} (hC : 0 ≤ C) (hs : HasSum t s) (h : ∀ i, ‖t i‖ ≤ C) : ‖s‖ ≤ C := by
  have hcl : IsClosed {x : E | ‖x‖ ≤ C} := isClosed_le continuous_norm continuous_const
  exact hcl.mem_of_tendsto hs (Eventually.of_forall fun n =>
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC fun i _ => h i)

lemma norm_sub_sum_le_of_hasSum {κ : Type*} {E : Type u} [NormedField E] [IsUltrametricDist E] {t : κ → E} {s : E}
    {C : ℝ} (hC : 0 ≤ C) (hs : HasSum t s) (n : Finset κ) (h : ∀ i ∉ n, ‖t i‖ ≤ C) :
    ‖s - ∑ i ∈ n, t i‖ ≤ C := by
  classical
  have h1 : HasSum (fun i => if i ∈ n then t i else 0) (∑ i ∈ n, t i) := by
    have : HasSum (fun i => if i ∈ n then t i else 0) (∑ i ∈ n, if i ∈ n then t i else 0) :=
      hasSum_sum_of_ne_finset_zero (fun i hi => by simp [hi])
    rwa [Finset.sum_congr rfl (fun i hi => if_pos hi)] at this
  refine norm_le_of_hasSum hC (hs.sub h1) fun i => ?_
  by_cases hi : i ∈ n
  · simp [hi, hC]
  · simpa [hi] using h i hi

variable [∀ a, IsUltrametricDist (H a)]

theorem Ultralimit.hasSum_limitMap {κ : Type*} (t : κ → D.R) (s : D.R)
    (hs : ∀ a, HasSum (fun i => (t i : ∀ a, H a) a) ((s : ∀ a, H a) a))
    (hsm : ∀ ε : ℝ, 0 < ε → ∃ F : Finset κ, ∀ i ∉ F, ∀ a, ‖(t i : ∀ a, H a) a‖ ≤ ε) :
    HasSum (fun i => D.φ (t i)) (D.φ s) := by
  classical
  rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨F, hF⟩ := hsm (ε / 2) (half_pos hε)
  refine ⟨F, fun n hn => ?_⟩
  rw [dist_eq_norm, ← map_sum, ← map_sub, ← norm_neg, ← map_neg, neg_sub]
  refine lt_of_le_of_lt (D.norm_limitMap_le_of_eventually (Eventually.of_forall fun a => ?_)) (half_lt_self hε)
  have hc : ((s - ∑ i ∈ n, t i : D.R) : ∀ a, H a) a = (s : ∀ a, H a) a - ∑ i ∈ n, (t i : ∀ a, H a) a := by
    simp [Finset.sum_apply]
  rw [hc]
  exact norm_sub_sum_le_of_hasSum (half_pos hε).le (hs a) n fun i hi => hF i (fun h => hi (hn h)) a

end Desingularization.LogResolution.FiberSystems.UltralimitOfGraphPoints

end Ultralimit

section LimitSubfield

open scoped Topology
open Filter Polynomial

universe u
namespace Desingularization.LogResolution.FiberSystems.UltralimitOfGraphPoints

variable {ι : Type u} {H : ι → Type u} [∀ a, NormedField (H a)] {U : Ultrafilter ι} (D : Ultralimit H U)

def Ultralimit.piRingHom {F : Type*} [NormedRing F] (f : ∀ a, F →+* H a) (hf : ∀ a x, ‖f a x‖ ≤ ‖x‖) : F →+* D.R :=
  (RingHom.pi f).codRestrict D.R fun x => (D.mem _).2 ⟨‖x‖, fun a => hf a x⟩

@[simp] lemma Ultralimit.piRingHom_apply {F : Type*} [NormedRing F] (f : ∀ a, F →+* H a) (hf : ∀ a x, ‖f a x‖ ≤ ‖x‖)
    (x : F) (a : ι) : ((D.piRingHom f hf x : D.R) : ∀ a, H a) a = f a x := rfl

lemma Ultralimit.norm_limitMap_piRingHom {F : Type*} [NormedRing F] (f : ∀ a, F →+* H a) (hf : ∀ a x, ‖f a x‖ = ‖x‖) (x : F) :
    ‖D.φ (D.piRingHom f (fun a x => (hf a x).le) x)‖ = ‖x‖ := D.norm_limitMap_of_forall_norm_eq fun a => hf a x

def Ultralimit.boundedFamiliesIn (Om : ∀ a, Subfield (H a)) : Subring D.R where
  carrier := {y | ∀ a, (y : ∀ a, H a) a ∈ Om a}
  mul_mem' := fun hx hy a => (Om a).mul_mem (hx a) (hy a)
  one_mem' := fun a => (Om a).one_mem
  add_mem' := fun hx hy a => (Om a).add_mem (hx a) (hy a)
  zero_mem' := fun a => (Om a).zero_mem
  neg_mem' := fun hx a => (Om a).neg_mem (hx a)

def Ultralimit.limitSubfield (Om : ∀ a, Subfield (H a)) : Subfield D.S :=
  { (D.boundedFamiliesIn Om).map D.φ with
    inv_mem' := by
      classical
      intro y hy
      obtain ⟨w, hw, rfl⟩ := Subring.mem_map.1 hy
      by_cases h0 : D.φ w = 0
      · rw [h0, inv_zero]; exact ((D.boundedFamiliesIn Om).map D.φ).zero_mem
      set c := ‖D.φ w‖
      have hc : 0 < c := norm_pos_iff.2 h0
      let w' : ∀ a, H a := fun a => if c / 2 < ‖(w : ∀ a, H a) a‖ then ((w : ∀ a, H a) a)⁻¹ else 0
      have hb : ∃ C : ℝ, ∀ a, ‖w' a‖ ≤ C := ⟨2 / c, fun a => by
        simp only [w']
        split_ifs with h
        · rw [norm_inv]
          have : 0 < ‖(w : ∀ a, H a) a‖ := lt_trans (half_pos hc) h
          rw [inv_le_iff_one_le_mul₀ this]
          rw [div_lt_iff₀ (by norm_num : (0:ℝ) < 2)] at h
          rw [div_mul_eq_mul_div, le_div_iff₀ hc]; linarith
        · simp; positivity⟩
      have hm : D.mkBounded w' hb ∈ D.boundedFamiliesIn Om := fun a => by
        simp only [Ultralimit.coe_mkBounded, w']
        split_ifs
        · exact (Om a).inv_mem (hw a)
        · exact (Om a).zero_mem
      have hinv : D.φ (D.mkBounded w' hb) = (D.φ w)⁻¹ := by
        refine eq_inv_of_mul_eq_one_left ?_
        rw [← map_mul, ← map_one D.φ]
        refine D.limitMap_eq_of_eventually_eq ((D.eventually_lt_norm_of_lt_norm_limitMap (half_lt_self hc)).mono fun a ha => ?_)
        have ha' : c / 2 < ‖(w : ∀ a, H a) a‖ := ha
        have : (w : ∀ a, H a) a ≠ 0 := fun h => by simp [h] at ha; linarith
        simp [w', ha', this]
      rw [← hinv]
      exact Subring.mem_map.2 ⟨_, hm, rfl⟩ }

lemma Ultralimit.mem_limitSubfield {Om : ∀ a, Subfield (H a)} {y : D.S} : y ∈ D.limitSubfield Om ↔ ∃ w ∈ D.boundedFamiliesIn Om, D.φ w = y :=
  Subring.mem_map

lemma norm_le_max_one_sum_of_root {E : Type*} [NormedField E] {n : ℕ} (hn : 0 < n) (c : Fin n → E) (r : E)
    (h : r ^ n + ∑ i : Fin n, c i * r ^ (i : ℕ) = 0) : ‖r‖ ≤ max 1 (∑ i, ‖c i‖) := by
  by_contra hlt
  push Not at hlt
  have h1 : 1 < ‖r‖ := lt_of_le_of_lt (le_max_left _ _) hlt
  have h2 : ∑ i, ‖c i‖ < ‖r‖ := lt_of_le_of_lt (le_max_right _ _) hlt
  have heq : r ^ n = -∑ i : Fin n, c i * r ^ (i : ℕ) := eq_neg_of_add_eq_zero_left h
  have hle : ‖r‖ ^ n ≤ (∑ i, ‖c i‖) * ‖r‖ ^ (n - 1) := by
    rw [← norm_pow, heq, norm_neg, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_mul, norm_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1.le (by omega)) (norm_nonneg _)
  have : (∑ i, ‖c i‖) * ‖r‖ ^ (n - 1) < ‖r‖ * ‖r‖ ^ (n - 1) :=
    mul_lt_mul_of_pos_right h2 (pow_pos (by linarith) _)
  rw [← pow_succ', Nat.sub_add_cancel hn] at this
  linarith

theorem Ultralimit.isAlgClosed_limitSubfield (Om : ∀ a, Subfield (H a)) (hac : ∀ a, IsAlgClosed (Om a)) : IsAlgClosed (D.limitSubfield Om) := by
  classical
  refine IsAlgClosed.of_exists_root _ fun q hq hirr => ?_
  set n := q.natDegree with hn
  have hn0 : 0 < n := hq.natDegree_pos_of_not_isUnit hirr.not_isUnit
  have hco : ∀ i : Fin n, ∃ w ∈ D.boundedFamiliesIn Om, D.φ w = (q.coeff i : D.S) := fun i => D.mem_limitSubfield.1 (q.coeff i).2
  choose w hw hφw using hco
  have hbd : ∀ i, ∃ C : ℝ, ∀ a, ‖(w i : ∀ a, H a) a‖ ≤ C := fun i => (D.mem _).1 (w i).2
  choose Cw hCw using hbd
  have hroot : ∀ a, ∃ r : Om a, ((X ^ n + ∑ i : Fin n, Polynomial.C (⟨(w i : ∀ a, H a) a, hw i a⟩ : Om a) *
      X ^ (i : ℕ)) : (Om a)[X]).eval r = 0 := fun a => by
    have := hac a
    refine IsAlgClosed.exists_root _ ?_
    rw [degree_add_eq_left_of_degree_lt, degree_X_pow]
    · exact_mod_cast hn0.ne'
    · rw [degree_X_pow]; exact degree_sum_fin_lt _
  choose r hr using hroot
  have hr' : ∀ a, ((r a : H a)) ^ n + ∑ i : Fin n, (w i : ∀ a, H a) a * (r a : H a) ^ (i : ℕ) = 0 := fun a => by
    have := congrArg (fun t : Om a => (t : H a)) (hr a)
    simpa [eval_finsetSum] using this
  have hrb : ∃ C : ℝ, ∀ a, ‖(fun a => (r a : H a)) a‖ ≤ C := ⟨max 1 (∑ i, Cw i), fun a =>
    (norm_le_max_one_sum_of_root hn0 _ _ (hr' a)).trans (max_le_max le_rfl (Finset.sum_le_sum fun i _ => hCw i a))⟩
  set ρ := D.mkBounded (fun a => (r a : H a)) hrb
  have hρ : ρ ∈ D.boundedFamiliesIn Om := fun a => (r a).2
  refine ⟨⟨D.φ ρ, D.mem_limitSubfield.2 ⟨ρ, hρ, rfl⟩⟩, ?_⟩
  apply Subtype.val_injective
  have hz : ρ ^ n + ∑ i : Fin n, w i * ρ ^ (i : ℕ) = 0 := by
    apply Subtype.ext; funext a
    simpa [Finset.sum_apply, ρ] using hr' a
  have := congrArg D.φ hz
  simp only [map_add, map_pow, map_sum, map_mul, map_zero, hφw] at this
  conv_lhs => rw [hq.as_sum]
  simp only [eval_add, eval_pow, eval_X, eval_finsetSum, eval_mul, eval_C]
  push_cast
  rw [Finset.sum_range (fun i => (q.coeff i : D.S) * D.φ ρ ^ i)]
  simpa using this

end Desingularization.LogResolution.FiberSystems.UltralimitOfGraphPoints

end LimitSubfield

section GaussPointLimit

open scoped Topology
open Filter Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.UltralimitOfGraphPoints

variable {ι : Type u} {H : ι → Type u} [∀ a, NormedField (H a)] {U : Ultrafilter ι} (D : Ultralimit H U)
  {j : ℕ}

def monomialEval {R : Type*} [CommRing R] (y : Fin j → R) (I : Fin j →₀ ℕ) : R := I.prod fun m e => y m ^ e

lemma Ultralimit.monomialEval_apply (xR : Fin j → D.R) (I : Fin j →₀ ℕ) (a : ι) :
    ((monomialEval xR I : D.R) : ∀ a, H a) a = Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (fun m => (xR m : ∀ a, H a) a) I := by
  simp [monomialEval, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, Finsupp.prod, Finset.prod_apply]

lemma Ultralimit.limitMap_monomialEval (xR : Fin j → D.R) (I : Fin j →₀ ℕ) :
    D.φ (monomialEval xR I) = Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (fun m => D.φ (xR m)) I := by
  simp [monomialEval, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, Finsupp.prod]

def Ultralimit.boundedVector (x : ∀ a, Fin j → H a) (C : ℝ) (hx : ∀ a m, ‖x a m‖ ≤ C) : Fin j → D.R :=
  fun m => D.mkBounded (fun a => x a m) ⟨C, fun a => hx a m⟩

@[simp] lemma Ultralimit.boundedVector_apply (x : ∀ a, Fin j → H a) (C : ℝ) (hx : ∀ a m, ‖x a m‖ ≤ C) (m : Fin j) (a : ι) :
    ((D.boundedVector x C hx m : D.R) : ∀ a, H a) a = x a m := rfl

variable {Om : ∀ a, Subfield (H a)} {l : ℝ} {x : ∀ a, Fin j → H a}

lemma Ultralimit.norm_coeff_mul_pow_le_of_mem_limitSubfield (hl : ∀ a m, ‖x a m‖ ≤ l) (hg : ∀ a, IsGaussPoint (Om a) l (x a))
    (s : Finset (Fin j →₀ ℕ)) (c : (Fin j →₀ ℕ) → D.S) (hc : ∀ I ∈ s, c I ∈ D.limitSubfield Om) {I₀ : Fin j →₀ ℕ}
    (hI₀ : I₀ ∈ s) :
    ‖c I₀‖ * l ^ I₀.degree ≤ ‖∑ I ∈ s, c I * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (fun m => D.φ (D.boundedVector x l hl m)) I‖ := by
  classical
  have hw : ∀ I, ∃ w ∈ D.boundedFamiliesIn Om, I ∈ s → D.φ w = c I := fun I => by
    by_cases hI : I ∈ s
    · obtain ⟨w, hw, he⟩ := D.mem_limitSubfield.1 (hc I hI); exact ⟨w, hw, fun _ => he⟩
    · exact ⟨0, (D.boundedFamiliesIn Om).zero_mem, fun h => absurd h hI⟩
  choose w hwm hwe using hw
  set E : D.R := ∑ I ∈ s, w I * monomialEval (D.boundedVector x l hl) I
  have hE : D.φ E = ∑ I ∈ s, c I * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (fun m => D.φ (D.boundedVector x l hl m)) I := by
    simp only [E, map_sum, map_mul, Ultralimit.limitMap_monomialEval]
    exact Finset.sum_congr rfl fun I hI => by rw [hwe I hI]
  have hEa : ∀ a, ((E : D.R) : ∀ a, H a) a = ∑ I ∈ s, (w I : ∀ a, H a) a * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (x a) I := fun a => by
    simp only [E]
    rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun I _ => by rw [Subring.coe_mul, Pi.mul_apply, Ultralimit.monomialEval_apply]; rfl
  have hga : ∀ a, ‖(w I₀ : ∀ a, H a) a‖ * l ^ I₀.degree ≤ ‖((E : D.R) : ∀ a, H a) a‖ := fun a => by
    let F : MvPolynomial (Fin j) (H a) := ∑ I ∈ s, MvPolynomial.monomial I ((w I : ∀ a, H a) a)
    have hcoeff : ∀ J, F.coeff J = if J ∈ s then (w J : ∀ a, H a) a else 0 := fun J => by
      simp only [F, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      rw [Finset.sum_ite_eq']
    have hmem : ∀ J, F.coeff J ∈ Om a := fun J => by
      rw [hcoeff]; split_ifs
      · exact hwm J a
      · exact (Om a).zero_mem
    have h := (hg a).2 F hmem I₀
    rw [hcoeff, if_pos hI₀] at h
    rw [hEa]
    convert h using 2
    simp only [F, map_sum, MvPolynomial.eval_monomial]
    rfl
  rw [← hE, ← hwe I₀ hI₀]
  exact le_of_tendsto_of_tendsto' ((D.lim (w I₀)).mul_const _) (D.lim E) hga

lemma Ultralimit.norm_coeff_mul_pow_le_of_mem_closure (hl0 : 0 ≤ l) (hl : ∀ a m, ‖x a m‖ ≤ l) (hg : ∀ a, IsGaussPoint (Om a) l (x a))
    (s : Finset (Fin j →₀ ℕ)) (c : (Fin j →₀ ℕ) → D.S)
    (hc : ∀ I ∈ s, c I ∈ (D.limitSubfield Om).topologicalClosure) {I₀ : Fin j →₀ ℕ} (hI₀ : I₀ ∈ s) :
    ‖c I₀‖ * l ^ I₀.degree ≤ ‖∑ I ∈ s, c I * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (fun m => D.φ (D.boundedVector x l hl m)) I‖ := by
  classical
  set y := fun m => D.φ (D.boundedVector x l hl m) with hydef
  have hy : ∀ m, ‖y m‖ ≤ l := fun m => D.norm_limitMap_le_of_eventually (Eventually.of_forall fun a => hl a m)
  set K := ∑ I ∈ s, l ^ I.degree with hKdef
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ => pow_nonneg hl0 _
  have hd0 : 0 ≤ l ^ I₀.degree := pow_nonneg hl0 _
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hden : 0 < K + l ^ I₀.degree + 1 := by linarith
  set δ := ε / (K + l ^ I₀.degree + 1) with hδdef
  have hδ : 0 < δ := div_pos hε hden
  have happ : ∀ I, ∃ c' : D.S, (I ∈ s → c' ∈ D.limitSubfield Om ∧ ‖c I - c'‖ < δ) := fun I => by
    by_cases hI : I ∈ s
    · obtain ⟨b, hb, hd⟩ := Metric.mem_closure_iff.1 (hc I hI) δ hδ
      exact ⟨b, fun _ => ⟨hb, by rwa [← dist_eq_norm]⟩⟩
    · exact ⟨0, fun h => absurd h hI⟩
  choose c' hc' using happ
  have h1 := D.norm_coeff_mul_pow_le_of_mem_limitSubfield hl hg s c' (fun I hI => (hc' I hI).1) hI₀
  have h2 : ‖∑ I ∈ s, c' I * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval y I - ∑ I ∈ s, c I * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval y I‖ ≤ δ * K := by
    rw [← Finset.sum_sub_distrib, hKdef, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun I hI => ?_)
    rw [← sub_mul, norm_mul, norm_sub_rev]
    exact mul_le_mul (hc' I hI).2.le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_monomialEval_le_pow_degree hl0 hy I) (norm_nonneg _) hδ.le
  have h3 : ‖c I₀‖ ≤ ‖c' I₀‖ + δ := by
    have := norm_sub_norm_le (c I₀) (c' I₀); linarith [(hc' I₀ hI₀).2]
  have h4 : ‖∑ I ∈ s, c' I * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval y I‖ ≤ ‖∑ I ∈ s, c I * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval y I‖ + δ * K := by
    have := norm_sub_norm_le (∑ I ∈ s, c' I * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval y I) (∑ I ∈ s, c I * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval y I); linarith
  have h5 : δ * K + δ * l ^ I₀.degree + δ = ε := by
    have : δ * (K + l ^ I₀.degree + 1) = ε := div_mul_cancel₀ _ hden.ne'
    rw [← this]; ring
  calc ‖c I₀‖ * l ^ I₀.degree ≤ (‖c' I₀‖ + δ) * l ^ I₀.degree := mul_le_mul_of_nonneg_right h3 hd0
    _ = ‖c' I₀‖ * l ^ I₀.degree + δ * l ^ I₀.degree := by ring
    _ ≤ ‖∑ I ∈ s, c I * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval y I‖ + ε := by linarith

theorem Ultralimit.isGaussPoint_limit (hl0 : 0 ≤ l) (hx : ∀ a m, ‖x a m‖ = l) (hg : ∀ a, IsGaussPoint (Om a) l (x a)) :
    IsGaussPoint (D.limitSubfield Om).topologicalClosure l (fun m => D.φ (D.boundedVector x l (fun a m => (hx a m).le) m)) := by
  classical
  refine ⟨fun m => D.norm_limitMap_of_forall_norm_eq fun a => hx a m, fun F hF I => ?_⟩
  have hev : MvPolynomial.eval (fun m => D.φ (D.boundedVector x l (fun a m => (hx a m).le) m)) F =
      ∑ J ∈ F.support, F.coeff J * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (fun m => D.φ (D.boundedVector x l (fun a m => (hx a m).le) m)) J := by
    conv_lhs => rw [F.as_sum]
    simp only [map_sum, MvPolynomial.eval_monomial]; rfl
  rw [hev]
  by_cases hI : I ∈ F.support
  · exact D.norm_coeff_mul_pow_le_of_mem_closure hl0 _ hg F.support F.coeff (fun J _ => hF J) hI
  · rw [MvPolynomial.notMem_support_iff.1 hI, norm_zero, zero_mul]; exact norm_nonneg _

end Desingularization.LogResolution.FiberSystems.UltralimitOfGraphPoints

end GaussPointLimit

section LimitOfSeriesEvaluation

open scoped Topology
open Filter MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.UltralimitOfGraphPoints

variable {ι : Type u} {H : ι → Type u} [∀ a, NormedField (H a)] [∀ a, IsUltrametricDist (H a)]
  [∀ a, CompleteSpace (H a)] {U : Ultrafilter ι} (D : Ultralimit H U) {j : ℕ}

lemma exists_finset_mul_pow_degree_le {C r : ℝ} (hC : 0 ≤ C) (hr0 : 0 ≤ r) (hr : r < 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ F : Finset (Fin j →₀ ℕ), ∀ I ∉ F, C * r ^ I.degree ≤ ε := by
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hε (by linarith : (0:ℝ) < C + 1)) hr
  refine ⟨(Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.finite_setOf_degree_le (σ := Fin j) N).toFinset, fun I hI => ?_⟩
  simp only [Set.Finite.mem_toFinset, Set.mem_setOf_eq, not_le] at hI
  have h1 : r ^ I.degree ≤ r ^ N := pow_le_pow_of_le_one hr0 hr.le hI.le
  have h2 : (C + 1) * r ^ N < ε := by rwa [lt_div_iff₀' (by linarith)] at hN
  nlinarith [pow_nonneg hr0 I.degree, pow_nonneg hr0 N]

variable {E : Type u} [NormedField E]

lemma norm_evalTsum_map_le {K : Type u} [NormedField K] [IsUltrametricDist K] (g : E →+* K)
    (hg : ∀ x, ‖g x‖ = ‖x‖) (f : MvPowerSeries (Fin j) E) (e : Fin j → K) {B C r : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hr0 : 0 ≤ r) (hr : r ≤ 1)
    (he : ∀ m, ‖e m‖ ≤ B) (hf : ∀ I, ‖coeff I f‖ * B ^ I.degree ≤ C * r ^ I.degree) :
    ‖Desingularization.NonarchimedeanAnalysis.evalTsum e (map g f)‖ ≤ C :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le hC fun I => by
    rw [coeff_map, norm_mul, hg]
    calc ‖coeff I f‖ * ‖Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval e I‖ ≤ ‖coeff I f‖ * B ^ I.degree :=
          mul_le_mul_of_nonneg_left (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_monomialEval_le_pow_degree hB he I) (norm_nonneg _)
      _ ≤ C * r ^ I.degree := hf I
      _ ≤ C * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hr0 hr) hC
      _ = C := mul_one C

theorem Ultralimit.limitMap_mkBounded_evalTsum (g : ∀ a, E →+* H a) (hg : ∀ a x, ‖g a x‖ = ‖x‖) (f : MvPowerSeries (Fin j) E)
    (e : ∀ a, Fin j → H a) {B C r : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hr0 : 0 ≤ r) (hr : r < 1)
    (he : ∀ a m, ‖e a m‖ ≤ B) (hf : ∀ I, ‖coeff I f‖ * B ^ I.degree ≤ C * r ^ I.degree)
    (hb : ∃ K : ℝ, ∀ a, ‖Desingularization.NonarchimedeanAnalysis.evalTsum (e a) (map (g a) f)‖ ≤ K) :
    D.φ (D.mkBounded (fun a => Desingularization.NonarchimedeanAnalysis.evalTsum (e a) (map (g a) f)) hb) =
      Desingularization.NonarchimedeanAnalysis.evalTsum (fun m => D.φ (D.boundedVector e B he m)) (map (D.φ.comp (D.piRingHom g fun a x => (hg a x).le)) f) := by
  have hterm : ∀ a I, ‖coeff I (map (g a) f) * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (e a) I‖ ≤ C * r ^ I.degree := fun a I => by
    rw [coeff_map, norm_mul, hg]
    exact (mul_le_mul_of_nonneg_left (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_monomialEval_le_pow_degree hB (he a) I) (norm_nonneg _)).trans (hf I)
  set t : (Fin j →₀ ℕ) → D.R := fun I => D.piRingHom g (fun a x => (hg a x).le) (coeff I f) * monomialEval (D.boundedVector e B he) I
  have ht : ∀ I a, ((t I : D.R) : ∀ a, H a) a = coeff I (map (g a) f) * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (e a) I := fun I a => by
    simp only [t, Subring.coe_mul, Pi.mul_apply, Ultralimit.monomialEval_apply, Ultralimit.piRingHom_apply, coeff_map]; rfl
  have hs := D.hasSum_limitMap t (D.mkBounded _ hb) (fun a => by
      simp only [ht, Ultralimit.coe_mkBounded]
      exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_of_norm_le_geometric hr0 hr (hterm a)).hasSum)
    (fun ε hε => by
      obtain ⟨F, hF⟩ := exists_finset_mul_pow_degree_le (j := j) hC hr0 hr ε hε
      exact ⟨F, fun I hI a => by rw [ht]; exact (hterm a I).trans (hF I hI)⟩)
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, ← hs.tsum_eq]
  refine tsum_congr fun I => ?_
  simp only [t, map_mul, Ultralimit.limitMap_monomialEval, coeff_map, RingHom.comp_apply]

end Desingularization.LogResolution.FiberSystems.UltralimitOfGraphPoints

end LimitOfSeriesEvaluation

section GraphPointLimit

open scoped Topology
open Filter MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.UltralimitOfGraphPoints

variable {ι : Type u} {H : ι → Type u} [∀ a, NormedField (H a)] [∀ a, IsUltrametricDist (H a)]
  [∀ a, CompleteSpace (H a)] {U : Ultrafilter ι} (D : Ultralimit H U) {j p : ℕ} {P : Type u} [NormedField P]
  {G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P} {β : Fin j → G.O} {Kh : Subfield G.E} {γ : ℝ} (L : TowerLevel p G β Kh γ)

lemma norm_coeff_taylor_sub_C_le (a : G.E) (I : Fin j →₀ ℕ) : ‖coeff I (G.taylor a - C a)‖ ≤ ‖a‖ := by
  rw [map_sub, coeff_C]
  split_ifs with h
  · subst h
    rw [coeff_zero_eq_constantCoeff_apply, G.constantCoeff_taylor, sub_self, norm_zero]
    exact norm_nonneg _
  · rw [sub_zero]
    exact G.norm_coeff_taylor_le a I

lemma norm_coeff_inverseSeries_mul_pow_le {l : ℝ} (hγ : 0 < γ) (hl0 : 0 ≤ l) (m : Fin j) (I : Fin j →₀ ℕ) :
    ‖coeff I (L.s m)‖ * l ^ I.degree ≤ γ * (l / γ ^ 2) ^ I.degree := by
  have h := L.s_le m I
  have hl : l ^ I.degree = (l / γ ^ 2) ^ I.degree * γ ^ (2 * I.degree) := by
    rw [pow_mul, ← mul_pow, div_mul_cancel₀ _ (by positivity)]
  rw [hl, ← mul_assoc, mul_comm (‖coeff I (L.s m)‖), mul_assoc]
  rw [mul_comm γ]
  exact mul_le_mul_of_nonneg_left h (pow_nonneg (by positivity) _)

theorem Ultralimit.isGraphPoint_limit {l : ℝ} (hγ : 0 < γ) (hl0 : 0 ≤ l) (hlγ : l < γ ^ 2)
    (ιf : ∀ a, G.E →+* H a) (hι : ∀ a x, ‖ιf a x‖ = ‖x‖)
    (xf : ∀ a, Fin j → H a) (hx : ∀ a m, ‖xf a m‖ ≤ l)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) (ef : ∀ a, Fin j → H a) (he : ∀ a m, ‖ef a m‖ ≤ ρ)
    (Tf : ∀ a, G.E →+* H a) (hT : ∀ a x, ‖Tf a x‖ = ‖x‖)
    (hpt : ∀ a, L.IsGraphPoint (ιf a) (xf a) (ef a) (Tf a)) :
    L.IsGraphPoint (D.φ.comp (D.piRingHom ιf fun a x => (hι a x).le)) (fun m => D.φ (D.boundedVector xf l hx m))
      (fun m => D.φ (D.boundedVector ef ρ he m)) (D.φ.comp (D.piRingHom Tf fun a x => (hT a x).le)) := by
  have hr0 : 0 ≤ l / γ ^ 2 := by positivity
  have hr1 : l / γ ^ 2 < 1 := (div_lt_one (by positivity)).2 hlγ
  have hισ : ∀ a x, ‖((ιf a).comp L.σ) x‖ = ‖x‖ := fun a x => by
    rw [RingHom.comp_apply, hι]; exact L.sig.1 x
  refine ⟨fun m => lt_of_le_of_lt (D.norm_limitMap_le_of_eventually (Eventually.of_forall fun a => he a m)) hρ,
    fun m => ?_, fun x => ?_⟩
  · set f := G.taylor (G.ψ (L.w m)) - C (G.ψ (L.w m))
    have hf : ∀ I, ‖coeff I f‖ * ρ ^ I.degree ≤ ‖G.ψ (L.w m)‖ * ρ ^ I.degree := fun I =>
      mul_le_mul_of_nonneg_right (norm_coeff_taylor_sub_C_le _ I) (pow_nonneg hρ0 _)
    have hbL : ∃ K : ℝ, ∀ a, ‖Desingularization.NonarchimedeanAnalysis.evalTsum (ef a) (map (ιf a) f)‖ ≤ K :=
      ⟨_, fun a => norm_evalTsum_map_le _ (hι a) f (ef a) hρ0 (norm_nonneg _) hρ0 hρ.le (he a) hf⟩
    have hs : ∀ I, ‖coeff I (L.s m)‖ * l ^ I.degree ≤ γ * (l / γ ^ 2) ^ I.degree :=
      norm_coeff_inverseSeries_mul_pow_le L hγ hl0 m
    have hbR : ∃ K : ℝ, ∀ a, ‖Desingularization.NonarchimedeanAnalysis.evalTsum (xf a) (map ((ιf a).comp L.σ) (L.s m))‖ ≤ K :=
      ⟨_, fun a => norm_evalTsum_map_le _ (hισ a) _ (xf a) hl0 hγ.le hr0 hr1.le (hx a) hs⟩
    have hL := D.limitMap_mkBounded_evalTsum ιf hι f ef hρ0 (norm_nonneg _) hρ0 hρ he hf hbL
    have hR := D.limitMap_mkBounded_evalTsum (fun a => (ιf a).comp L.σ) hισ (L.s m) xf hl0 hγ.le hr0 hr1 hx hs hbR
    calc _ = D.φ (D.mkBounded _ hbL) := hL.symm
      _ = D.φ (D.mkBounded _ hbR) := congrArg D.φ (Subtype.ext (funext fun a => (hpt a).2.1 m))
      _ = _ := hR
  · have hf : ∀ I, ‖coeff I (G.taylor x)‖ * ρ ^ I.degree ≤ ‖x‖ * ρ ^ I.degree := fun I =>
      mul_le_mul_of_nonneg_right (G.norm_coeff_taylor_le x I) (pow_nonneg hρ0 _)
    have hb : ∃ K : ℝ, ∀ a, ‖Desingularization.NonarchimedeanAnalysis.evalTsum (ef a) (map (ιf a) (G.taylor x))‖ ≤ K :=
      ⟨_, fun a => norm_evalTsum_map_le _ (hι a) _ (ef a) hρ0 (norm_nonneg _) hρ0 hρ.le (he a) hf⟩
    have h := D.limitMap_mkBounded_evalTsum ιf hι (G.taylor x) ef hρ0 (norm_nonneg _) hρ0 hρ he hf hb
    rw [← h]
    exact congrArg D.φ (Subtype.ext (funext fun a => (hpt a).2.2 x))

end Desingularization.LogResolution.FiberSystems.UltralimitOfGraphPoints

end GraphPointLimit

section MatrixDistanceLimit

open scoped Topology
open Filter Polynomial Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.LogResolution.FiberSystems.UltralimitOfGraphPoints

lemma inv_map_eq_map_inv {K L : Type*} [Field K] [Field L] {n : ℕ} (f : K →+* L) (M : Matrix (Fin n) (Fin n) K) :
    (M.map f)⁻¹ = (M⁻¹).map f := by
  rw [Matrix.inv_def, Matrix.inv_def]
  have h1 : M.map f = f.mapMatrix M := rfl
  rw [h1, ← RingHom.map_adjugate, ← RingHom.map_det]
  ext a b
  simp [Matrix.smul_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Ring.inverse_eq_inv, map_inv₀]

lemma map_mul_inv_map_apply {K L : Type*} [Field K] [Field L] {n : ℕ} (M : Matrix (Fin n) (Fin n) K) (T₁ T₂ : K →+* L)
    (a b : Fin n) : (M.map T₂ * (M.map T₁)⁻¹) a b = ∑ c, T₂ (M a c) * T₁ (M⁻¹ c b) := by
  rw [inv_map_eq_map_inv, Matrix.mul_apply]; rfl

variable {ι : Type u} {H : ι → Type u} [∀ a, NormedField (H a)] {U : Ultrafilter ι} (D : Ultralimit H U)
  {j p : ℕ} {P : Type u} [NormedField P] {G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P}

lemma Ultralimit.exists_boundedFamilies_mul_inv_entry {n : ℕ} (M : Matrix (Fin n) (Fin n) G.E) (T₁ T₂ : ∀ a, G.E →+* H a)
    (h₁ : ∀ a x, ‖T₁ a x‖ ≤ ‖x‖) (h₂ : ∀ a x, ‖T₂ a x‖ ≤ ‖x‖) (a b : Fin n) :
    ∃ y : D.R, (∀ α, (y : ∀ α, H α) α = (M.map (T₂ α) * (M.map (T₁ α))⁻¹) a b) ∧
      D.φ y = (M.map (D.φ.comp (D.piRingHom T₂ h₂)) * (M.map (D.φ.comp (D.piRingHom T₁ h₁)))⁻¹) a b := by
  refine ⟨∑ c, D.piRingHom T₂ h₂ (M a c) * D.piRingHom T₁ h₁ (M⁻¹ c b), fun α => ?_, ?_⟩
  · rw [map_mul_inv_map_apply, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]; rfl
  · rw [map_mul_inv_map_apply, map_sum]; simp only [map_mul, RingHom.comp_apply]

lemma Ultralimit.matrixDistanceLE_limit_of_eventually {n : ℕ} (M : Matrix (Fin n) (Fin n) G.E) (T₁ T₂ : ∀ a, G.E →+* H a)
    (h₁ : ∀ a x, ‖T₁ a x‖ ≤ ‖x‖) (h₂ : ∀ a x, ‖T₂ a x‖ ≤ ‖x‖) {c : ℝ}
    (h : ∀ᶠ α in (U : Filter ι), Desingularization.NonarchimedeanAnalysis.Polydisc.MatrixDistanceLE G M (T₁ α) (T₂ α) c) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.MatrixDistanceLE G M (D.φ.comp (D.piRingHom T₁ h₁)) (D.φ.comp (D.piRingHom T₂ h₂)) c := by
  obtain ⟨α₀, hα₀⟩ := h.exists
  refine ⟨hα₀.1, fun a b => ⟨?_, ?_⟩⟩
  · obtain ⟨y, hy, hφ⟩ := D.exists_boundedFamilies_mul_inv_entry M T₁ T₂ h₁ h₂ a b
    rw [← hφ]; exact D.norm_limitMap_le_of_eventually (h.mono fun α hα => by rw [hy]; exact (hα.2 a b).1)
  · obtain ⟨y, hy, hφ⟩ := D.exists_boundedFamilies_mul_inv_entry M T₂ T₁ h₂ h₁ a b
    rw [← hφ]; exact D.norm_limitMap_le_of_eventually (h.mono fun α hα => by rw [hy]; exact (hα.2 a b).2)

lemma Ultralimit.eventually_matrixDistanceLE_of_lt {n : ℕ} (M : Matrix (Fin n) (Fin n) G.E) (T₁ T₂ : ∀ a, G.E →+* H a)
    (h₁ : ∀ a x, ‖T₁ a x‖ ≤ ‖x‖) (h₂ : ∀ a x, ‖T₂ a x‖ ≤ ‖x‖) {c₁ c₂ : ℝ}
    (h : Desingularization.NonarchimedeanAnalysis.Polydisc.MatrixDistanceLE G M (D.φ.comp (D.piRingHom T₁ h₁)) (D.φ.comp (D.piRingHom T₂ h₂)) c₁) (hc : c₁ < c₂) :
    ∀ᶠ α in (U : Filter ι), Desingularization.NonarchimedeanAnalysis.Polydisc.MatrixDistanceLE G M (T₁ α) (T₂ α) c₂ := by
  have h1 : ∀ a b, ∀ᶠ α in (U : Filter ι), ‖(M.map (T₂ α) * (M.map (T₁ α))⁻¹) a b‖ ≤ c₂ ∧
      ‖(M.map (T₁ α) * (M.map (T₂ α))⁻¹) a b‖ ≤ c₂ := fun a b => by
    obtain ⟨y, hy, hφ⟩ := D.exists_boundedFamilies_mul_inv_entry M T₁ T₂ h₁ h₂ a b
    obtain ⟨y', hy', hφ'⟩ := D.exists_boundedFamilies_mul_inv_entry M T₂ T₁ h₂ h₁ a b
    have e1 := D.eventually_norm_lt_of_norm_limitMap_lt (x := y) (c := c₂) (by rw [hφ]; exact lt_of_le_of_lt (h.2 a b).1 hc)
    have e2 := D.eventually_norm_lt_of_norm_limitMap_lt (x := y') (c := c₂) (by rw [hφ']; exact lt_of_le_of_lt (h.2 a b).2 hc)
    filter_upwards [e1, e2] with α k1 k2
    rw [hy] at k1; rw [hy'] at k2; exact ⟨k1.le, k2.le⟩
  have h2 : ∀ᶠ α in (U : Filter ι), ∀ a b, ‖(M.map (T₂ α) * (M.map (T₁ α))⁻¹) a b‖ ≤ c₂ ∧
      ‖(M.map (T₁ α) * (M.map (T₂ α))⁻¹) a b‖ ≤ c₂ :=
    Filter.eventually_all.2 fun a => Filter.eventually_all.2 fun b => h1 a b
  filter_upwards [h2] with α hα
  exact ⟨h.1.trans hc.le, hα⟩

end Desingularization.LogResolution.FiberSystems.UltralimitOfGraphPoints

end MatrixDistanceLimit

section DistanceLimit

namespace Desingularization.LogResolution.FiberSystems.UltralimitOfGraphPoints

variable {j : ℕ}

lemma norm_apply_le_of_norm_le {E : Type*} [NormedField E] {e : Fin j → E} {ρ : ℝ} (h : ‖e‖ ≤ ρ) (m : Fin j) :
    ‖e m‖ ≤ ρ :=
  le_trans (norm_le_pi_norm e m) h

end Desingularization.LogResolution.FiberSystems.UltralimitOfGraphPoints

end DistanceLimit

section GraphPointFamily

namespace Desingularization.LogResolution.FiberSystems.UltralimitOfGraphPoints

lemma exists_injective_fin_of_le_encard {X : Type*} (s : Set X) (N : ℕ) (h : (N : ℕ∞) ≤ s.encard) :
    ∃ g : Fin N → X, Function.Injective g ∧ ∀ i, g i ∈ s := by
  obtain ⟨t, hts, htc⟩ := Set.exists_subset_encard_eq h
  have hfin : t.Finite := Set.finite_of_encard_eq_coe htc
  have hn : Nat.card t = N := by
    rw [Nat.card_coe_set_eq]
    have := hfin.cast_ncard_eq
    rw [htc] at this
    exact_mod_cast this
  have := hfin.to_subtype
  let eqv := (Finite.equivFin t).trans (finCongr hn)
  exact ⟨fun i => (eqv.symm i).1, Subtype.val_injective.comp eqv.symm.injective,
    fun i => hts (eqv.symm i).2⟩

end Desingularization.LogResolution.FiberSystems.UltralimitOfGraphPoints

end GraphPointFamily
