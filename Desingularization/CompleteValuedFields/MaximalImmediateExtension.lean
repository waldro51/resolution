module

public import Desingularization.CompleteValuedFields.NormEvalNearRoots
public import Desingularization.HahnEmbedding.AlgebraicMatroidGeometry
public import Mathlib.Analysis.Normed.Module.Basic

@[expose] public section

section ImmediateExtension

open Polynomial

universe u

namespace Desingularization.NonarchimedeanAnalysis.MaximalImmediateExtension

def NestedClosedBallsIntersect (Ω : Type*) [NormedField Ω] : Prop :=
  ∀ (c : ℕ → Ω) (ρ : ℕ → ℝ), Antitone ρ → (∀ n, ‖c (n + 1) - c n‖ ≤ ρ n) →
    ∃ x, ∀ n, ‖x - c n‖ ≤ ρ n

section
variable {C : Type u} [NormedField C] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
  [IsAlgClosed Ω] [Algebra C Ω]

def IsImmediate (K : IntermediateField C Ω) : Prop :=
  ∀ z ∈ K, z ≠ 0 → ∃ c : C, ‖z - algebraMap C Ω c‖ < ‖z‖

lemma aeval_mem (K : IntermediateField C Ω) (g : Polynomial K) {m : Ω} (hm : m ∈ K) :
    aeval m g ∈ K := by
  have : m = algebraMap K Ω ⟨m, hm⟩ := rfl
  rw [this, aeval_algebraMap_apply_eq_algebraMap_eval]
  exact SetLike.coe_mem _

lemma isImmediate_adjoin (K : IntermediateField C Ω) (hK : IsImmediate K) (y : Ω) (r : ℝ)
    (happrox : ∀ s, r < s → ∃ m ∈ K, ‖y - m‖ < s)
    (hrep : ∀ z ∈ IntermediateField.adjoin K {y}, ∃ g h : Polynomial K,
      (g ≠ 0 → ∀ z' ∈ (g.map (algebraMap K Ω)).roots, r < ‖z' - y‖) ∧
      (h ≠ 0 → ∀ z' ∈ (h.map (algebraMap K Ω)).roots, r < ‖z' - y‖) ∧
      z = aeval y g / aeval y h) :
    IsImmediate ((IntermediateField.adjoin K {y}).restrictScalars C) := by
  intro z hz hz0
  rw [IntermediateField.mem_restrictScalars] at hz
  obtain ⟨g, h, hg, hh, rfl⟩ := hrep z hz
  have hg0 : g ≠ 0 := by rintro rfl; simp at hz0
  have hh0 : h ≠ 0 := by rintro rfl; simp at hz0
  have e1 : ∀ (p : Polynomial K) (x : Ω), aeval x p = (p.map (algebraMap K Ω)).eval x :=
    fun p x => by rw [aeval_def, eval_map]
  obtain ⟨m, hmK, hm⟩ := exists_mem_approx_eval_div (K : Set Ω) y r happrox _ _ (Polynomial.map_ne_zero hg0)
    (Polynomial.map_ne_zero hh0) (hg hg0) (hh hh0)
  rw [← e1, ← e1, ← e1, ← e1] at hm
  set c0 := aeval m g / aeval m h
  have hc0K : c0 ∈ K := K.div_mem (aeval_mem K g hmK) (aeval_mem K h hmK)
  have hc0 : ‖c0‖ = ‖aeval y g / aeval y h‖ := norm_eq_of_norm_sub_lt hm
  have hc00 : c0 ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hc0; exact hz0 (norm_eq_zero.1 hc0.symm)
  obtain ⟨c, hc⟩ := hK c0 hc0K hc00
  refine ⟨c, ?_⟩
  have : aeval y g / aeval y h - algebraMap C Ω c =
      (aeval y g / aeval y h - c0) + (c0 - algebraMap C Ω c) := by ring
  rw [this]
  exact lt_of_le_of_lt (norm_add_le_max _ _) (max_lt hm (hc0 ▸ hc))

theorem false_of_maximal_of_dist_not_attained (K : IntermediateField C Ω) (hK : IsImmediate K)
    (hmax : ∀ K' : IntermediateField C Ω, IsImmediate K' → K ≤ K' → K' ≤ K) (x : Ω) (r : ℝ)
    (hfar : ∀ m ∈ K, r < ‖x - m‖) (happrox : ∀ s, r < s → ∃ m ∈ K, ‖x - m‖ < s) : False := by
  have hr0 : 0 ≤ r := by
    by_contra hr; push_neg at hr
    obtain ⟨m, -, hm⟩ := happrox (r / 2) (by linarith)
    linarith [norm_nonneg (x - m)]
  have far_y : ∀ y, ‖y - x‖ ≤ r → ∀ m ∈ K, r < ‖y - m‖ := by
    intro y hy m hm
    by_contra hc; push_neg at hc
    exact absurd (norm_sub_le_of_le_of_le (by rw [norm_sub_rev]; exact hy) hc) (not_le.2 (hfar m hm))
  have approx_y : ∀ y, ‖y - x‖ ≤ r → ∀ s, r < s → ∃ m ∈ K, ‖y - m‖ < s := by
    intro y hy s hs
    obtain ⟨m, hm, h⟩ := happrox s hs
    refine ⟨m, hm, ?_⟩
    have : y - m = (y - x) + (x - m) := by ring
    rw [this]
    exact lt_of_le_of_lt (norm_add_le_max _ _) (max_lt (lt_of_le_of_lt hy hs) h)
  let P : ℕ → Prop := fun n => ∃ g : Polynomial K, g ≠ 0 ∧ g.natDegree = n ∧
    ∃ y : Ω, ‖y - x‖ ≤ r ∧ aeval y g = 0
  have root_in : ∀ (g : Polynomial K) (y z' : Ω), g ≠ 0 → ‖y - x‖ ≤ r →
      z' ∈ (g.map (algebraMap K Ω)).roots → ‖z' - y‖ ≤ r → P g.natDegree := by
    intro g y z' hg hy hz hz'
    refine ⟨g, hg, rfl, z', norm_sub_le_of_le_of_le hz' hy, ?_⟩
    rw [mem_roots_map hg] at hz
    rwa [aeval_def]
  have key : ∃ y, ‖y - x‖ ≤ r ∧ ∀ z ∈ IntermediateField.adjoin K {y}, ∃ g h : Polynomial K,
      (g ≠ 0 → ∀ z' ∈ (g.map (algebraMap K Ω)).roots, r < ‖z' - y‖) ∧
      (h ≠ 0 → ∀ z' ∈ (h.map (algebraMap K Ω)).roots, r < ‖z' - y‖) ∧
      z = aeval y g / aeval y h := by
    classical
    by_cases hex : ∃ n, P n
    · obtain ⟨g, hg0, hgn, y, hy, hgy⟩ := Nat.find_spec hex
      refine ⟨y, hy, fun z hz => ?_⟩
      obtain ⟨a, b, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff (F := K) (α := y) z).1 hz
      have red : ∀ a : Polynomial K, aeval y (a % g) = aeval y a := by
        intro a
        conv_rhs => rw [← EuclideanDomain.div_add_mod a g]
        simp [hgy]
      have good : ∀ a : Polynomial K, a % g ≠ 0 →
          ∀ z' ∈ ((a % g).map (algebraMap K Ω)).roots, r < ‖z' - y‖ := by
        intro a ha z' hz'
        by_contra hc; push_neg at hc
        have hP := root_in (a % g) y z' ha hy hz' hc
        have h1 := Nat.find_min' hex hP
        have h2 : (a % g).natDegree < g.natDegree :=
          natDegree_lt_natDegree ha (degree_mod_lt a hg0)
        omega
      exact ⟨a % g, b % g, good a, good b, by rw [red, red]⟩
    · refine ⟨x, by simpa using hr0, fun z hz => ?_⟩
      obtain ⟨a, b, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff (F := K) (α := x) z).1 hz
      have good : ∀ a : Polynomial K, a ≠ 0 →
          ∀ z' ∈ (a.map (algebraMap K Ω)).roots, r < ‖z' - x‖ := by
        intro a ha z' hz'
        by_contra hc; push_neg at hc
        exact hex ⟨_, root_in a x z' ha (by simpa using hr0) hz' hc⟩
      exact ⟨a, b, good a, good b, rfl⟩
  obtain ⟨y, hy, hrep⟩ := key
  have hI := isImmediate_adjoin K hK y r (approx_y y hy) hrep
  have hle : K ≤ (IntermediateField.adjoin K {y}).restrictScalars C := by
    intro m hm
    rw [IntermediateField.mem_restrictScalars]
    exact IntermediateField.algebraMap_mem _ (⟨m, hm⟩ : K)
  have hyK : y ∈ K := hmax _ hI hle (by
    rw [IntermediateField.mem_restrictScalars]
    exact IntermediateField.mem_adjoin_simple_self K y)
  have := far_y y hy y hyK
  simp at this
  linarith

end

end Desingularization.NonarchimedeanAnalysis.MaximalImmediateExtension

end ImmediateExtension

section MaximalImmediateExtension

open Polynomial

universe u

namespace Desingularization.NonarchimedeanAnalysis.MaximalImmediateExtension

section
variable {C : Type u} [NormedField C] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
  [IsAlgClosed Ω] [Algebra C Ω]

lemma dist_eq_norm_coe_sub (K : IntermediateField C Ω) (a b : K) : dist a b = ‖(a : Ω) - b‖ := by
  rw [dist_eq_norm]; rfl

theorem sphericallyComplete_of_maximal (hN : NestedClosedBallsIntersect Ω) (K : IntermediateField C Ω) (hK : IsImmediate K)
    (hmax : ∀ K' : IntermediateField C Ω, IsImmediate K' → K ≤ K' → K' ≤ K) :
    Desingularization.AbsorbingWords.SphericallyComplete K := by
  intro S hS hmeet
  have meet : ∀ a ∈ S, ∀ b ∈ S, ‖(a.1 : Ω) - b.1‖ ≤ max a.2 b.2 := by
    intro a ha b hb
    obtain ⟨p, hpa, hpb⟩ := hmeet a ha b hb
    rw [Metric.mem_closedBall, dist_eq_norm_coe_sub] at hpa hpb
    exact norm_sub_le_max_of_common_point hpa hpb
  have hnn : ∀ a ∈ S, 0 ≤ a.2 := by
    intro a ha
    obtain ⟨p, hpa, -⟩ := hmeet a ha a ha
    exact Metric.nonempty_closedBall.1 ⟨p, hpa⟩
  by_cases hmin : ∃ a ∈ S, ∀ b ∈ S, a.2 ≤ b.2
  · obtain ⟨a, ha, hab⟩ := hmin
    refine ⟨a.1, Set.mem_iInter₂.2 fun b hb => ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm_coe_sub]
    exact (meet a ha b hb).trans (max_le (hab b hb) le_rfl)
  push_neg at hmin
  set Rs := Prod.snd '' S with hRs
  have hRne : Rs.Nonempty := hS.image _
  have hRbdd : BddBelow Rs := ⟨0, by rintro _ ⟨a, ha, rfl⟩; exact hnn a ha⟩
  obtain ⟨u, hu, hlim, huR⟩ := exists_seq_tendsto_sInf hRne hRbdd
  have hch : ∀ n, ∃ a ∈ S, a.2 = u n := fun n => huR n
  choose a haS ha2 using hch
  obtain ⟨x, hx⟩ := hN (fun n => ((a n).1 : Ω)) u hu (fun n => by
    have := meet (a (n + 1)) (haS _) (a n) (haS n)
    rw [ha2, ha2] at this
    exact this.trans (max_le (hu (Nat.le_succ n)) le_rfl))
  have hr : ∀ b ∈ S, sInf Rs ≤ b.2 := fun b hb => csInf_le hRbdd ⟨b, hb, rfl⟩
  have hxin : ∀ b ∈ S, ‖x - b.1‖ ≤ b.2 := by
    intro b hb
    obtain ⟨b', hb', hlt⟩ := hmin b hb
    have hev : ∀ᶠ n in Filter.atTop, u n < b.2 :=
      hlim.eventually (gt_mem_nhds (lt_of_le_of_lt (hr b' hb') hlt))
    obtain ⟨n, hn⟩ := hev.exists
    have h1 := meet (a n) (haS n) b hb
    rw [ha2] at h1
    exact norm_sub_le_of_le_of_le ((hx n).trans hn.le) (h1.trans (max_le hn.le le_rfl))
  by_contra hne
  apply false_of_maximal_of_dist_not_attained K hK hmax x (sInf Rs)
  · intro m hm
    by_contra hc; push_neg at hc
    apply hne
    refine ⟨⟨m, hm⟩, Set.mem_iInter₂.2 fun b hb => ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm_coe_sub]
    exact norm_sub_le_of_le_of_le (by rw [norm_sub_rev]; exact hc.trans (hr b hb)) (hxin b hb)
  · intro s hs
    obtain ⟨_, ⟨b, hb, rfl⟩, hbs⟩ := exists_lt_of_csInf_lt hRne hs
    exact ⟨b.1, b.1.2, lt_of_le_of_lt (hxin b hb) hbs⟩

theorem isImmediate_bot : IsImmediate (⊥ : IntermediateField C Ω) := by
  intro z hz hz0
  obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.1 hz
  exact ⟨c, by simpa using norm_pos_iff.2 hz0⟩

theorem exists_maximal_isImmediate :
    ∃ K : IntermediateField C Ω, IsImmediate K ∧
      ∀ K' : IntermediateField C Ω, IsImmediate K' → K ≤ K' → K' ≤ K := by
  obtain ⟨K, -, hK, hmax⟩ := zorn_le_nonempty₀ {K : IntermediateField C Ω | IsImmediate K}
    (fun c hcs hchain y hy => by
      have hne : Nonempty c := ⟨⟨y, hy⟩⟩
      have hdir : Directed (· ≤ ·) (fun K : c => (K : IntermediateField C Ω)) :=
        hchain.directedOn.directed_val
      refine ⟨⨆ K : c, (K : IntermediateField C Ω), ?_, fun z hz =>
        le_iSup (fun K : c => (K : IntermediateField C Ω)) ⟨z, hz⟩⟩
      intro w hw hw0
      have : w ∈ (⋃ K : c, ((K : IntermediateField C Ω) : Set Ω)) := by
        rw [← IntermediateField.coe_iSup_of_directed hdir]; exact hw
      obtain ⟨K, hK⟩ := Set.mem_iUnion.1 this
      exact hcs K.2 w hK hw0) ⊥ isImmediate_bot
  exact ⟨K, hK, fun K' h1 h2 => hmax h1 h2⟩

end

theorem exists_sphericallyComplete_immediate_extension (C : Type u) [NormedField C] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω]
    [IsAlgClosed Ω] [Algebra C Ω] (hnorm : ∀ c : C, ‖algebraMap C Ω c‖ = ‖c‖)
    (hN : NestedClosedBallsIntersect Ω) :
    ∃ (M : Type u) (_ : NormedField M) (_ : IsUltrametricDist M) (_ : NormedAlgebra C M),
      Desingularization.AbsorbingWords.SphericallyComplete M ∧ ∀ x : M, x ≠ 0 → ∃ c : C, ‖x - algebraMap C M c‖ < ‖x‖ := by
  obtain ⟨K, hK, hmax⟩ := exists_maximal_isImmediate (C := C) (Ω := Ω)
  have hU : IsUltrametricDist K :=
    IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun a b =>
      norm_add_le_max (a : Ω) b
  let alg : NormedAlgebra C K :=
    { (inferInstance : Algebra C K) with
      norm_smul_le := fun c x => by
        show ‖((c • x : K) : Ω)‖ ≤ ‖c‖ * ‖(x : Ω)‖
        rw [IntermediateField.coe_smul, Algebra.smul_def, norm_mul, hnorm] }
  refine ⟨K, inferInstance, hU, alg, sphericallyComplete_of_maximal hN K hK hmax, fun x hx => ?_⟩
  obtain ⟨c, hc⟩ := hK x x.2 (by simpa using hx)
  exact ⟨c, hc⟩

end Desingularization.NonarchimedeanAnalysis.MaximalImmediateExtension

end MaximalImmediateExtension
