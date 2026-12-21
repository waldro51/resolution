module

public import Desingularization.LogResolution.OrthonormalFrames.FiberCoefficient

@[expose] public section

section SphericallyCompleteFieldRange

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.DeckTransformations.VerticalExpansion
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section

lemma sphericallyComplete_of_isometry_surjective {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] (e : X → Y)
    (he : Isometry e) (hs : Function.Surjective e) (h : Desingularization.AbsorbingWords.SphericallyComplete X) :
    Desingularization.AbsorbingWords.SphericallyComplete Y := by
  intro S hne hpair
  choose g hg using hs
  obtain ⟨x, hx⟩ := h ((fun a => (g a.1, a.2)) '' S) (hne.image _) (by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    obtain ⟨y, hy1, hy2⟩ := hpair a ha b hb
    refine ⟨g y, ?_, ?_⟩
    · rw [Metric.mem_closedBall, ← he.dist_eq, hg, hg]; exact hy1
    · rw [Metric.mem_closedBall, ← he.dist_eq, hg, hg]; exact hy2)
  refine ⟨e x, ?_⟩
  simp only [Set.mem_iInter, Metric.mem_closedBall] at hx ⊢
  intro a ha
  have := hx (g a.1, a.2) ⟨a, ha, rfl⟩
  rw [← hg a.1, he.dist_eq]; exact this

lemma isOrthonormalPBasis_map_ringEquiv {σ : Type} [Fintype σ] [DecidableEq σ] {K₁ K₂ : Type*} [NormedField K₁]
    [NormedField K₂] {p : ℕ} (e : K₁ ≃+* K₂) (he : ∀ x, ‖e x‖ = ‖x‖) {u : σ → K₁}
    (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p fun m => e (u m) := by
  refine ⟨fun x => ?_, fun a J => ?_⟩
  · obtain ⟨a, ha⟩ := hu.1 (e.symm x)
    refine ⟨fun I => e (a I), ?_⟩
    have := congrArg e ha
    rw [e.apply_symm_apply] at this
    rw [this, map_sum]; simp [map_mul, map_prod, map_pow]
  · have h := hu.2 (fun I => e.symm (a I)) J
    have e1 : ∑ I, (∏ m, e (u m) ^ (I m : ℕ)) * a I ^ p =
        e (∑ I, (∏ m, u m ^ (I m : ℕ)) * e.symm (a I) ^ p) := by
      simp [map_sum, map_mul, map_prod, map_pow]
    refine ⟨?_, fun m => by rw [he]; exact h.2 m⟩
    rw [e1, he]
    have := h.1
    rwa [← he (e.symm (a J)), e.apply_symm_apply] at this

lemma isOrthonormalPBasis_comp_equiv {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
    {E : Type*} [NormedField E] {p : ℕ} (e : τ ≃ σ) {u : σ → E} (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) :
    Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (u ∘ e) := by
  let A : (σ → Fin p) ≃ (τ → Fin p) := Equiv.arrowCongr e.symm (Equiv.refl _)
  have hA : ∀ I : σ → Fin p, A I = I ∘ e := fun I => by
    funext m; simp [A, Equiv.arrowCongr_apply]
  have key : ∀ a : (τ → Fin p) → E, ∑ I : τ → Fin p, (∏ m, (u ∘ e) m ^ (I m : ℕ)) * a I ^ p =
      ∑ I : σ → Fin p, (∏ s, u s ^ (I s : ℕ)) * a (I ∘ e) ^ p := by
    intro a
    rw [← Equiv.sum_comp A]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [hA I]
    congr 1
    exact Equiv.prod_comp e (fun s => u s ^ (I s : ℕ))
  refine ⟨fun x => ?_, fun a J => ?_⟩
  · obtain ⟨a, ha⟩ := hu.1 x
    refine ⟨fun I => a (I ∘ e.symm), ?_⟩
    rw [key, ha]
    refine Finset.sum_congr rfl fun I _ => ?_
    congr 3; funext s; simp
  · have h := hu.2 (fun I => a (I ∘ e)) (J ∘ e.symm)
    refine ⟨?_, fun m => h.2 (e m)⟩
    rw [key]
    have : J ∘ e.symm ∘ e = J := by funext m; simp
    have h1 := h.1
    simp only [Function.comp_assoc, this] at h1
    exact h1

lemma norm_rangeRestrictFieldEquiv {A B : Type*} [NormedField A] [NormedField B] (φ : A →+* B) (hφ : ∀ x, ‖φ x‖ = ‖x‖)
    (x : A) : ‖φ.rangeRestrictFieldEquiv x‖ = ‖x‖ := hφ x

lemma coe_rangeRestrictFieldEquiv_apply {A B : Type*} [NormedField A] [NormedField B] (φ : A →+* B) (x : A) :
    ((φ.rangeRestrictFieldEquiv x : φ.fieldRange) : B) = φ x := rfl

lemma sphericallyComplete_fieldRange {A B : Type*} [NormedField A] [NormedField B] (φ : A →+* B) (hφ : ∀ x, ‖φ x‖ = ‖x‖)
    (h : Desingularization.AbsorbingWords.SphericallyComplete A) : Desingularization.AbsorbingWords.SphericallyComplete φ.fieldRange :=
  sphericallyComplete_of_isometry_surjective φ.rangeRestrictFieldEquiv
    (AddMonoidHomClass.isometry_of_norm φ.rangeRestrictFieldEquiv (norm_rangeRestrictFieldEquiv φ hφ))
    φ.rangeRestrictFieldEquiv.surjective h

end

end Desingularization.LogResolution.DeckTransformations.VerticalExpansion

end SphericallyCompleteFieldRange

section InBasisSpan

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.DeckTransformations.VerticalExpansion
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {E : Type u} [NormedField E] {d : ℕ} (σ : E →+* E) (b : Fin d → E)

def InBasisSpan (x : E) : Prop := ∃ c : Fin d → E, x = ∑ i, σ (c i) * b i

lemma inBasisSpan_zero : InBasisSpan σ b 0 := ⟨0, by simp⟩

lemma inBasisSpan_add {x y : E} (hx : InBasisSpan σ b x) (hy : InBasisSpan σ b y) : InBasisSpan σ b (x + y) := by
  obtain ⟨c, rfl⟩ := hx
  obtain ⟨c', rfl⟩ := hy
  exact ⟨c + c', by simp [add_mul, Finset.sum_add_distrib]⟩

lemma inBasisSpan_mul_left (y : E) {x : E} (hx : InBasisSpan σ b x) : InBasisSpan σ b (σ y * x) := by
  obtain ⟨c, rfl⟩ := hx
  exact ⟨fun i => y * c i, by simp [Finset.mul_sum, mul_assoc]⟩

lemma inBasisSpan_sum {ι : Type*} (s : Finset ι) (f : ι → E) (h : ∀ i ∈ s, InBasisSpan σ b (f i)) :
    InBasisSpan σ b (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using inBasisSpan_zero σ b
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact inBasisSpan_add σ b (h a (by simp)) (ih fun i hi => h i (by simp [hi]))

lemma inBasisSpan_mul (hbb : ∀ i l, InBasisSpan σ b (b i * b l)) {x y : E} (hx : InBasisSpan σ b x) (hy : InBasisSpan σ b y) :
    InBasisSpan σ b (x * y) := by
  obtain ⟨c, rfl⟩ := hx
  obtain ⟨c', rfl⟩ := hy
  rw [Finset.sum_mul_sum]
  refine inBasisSpan_sum σ b _ _ fun i _ => inBasisSpan_sum σ b _ _ fun l _ => ?_
  have : σ (c i) * b i * (σ (c' l) * b l) = σ (c i * c' l) * (b i * b l) := by
    rw [map_mul]; ring
  rw [this]
  exact inBasisSpan_mul_left σ b _ (hbb i l)

lemma mem_span_range_iff_inBasisSpan (x : E) : x ∈ Submodule.span σ.fieldRange (Set.range b) ↔ InBasisSpan σ b x := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, rfl⟩
    choose y hy using fun i => (RingHom.mem_fieldRange).1 (c i).2
    refine ⟨y, Finset.sum_congr rfl fun i _ => ?_⟩
    rw [Algebra.smul_def, hy]; rfl
  · rintro ⟨c, rfl⟩
    refine ⟨fun i => ⟨σ (c i), RingHom.mem_fieldRange.2 ⟨_, rfl⟩⟩,
      Finset.sum_congr rfl fun i _ => ?_⟩
    rw [Algebra.smul_def]; rfl

lemma inBasisSpan_inv (h1 : InBasisSpan σ b 1) (hbb : ∀ i l, InBasisSpan σ b (b i * b l)) {x : E} (hx : InBasisSpan σ b x) :
    InBasisSpan σ b x⁻¹ := by
  let A : Subalgebra σ.fieldRange E :=
    { carrier := {x | InBasisSpan σ b x}
      mul_mem' := fun ha hb' => inBasisSpan_mul σ b hbb ha hb'
      add_mem' := fun ha hb' => inBasisSpan_add σ b ha hb'
      algebraMap_mem' := fun r => by
        obtain ⟨y, hy⟩ := (RingHom.mem_fieldRange).1 r.2
        have := inBasisSpan_mul_left σ b y h1
        rw [mul_one, hy] at this
        exact this }
  have hA : Subalgebra.toSubmodule A = Submodule.span σ.fieldRange (Set.range b) := by
    ext z; rw [mem_span_range_iff_inBasisSpan]; rfl
  have hFG : (Subalgebra.toSubmodule A).FG := by
    rw [hA]; exact Submodule.fg_span (Set.finite_range b)
  have hint : IsIntegral σ.fieldRange x := IsIntegral.of_mem_of_fg A hFG x hx
  exact Subalgebra.inv_mem_of_algebraic A (x := ⟨x, hx⟩) hint.isAlgebraic

lemma inBasisSpan_of_approx [CompleteSpace E] (hσ : ∀ x, ‖σ x‖ = ‖x‖)
    (horth : ∀ (c : Fin d → E) i, ‖c i‖ ≤ ‖∑ l, σ (c l) * b l‖) (x : E)
    (h : ∀ ε : ℝ, 0 < ε → ∃ y, InBasisSpan σ b y ∧ ‖x - y‖ < ε) : InBasisSpan σ b x := by
  choose y hy using fun n : ℕ => h (1 / ((n : ℝ) + 1)) (by positivity)
  choose c hc using fun n => (hy n).1
  have hyx : ∀ n, ‖y n - x‖ < 1 / ((n : ℝ) + 1) := fun n => by
    rw [norm_sub_rev]; exact (hy n).2
  have hcau : ∀ i, CauchySeq fun n => c n i := by
    intro i
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_eq_norm]
    have e1 : y n - y N = ∑ l, σ ((fun l => c n l - c N l) l) * b l := by
      rw [hc n, hc N, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_sub, sub_mul]
    have h2 := horth (fun l => c n l - c N l) i
    rw [← e1] at h2
    have h3 : ‖y n - y N‖ ≤ ‖y n - x‖ + ‖x - y N‖ := by
      have := norm_sub_le (y n - x) (y N - x)
      simpa [norm_sub_rev x (y N)] using this
    have h4 : ‖x - y N‖ < 1 / ((N : ℝ) + 1) := (hy N).2
    have h5 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast Nat.add_le_add_right hn 1
    have h6 : 2 / ((N : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hε] at hN
      nlinarith
    calc ‖c n i - c N i‖ ≤ ‖y n - y N‖ := h2
      _ < 1 / ((N : ℝ) + 1) + 1 / ((N : ℝ) + 1) := by linarith [hyx n]
      _ = 2 / ((N : ℝ) + 1) := by ring
      _ < ε := h6
  choose z hz using fun i => cauchySeq_tendsto_of_complete (hcau i)
  have hσc : Continuous σ := (AddMonoidHomClass.isometry_of_norm σ hσ).continuous
  have t1 : Filter.Tendsto y Filter.atTop (nhds (∑ i, σ (z i) * b i)) := by
    have : Filter.Tendsto (fun n => ∑ i, σ (c n i) * b i) Filter.atTop
        (nhds (∑ i, σ (z i) * b i)) :=
      tendsto_finsetSum _ fun i _ => ((hσc.tendsto _).comp (hz i)).mul_const _
    exact this.congr fun n => (hc n).symm
  have t2 : Filter.Tendsto y Filter.atTop (nhds x) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => (hyx n).le) ?_
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  exact ⟨z, tendsto_nhds_unique t2 t1⟩

end

end Desingularization.LogResolution.DeckTransformations.VerticalExpansion

end InBasisSpan

section BoundedSubstitution

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.DeckTransformations.VerticalExpansion
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {p j : ℕ} {P : Type u} [NormedField P] (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (w : Fin j → G.O) (σ : G.E →+* G.E)
  (hσ : FiberSystems.IsTowerFieldMap G w σ)
  (hsub : ∀ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g → Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst (fun m => (w m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
  {d : ℕ} (bas : Fin d → G.O)

noncomputable def substBounded (g : G.O) : G.O :=
  ⟨subst (fun m => (w m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), (G.O_eq _).2 (hsub _ ((G.O_eq _).1 g.2))⟩

include hσ in
lemma apply_embedding_eq_embedding_substBounded (g : G.O) : σ (G.ψ g) = G.ψ (substBounded G w hsub g) := hσ.2.1 g _ rfl

lemma coe_sum_boundedSubalgebra (f : Fin d → G.O) : ((∑ i, f i : G.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = ∑ i, (f i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  push_cast; rfl

include hσ in
lemma sum_apply_embedding_mul_eq_embedding_sum (cO : Fin d → G.O) :
    ∑ i, σ (G.ψ (cO i)) * G.ψ (bas i) = G.ψ (∑ i, substBounded G w hsub (cO i) * bas i) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, apply_embedding_eq_embedding_substBounded G w σ hσ hsub]

include hσ hsub in
lemma inBasisSpan_embedding
    (hspan : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → ∃ c : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, (∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c i)) ∧
      f = ∑ i, subst (fun m => (w m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (c i) * (bas i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
    (f : G.O) : InBasisSpan σ (fun i => G.ψ (bas i)) (G.ψ f) := by
  obtain ⟨c, hcb, hc⟩ := hspan f ((G.O_eq _).1 f.2)
  let cO : Fin d → G.O := fun i => ⟨c i, (G.O_eq _).2 (hcb i)⟩
  refine ⟨fun i => G.ψ (cO i), ?_⟩
  rw [sum_apply_embedding_mul_eq_embedding_sum G w σ hσ hsub bas cO]
  congr 1
  apply Subtype.ext
  rw [hc, coe_sum_boundedSubalgebra]
  rfl

include hσ hsub in
lemma norm_embedding_coeff_le_norm_sum
    (horth : ∀ c : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, (∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c i)) → ∀ i,
      Desingularization.NonarchimedeanAnalysis.supNorm (c i) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ i', subst (fun m => (w m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (c i') * (bas i' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)))
    (cO : Fin d → G.O) (i : Fin d) :
    ‖G.ψ (cO i)‖ ≤ ‖∑ l, σ (G.ψ (cO l)) * G.ψ (bas l)‖ := by
  rw [sum_apply_embedding_mul_eq_embedding_sum G w σ hσ hsub bas cO, G.iso, G.iso, coe_sum_boundedSubalgebra]
  exact horth (fun l => (cO l : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (fun l => (G.O_eq _).1 (cO l).2) i

lemma exists_norm_sub_embedding_div_lt (x : G.E) (ε : ℝ) (hε : 0 < ε) : ∃ a b : G.O, G.ψ b ≠ 0 ∧ ‖x - G.ψ a / G.ψ b‖ < ε := by
  obtain ⟨a, b, h⟩ := G.dense x ε hε
  by_cases hb : G.ψ b = 0
  · refine ⟨0, 1, by simp, ?_⟩
    rw [hb, div_zero] at h
    simpa using h
  · exact ⟨a, b, hb, h⟩

include hσ hsub in
lemma norm_coeff_le_norm_sum
    (horth : ∀ c : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, (∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c i)) → ∀ i,
      Desingularization.NonarchimedeanAnalysis.supNorm (c i) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ i', subst (fun m => (w m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (c i') * (bas i' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)))
    (hb1 : ∀ l, ‖G.ψ (bas l)‖ ≤ 1) (c : Fin d → G.E) (i : Fin d) :
    ‖c i‖ ≤ ‖∑ l, σ (c l) * G.ψ (bas l)‖ := by
  classical
  set S := ∑ l, σ (c l) * G.ψ (bas l) with hS
  by_contra hlt
  rw [not_le] at hlt
  set ε := (‖S‖ + ‖c i‖) / 2 with hε
  have hε0 : 0 < ε := by have := norm_nonneg S; rw [hε]; linarith
  choose an bd hbd happ using fun l => exists_norm_sub_embedding_div_lt G (c l) ε hε0
  set c' : Fin d → G.E := fun l => G.ψ (an l) / G.ψ (bd l) with hc'
  have hfrac : ‖c' i‖ ≤ ‖∑ l, σ (c' l) * G.ψ (bas l)‖ := by
    set t := ∏ l, G.ψ (bd l) with ht
    have ht0 : t ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => hbd l
    let cO : Fin d → G.O := fun l => an l * ∏ m ∈ Finset.univ.erase l, bd m
    have hcO : ∀ l, G.ψ (cO l) = t * c' l := by
      intro l
      simp only [cO, c', t, map_mul, map_prod]
      rw [← Finset.mul_prod_erase Finset.univ (fun m => G.ψ (bd m)) (Finset.mem_univ l)]
      field_simp [hbd l]
    have h2 : ∑ l, σ (t * c' l) * G.ψ (bas l) = σ t * ∑ l, σ (c' l) * G.ψ (bas l) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_mul, mul_assoc]
    have h := norm_embedding_coeff_le_norm_sum G w σ hσ hsub bas horth cO i
    simp only [hcO] at h
    rw [h2, norm_mul, norm_mul, hσ.1 t] at h
    exact le_of_mul_le_mul_left h (norm_pos_iff.2 ht0)
  have hdiff : ‖∑ l, σ (c' l) * G.ψ (bas l) - S‖ ≤ ε := by
    rw [hS, ← Finset.sum_sub_distrib]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hε0.le fun l _ => ?_
    rw [← sub_mul, ← map_sub, norm_mul, hσ.1]
    have h1 : ‖c' l - c l‖ ≤ ε := by rw [norm_sub_rev]; exact (happ l).le
    calc ‖c' l - c l‖ * ‖G.ψ (bas l)‖ ≤ ε * 1 := mul_le_mul h1 (hb1 l) (norm_nonneg _) hε0.le
      _ = ε := mul_one ε
  have h3 : ‖∑ l, σ (c' l) * G.ψ (bas l)‖ ≤ max ‖S‖ ε := by
    have e : S + (∑ l, σ (c' l) * G.ψ (bas l) - S) = ∑ l, σ (c' l) * G.ψ (bas l) := by abel
    have := IsUltrametricDist.norm_add_le_max S (∑ l, σ (c' l) * G.ψ (bas l) - S)
    rw [e] at this
    exact this.trans (max_le_max le_rfl hdiff)
  have h4 : ‖c i‖ ≤ max ‖c' i‖ ε := by
    have e : c' i + (c i - c' i) = c i := by abel
    have := IsUltrametricDist.norm_add_le_max (c' i) (c i - c' i)
    rw [e] at this
    exact this.trans (max_le_max le_rfl (happ i).le)
  have h5 : ‖c i‖ ≤ max ‖S‖ ε := h4.trans (max_le (hfrac.trans h3) (le_max_right _ _))
  have h6 : max ‖S‖ ε < ‖c i‖ := max_lt hlt (by rw [hε]; linarith)
  linarith

include hσ hsub in
lemma inBasisSpan_of_spanning
    (hspan : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → ∃ c : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, (∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c i)) ∧
      f = ∑ i, subst (fun m => (w m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (c i) * (bas i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
    (horth : ∀ c : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, (∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c i)) → ∀ i,
      Desingularization.NonarchimedeanAnalysis.supNorm (c i) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ i', subst (fun m => (w m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (c i') * (bas i' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)))
    (hb1 : ∀ l, ‖G.ψ (bas l)‖ ≤ 1) (x : G.E) : InBasisSpan σ (fun i => G.ψ (bas i)) x := by
  refine inBasisSpan_of_approx σ _ hσ.1 (fun c i => norm_coeff_le_norm_sum G w σ hσ hsub bas horth hb1 c i) x fun ε hε => ?_
  obtain ⟨a, b, hb, h⟩ := exists_norm_sub_embedding_div_lt G x ε hε
  refine ⟨_, ?_, h⟩
  have hbb : ∀ i l, InBasisSpan σ (fun i => G.ψ (bas i)) (G.ψ (bas i) * G.ψ (bas l)) := fun i l => by
    rw [← map_mul]
    exact inBasisSpan_embedding G w σ hσ hsub bas hspan _
  have h1 : InBasisSpan σ (fun i => G.ψ (bas i)) 1 := by
    rw [← map_one G.ψ]
    exact inBasisSpan_embedding G w σ hσ hsub bas hspan 1
  rw [div_eq_mul_inv]
  exact inBasisSpan_mul σ _ hbb (inBasisSpan_embedding G w σ hσ hsub bas hspan a)
    (inBasisSpan_inv σ _ h1 hbb (inBasisSpan_embedding G w σ hσ hsub bas hspan b))

end

end Desingularization.LogResolution.DeckTransformations.VerticalExpansion

end BoundedSubstitution

section VerticalExpansion

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.DeckTransformations.VerticalExpansion
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {p n j : ℕ} {P H : Type u} [NormedField P] [NormedField H] (hj : j ≤ n) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P)
  (Gn : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p n P) (f' : G.E →+* H)

noncomputable def fiberCoeffInBoundedSubalgebra (F : Gn.O) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) : G.O :=
  ⟨fiberCoeff hj (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) I, (G.O_eq _).2 (hasBoundedCoeffs_fiberCoeff hj ((Gn.O_eq _).1 F.2) I)⟩

noncomputable def verticalExpansion (F : Gn.O) : MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) H := fun I => f' (G.ψ (fiberCoeffInBoundedSubalgebra hj G Gn F I))

lemma coeff_verticalExpansion (F : Gn.O) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) : coeff I (verticalExpansion hj G Gn f' F) = f' (G.ψ (fiberCoeffInBoundedSubalgebra hj G Gn F I)) :=
  rfl

lemma norm_coeff_verticalExpansion (hf' : ∀ x, ‖f' x‖ = ‖x‖) (F : Gn.O) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) :
    ‖coeff I (verticalExpansion hj G Gn f' F)‖ = Desingularization.NonarchimedeanAnalysis.supNorm (fiberCoeff hj (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) I) := by
  rw [coeff_verticalExpansion, hf', G.iso]; rfl

lemma hasBoundedCoeffs_verticalExpansion (hf' : ∀ x, ‖f' x‖ = ‖x‖) (F : Gn.O) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (verticalExpansion hj G Gn f' F) :=
  ⟨Desingularization.NonarchimedeanAnalysis.supNorm (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P), fun I => by
    rw [norm_coeff_verticalExpansion hj G Gn f' hf']; exact supNorm_fiberCoeff_le hj ((Gn.O_eq _).1 F.2) I⟩

lemma supNorm_verticalExpansion (hf' : ∀ x, ‖f' x‖ = ‖x‖) (F : Gn.O) : Desingularization.NonarchimedeanAnalysis.supNorm (verticalExpansion hj G Gn f' F) = Desingularization.NonarchimedeanAnalysis.supNorm (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) := by
  rw [supNorm_eq_iSup_supNorm_fiberCoeff hj ((Gn.O_eq _).1 F.2)]
  show (⨆ I, ‖coeff I (verticalExpansion hj G Gn f' F)‖) = _
  simp_rw [norm_coeff_verticalExpansion hj G Gn f' hf']

lemma fiberCoeffBounded_add (F F' : Gn.O) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) : fiberCoeffInBoundedSubalgebra hj G Gn (F + F') I = fiberCoeffInBoundedSubalgebra hj G Gn F I + fiberCoeffInBoundedSubalgebra hj G Gn F' I :=
  Subtype.ext (fiberCoeff_add hj _ _ I)

lemma fiberCoeffBounded_mul (F F' : Gn.O) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) : fiberCoeffInBoundedSubalgebra hj G Gn (F * F') I =
    ∑ q ∈ Finset.HasAntidiagonal.antidiagonal I, fiberCoeffInBoundedSubalgebra hj G Gn F q.1 * fiberCoeffInBoundedSubalgebra hj G Gn F' q.2 := by
  apply Subtype.ext
  show fiberCoeff hj ((F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) * (F' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P)) I = _
  rw [fiberCoeff_mul]; push_cast; rfl

lemma fiberCoeffBounded_one (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) : fiberCoeffInBoundedSubalgebra hj G Gn 1 I = if I = 0 then 1 else 0 := by
  apply Subtype.ext
  show fiberCoeff hj (1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) I = _
  rw [fiberCoeff_one]; split_ifs <;> rfl

lemma fiberCoeffBounded_zero (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) : fiberCoeffInBoundedSubalgebra hj G Gn 0 I = 0 :=
  Subtype.ext (fiberCoeff_zero hj I)

noncomputable def verticalExpansionHom (hf' : ∀ x, ‖f' x‖ = ‖x‖) (O2 : Subring (MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) H))
    (hO2 : ∀ f, f ∈ O2 ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Gn.O →+* O2 where
  toFun F := ⟨verticalExpansion hj G Gn f' F, (hO2 _).2 (hasBoundedCoeffs_verticalExpansion hj G Gn f' hf' F)⟩
  map_one' := by
    apply Subtype.ext
    refine MvPowerSeries.ext fun I => ?_
    show f' (G.ψ (fiberCoeffInBoundedSubalgebra hj G Gn 1 I)) = coeff I (1 : MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) H)
    rw [fiberCoeffBounded_one, coeff_one]; split_ifs <;> simp
  map_mul' F F' := by
    apply Subtype.ext
    refine MvPowerSeries.ext fun I => ?_
    show f' (G.ψ (fiberCoeffInBoundedSubalgebra hj G Gn (F * F') I)) = coeff I (verticalExpansion hj G Gn f' F * verticalExpansion hj G Gn f' F')
    rw [fiberCoeffBounded_mul, coeff_mul, map_sum, map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_mul, map_mul]; rfl
  map_zero' := by
    apply Subtype.ext
    refine MvPowerSeries.ext fun I => ?_
    show f' (G.ψ (fiberCoeffInBoundedSubalgebra hj G Gn 0 I)) = coeff I (0 : MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) H)
    rw [fiberCoeffBounded_zero]; simp
  map_add' F F' := by
    apply Subtype.ext
    refine MvPowerSeries.ext fun I => ?_
    show f' (G.ψ (fiberCoeffInBoundedSubalgebra hj G Gn (F + F') I)) = coeff I (verticalExpansion hj G Gn f' F + verticalExpansion hj G Gn f' F')
    rw [fiberCoeffBounded_add, map_add, map_add, map_add]; rfl

lemma coe_verticalExpansionHom (hf' : ∀ x, ‖f' x‖ = ‖x‖) (O2 : Subring (MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) H))
    (hO2 : ∀ f, f ∈ O2 ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (F : Gn.O) :
    ((verticalExpansionHom hj G Gn f' hf' O2 hO2 F : O2) : MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) H) = verticalExpansion hj G Gn f' F := rfl

lemma verticalExpansion_eq_C_of_eq_baseToAll (F : Gn.O) (g : G.O) (h : (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) = baseToAll hj (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) :
    verticalExpansion hj G Gn f' F = C (f' (G.ψ g)) := by
  refine MvPowerSeries.ext fun I => ?_
  rw [coeff_verticalExpansion, coeff_C]
  have key : fiberCoeffInBoundedSubalgebra hj G Gn F I = if I = 0 then g else 0 := by
    apply Subtype.ext
    show fiberCoeff hj (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) I = _
    rw [h, fiberCoeff_baseToAll]; split_ifs <;> rfl
  rw [key]; split_ifs <;> simp

lemma verticalExpansion_eq_X_of_eq_X (F : Gn.O) (v : Desingularization.NonarchimedeanAnalysis.FrameIndex n j) (h : (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) = X v.1) :
    verticalExpansion hj G Gn f' F = X v := by
  refine MvPowerSeries.ext fun I => ?_
  rw [coeff_verticalExpansion, coeff_X]
  have key : fiberCoeffInBoundedSubalgebra hj G Gn F I = if I = Finsupp.single v 1 then 1 else 0 := by
    apply Subtype.ext
    show fiberCoeff hj (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) I = _
    rw [h, fiberCoeff_X_vertical]; split_ifs <;> rfl
  rw [key]; split_ifs <;> simp

end

end Desingularization.LogResolution.DeckTransformations.VerticalExpansion

end VerticalExpansion

section SeriesEmbeddingCompletion

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.DeckTransformations.VerticalExpansion
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {p n j : ℕ} {P : Type u} [NormedField P] (hj : j ≤ n) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P) (Gn : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p n P)
  {N H H2 Q : Type u} [NormedField N] [NormedField H] [NormedField H2] [NormedField Q]
  (f' : G.E →+* H) (hf' : ∀ x, ‖f' x‖ = ‖x‖)
  (O2 : Subring (MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) H)) (hO2 : ∀ f, f ∈ O2 ↔ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (ζ : O2 →+* H2)
  (χ : H2 →+* Q)

noncomputable def constBounded : H →+* O2 :=
  (C : H →+* MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) H).codRestrict O2 (fun c => (hO2 _).2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C c))

noncomputable def constCompletion : H →+* H2 := ζ.comp (constBounded O2 hO2)

noncomputable def seriesEmbeddingCompletion : Gn.O →+* H2 := ζ.comp (verticalExpansionHom hj G Gn f' hf' O2 hO2)

lemma coe_constBounded (c : H) : ((constBounded O2 hO2 c : O2) : MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) H) = C c := rfl

lemma seriesEmbeddingCompletion_of_eq_baseToAll (F : Gn.O) (g : G.O) (h : (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) = baseToAll hj (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) :
    seriesEmbeddingCompletion hj G Gn f' hf' O2 hO2 ζ F = constCompletion O2 hO2 ζ (f' (G.ψ g)) := by
  simp only [seriesEmbeddingCompletion, constCompletion, RingHom.comp_apply]
  congr 1
  apply Subtype.ext
  exact verticalExpansion_eq_C_of_eq_baseToAll hj G Gn f' F g h

lemma norm_seriesEmbeddingCompletion (hζ : ∀ f : O2, ‖ζ f‖ = Desingularization.NonarchimedeanAnalysis.supNorm (f : MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) H)) (F : Gn.O) :
    ‖seriesEmbeddingCompletion hj G Gn f' hf' O2 hO2 ζ F‖ = Desingularization.NonarchimedeanAnalysis.supNorm (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) := by
  simp only [seriesEmbeddingCompletion, RingHom.comp_apply]
  rw [hζ, coe_verticalExpansionHom, supNorm_verticalExpansion hj G Gn f' hf']

lemma norm_constCompletion (hζ : ∀ f : O2, ‖ζ f‖ = Desingularization.NonarchimedeanAnalysis.supNorm (f : MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) H)) (c : H) :
    ‖constCompletion O2 hO2 ζ c‖ = ‖c‖ := by
  simp only [constCompletion, RingHom.comp_apply]
  rw [hζ, coe_constBounded, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_C]

variable (f : G.E →+* N) (σ' : N →+* H) (σ : G.E →+* G.E) (hcomm : f'.comp σ = σ'.comp f)
  (wO : Fin j → G.O) (hσ : FiberSystems.IsTowerFieldMap G wO σ)
  (hsub : ∀ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g → Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst (fun m => (wO m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))

include hσ hcomm hsub in
lemma seriesEmbeddingCompletion_of_eq_baseToAll_subst (F : Gn.O) (g : G.O)
    (h : (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) = baseToAll hj (subst (fun m => (wO m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) :
    seriesEmbeddingCompletion hj G Gn f' hf' O2 hO2 ζ F = constCompletion O2 hO2 ζ (σ' (f (G.ψ g))) := by
  rw [seriesEmbeddingCompletion_of_eq_baseToAll hj G Gn f' hf' O2 hO2 ζ F (substBounded G wO hsub g) h, ← apply_embedding_eq_embedding_substBounded G wO σ hσ hsub g,
    ← RingHom.comp_apply f' σ, hcomm, RingHom.comp_apply]

include hσ hcomm hsub in
lemma mem_fieldRange_of_eq_baseToAll_subst (F : Gn.O) (g : G.O)
    (h : (F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) = baseToAll hj (subst (fun m => (wO m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) :
    χ (seriesEmbeddingCompletion hj G Gn f' hf' O2 hO2 ζ F) ∈ (χ.comp ((constCompletion O2 hO2 ζ).comp σ')).fieldRange := by
  rw [seriesEmbeddingCompletion_of_eq_baseToAll_subst hj G Gn f' hf' O2 hO2 ζ f σ' σ hcomm wO hσ hsub F g h]
  exact ⟨f (G.ψ g), rfl⟩

include hσ hcomm hsub in
lemma exists_baseToAll_norm_sub_div_lt [IsUltrametricDist N] (hχ : ∀ x, ‖χ x‖ = ‖x‖)
    (hζ : ∀ f : O2, ‖ζ f‖ = Desingularization.NonarchimedeanAnalysis.supNorm (f : MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) H)) (hσ'i : ∀ x, ‖σ' x‖ = ‖x‖)
    (hfi : ∀ x, ‖f x‖ = ‖x‖) (himm : ∀ x : N, x ≠ 0 → ∃ c, ‖x - f c‖ < ‖x‖)
    (x : Q) (hx : x ∈ (χ.comp ((constCompletion O2 hO2 ζ).comp σ')).fieldRange) (hx0 : x ≠ 0) :
    ∃ (a b : Gn.O) (g g' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g ∧ Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g' ∧
      (a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) = baseToAll hj (subst (fun m => (wO m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ∧
      (b : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) = baseToAll hj (subst (fun m => (wO m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) g' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ∧
      ‖x - χ (seriesEmbeddingCompletion hj G Gn f' hf' O2 hO2 ζ a) / χ (seriesEmbeddingCompletion hj G Gn f' hf' O2 hO2 ζ b)‖ < ‖x‖ := by
  obtain ⟨y, rfl⟩ := hx
  set Φ := χ.comp ((constCompletion O2 hO2 ζ).comp σ') with hΦdef
  have hΦ : ∀ y, ‖Φ y‖ = ‖y‖ := fun y => by
    simp only [Φ, RingHom.comp_apply]; rw [hχ, norm_constCompletion O2 hO2 ζ hζ, hσ'i]
  have hy0 : y ≠ 0 := by rintro rfl; exact hx0 (map_zero _)
  obtain ⟨c, hc⟩ := himm y hy0
  have hδ : 0 < ‖y‖ - ‖y - f c‖ := by linarith
  obtain ⟨a, b, hb, hab⟩ := exists_norm_sub_embedding_div_lt G c _ hδ
  have ha' := (G.O_eq _).1 a.2
  have hb' := (G.O_eq _).1 b.2
  let A : Gn.O := ⟨baseToAll hj (subst (fun m => (wO m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P),
    (Gn.O_eq _).2 (Desingularization.LogResolution.AnalyticFrames.BlockHomogeneity.hasBoundedCoeffs_baseToAll hj (hsub _ ha'))⟩
  let B : Gn.O := ⟨baseToAll hj (subst (fun m => (wO m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (b : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P),
    (Gn.O_eq _).2 (Desingularization.LogResolution.AnalyticFrames.BlockHomogeneity.hasBoundedCoeffs_baseToAll hj (hsub _ hb'))⟩
  refine ⟨A, B, a, b, ha', hb', rfl, rfl, ?_⟩
  rw [seriesEmbeddingCompletion_of_eq_baseToAll_subst hj G Gn f' hf' O2 hO2 ζ f σ' σ hcomm wO hσ hsub A a rfl,
    seriesEmbeddingCompletion_of_eq_baseToAll_subst hj G Gn f' hf' O2 hO2 ζ f σ' σ hcomm wO hσ hsub B b rfl]
  have e1 : χ (constCompletion O2 hO2 ζ (σ' (f (G.ψ a)))) / χ (constCompletion O2 hO2 ζ (σ' (f (G.ψ b)))) =
      Φ (f (G.ψ a / G.ψ b)) := by
    simp only [Φ, RingHom.comp_apply, map_div₀]
  have e2 : Φ y - Φ (f (G.ψ a / G.ψ b)) = Φ (y - f (G.ψ a / G.ψ b)) := (map_sub _ _ _).symm
  rw [e1, e2, hΦ, hΦ]
  have e3 : y - f (G.ψ a / G.ψ b) = (y - f c) + f (c - G.ψ a / G.ψ b) := by rw [map_sub]; abel
  rw [e3]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hc ?_)
  rw [hfi]; linarith [norm_nonneg (y - f c)]

lemma hasSubst_of_constantCoeff_eq_zero (hw0 : ∀ m, constantCoeff (wO m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0) :
    HasSubst (fun m => (wO m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) := hasSubst_of_constantCoeff_zero hw0

lemma subst_coordinate (hw0 : ∀ m, constantCoeff (wO m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0) (i : Fin j) :
    subst (fun m => (wO m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (G.u i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = (wO i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  rw [G.u_eq, subst_X (hasSubst_of_constantCoeff_eq_zero G wO hw0)]

lemma baseToAll_X (i : Fin j) : baseToAll hj (X i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = X (Fin.castLE hj i) := by
  unfold baseToAll; rw [subst_X (Desingularization.LogResolution.AnalyticFrames.BlockHomogeneity.hasSubst_X_castLE hj)]

lemma coe_algebraMap_boundedSubalgebra {m : ℕ} (G' : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p m P) (c : P) : ((algebraMap P G'.O c : G'.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) = C c := rfl

lemma baseToAll_C (c : P) : baseToAll hj (C c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = C c := by unfold baseToAll; rw [subst_C]

lemma hasBoundedCoeffs_of_baseToAll {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (baseToAll hj g)) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g := by
  obtain ⟨C', hC⟩ := h
  exact ⟨C', fun d => by rw [← Desingularization.LogResolution.AnalyticFrames.BlockHomogeneity.coeff_mapDomain_castLE_baseToAll hj g d]; exact hC _⟩

end

end Desingularization.LogResolution.DeckTransformations.VerticalExpansion

end SeriesEmbeddingCompletion
