module

public import Desingularization.CompleteValuedFields.IsometricAlgClosedExtension

@[expose] public section

section UltrametricFunctionalExtension

open scoped NNReal

namespace Desingularization.NonarchimedeanAnalysis.Amalgamation

section
variable {K : Type*} [NormedField K] [CompleteSpace K] {E : Type*} [NormedAddCommGroup E]
  [Module K E]

theorem exists_pos_le_norm_sub_of_not_mem_span (hsm : ∀ (c : K) (x : E), ‖c • x‖ = ‖c‖ * ‖x‖) (s : Finset E) :
    ∀ x : E, x ∉ Submodule.span K (s : Set E) →
      ∃ δ > 0, ∀ u ∈ Submodule.span K (s : Set E), δ ≤ ‖x - u‖ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro x hx
    simp only [Finset.coe_empty, Submodule.span_empty, Submodule.mem_bot] at hx ⊢
    refine ⟨‖x‖, norm_pos_iff.2 hx, fun u hu => by rw [hu, sub_zero]⟩
  | insert y s hys ih =>
    intro x hx
    rw [Finset.coe_insert] at hx ⊢
    by_cases hy : y ∈ Submodule.span K (s : Set E)
    · rw [Submodule.span_insert_eq_span hy] at hx ⊢
      exact ih x hx
    obtain ⟨δy, hδy, hy'⟩ := ih y hy
    by_contra hno
    push Not at hno
    have hch : ∀ n : ℕ, ∃ c : K, ∃ w ∈ Submodule.span K (s : Set E),
        ‖x - (c • y + w)‖ < 1 / ((n : ℝ) + 1) := by
      intro n
      obtain ⟨u, hu, hlt⟩ := hno (1 / ((n : ℝ) + 1)) (by positivity)
      rw [Submodule.span_insert, Submodule.mem_sup] at hu
      obtain ⟨z, hz, w, hw, rfl⟩ := hu
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
      exact ⟨c, w, hw, hlt⟩
    choose c w hw hcw using hch
    have hlow : ∀ (d : K) (w' : E), w' ∈ Submodule.span K (s : Set E) → ‖d‖ * δy ≤ ‖d • y + w'‖ := by
      intro d w' hw'
      by_cases hd : d = 0
      · simp [hd]
      have : d • y + w' = d • (y - (-(d⁻¹ • w'))) := by
        rw [smul_sub, smul_neg, smul_smul, mul_inv_cancel₀ hd, one_smul, sub_neg_eq_add]
      rw [this, hsm]
      exact mul_le_mul_of_nonneg_left
        (hy' _ (Submodule.neg_mem _ (Submodule.smul_mem _ _ hw'))) (norm_nonneg _)
    have hcc : ∀ n m : ℕ, ‖c n - c m‖ * δy ≤ 1 / ((n : ℝ) + 1) + 1 / ((m : ℝ) + 1) := by
      intro n m
      refine (hlow (c n - c m) (w n - w m) (Submodule.sub_mem _ (hw n) (hw m))).trans ?_
      have : (c n - c m) • y + (w n - w m) = (x - (c m • y + w m)) - (x - (c n • y + w n)) := by
        rw [sub_smul]; abel
      rw [this]
      refine (norm_sub_le _ _).trans ?_
      linarith [hcw n, hcw m]
    have hcauchy : CauchySeq c := by
      rw [Metric.cauchySeq_iff']
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (2 / (ε * δy))
      refine ⟨N, fun n hn => ?_⟩
      rw [dist_eq_norm]
      have h1 := hcc n N
      have hn' : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
      have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have h2 : 2 / ((N : ℝ) + 1) < ε * δy := by
        rw [div_lt_iff₀ hNpos]
        have := (div_lt_iff₀ (mul_pos hε hδy)).1 hN
        nlinarith
      have h3 : ‖c n - c N‖ * δy < ε * δy := by
        calc ‖c n - c N‖ * δy ≤ 1 / ((n : ℝ) + 1) + 1 / ((N : ℝ) + 1) := h1
          _ ≤ 2 / ((N : ℝ) + 1) := by
              rw [show (2 : ℝ) / ((N : ℝ) + 1) = 1 / ((N : ℝ) + 1) + 1 / ((N : ℝ) + 1) by ring]
              linarith
          _ < ε * δy := h2
      exact lt_of_mul_lt_mul_right h3 hδy.le
    obtain ⟨c₀, hc₀⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hx0 : x - c₀ • y ∉ Submodule.span K (s : Set E) := by
      intro hmem
      apply hx
      rw [Submodule.span_insert, Submodule.mem_sup]
      exact ⟨c₀ • y, Submodule.mem_span_singleton.2 ⟨c₀, rfl⟩, x - c₀ • y, hmem, by abel⟩
    obtain ⟨δ₀, hδ₀, h₀⟩ := ih (x - c₀ • y) hx0
    have hev : ∀ᶠ n in Filter.atTop, ‖c n - c₀‖ * ‖y‖ < δ₀ / 2 := by
      have ht : Filter.Tendsto (fun n => ‖c n - c₀‖ * ‖y‖) Filter.atTop (nhds (0 * ‖y‖)) :=
        (tendsto_iff_norm_sub_tendsto_zero.1 hc₀).mul_const _
      rw [zero_mul] at ht
      exact ht.eventually (gt_mem_nhds (half_pos hδ₀))
    obtain ⟨n₁, hn₁⟩ := Filter.eventually_atTop.1 hev
    obtain ⟨n₂, hn₂⟩ := exists_nat_gt (2 / δ₀)
    set n := max n₁ n₂
    have hA := hn₁ n (le_max_left _ _)
    have hB : 1 / ((n : ℝ) + 1) < δ₀ / 2 := by
      rw [div_lt_iff₀ (by positivity)]
      have : (n₂ : ℝ) ≤ n := by exact_mod_cast le_max_right n₁ n₂
      have := (div_lt_iff₀ hδ₀).1 hn₂
      nlinarith
    have hC := h₀ (w n) (hw n)
    have : x - c₀ • y - w n = (x - (c n • y + w n)) + (c n - c₀) • y := by rw [sub_smul]; abel
    rw [this] at hC
    have := (norm_add_le _ _).trans_lt (add_lt_add (hcw n) (by rw [hsm]; exact hA))
    linarith [hC, this, hB]

end

section
variable {K : Type*} [NormedField K] [CompleteSpace K] {E : Type*} [NormedAddCommGroup E]
  [IsUltrametricDist E] [Module K E]

theorem exists_linearPMap_span_insert_eq_one_norm_le (hsm : ∀ (c : K) (x : E), ‖c • x‖ = ‖c‖ * ‖x‖) (e : E) (he : ‖e‖ = 1)
    (s : Finset E) : ∀ C : ℝ, 1 < C → ∃ f : E →ₗ.[K] K,
      f.domain = Submodule.span K (insert e (s : Set E)) ∧ (∀ y : f.domain, (y : E) = e → f y = 1) ∧
      ∀ y : f.domain, ‖f y‖ ≤ C * ‖(y : E)‖ := by
  classical
  have he0 : e ≠ 0 := by intro h; rw [h, norm_zero] at he; exact zero_ne_one he
  induction s using Finset.induction_on with
  | empty =>
    intro C hC
    have H : ∀ c : K, c • e = 0 → (RingHom.id K) c • (1 : K) = 0 := fun c hc => by
      rcases smul_eq_zero.1 hc with h | h
      · rw [h, map_zero, zero_smul]
      · exact absurd h he0
    refine ⟨LinearPMap.mkSpanSingleton' e (1 : K) H, ?_, ?_, ?_⟩
    · rw [LinearPMap.domain_mkSpanSingleton]; simp
    all_goals
      intro y
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1
        (show (y : E) ∈ K ∙ e by rw [← LinearPMap.domain_mkSpanSingleton e (1 : K) H]; exact y.2)
      have hy : y = ⟨c • e, hc ▸ y.2⟩ := Subtype.ext hc.symm
      rw [hy, LinearPMap.mkSpanSingleton'_apply, RingHom.id_apply, smul_eq_mul, mul_one]
    · intro h
      have h' : c • e = e := h
      have h2 : (c - 1) • e = 0 := by rw [sub_smul, one_smul, h', sub_self]
      rcases smul_eq_zero.1 h2 with h3 | h3
      · exact sub_eq_zero.1 h3
      · exact absurd h3 he0
    · show ‖c‖ ≤ C * ‖c • e‖
      rw [hsm, he, mul_one]
      exact le_mul_of_one_le_left (norm_nonneg _) hC.le
  | insert x s hxs ih =>
    intro C hC
    set C₀ := (1 + C) / 2 with hC₀
    have hC₀1 : 1 < C₀ := by rw [hC₀]; linarith
    have hC₀C : C₀ < C := by rw [hC₀]; linarith
    have hC₀p : 0 < C₀ := by linarith
    obtain ⟨f, hfd, hf1, hfb⟩ := ih C₀ hC₀1
    have hspan : Submodule.span K (insert e ((insert x s : Finset E) : Set E)) =
        f.domain ⊔ K ∙ x := by
      rw [Finset.coe_insert, Set.insert_comm, Submodule.span_insert, hfd, sup_comm]
    by_cases hx : x ∈ f.domain
    · refine ⟨f, ?_, hf1, fun y => (hfb y).trans (by gcongr)⟩
      rw [hspan, sup_eq_left.2 ((Submodule.span_singleton_le_iff_mem _ _).2 hx)]
    have hx' : x ∉ Submodule.span K (((insert e s : Finset E)) : Set E) := by
      rw [Finset.coe_insert, ← hfd]; exact hx
    obtain ⟨δ, hδ, hδx⟩ := exists_pos_le_norm_sub_of_not_mem_span hsm (insert e s) x hx'
    set R := Set.range fun u : f.domain => ‖x - (u : E)‖ with hR
    have hRne : R.Nonempty := ⟨_, ⟨0, rfl⟩⟩
    have hRbdd : BddBelow R := ⟨0, by rintro _ ⟨u, rfl⟩; exact norm_nonneg _⟩
    set d := sInf R with hd
    have hdδ : δ ≤ d := le_csInf hRne (by
      rintro _ ⟨u, rfl⟩; exact hδx u (by rw [Finset.coe_insert, ← hfd]; exact u.2))
    have hdpos : 0 < d := lt_of_lt_of_le hδ hdδ
    have hlt : d < d * (C / C₀) := by
      have : 1 < C / C₀ := (one_lt_div hC₀p).2 hC₀C
      nlinarith
    obtain ⟨_, ⟨u₀, rfl⟩, hu₀⟩ := exists_lt_of_csInf_lt hRne hlt
    have hdle : ∀ u : f.domain, d ≤ ‖x - (u : E)‖ := fun u => csInf_le hRbdd ⟨u, rfl⟩
    refine ⟨f.supSpanSingleton x (f u₀) hx, ?_, ?_, ?_⟩
    · rw [LinearPMap.domain_supSpanSingleton, hspan]
    · intro y hy
      have he' : e ∈ f.domain := by rw [hfd]; exact Submodule.subset_span (Set.mem_insert _ _)
      have : y = ⟨e, Submodule.mem_sup_left he'⟩ := Subtype.ext hy
      rw [this, LinearPMap.supSpanSingleton_apply_mk_of_mem _ _ hx he']
      exact hf1 ⟨e, he'⟩ rfl
    · intro y
      obtain ⟨u, hu, z, hz, hyz⟩ := Submodule.mem_sup.1
        (show (y : E) ∈ f.domain ⊔ K ∙ x by
          rw [← LinearPMap.domain_supSpanSingleton f x (f u₀) hx]; exact y.2)
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
      have hy : y = ⟨u + c • x, hyz ▸ y.2⟩ := Subtype.ext hyz.symm
      rw [hy, LinearPMap.supSpanSingleton_apply_mk _ _ _ hx _ hu, RingHom.id_apply]
      have hsum : f ⟨u, hu⟩ + c • f u₀ = f (⟨u, hu⟩ + c • u₀) := by
        rw [LinearPMap.map_add, LinearPMap.map_smul]
      rw [hsum]
      refine (hfb _).trans ?_
      simp only [Submodule.coe_add, Submodule.coe_smul]
      by_cases hc : c = 0
      · simp only [hc, zero_smul, add_zero]
        exact mul_le_mul_of_nonneg_right hC₀C.le (norm_nonneg _)
      set Y := u + c • x with hY
      have h1 : ‖c • (x - (u₀ : E))‖ ≤ ‖Y‖ * (C / C₀) := by
        have hm : -(c⁻¹ • u) ∈ f.domain := Submodule.neg_mem _ (Submodule.smul_mem _ _ hu)
        have h2 := hdle ⟨_, hm⟩
        have hYe : Y = c • (x - (-(c⁻¹ • u))) := by
          rw [hY, sub_neg_eq_add, smul_add, smul_smul, mul_inv_cancel₀ hc, one_smul, add_comm]
        rw [hsm, hYe, hsm]
        have hcn : 0 ≤ ‖c‖ := norm_nonneg c
        have hCC : 0 ≤ C / C₀ := by positivity
        calc ‖c‖ * ‖x - (u₀ : E)‖ ≤ ‖c‖ * (d * (C / C₀)) := by gcongr
          _ ≤ ‖c‖ * (‖x - -(c⁻¹ • u)‖ * (C / C₀)) := by gcongr
          _ = ‖c‖ * ‖x - -(c⁻¹ • u)‖ * (C / C₀) := by ring
      have hsplit : u + c • (u₀ : E) = Y - c • (x - (u₀ : E)) := by rw [hY, smul_sub]; abel
      rw [hsplit]
      have hmax := IsUltrametricDist.norm_add_le_max Y (-(c • (x - (u₀ : E))))
      rw [← sub_eq_add_neg, norm_neg] at hmax
      have hCC1 : 1 ≤ C / C₀ := ((one_lt_div hC₀p).2 hC₀C).le
      have h3 : ‖Y - c • (x - (u₀ : E))‖ ≤ ‖Y‖ * (C / C₀) :=
        hmax.trans (max_le (le_mul_of_one_le_right (norm_nonneg _) hCC1) h1)
      calc C₀ * ‖Y - c • (x - (u₀ : E))‖ ≤ C₀ * (‖Y‖ * (C / C₀)) := by gcongr
        _ = C * ‖Y‖ := by field_simp

theorem exists_linearMap_eq_one_norm_le (hsm : ∀ (c : K) (x : E), ‖c • x‖ = ‖c‖ * ‖x‖) (e : E) (he : ‖e‖ = 1)
    {ι : Type*} [Fintype ι] (a : ι → E) (C : ℝ) (hC : 1 < C) :
    ∃ φ : E →ₗ[K] K, φ e = 1 ∧ ∀ i, ‖φ (a i)‖ ≤ C * ‖a i‖ := by
  classical
  obtain ⟨f, hfd, hf1, hfb⟩ := exists_linearPMap_span_insert_eq_one_norm_le hsm e he (Finset.univ.image a) C hC
  obtain ⟨g, hg⟩ := LinearMap.exists_extend f.toFun
  have hmem : ∀ y (hy : y ∈ f.domain), g y = f ⟨y, hy⟩ := fun y hy => by
    have := LinearMap.congr_fun hg ⟨y, hy⟩
    simpa using this
  refine ⟨g, ?_, fun i => ?_⟩
  · rw [hmem e (hfd ▸ Submodule.subset_span (Set.mem_insert _ _))]
    exact hf1 _ rfl
  · have hi : a i ∈ Submodule.span K (insert e ((Finset.univ.image a : Finset E) : Set E)) :=
      Submodule.subset_span (Set.mem_insert_of_mem _ (by simp))
    rw [hmem _ (hfd ▸ hi)]
    exact hfb _

end

end Desingularization.NonarchimedeanAnalysis.Amalgamation

end UltrametricFunctionalExtension

section TensorSeminorm

open scoped NNReal TensorProduct

universe u
namespace Desingularization.NonarchimedeanAnalysis.Amalgamation

section
variable {R A B : Type*} [CommRing R] [NormedField A] [NormedField B] [Algebra R A] [Algebra R B]

def HasBoundedTensorDecomposition (x : A ⊗[R] B) (r : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (a : ι → A) (b : ι → B), x = ∑ i, a i ⊗ₜ[R] b i ∧
    ∀ i, ‖a i‖ * ‖b i‖ ≤ r

noncomputable def tensorSeminorm (x : A ⊗[R] B) : ℝ := sInf {r | 0 ≤ r ∧ HasBoundedTensorDecomposition x r}

theorem hasBoundedTensorDecomposition_tmul (a : A) (b : B) : HasBoundedTensorDecomposition (a ⊗ₜ[R] b) (‖a‖ * ‖b‖) :=
  ⟨Unit, inferInstance, fun _ => a, fun _ => b, by simp, fun _ => le_rfl⟩

theorem hasBoundedTensorDecomposition_zero : HasBoundedTensorDecomposition (0 : A ⊗[R] B) 0 :=
  ⟨Empty, inferInstance, fun _ => 0, fun _ => 0, by simp, fun i => i.elim⟩

theorem hasBoundedTensorDecomposition_add {x y : A ⊗[R] B} {r s : ℝ} (hx : HasBoundedTensorDecomposition x r) (hy : HasBoundedTensorDecomposition y s) : HasBoundedTensorDecomposition (x + y) (max r s) := by
  obtain ⟨ι, _, a, b, rfl, hb⟩ := hx
  obtain ⟨κ, _, a', b', rfl, hb'⟩ := hy
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim a a', Sum.elim b b', by simp [Fintype.sum_sum_type], ?_⟩
  rintro (i | i)
  · exact (hb i).trans (le_max_left _ _)
  · exact (hb' i).trans (le_max_right _ _)

theorem hasBoundedTensorDecomposition_neg {x : A ⊗[R] B} {r : ℝ} (hx : HasBoundedTensorDecomposition x r) : HasBoundedTensorDecomposition (-x) r := by
  obtain ⟨ι, _, a, b, rfl, hb⟩ := hx
  refine ⟨ι, inferInstance, fun i => -a i, b, ?_, fun i => by simpa using hb i⟩
  simp [TensorProduct.neg_tmul, Finset.sum_neg_distrib]

theorem hasBoundedTensorDecomposition_mul {x y : A ⊗[R] B} {r s : ℝ} (hx : HasBoundedTensorDecomposition x r) (hy : HasBoundedTensorDecomposition y s) (hr : 0 ≤ r) :
    HasBoundedTensorDecomposition (x * y) (r * s) := by
  obtain ⟨ι, _, a, b, rfl, hb⟩ := hx
  obtain ⟨κ, _, a', b', rfl, hb'⟩ := hy
  refine ⟨ι × κ, inferInstance, fun p => a p.1 * a' p.2, fun p => b p.1 * b' p.2, ?_, ?_⟩
  · rw [Finset.sum_mul_sum, ← Finset.univ_product_univ, Finset.sum_product]
    simp [Algebra.TensorProduct.tmul_mul_tmul]
  · rintro ⟨i, j⟩
    simp only [norm_mul]
    calc ‖a i‖ * ‖a' j‖ * (‖b i‖ * ‖b' j‖) = (‖a i‖ * ‖b i‖) * (‖a' j‖ * ‖b' j‖) := by ring
      _ ≤ r * s := mul_le_mul (hb i) (hb' j) (by positivity) hr

theorem exists_hasBoundedTensorDecomposition (x : A ⊗[R] B) : ∃ r, 0 ≤ r ∧ HasBoundedTensorDecomposition x r := by
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, le_rfl, hasBoundedTensorDecomposition_zero⟩
  | tmul a b => exact ⟨_, by positivity, hasBoundedTensorDecomposition_tmul a b⟩
  | add x y hx hy =>
    obtain ⟨r, hr, hx⟩ := hx
    obtain ⟨s, hs, hy⟩ := hy
    exact ⟨_, le_max_of_le_left hr, hasBoundedTensorDecomposition_add hx hy⟩

theorem nonempty_hasBoundedTensorDecomposition_set (x : A ⊗[R] B) : {r | 0 ≤ r ∧ HasBoundedTensorDecomposition x r}.Nonempty := exists_hasBoundedTensorDecomposition x

theorem bddBelow_hasBoundedTensorDecomposition_set (x : A ⊗[R] B) : BddBelow {r | 0 ≤ r ∧ HasBoundedTensorDecomposition x r} := ⟨0, fun _ h => h.1⟩

theorem tensorSeminorm_nonneg (x : A ⊗[R] B) : 0 ≤ tensorSeminorm x := le_csInf (nonempty_hasBoundedTensorDecomposition_set x) fun _ h => h.1

theorem tensorSeminorm_le_of_hasBoundedTensorDecomposition {x : A ⊗[R] B} {r : ℝ} (hr : 0 ≤ r) (h : HasBoundedTensorDecomposition x r) : tensorSeminorm x ≤ r :=
  csInf_le (bddBelow_hasBoundedTensorDecomposition_set x) ⟨hr, h⟩

theorem exists_hasBoundedTensorDecomposition_lt_tensorSeminorm_add (x : A ⊗[R] B) {ε : ℝ} (hε : 0 < ε) : ∃ r, 0 ≤ r ∧ HasBoundedTensorDecomposition x r ∧ r < tensorSeminorm x + ε := by
  obtain ⟨r, ⟨hr, hrep⟩, hlt⟩ := exists_lt_of_csInf_lt (nonempty_hasBoundedTensorDecomposition_set x) (lt_add_of_pos_right (tensorSeminorm x) hε)
  exact ⟨r, hr, hrep, hlt⟩

theorem tensorSeminorm_zero : tensorSeminorm (0 : A ⊗[R] B) = 0 :=
  le_antisymm (tensorSeminorm_le_of_hasBoundedTensorDecomposition le_rfl hasBoundedTensorDecomposition_zero) (tensorSeminorm_nonneg _)

theorem tensorSeminorm_tmul_le (a : A) (b : B) : tensorSeminorm (a ⊗ₜ[R] b) ≤ ‖a‖ * ‖b‖ :=
  tensorSeminorm_le_of_hasBoundedTensorDecomposition (by positivity) (hasBoundedTensorDecomposition_tmul a b)

theorem tensorSeminorm_neg (x : A ⊗[R] B) : tensorSeminorm (-x) = tensorSeminorm x := by
  unfold tensorSeminorm
  congr 1
  ext r
  refine ⟨fun ⟨h0, h⟩ => ⟨h0, by simpa using hasBoundedTensorDecomposition_neg h⟩, fun ⟨h0, h⟩ => ⟨h0, hasBoundedTensorDecomposition_neg h⟩⟩

theorem tensorSeminorm_add_le_max (x y : A ⊗[R] B) : tensorSeminorm (x + y) ≤ max (tensorSeminorm x) (tensorSeminorm y) := by
  refine le_of_forall_pos_lt_add fun ε hε => ?_
  obtain ⟨r, hr, hx, hrlt⟩ := exists_hasBoundedTensorDecomposition_lt_tensorSeminorm_add x hε
  obtain ⟨s, hs, hy, hslt⟩ := exists_hasBoundedTensorDecomposition_lt_tensorSeminorm_add y hε
  calc tensorSeminorm (x + y) ≤ max r s := tensorSeminorm_le_of_hasBoundedTensorDecomposition (le_max_of_le_left hr) (hasBoundedTensorDecomposition_add hx hy)
    _ < max (tensorSeminorm x) (tensorSeminorm y) + ε := by
      rw [← max_add_add_right]; exact max_lt_max hrlt hslt

theorem tensorSeminorm_mul_le (x y : A ⊗[R] B) : tensorSeminorm (x * y) ≤ tensorSeminorm x * tensorSeminorm y := by
  have hx0 := tensorSeminorm_nonneg x
  have hy0 := tensorSeminorm_nonneg y
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set ε := min 1 (δ / (tensorSeminorm x + tensorSeminorm y + 1)) with hε
  have hεp : 0 < ε := lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεδ : ε * (tensorSeminorm x + tensorSeminorm y + 1) ≤ δ := by
    have := min_le_right 1 (δ / (tensorSeminorm x + tensorSeminorm y + 1))
    rw [← hε] at this
    calc ε * (tensorSeminorm x + tensorSeminorm y + 1) ≤ δ / (tensorSeminorm x + tensorSeminorm y + 1) * (tensorSeminorm x + tensorSeminorm y + 1) := by
          gcongr
      _ = δ := div_mul_cancel₀ _ (by positivity)
  obtain ⟨r, hr, hxr, hrlt⟩ := exists_hasBoundedTensorDecomposition_lt_tensorSeminorm_add x hεp
  obtain ⟨s, hs, hys, hslt⟩ := exists_hasBoundedTensorDecomposition_lt_tensorSeminorm_add y hεp
  calc tensorSeminorm (x * y) ≤ r * s := tensorSeminorm_le_of_hasBoundedTensorDecomposition (by positivity) (hasBoundedTensorDecomposition_mul hxr hys hr)
    _ ≤ (tensorSeminorm x + ε) * (tensorSeminorm y + ε) := mul_le_mul hrlt.le hslt.le hs (by positivity)
    _ = tensorSeminorm x * tensorSeminorm y + ε * (tensorSeminorm x + tensorSeminorm y + ε) := by ring
    _ ≤ tensorSeminorm x * tensorSeminorm y + δ := by nlinarith

end

theorem tensorSeminorm_one {R A B : Type*} [NormedField R] [CompleteSpace R] [NormedField A] [NormedField B]
    [IsUltrametricDist A] [IsUltrametricDist B] [Algebra R A] [Algebra R B]
    (hA : ∀ c : R, ‖algebraMap R A c‖ = ‖c‖) (hB : ∀ c : R, ‖algebraMap R B c‖ = ‖c‖) :
    tensorSeminorm (1 : A ⊗[R] B) = 1 := by
  refine le_antisymm (tensorSeminorm_le_of_hasBoundedTensorDecomposition zero_le_one ?_) (le_csInf (nonempty_hasBoundedTensorDecomposition_set _) ?_)
  · have := hasBoundedTensorDecomposition_tmul (R := R) (1 : A) (1 : B)
    rwa [norm_one, norm_one, mul_one, ← Algebra.TensorProduct.one_def] at this
  rintro r ⟨hr0, ι, _, a, b, h1, hb⟩
  by_contra hlt
  push Not at hlt
  set C : ℝ := 2 / (1 + r) with hCdef
  have hC : 1 < C := by rw [hCdef, one_lt_div (by linarith)]; linarith
  have hCr : C * r < 1 := by
    rw [hCdef, div_mul_eq_mul_div, div_lt_one (by linarith)]; linarith
  have hsm : ∀ (c : R) (x : A), ‖c • x‖ = ‖c‖ * ‖x‖ := fun c x => by
    rw [Algebra.smul_def, norm_mul, hA]
  have hsmB : ∀ (c : R) (x : B), ‖c • x‖ = ‖c‖ * ‖x‖ := fun c x => by
    rw [Algebra.smul_def, norm_mul, hB]
  obtain ⟨φ, hφ1, hφ⟩ := exists_linearMap_eq_one_norm_le hsm (1 : A) norm_one a C hC
  set Φ : A ⊗[R] B →ₗ[R] B := TensorProduct.lift ((LinearMap.lsmul R B).comp φ) with hΦdef
  have hΦ : ∀ (x : A) (y : B), Φ (x ⊗ₜ y) = φ x • y := fun x y => by
    simp [hΦdef, TensorProduct.lift.tmul]
  have e1 : Φ 1 = 1 := by rw [Algebra.TensorProduct.one_def, hΦ, hφ1, one_smul]
  have e2 : Φ 1 = ∑ i, φ (a i) • b i := by rw [h1, map_sum]; simp only [hΦ]
  have hle : ‖(1 : B)‖ ≤ C * r := by
    rw [← e1, e2]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => ?_
    rw [hsmB]
    calc ‖φ (a i)‖ * ‖b i‖ ≤ C * ‖a i‖ * ‖b i‖ := by gcongr; exact hφ i
      _ = C * (‖a i‖ * ‖b i‖) := by ring
      _ ≤ C * r := by gcongr; exact hb i
  rw [norm_one] at hle
  linarith

end Desingularization.NonarchimedeanAnalysis.Amalgamation

end TensorSeminorm

section BoundedUltrametricSeminorm

open scoped NNReal

namespace Desingularization.NonarchimedeanAnalysis.Amalgamation

section
variable {T : Type*} [CommRing T]

structure IsBoundedUltrametricSeminorm (ν μ : T → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ μ x
  zero : μ 0 = 0
  neg : ∀ x, μ (-x) = μ x
  add : ∀ x y, μ (x + y) ≤ max (μ x) (μ y)
  mul : ∀ x y, μ (x * y) ≤ μ x * μ y
  one : μ 1 = 1
  le : ∀ x, μ x ≤ ν x

theorem le_mul_of_forall_le_add_mul_add {z a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ ε > 0, z ≤ (a + ε) * (b + ε)) : z ≤ a * b := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set ε := min 1 (δ / (a + b + 1)) with hε
  have hεp : 0 < ε := lt_min one_pos (by positivity)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεδ : ε * (a + b + 1) ≤ δ := by
    have := min_le_right 1 (δ / (a + b + 1))
    rw [← hε] at this
    calc ε * (a + b + 1) ≤ δ / (a + b + 1) * (a + b + 1) := by gcongr
      _ = δ := div_mul_cancel₀ _ (by positivity)
  calc z ≤ (a + ε) * (b + ε) := h ε hεp
    _ = a * b + ε * (a + b + ε) := by ring
    _ ≤ a * b + δ := by nlinarith

noncomputable def IsBoundedUltrametricSeminorm.toRingSeminorm {ν μ : T → ℝ} (h : IsBoundedUltrametricSeminorm ν μ) : RingSeminorm T where
  toFun := μ
  map_zero' := h.zero
  add_le' x y := (h.add x y).trans (max_le_add_of_nonneg (h.nonneg x) (h.nonneg y))
  neg' := h.neg
  mul_le' := h.mul

theorem exists_minimal_isBoundedUltrametricSeminorm (ν : T → ℝ) (hν : IsBoundedUltrametricSeminorm ν ν) :
    ∃ μ, IsBoundedUltrametricSeminorm ν μ ∧ ∀ μ', IsBoundedUltrametricSeminorm ν μ' → μ' ≤ μ → μ ≤ μ' := by
  let s : Set (T → ℝ)ᵒᵈ := {μ | IsBoundedUltrametricSeminorm ν (OrderDual.ofDual μ)}
  have hchain : ∀ c ⊆ s, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ s, ∀ z ∈ c, z ≤ ub := by
    intro c hcs hc y hy
    let g : T → ℝ := fun x => sInf ((fun μ : (T → ℝ)ᵒᵈ => OrderDual.ofDual μ x) '' c)
    have hne : ∀ x, ((fun μ : (T → ℝ)ᵒᵈ => OrderDual.ofDual μ x) '' c).Nonempty :=
      fun x => ⟨_, y, hy, rfl⟩
    have hbdd : ∀ x, BddBelow ((fun μ : (T → ℝ)ᵒᵈ => OrderDual.ofDual μ x) '' c) :=
      fun x => ⟨0, by rintro _ ⟨μ, hμ, rfl⟩; exact (hcs hμ).nonneg x⟩
    have hgle : ∀ μ ∈ c, ∀ x, g x ≤ OrderDual.ofDual μ x :=
      fun μ hμ x => csInf_le (hbdd x) ⟨μ, hμ, rfl⟩
    have hgnn : ∀ x, 0 ≤ g x := fun x =>
      le_csInf (hne x) (by rintro _ ⟨μ, hμ, rfl⟩; exact (hcs hμ).nonneg x)
    have hlow : ∀ x, ∀ r, (∀ μ ∈ c, r ≤ OrderDual.ofDual μ x) → r ≤ g x :=
      fun x r h => le_csInf (hne x) (by rintro _ ⟨μ, hμ, rfl⟩; exact h μ hμ)
    have hcommon : ∀ x z, ∀ ε > 0, ∃ μ ∈ c, OrderDual.ofDual μ x < g x + ε ∧
        OrderDual.ofDual μ z < g z + ε := by
      intro x z ε hε
      obtain ⟨_, ⟨μ₁, h₁, rfl⟩, hlt₁⟩ :=
        exists_lt_of_csInf_lt (hne x) (lt_add_of_pos_right (g x) hε)
      obtain ⟨_, ⟨μ₂, h₂, rfl⟩, hlt₂⟩ :=
        exists_lt_of_csInf_lt (hne z) (lt_add_of_pos_right (g z) hε)
      rcases hc.total h₁ h₂ with h12 | h12
      · exact ⟨μ₂, h₂, lt_of_le_of_lt (h12 x) hlt₁, hlt₂⟩
      · exact ⟨μ₁, h₁, hlt₁, lt_of_le_of_lt (h12 z) hlt₂⟩
    have hy' := hcs hy
    have hgood : IsBoundedUltrametricSeminorm ν g := by
      refine ⟨hgnn, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact le_antisymm ((hgle y hy 0).trans hy'.zero.le) (hgnn 0)
      · intro x
        refine le_antisymm (hlow x (g (-x)) fun μ hμ => ?_) (hlow (-x) (g x) fun μ hμ => ?_)
        · exact (hgle μ hμ (-x)).trans ((hcs hμ).neg x).le
        · rw [(hcs hμ).neg x]; exact hgle μ hμ x
      · intro x z
        refine le_of_forall_pos_lt_add fun ε hε => ?_
        obtain ⟨μ, hμ, h1, h2⟩ := hcommon x z ε hε
        calc g (x + z) ≤ OrderDual.ofDual μ (x + z) := hgle μ hμ _
          _ ≤ max (OrderDual.ofDual μ x) (OrderDual.ofDual μ z) := (hcs hμ).add x z
          _ < max (g x) (g z) + ε := by rw [← max_add_add_right]; exact max_lt_max h1 h2
      · intro x z
        refine le_mul_of_forall_le_add_mul_add (hgnn x) (hgnn z) fun ε hε => ?_
        obtain ⟨μ, hμ, h1, h2⟩ := hcommon x z ε hε
        calc g (x * z) ≤ OrderDual.ofDual μ (x * z) := hgle μ hμ _
          _ ≤ OrderDual.ofDual μ x * OrderDual.ofDual μ z := (hcs hμ).mul x z
          _ ≤ (g x + ε) * (g z + ε) :=
            mul_le_mul h1.le h2.le ((hcs hμ).nonneg z) (by linarith [hgnn x])
      · exact le_antisymm ((hgle y hy 1).trans hy'.one.le) (hlow _ _ fun μ hμ => (hcs hμ).one.ge)
      · intro x; exact (hgle y hy x).trans (hy'.le x)
    exact ⟨OrderDual.toDual g, hgood, fun μ hμ x => hgle μ hμ x⟩
  obtain ⟨m, -, hm⟩ := zorn_le_nonempty₀ s hchain (OrderDual.toDual ν) hν
  refine ⟨OrderDual.ofDual m, hm.1, fun μ' hμ' hle => ?_⟩
  exact hm.2 (y := OrderDual.toDual μ') hμ' hle

end

theorem exists_multiplicative_isBoundedUltrametricSeminorm {T : Type*} [CommRing T] (ν : T → ℝ) (hν : IsBoundedUltrametricSeminorm ν ν) :
    ∃ μ, IsBoundedUltrametricSeminorm ν μ ∧ ∀ x y, μ (x * y) = μ x * μ y := by
  obtain ⟨μ, hμ, hmin⟩ := exists_minimal_isBoundedUltrametricSeminorm ν hν
  set f := hμ.toRingSeminorm with hfdef
  have hfμ : ∀ x, f x = μ x := fun x => rfl
  have hf1 : f 1 ≤ 1 := hμ.one.le
  have hna : IsNonarchimedean f := fun x y => hμ.add x y
  have hs : IsBoundedUltrametricSeminorm ν (smoothingFun f) := by
    refine ⟨fun x => apply_nonneg (smoothingSeminorm f hf1 hna) x,
      map_zero (smoothingSeminorm f hf1 hna),
      fun x => map_neg_eq_map (smoothingSeminorm f hf1 hna) x,
      isNonarchimedean_smoothingFun f hf1 hna,
      fun x y => map_mul_le_mul (smoothingSeminorm f hf1 hna) x y,
      ?_, fun x => (smoothingFun_le_self f x).trans (hμ.le x)⟩
    rw [smoothingFun_apply_of_map_mul_eq_mul f hf1 (x := 1) (fun y => by
      rw [one_mul, hfμ, hfμ, hμ.one, one_mul])]
    exact hμ.one
  have hseq : smoothingFun f = μ :=
    funext fun x => le_antisymm (smoothingFun_le_self f x)
      (hmin _ hs (fun x => smoothingFun_le_self f x) x)
  have hpm : IsPowMul f := by
    have := isPowMul_smoothingFun f hf1
    rw [hseq] at this
    exact this
  refine ⟨μ, hμ, fun a x => ?_⟩
  by_cases ha : μ a = 0
  · have h1 := hμ.mul a x
    rw [ha, zero_mul] at h1 ⊢
    exact le_antisymm h1 (hμ.nonneg _)
  have hc : f a ≠ 0 := ha
  have hg : IsBoundedUltrametricSeminorm ν (seminormFromConst' a f) := by
    refine ⟨fun x => apply_nonneg (seminormFromConst hf1 hc hpm) x,
      map_zero (seminormFromConst hf1 hc hpm),
      fun x => map_neg_eq_map (seminormFromConst hf1 hc hpm) x,
      seminormFromConst_isNonarchimedean hf1 hc hpm hna,
      fun x y => map_mul_le_mul (seminormFromConst hf1 hc hpm) x y,
      seminormFromConst_one hf1 hc hpm,
      fun x => (seminormFromConst_le_seminorm hf1 hc hpm x).trans (hμ.le x)⟩
  have hgeq : seminormFromConst' a f = μ :=
    funext fun x => le_antisymm (seminormFromConst_le_seminorm hf1 hc hpm x)
      (hmin _ hg (fun x => seminormFromConst_le_seminorm hf1 hc hpm x) x)
  have := seminormFromConst_const_mul hf1 hc hpm x
  rw [hgeq] at this
  exact this

end Desingularization.NonarchimedeanAnalysis.Amalgamation

end BoundedUltrametricSeminorm
