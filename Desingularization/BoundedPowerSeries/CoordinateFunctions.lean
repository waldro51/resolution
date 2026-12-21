module

public import Desingularization.BoundedPowerSeries.InterFiltrationGenerators
public import Mathlib.Algebra.CharP.Pi
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty

@[expose] public section

section GeneratorPowBasis

open Module Submodule

namespace Desingularization.PolydiscAutomorphisms.FrobeniusFiltration

noncomputable section
variable {E : Type*} {Rg : Type*} [Field E] [CommRing Rg] [Algebra E Rg] (p : ℕ) [Fact p.Prime]
  [CharP Rg p] {N : ℕ} (z : Fin N → Rg) (U : Submodule E Rg) (hUF : ∀ x ∈ U, x ^ p ∈ U)

theorem linearIndependentModOn_mono {ι : Type*} (W : Submodule E Rg) {s t : Finset ι} (hst : s ⊆ t) (x : ι → Rg)
    (h : LinearIndependentModOn W t x) : LinearIndependentModOn W s x := by
  classical
  intro c hc i hi
  have := h (fun j => if j ∈ s then c j else 0) ?_ i (hst hi)
  · simpa [hi] using this
  · rw [← Finset.sum_subset hst (fun j _ hj => by simp [hj])]
    convert hc using 1
    exact Finset.sum_congr rfl fun j hj => by simp [hj]

def generatorPowFamily (q : GeneratorIndex p z U hUF × ℕ) : Rg := levelGenerators p z U hUF q.1.1 q.1.2 ^ p ^ q.2

theorem generatorPowFamily_eq_levelFamily (q : GeneratorIndex p z U hUF × ℕ) : generatorPowFamily p z U hUF q = levelFamily p z U hUF (q.1.1 + q.2) q.1 := by
  simp [generatorPowFamily, levelFamily]

theorem generatorPowFamily_mem_interFiltration (q : GeneratorIndex p z U hUF × ℕ) : generatorPowFamily p z U hUF q ∈ interFiltration p z U (q.1.1 + q.2 + 1) := by
  rw [generatorPowFamily_eq_levelFamily]; exact levelFamily_mem_interFiltration p z U hUF _ _ (by omega)

theorem linearIndependent_generatorPowFamily {n : ℕ} (hn : ∀ e, n ≤ e → gradedFinrank (E := E) p z e = gradedFinrank (E := E) p z n)
    (hU0 : U ⊓ powSpanFiltration p z (n + 1) = ⊥) : LinearIndependent E (generatorPowFamily p z U hUF) := by
  classical
  rw [linearIndependent_iff']
  suffices H : ∀ L (s : Finset (GeneratorIndex p z U hUF × ℕ)) (g : GeneratorIndex p z U hUF × ℕ → E),
      (∀ i ∈ s, i.1.1 + i.2 ≤ L) → ∑ i ∈ s, g i • generatorPowFamily p z U hUF i = 0 → ∀ i ∈ s, g i = 0 by
    intro s g hg i hi
    exact H (s.sup fun i => i.1.1 + i.2) s g (fun i hi => Finset.le_sup (f := fun i => i.1.1 + i.2) hi) hg i hi
  intro L
  induction L with
  | zero =>
    intro s g hs _ i hi
    have h0 := hs i hi
    have := numLevelGenerators_eq_zero p z U hUF hU0 (n := n) (e := i.1.1) (by omega)
    have := i.1.2.2
    omega
  | succ L ih =>
    intro s g hs hg
    set st := s.filter fun i => i.1.1 + i.2 = L + 1 with hst
    set sr := s.filter fun i => ¬ (i.1.1 + i.2 = L + 1) with hsr
    have hsum : ∑ i ∈ st, g i • generatorPowFamily p z U hUF i + ∑ i ∈ sr, g i • generatorPowFamily p z U hUF i = 0 := by
      rw [hst, hsr, Finset.sum_filter_add_sum_filter_not]; exact hg
    have hrest : ∑ i ∈ sr, g i • generatorPowFamily p z U hUF i ∈ powSpanFiltration (E := E) p z (L + 1) := by
      refine sum_mem fun i hi => smul_mem _ _ ?_
      obtain ⟨his, hne⟩ := Finset.mem_filter.1 hi
      have h1 := (mem_inf.1 (generatorPowFamily_mem_interFiltration p z U hUF i)).2
      exact powSpanFiltration_mono p z (by have := hs i his; omega) h1
    have htop : ∑ i ∈ st, g i • generatorPowFamily p z U hUF i ∈ powSpanFiltration (E := E) p z (L + 1) := by
      have : ∑ i ∈ st, g i • generatorPowFamily p z U hUF i = -∑ i ∈ sr, g i • generatorPowFamily p z U hUF i := by
        rw [eq_neg_iff_add_eq_zero]; exact hsum
      rw [this]; exact neg_mem hrest
    let f : GeneratorIndex p z U hUF → GeneratorIndex p z U hUF × ℕ := fun gg => (gg, L + 1 - gg.1)
    have hfinj : Function.Injective f := fun a b h => (Prod.mk.inj h).1
    have hst_sub : st ⊆ (st.image Prod.fst).image f := by
      intro i hi
      obtain ⟨his, hl⟩ := Finset.mem_filter.1 hi
      refine Finset.mem_image.2 ⟨i.1, Finset.mem_image_of_mem _ hi, ?_⟩
      exact Prod.ext rfl (show L + 1 - i.1.1 = i.2 by omega)
    have himg_sub : st.image Prod.fst ⊆ generatorsLevelLE p z U hUF (L + 1) := by
      intro gg hgg
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hgg
      exact (mem_generatorsLevelLE p z U hUF).2 (by have := (Finset.mem_filter.1 hi).2; omega)
    have hlev := linearIndependentModOn_mono _ himg_sub _ (linearIndependentModOn_levelFamily p z U hUF hn hU0 (L + 1))
    have htop0 : ∀ i ∈ st, g i = 0 := by
      have hI : LinearIndependentModOn (powSpanFiltration (E := E) p z (L + 1)) ((st.image Prod.fst).image f) (generatorPowFamily p z U hUF) := by
        intro c hc i hi
        obtain ⟨gg, hgg, rfl⟩ := Finset.mem_image.1 hi
        apply hlev (fun gg => c (f gg)) _ gg hgg
        rw [Finset.sum_image (fun a _ b _ h => hfinj h)] at hc
        have e : ∑ gg ∈ st.image Prod.fst, c (f gg) • levelFamily p z U hUF (L + 1) gg =
            ∑ gg ∈ st.image Prod.fst, c (f gg) • generatorPowFamily p z U hUF (f gg) := by
          refine Finset.sum_congr rfl fun gg hgg' => ?_
          have : gg.1 ≤ L + 1 := (mem_generatorsLevelLE p z U hUF).1 (himg_sub hgg')
          rw [generatorPowFamily_eq_levelFamily]
          show _ = c (f gg) • levelFamily p z U hUF (gg.1 + (L + 1 - gg.1)) gg
          rw [show gg.1 + (L + 1 - gg.1) = L + 1 by omega]
        rw [e]; exact hc
      have := linearIndependentModOn_mono _ hst_sub _ hI
      exact this g htop
    have hrest0 : ∑ i ∈ sr, g i • generatorPowFamily p z U hUF i = 0 := by
      have h0 : ∑ i ∈ st, g i • generatorPowFamily p z U hUF i = 0 :=
        Finset.sum_eq_zero (fun i hi => by rw [htop0 i hi, zero_smul])
      rw [h0, zero_add] at hsum; exact hsum
    have hsr0 := ih sr g (fun i hi => by
      obtain ⟨his, hne⟩ := Finset.mem_filter.1 hi; have := hs i his; omega) hrest0
    intro i hi
    by_cases h : i.1.1 + i.2 = L + 1
    · exact htop0 i (Finset.mem_filter.2 ⟨hi, h⟩)
    · exact hsr0 i (Finset.mem_filter.2 ⟨hi, h⟩)

theorem interFiltration_le_span_range_generatorPowFamily (e : ℕ) : interFiltration p z U e ≤ span E (Set.range (generatorPowFamily p z U hUF)) := by
  induction e with
  | zero => rw [interFiltration, powSpanFiltration_zero, inf_bot_eq]; exact bot_le
  | succ e ih =>
    refine (levelGenerators_spec p z U hUF e).2.2.trans (sup_le (sup_le ih ?_) (span_le.2 ?_))
    · refine (spanFrobeniusImage_mono p ih).trans ?_
      rw [spanFrobeniusImage_span, span_le]
      rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
      refine subset_span ⟨(q.1, q.2 + 1), ?_⟩
      simp only [generatorPowFamily]
      rw [← pow_mul, ← pow_succ]
    · rintro _ ⟨k, rfl⟩
      exact subset_span ⟨(⟨e, k⟩, 0), by simp [generatorPowFamily]⟩

theorem le_span_range_generatorPowFamily (hUL : ∀ x ∈ U, ∃ e, x ∈ powSpanFiltration (E := E) p z e) :
    U ≤ span E (Set.range (generatorPowFamily p z U hUF)) := by
  intro x hx
  obtain ⟨e, he⟩ := hUL x hx
  exact interFiltration_le_span_range_generatorPowFamily p z U hUF e (mem_inf.2 ⟨hx, he⟩)

theorem sum_numLevelGenerators_le_gradedFinrank_zero {n : ℕ} (hn : ∀ e, n ≤ e → gradedFinrank (E := E) p z e = gradedFinrank (E := E) p z n)
    (hU0 : U ⊓ powSpanFiltration p z (n + 1) = ⊥) (L : ℕ) :
    ∑ e ∈ Finset.range (L + 1), numLevelGenerators p z U hUF e ≤ gradedFinrank (E := E) p z 0 := by
  have h := card_add_finrank_le_of_linearIndependentModOn (powSpanFiltration (E := E) p z L) (powSpanFiltration p z (L + 1)) (powSpanFiltration_mono p z (by omega))
    (generatorsLevelLE p z U hUF L) (levelFamily p z U hUF L) (linearIndependentModOn_levelFamily p z U hUF hn hU0 L)
    (fun g hg => (mem_inf.1 (levelFamily_mem_interFiltration p z U hUF L g ((mem_generatorsLevelLE p z U hUF).1 hg))).2)
  have hc : (generatorsLevelLE p z U hUF L).card = ∑ e ∈ Finset.range (L + 1), numLevelGenerators p z U hUF e := by
    simp [generatorsLevelLE, Finset.card_sigma]
  have ha : gradedFinrank (E := E) p z L ≤ gradedFinrank (E := E) p z 0 := antitone_nat_of_succ_le (gradedFinrank_succ_le (E := E) p z) (Nat.zero_le L)
  unfold gradedFinrank at ha ⊢
  omega

theorem eventually_eq_zero_of_sum_range_le (f : ℕ → ℕ) (B : ℕ) (h : ∀ L, ∑ e ∈ Finset.range L, f e ≤ B) :
    ∃ E0, ∀ e, E0 ≤ e → f e = 0 := by
  by_contra hc
  push Not at hc
  have key : ∀ k, ∃ L, k ≤ ∑ e ∈ Finset.range L, f e := by
    intro k
    induction k with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ k ih =>
      obtain ⟨L, hL⟩ := ih
      obtain ⟨e, he, hfe⟩ := hc L
      refine ⟨e + 1, ?_⟩
      rw [Finset.sum_range_succ]
      have : ∑ i ∈ Finset.range L, f i ≤ ∑ i ∈ Finset.range e, f i :=
        Finset.sum_le_sum_of_subset (Finset.range_mono he)
      omega
  obtain ⟨L, hL⟩ := key (B + 1)
  have := h L
  omega

include hUF in
theorem exists_basis_pow_pow {n : ℕ} (hn : ∀ e, n ≤ e → gradedFinrank (E := E) p z e = gradedFinrank (E := E) p z n)
    (hU0 : U ⊓ powSpanFiltration p z (n + 1) = ⊥) (hUL : ∀ x ∈ U, ∃ e, x ∈ powSpanFiltration (E := E) p z e) :
    ∃ (m : ℕ) (χ : Fin m → Rg), (∀ l, χ l ∈ U) ∧
      LinearIndependent E (fun q : Fin m × ℕ => χ q.1 ^ p ^ q.2) ∧
      U ≤ span E (Set.range fun q : Fin m × ℕ => χ q.1 ^ p ^ q.2) := by
  obtain ⟨E0, hE0⟩ := eventually_eq_zero_of_sum_range_le (numLevelGenerators p z U hUF) (gradedFinrank (E := E) p z 0) (fun L => by
    rcases L with _ | L
    · simp
    · exact sum_numLevelGenerators_le_gradedFinrank_zero p z U hUF hn hU0 L)
  let c : Fin E0 → ℕ := fun i => numLevelGenerators p z U hUF i
  let eqv : (Σ i : Fin E0, Fin (c i)) ≃ Fin (∑ i, c i) := finSigmaFinEquiv
  let ψ : (Σ i : Fin E0, Fin (c i)) → GeneratorIndex p z U hUF := fun x => ⟨x.1.1, x.2⟩
  have hψ : Function.Injective ψ := by
    rintro ⟨i, k⟩ ⟨j, k'⟩ h
    obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 h
    have hij : i = j := Fin.ext h1
    subst hij
    rw [heq_iff_eq] at h2
    have h3 : k = k' := h2
    rw [h3]
  refine ⟨∑ i, c i, fun l => levelGenerators p z U hUF (eqv.symm l).1 (eqv.symm l).2, fun l => ?_, ?_, ?_⟩
  · exact (mem_inf.1 ((levelGenerators_spec p z U hUF _).1 _)).1
  · let φ : Fin (∑ i, c i) × ℕ → GeneratorIndex p z U hUF × ℕ := fun q => (ψ (eqv.symm q.1), q.2)
    have hφ : Function.Injective φ := by
      rintro ⟨a, j⟩ ⟨b, j'⟩ h
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      exact Prod.ext (eqv.symm.injective (hψ h1)) h2
    exact (linearIndependent_generatorPowFamily p z U hUF hn hU0).comp φ hφ
  · refine (le_span_range_generatorPowFamily p z U hUF hUL).trans (span_mono ?_)
    rintro _ ⟨⟨⟨e, k⟩, j⟩, rfl⟩
    have he : e < E0 := by
      by_contra h
      have := hE0 e (by omega)
      have := k.2
      omega
    refine ⟨(eqv ⟨⟨e, he⟩, k⟩, j), ?_⟩
    show levelGenerators p z U hUF _ _ ^ p ^ j = _
    rw [Equiv.symm_apply_apply]
    rfl

end
end Desingularization.PolydiscAutomorphisms.FrobeniusFiltration

end GeneratorPowBasis

section TruncMonomialSpan

open Module Submodule

namespace Desingularization.PolydiscAutomorphisms.FrobeniusFiltration

noncomputable section
variable {E : Type*} {Rg : Type*} [Field E] [CommRing Rg] [Algebra E Rg] (p : ℕ) [Fact p.Prime]

def truncMonomial {r : ℕ} (β : Fin r → Rg) (k : Fin r → Fin p) : Rg := ∏ j, β j ^ (k j : ℕ)

def spanMulTruncMonomial {r : ℕ} (P : Subalgebra E Rg) (β : Fin r → Rg) : Submodule E Rg :=
  span E {y | ∃ x ∈ P, ∃ k : Fin r → Fin p, y = x * truncMonomial p β k}

variable {r : ℕ} (P : Subalgebra E Rg) (β : Fin r → Rg)
  (hβ : ∀ j, β j ^ p ∈ Subalgebra.toSubmodule P ⊔ span E (Set.range β))

theorem truncMonomial_eq_pow_mul_prod_erase (k : Fin r → Fin p) (j : Fin r) :
    truncMonomial p β k = β j ^ (k j : ℕ) * ∏ i ∈ Finset.univ.erase j, β i ^ (k i : ℕ) :=
  (Finset.mul_prod_erase Finset.univ (fun i => β i ^ (k i : ℕ)) (Finset.mem_univ j)).symm

theorem prod_erase_update_pow [DecidableEq (Fin r)] (k : Fin r → Fin p) (j : Fin r) (a : Fin p) :
    ∏ i ∈ Finset.univ.erase j, β i ^ ((Function.update k j a i : Fin p) : ℕ) =
      ∏ i ∈ Finset.univ.erase j, β i ^ (k i : ℕ) :=
  Finset.prod_congr rfl (fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)])

theorem truncMonomial_update_succ (k : Fin r → Fin p) (j : Fin r) (h : (k j : ℕ) + 1 < p) :
    truncMonomial p β (Function.update k j ⟨k j + 1, h⟩) = truncMonomial p β k * β j := by
  classical
  rw [truncMonomial_eq_pow_mul_prod_erase p β _ j, truncMonomial_eq_pow_mul_prod_erase p β k j, prod_erase_update_pow, Function.update_self, pow_succ]
  ring

theorem truncMonomial_mul_eq_update_zero_mul_pow (k : Fin r → Fin p) (j : Fin r) (h : (k j : ℕ) + 1 = p) :
    truncMonomial p β k * β j = truncMonomial p β (Function.update k j ⟨0, (Fact.out : p.Prime).pos⟩) * β j ^ p := by
  classical
  rw [truncMonomial_eq_pow_mul_prod_erase p β (Function.update k j ⟨0, (Fact.out : p.Prime).pos⟩) j, truncMonomial_eq_pow_mul_prod_erase p β k j,
    prod_erase_update_pow, Function.update_self, show β j ^ p = β j ^ ((k j : ℕ) + 1) by rw [h], pow_succ]
  simp only [pow_zero]
  ring

theorem sum_update_zero_add (k : Fin r → Fin p) (j : Fin r) :
    ∑ i, ((Function.update k j ⟨0, (Fact.out : p.Prime).pos⟩ i : Fin p) : ℕ) + k j = ∑ i, (k i : ℕ) := by
  classical
  rw [← Finset.add_sum_erase Finset.univ
      (fun i => ((Function.update k j ⟨0, (Fact.out : p.Prime).pos⟩ i : Fin p) : ℕ)) (Finset.mem_univ j),
    ← Finset.add_sum_erase Finset.univ (fun i => (k i : ℕ)) (Finset.mem_univ j)]
  rw [Finset.sum_congr rfl (fun i hi => by
    show ((Function.update k j ⟨0, (Fact.out : p.Prime).pos⟩ i : Fin p) : ℕ) = (k i : ℕ)
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)])]
  simp only [Function.update_self]
  ring

theorem mul_truncMonomial_mem_spanMulTruncMonomial (x : Rg) (hx : x ∈ P) (k : Fin r → Fin p) : x * truncMonomial p β k ∈ spanMulTruncMonomial p P β :=
  subset_span ⟨x, hx, k, rfl⟩

include hβ in
theorem mul_truncMonomial_mul_mem_spanMulTruncMonomial : ∀ D, ∀ k : Fin r → Fin p, ∑ i, (k i : ℕ) ≤ D → ∀ x ∈ P, ∀ j,
    x * truncMonomial p β k * β j ∈ spanMulTruncMonomial p P β := by
  intro D
  induction D using Nat.strong_induction_on with
  | _ D ih =>
  intro k hk x hx j
  by_cases h : (k j : ℕ) + 1 < p
  · rw [mul_assoc, ← truncMonomial_update_succ p β k j h]; exact mul_truncMonomial_mem_spanMulTruncMonomial p P β x hx _
  · have h' : (k j : ℕ) + 1 = p := by have := (k j).2; omega
    have hsz := sum_update_zero_add p k j
    have hp := (Fact.out : p.Prime).two_le
    rw [mul_assoc, truncMonomial_mul_eq_update_zero_mul_pow p β k j h']
    have hk' : ∑ i, ((Function.update k j ⟨0, (Fact.out : p.Prime).pos⟩ i : Fin p) : ℕ) < D := by
      omega
    obtain ⟨y, hy, w, hw, hyw⟩ := mem_sup.1 (hβ j)
    rw [← hyw, mul_add, mul_add]
    refine add_mem ?_ ?_
    · rw [show x * (truncMonomial p β (Function.update k j ⟨0, (Fact.out : p.Prime).pos⟩) * y) =
        (x * y) * truncMonomial p β (Function.update k j ⟨0, (Fact.out : p.Prime).pos⟩) by ring]
      exact mul_truncMonomial_mem_spanMulTruncMonomial p P β _ (P.mul_mem hx hy) _
    · clear hyw
      induction hw using Submodule.span_induction with
      | mem w hw' =>
        obtain ⟨i, rfl⟩ := hw'
        rw [← mul_assoc]
        exact ih _ hk' _ le_rfl x hx i
      | zero => rw [mul_zero, mul_zero]; exact zero_mem _
      | add a b _ _ ha hb => rw [mul_add, mul_add]; exact add_mem ha hb
      | smul c a _ ha => rw [mul_smul_comm, mul_smul_comm]; exact smul_mem _ _ ha

include hβ in
theorem generator_mul_mem_spanMulTruncMonomial (j : Fin r) {y : Rg} (hy : y ∈ spanMulTruncMonomial p P β) : β j * y ∈ spanMulTruncMonomial p P β := by
  induction hy using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨x, hx, k, rfl⟩ := hw
    rw [mul_comm]; exact mul_truncMonomial_mul_mem_spanMulTruncMonomial p P β hβ _ k le_rfl x hx j
  | zero => rw [mul_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
  | smul c a _ ha => rw [mul_smul_comm]; exact smul_mem _ _ ha

theorem mul_mem_spanMulTruncMonomial_of_mem {x : Rg} (hx : x ∈ P) {y : Rg} (hy : y ∈ spanMulTruncMonomial p P β) : x * y ∈ spanMulTruncMonomial p P β := by
  induction hy using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨x', hx', k, rfl⟩ := hw
    rw [← mul_assoc]; exact mul_truncMonomial_mem_spanMulTruncMonomial p P β _ (P.mul_mem hx hx') k
  | zero => rw [mul_zero]; exact zero_mem _
  | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
  | smul c a _ ha => rw [mul_smul_comm]; exact smul_mem _ _ ha

theorem one_mem_spanMulTruncMonomial : (1 : Rg) ∈ spanMulTruncMonomial p P β := by
  have := mul_truncMonomial_mem_spanMulTruncMonomial p P β 1 P.one_mem (fun _ => ⟨0, (Fact.out : p.Prime).pos⟩)
  simpa [truncMonomial] using this

include hβ in
theorem mem_spanMulTruncMonomial_of_mem_adjoin {f : Rg} (hf : f ∈ Algebra.adjoin E ((P : Set Rg) ∪ Set.range β)) :
    f ∈ spanMulTruncMonomial p P β := by
  suffices H : ∀ y ∈ spanMulTruncMonomial p P β, f * y ∈ spanMulTruncMonomial p P β by
    simpa using H 1 (one_mem_spanMulTruncMonomial p P β)
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with hx | ⟨j, rfl⟩
    · exact fun y hy => mul_mem_spanMulTruncMonomial_of_mem p P β hx hy
    · exact fun y hy => generator_mul_mem_spanMulTruncMonomial p P β hβ j hy
  | algebraMap c => exact fun y hy => by rw [← Algebra.smul_def]; exact smul_mem _ _ hy
  | add a b _ _ ha hb => exact fun y hy => by rw [add_mul]; exact add_mem (ha y hy) (hb y hy)
  | mul a b _ _ ha hb => exact fun y hy => by rw [mul_assoc]; exact ha _ (hb y hy)

theorem exists_sum_mul_truncMonomial_of_mem {f : Rg} (hf : f ∈ spanMulTruncMonomial p P β) :
    ∃ x : (Fin r → Fin p) → Rg, (∀ k, x k ∈ P) ∧ f = ∑ k, x k * truncMonomial p β k := by
  classical
  induction hf using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨x, hx, k, rfl⟩ := hw
    refine ⟨fun k' => if k' = k then x else 0, fun k' => by by_cases hk : k' = k <;> simp [hk, hx, P.zero_mem], ?_⟩
    rw [Finset.sum_eq_single k (fun b _ hb => by simp [hb]) (by simp)]
    simp
  | zero => exact ⟨0, fun _ => P.zero_mem, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨x, hx, rfl⟩ := ha
    obtain ⟨y, hy, rfl⟩ := hb
    refine ⟨x + y, fun k => P.add_mem (hx k) (hy k), ?_⟩
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by simp [add_mul]
  | smul c a _ ha =>
    obtain ⟨x, hx, rfl⟩ := ha
    refine ⟨c • x, fun k => P.smul_mem (hx k) c, ?_⟩
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ => by simp

end
end Desingularization.PolydiscAutomorphisms.FrobeniusFiltration

end TruncMonomialSpan

section TruncMonomialIndependence

open Module Submodule

namespace Desingularization.PolydiscAutomorphisms.FrobeniusFiltration

noncomputable section
variable {E : Type*} [Field E] (p : ℕ) [Fact p.Prime]

theorem linearIndependent_truncMonomial_of_finrank_eq {Q : Type*} [CommRing Q] [Algebra E Q] [FiniteDimensional E Q] {K : ℕ} (Y : Fin K → Q)
    (hYp : ∀ j, Y j ^ p ∈ span E (Set.range Y)) (hgen : Algebra.adjoin E (Set.range Y) = ⊤)
    (hdim : finrank E Q = p ^ K) : LinearIndependent E (truncMonomial p Y) := by
  classical
  apply linearIndependent_of_top_le_span_of_card_eq_finrank
  · intro f _
    have hβ : ∀ j, Y j ^ p ∈ Subalgebra.toSubmodule (⊥ : Subalgebra E Q) ⊔ span E (Set.range Y) :=
      fun j => mem_sup_right (hYp j)
    have hf : f ∈ Algebra.adjoin E (((⊥ : Subalgebra E Q) : Set Q) ∪ Set.range Y) := by
      have : Algebra.adjoin E (Set.range Y) ≤
          Algebra.adjoin E (((⊥ : Subalgebra E Q) : Set Q) ∪ Set.range Y) :=
        Algebra.adjoin_mono Set.subset_union_right
      exact this (hgen ▸ Algebra.mem_top)
    obtain ⟨x, hx, rfl⟩ := exists_sum_mul_truncMonomial_of_mem p _ Y (mem_spanMulTruncMonomial_of_mem_adjoin p _ Y hβ hf)
    refine sum_mem fun k _ => ?_
    obtain ⟨c, hc⟩ := Algebra.mem_bot.1 (hx k)
    rw [← hc, ← Algebra.smul_def]
    exact smul_mem _ _ (subset_span ⟨k, rfl⟩)
  · rw [hdim, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

theorem linearIndependent_truncMonomial_of_mem_submodule {Q : Type*} [CommRing Q] [Algebra E Q] [FiniteDimensional E Q] (V : Submodule E Q)
    (hVp : ∀ x ∈ V, x ^ p ∈ V) (hgen : Algebra.adjoin E (V : Set Q) = ⊤)
    (hdim : finrank E Q = p ^ finrank E V) {s : ℕ} (α : Fin s → Q) (hαV : ∀ j, α j ∈ V)
    (hα : LinearIndependent E α) : LinearIndependent E (truncMonomial p α) := by
  classical
  have hWV : span E (Set.range α) ≤ V := span_le.2 (by rintro _ ⟨j, rfl⟩; exact hαV j)
  obtain ⟨r, x, hxV, hxi, hVle⟩ := exists_linearIndependentMod_le_sup_span _ V hWV
  let Y : Fin (s + r) → Q := Fin.append α x
  have hspan : span E (Set.range Y) = V := by
    apply le_antisymm
    · rw [span_le]; rintro _ ⟨j, rfl⟩
      refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simp only [Y, Fin.append_left]; exact hαV i
      · simp only [Y, Fin.append_right]; exact hxV i
    · refine hVle.trans (sup_le (span_mono ?_) (span_mono ?_))
      · rintro _ ⟨i, rfl⟩; exact ⟨Fin.castAdd r i, by simp [Y]⟩
      · rintro _ ⟨i, rfl⟩; exact ⟨Fin.natAdd s i, by simp [Y]⟩
  have hfin : finrank E V = s + r := by
    have h1 := finrank_sup_span_range_of_linearIndependentMod (span E (Set.range α)) x hxi
    rw [finrank_span_eq_card hα, Fintype.card_fin, Fintype.card_fin] at h1
    have h2 : span E (Set.range α) ⊔ span E (Set.range x) = V :=
      le_antisymm (sup_le hWV (span_le.2 (by rintro _ ⟨i, rfl⟩; exact hxV i))) hVle
    rw [h2] at h1
    exact h1
  have hY := linearIndependent_truncMonomial_of_finrank_eq p Y (fun j => by rw [hspan]; exact hVp _ (hspan ▸ subset_span ⟨j, rfl⟩))
    (by
      apply eq_top_iff.2
      rw [← hgen]
      apply Algebra.adjoin_le
      intro v hv
      rw [← hspan] at hv
      exact (Algebra.span_le_adjoin E (Set.range Y)) hv)
    (by rw [hdim, hfin])
  let emb : (Fin s → Fin p) → (Fin (s + r) → Fin p) :=
    fun k => Fin.append k (fun _ => ⟨0, (Fact.out : p.Prime).pos⟩)
  have hemb : Function.Injective emb := by
    intro k k' h
    funext i
    have := congrFun h (Fin.castAdd r i)
    simpa [emb] using this
  have := hY.comp emb hemb
  convert this using 1
  funext k
  simp only [Function.comp, truncMonomial, emb, Y, Fin.prod_univ_add, Fin.append_left, Fin.append_right]
  simp

theorem exists_finset_of_forall_apply_eq_zero {X V : Type*} [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    (f : X → V →ₗ[E] E) (hf : ∀ v, (∀ x, f x v = 0) → v = 0) :
    ∃ F : Finset X, ∀ v, (∀ x ∈ F, f x v = 0) → v = 0 := by
  classical
  let Kf : Finset X → Submodule E V := fun F => ⨅ x ∈ F, LinearMap.ker (f x)
  have hK : ∀ F v, v ∈ Kf F ↔ ∀ x ∈ F, f x v = 0 := by
    intro F v; simp [Kf, Submodule.mem_iInf]
  have hex : ∃ d, ∃ F : Finset X, finrank E (Kf F) = d := ⟨_, ∅, rfl⟩
  obtain ⟨F, hF⟩ := Nat.find_spec hex
  refine ⟨F, fun v hv => ?_⟩
  by_contra hv0
  obtain ⟨x, hx⟩ : ∃ x, f x v ≠ 0 := by
    by_contra h; push Not at h; exact hv0 (hf v h)
  have hlt : Kf (insert x F) < Kf F := by
    refine lt_of_le_of_ne
      (fun w hw => (hK F w).2 fun y hy => (hK _ w).1 hw y (Finset.mem_insert_of_mem hy)) ?_
    intro h
    have : v ∈ Kf (insert x F) := h ▸ (hK F v).2 hv
    exact hx ((hK _ v).1 this x (Finset.mem_insert_self _ _))
  have h1 := Submodule.finrank_lt_finrank_of_lt hlt
  have h2 := Nat.find_min' hex ⟨insert x F, rfl⟩
  omega

end
end Desingularization.PolydiscAutomorphisms.FrobeniusFiltration

end TruncMonomialIndependence

section CoordinateFunctions

open Module Submodule

namespace Desingularization.PolydiscAutomorphisms.FrobeniusFiltration

noncomputable section
variable {E : Type*} [Field E] (p : ℕ) [Fact p.Prime] [CharP E p]

def coordFun {F : Type*} (i : F) : (F → ZMod p) → E := fun t => ZMod.castHom (dvd_refl p) E (t i)

theorem coordFun_pow {F : Type*} (i : F) : coordFun (E := E) p i ^ p = coordFun p i := by
  funext t
  simp only [coordFun, Pi.pow_apply, ← map_pow, ZMod.pow_card]

def pointIndicator {F : Type*} [Fintype F] (a : F → ZMod p) : (F → ZMod p) → E :=
  ∏ i, (1 - (coordFun p i - algebraMap E _ (ZMod.castHom (dvd_refl p) E (a i))) ^ (p - 1))

theorem pointIndicator_apply {F : Type*} [Fintype F] [DecidableEq F] (a t : F → ZMod p) :
    pointIndicator (E := E) p a t = if t = a then 1 else 0 := by
  have hp := (Fact.out : p.Prime).two_le
  simp only [pointIndicator, Finset.prod_apply, Pi.sub_apply, Pi.one_apply, Pi.pow_apply, coordFun, Pi.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply]
  split_ifs with h
  · subst h
    refine Finset.prod_eq_one fun i _ => ?_
    rw [sub_self, zero_pow (by omega), sub_zero]
  · obtain ⟨i, hi⟩ : ∃ i, t i ≠ a i := by
      by_contra hc; push Not at hc; exact h (funext hc)
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [← map_sub, ← map_pow, ZMod.pow_card_sub_one_eq_one (sub_ne_zero.2 hi), map_one, sub_self]

theorem linearIndependent_coordFun {F : Type*} [Fintype F] [DecidableEq F] : LinearIndependent E (coordFun (E := E) p (F := F)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have := congrFun hc (Pi.single i 1)
  simp only [Finset.sum_apply, Pi.smul_apply, coordFun, smul_eq_mul, Pi.zero_apply] at this
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, map_zero, mul_zero])
    (by simp)] at this
  simpa using this

theorem adjoin_span_range_coordFun_eq_top {F : Type*} [Fintype F] [DecidableEq F] :
    Algebra.adjoin E (span E (Set.range (coordFun (E := E) p (F := F))) : Set ((F → ZMod p) → E)) = ⊤ := by
  classical
  rw [eq_top_iff]
  intro f _
  have hsub : ∀ i : F, coordFun (E := E) p i ∈
      Algebra.adjoin E (span E (Set.range (coordFun (E := E) p (F := F))) : Set ((F → ZMod p) → E)) :=
    fun i => Algebra.subset_adjoin (subset_span ⟨i, rfl⟩)
  have hd : ∀ a, pointIndicator (E := E) p a ∈
      Algebra.adjoin E (span E (Set.range (coordFun (E := E) p (F := F))) : Set ((F → ZMod p) → E)) := by
    intro a
    refine Subalgebra.prod_mem _ fun i _ => Subalgebra.sub_mem _ (Subalgebra.one_mem _) (Subalgebra.pow_mem _
      (Subalgebra.sub_mem _ (hsub i) (Subalgebra.algebraMap_mem _ _)) _)
  have hf : f = ∑ a, f a • pointIndicator (E := E) p a := by
    funext t
    simp only [Finset.sum_apply, Pi.smul_apply, pointIndicator_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]; simp
  rw [hf]
  exact Subalgebra.sum_mem _ fun a _ => Subalgebra.smul_mem _ (hd a) _

theorem linearIndependent_truncMonomial_addMonoidHom {G : Type*} [AddCommGroup G] {s : ℕ} (α : Fin s → (G →+ E))
    (hα : LinearIndependent E (fun j => ⇑(α j))) : LinearIndependent E (truncMonomial p (fun j => ⇑(α j))) := by
  classical
  have h1p : Fact (1 < p) := ⟨(Fact.out : p.Prime).one_lt⟩
  let fl : G → (Fin s → E) →ₗ[E] E := fun g => ∑ j, (α j g) • LinearMap.proj j
  have hfl : ∀ g c, fl g c = ∑ j, c j * α j g := by
    intro g c; simp [fl, mul_comm]
  obtain ⟨F, hF⟩ := exists_finset_of_forall_apply_eq_zero fl (fun c hc => by
    have h0 : ∑ j, c j • ⇑(α j) = 0 := by
      funext g
      have := hc g
      rw [hfl] at this
      simpa [Finset.sum_apply] using this
    funext j
    exact Fintype.linearIndependent_iff.1 hα c h0 j)
  let ι : (F → ZMod p) → G := fun t => ∑ i : F, (t i).val • (i : G)
  let β : Fin s → ((F → ZMod p) → E) := fun j => fun t => α j (ι t)
  have hβV : ∀ j, β j ∈ span E (Set.range (coordFun (E := E) p (F := F))) := by
    intro j
    have : β j = ∑ i : F, (α j i) • coordFun (E := E) p i := by
      funext t
      simp only [β, ι, map_sum, map_nsmul, Finset.sum_apply, Pi.smul_apply, coordFun, smul_eq_mul, nsmul_eq_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ZMod.castHom_apply, ZMod.natCast_val, mul_comm]
    rw [this]
    exact sum_mem fun i _ => smul_mem _ _ (subset_span ⟨i, rfl⟩)
  have hβi : LinearIndependent E β := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 : ∀ i ∈ F, fl i c = 0 := by
      intro i hi
      have := congrFun hc (Pi.single ⟨i, hi⟩ 1)
      have hι : ι (Pi.single ⟨i, hi⟩ 1) = i := by
        simp only [ι]
        rw [Finset.sum_eq_single ⟨i, hi⟩ (fun b _ hb => by rw [Pi.single_eq_of_ne hb, ZMod.val_zero, zero_smul])
          (by simp)]
        rw [Pi.single_eq_same, ZMod.val_one, one_smul]
      simp only [Finset.sum_apply, Pi.smul_apply, β, hι, smul_eq_mul, Pi.zero_apply] at this
      rw [hfl]; exact this
    exact fun j => congrFun (hF c h0) j
  have hVp : ∀ x ∈ span E (Set.range (coordFun (E := E) p (F := F))),
      x ^ p ∈ span E (Set.range (coordFun (E := E) p (F := F))) := by
    intro x hx
    have := pow_mem_span_image_pow p hx
    rwa [← Set.range_comp, show (fun y => y ^ p) ∘ coordFun (E := E) p (F := F) = coordFun p from
      funext (coordFun_pow p)] at this
  have hdim : finrank E ((F → ZMod p) → E) = p ^ finrank E (span E (Set.range (coordFun (E := E) p (F := F)))) := by
    rw [finrank_span_eq_card (linearIndependent_coordFun p), Module.finrank_fintype_fun_eq_card, Fintype.card_fun, ZMod.card]
  have hb := linearIndependent_truncMonomial_of_mem_submodule p _ hVp (adjoin_span_range_coordFun_eq_top p) hdim β hβV hβi
  rw [Fintype.linearIndependent_iff] at hb ⊢
  intro c hc k
  apply hb c
  funext t
  have := congrFun hc (ι t)
  simpa [truncMonomial, Finset.sum_apply, Finset.prod_apply, β] using this

end
end Desingularization.PolydiscAutomorphisms.FrobeniusFiltration

end CoordinateFunctions
