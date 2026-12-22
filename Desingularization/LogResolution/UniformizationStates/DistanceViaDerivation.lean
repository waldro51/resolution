module

public import Desingularization.LogResolution.UniformizationStates.MonomialExpansionUniqueness
public import Desingularization.LogResolution.AbhyankarInequality.RootDistanceEstimates
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Multiset
public import Desingularization.LogResolution.ThickLocalUniformization.LocalUniformizationThick
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

@[expose] public section

section BoundedTowerExpansion

section ValuationDistanceBounds

open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.OrthogonalPBasisTaylor

variable {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0)

lemma valuation_coeff_prod_X_sub_C_mul_pow_le (z : Ω) : ∀ s : Multiset Ω, ∀ j,
    w ((s.map fun r => X - C r).prod.coeff j) * w z ^ j ≤ (s.map fun r => max (w z) (w r)).prod := by
  intro s
  induction s using Multiset.induction_on with
  | empty =>
    intro j
    simp only [Multiset.map_zero, Multiset.prod_zero, coeff_one]
    split_ifs with h
    · subst h; simp
    · simp
  | cons a s ih =>
    intro j
    simp only [Multiset.map_cons, Multiset.prod_cons]
    set Q := (s.map fun r => X - C r).prod
    set M := (s.map fun r => max (w z) (w r)).prod
    have e : (X - C a) * Q = X * Q - C a * Q := by ring
    rw [e, coeff_sub, coeff_C_mul]
    have h2 : w (a * Q.coeff j) * w z ^ j ≤ max (w z) (w a) * M := by
      rw [map_mul, mul_assoc]
      exact mul_le_mul' (le_max_right _ _) (ih j)
    have h1 : w ((X * Q).coeff j) * w z ^ j ≤ max (w z) (w a) * M := by
      rcases j with _ | j
      · simp
      · rw [coeff_X_mul, pow_succ, mul_comm (w z ^ j) (w z), ← mul_assoc, mul_comm _ (w z),
          mul_assoc]
        exact mul_le_mul' (le_max_left _ _) (ih j)
    calc w ((X * Q).coeff j - a * Q.coeff j) * w z ^ j
        ≤ max (w ((X * Q).coeff j)) (w (a * Q.coeff j)) * w z ^ j := by
          gcongr; exact Valuation.map_sub _ _ _
      _ ≤ max (w z) (w a) * M := by
          rw [max_mul_of_nonneg _ _ zero_le]; exact max_le h1 h2

variable {k : Type u} [Field k] [Algebra k Ω] [IsAlgClosed Ω] {p : ℕ}

lemma max_le_of_valDist_le (E : IntermediateField k Ω) (z r : Ω) (c' : ℝ≥0) (hc : 1 ≤ c')
    (hρ : w z ≤ c' * LocalMonomialization.valDist w z E) (hd : LocalMonomialization.valDist w z E ≤ w (z - r)) :
    max (w z) (w r) ≤ c' * w (z - r) := by
  rcases le_or_gt (w r) (w z) with h | h
  · rw [max_eq_left h]; exact hρ.trans (by gcongr)
  · rw [max_eq_right h.le, Valuation.map_sub_eq_of_lt_right _ h]
    exact le_mul_of_one_le_left zero_le hc

lemma valuation_coeff_mul_pow_le_of_valDist (h4 : LocalMonomialization.PurelyInsepDistBound k Ω w p) (E : IntermediateField k Ω) (z : Ω) (hzp : z ^ p ∈ E)
    (hz : z ∉ E) (c' : ℝ≥0) (hc : 1 ≤ c') (hρ : w z ≤ c' * LocalMonomialization.valDist w z E) (G : Polynomial E)
    (hG : G.natDegree < p) (j : ℕ) :
    w (G.coeff j : Ω) * w z ^ j ≤ c' ^ (p - 1) * w (aeval z G) := by
  classical
  by_cases G0 : G = 0
  · simp [G0]
  set P := G.map (algebraMap E Ω) with hPdef
  have hP0 : P ≠ 0 := Polynomial.map_ne_zero G0
  have hPdeg : P.natDegree = G.natDegree := natDegree_map _
  have hcard : Multiset.card P.roots = P.natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hfac := C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
  set Q := (P.roots.map fun r => X - C r).prod
  have hroot : ∀ r ∈ P.roots, max (w z) (w r) ≤ c' * w (z - r) := by
    intro r hr
    have hr' : P.eval r = 0 := (mem_roots hP0).mp hr
    obtain ⟨hint, hdeg⟩ := Desingularization.LogResolution.Henselization.RootDiscs.isIntegral_and_natDegree_minpoly_le_of_root E P hP0
      (fun i => by rw [hPdef, coeff_map]; exact SetLike.coe_mem _) r hr'
    have hd := (h4 E z r hzp hz hint (by omega)).1
    exact max_le_of_valDist_le w E z r c' hc hρ hd
  have hcoef : (G.coeff j : Ω) = P.leadingCoeff * Q.coeff j := by
    have : P.coeff j = G.coeff j := by rw [hPdef, coeff_map]; rfl
    rw [← this]; conv_lhs => rw [← hfac]
    rw [coeff_C_mul]
  have heval : aeval z G = P.leadingCoeff * (P.roots.map fun r => z - r).prod := by
    have : aeval z G = P.eval z := by rw [hPdef, eval_map_algebraMap]
    rw [this]; conv_lhs => rw [← hfac]
    rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map]
    congr 2; apply Multiset.map_congr rfl; intro r _; simp
  have hQ := valuation_coeff_prod_X_sub_C_mul_pow_le w z P.roots j
  have h2 : (P.roots.map fun r => max (w z) (w r)).prod ≤
      (P.roots.map fun r => c' * w (z - r)).prod :=
    Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => zero_le) hroot
  have h3 : (P.roots.map fun r => c' * w (z - r)).prod =
      c' ^ Multiset.card P.roots * w (P.roots.map fun r => z - r).prod := by
    rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, map_multiset_prod,
      Multiset.map_map]
    rfl
  have h4' : c' ^ Multiset.card P.roots ≤ c' ^ (p - 1) :=
    pow_le_pow_right₀ hc (by omega)
  rw [hcoef, heval, map_mul, map_mul, mul_assoc]
  calc w P.leadingCoeff * (w (Q.coeff j) * w z ^ j)
      ≤ w P.leadingCoeff * (c' ^ Multiset.card P.roots * w (P.roots.map fun r => z - r).prod) := by
        exact mul_le_mul' le_rfl (hQ.trans (h2.trans h3.le))
    _ ≤ w P.leadingCoeff * (c' ^ (p - 1) * w (P.roots.map fun r => z - r).prod) := by gcongr
    _ = _ := by ring

end Desingularization.LogResolution.AlgClosedValuedFields.OrthogonalPBasisTaylor

end ValuationDistanceBounds

section DistanceToIntermediateField

open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.OrthogonalPBasisTaylor

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

noncomputable def distToIntermediateField (v : Valuation K ℝ≥0) (E : IntermediateField k K) (x : K) : ℝ≥0 :=
  ⨅ h : E, v (x - h)

variable (v : Valuation K ℝ≥0)

lemma distToIntermediateField_le (E : IntermediateField k K) (x h : K) (hh : h ∈ E) : distToIntermediateField v E x ≤ v (x - h) :=
  ciInf_le (OrderBot.bddBelow _) (⟨h, hh⟩ : E)

lemma le_distToIntermediateField (E : IntermediateField k K) (x : K) (r : ℝ≥0) (hb : ∀ h ∈ E, r ≤ v (x - h)) :
    r ≤ distToIntermediateField v E x :=
  le_ciInf fun h => hb h h.2

variable {Ω : Type u} [Field Ω] [Algebra k Ω] (w : Valuation Ω ℝ≥0) (f : K →ₐ[k] Ω)
  (hf : ∀ a, w (f a) = v a)
include hf

lemma valDist_map (E : IntermediateField k K) (x : K) :
    LocalMonomialization.valDist w (f x) (E.map f) = distToIntermediateField v E x := by
  apply le_antisymm
  · apply le_distToIntermediateField; intro h hh
    rw [← hf, map_sub]
    exact ciInf_le (OrderBot.bddBelow _) (⟨f h, (mem_map E).2 ⟨h, hh, rfl⟩⟩ : E.map f)
  · apply le_ciInf; rintro ⟨c, hc⟩
    obtain ⟨h, hh, rfl⟩ := (mem_map E).1 hc
    show distToIntermediateField v E x ≤ w (f x - f h)
    rw [← map_sub, hf]; exact distToIntermediateField_le v E x h hh

lemma valuation_coeff_mul_pow_le_of_distToIntermediateField [IsAlgClosed Ω] {p : ℕ} (h4 : LocalMonomialization.PurelyInsepDistBound k Ω w p) (E : IntermediateField k K) (τ : K)
    (hτp : τ ^ p ∈ E) (hpos : 0 < distToIntermediateField v E τ) (c' : ℝ≥0) (hc : 1 ≤ c')
    (hρ : v τ ≤ c' * distToIntermediateField v E τ) (G : Polynomial E) (hG : G.natDegree < p) (j : ℕ) :
    v (G.coeff j : K) * v τ ^ j ≤ c' ^ (p - 1) * v (aeval τ G) := by
  set E' := E.map f
  have hzp : f τ ^ p ∈ E' := by rw [← map_pow]; exact (mem_map E).2 ⟨_, hτp, rfl⟩
  have hz : f τ ∉ E' := by
    intro hz
    have h1 : LocalMonomialization.valDist w (f τ) E' ≤ w (f τ - f τ) :=
      ciInf_le (OrderBot.bddBelow _) (⟨f τ, hz⟩ : E')
    rw [sub_self, map_zero, valDist_map v w f hf] at h1
    exact absurd (le_antisymm h1 zero_le) hpos.ne'
  have hρ' : w (f τ) ≤ c' * LocalMonomialization.valDist w (f τ) E' := by rw [valDist_map v w f hf, hf]; exact hρ
  let φ : E →+* E' := (equivMap E f).toAlgHom.toRingHom
  have hφ : Function.Injective φ := (equivMap E f).injective
  have hdeg : (G.map φ).natDegree = G.natDegree := natDegree_map_eq_of_injective hφ G
  have key := valuation_coeff_mul_pow_le_of_valDist w h4 E' (f τ) hzp hz c' hc hρ' (G.map φ) (by rw [hdeg]; exact hG) j
  have hcoef : ((G.map φ).coeff j : Ω) = f (G.coeff j) := by
    rw [coeff_map]; rfl
  have hev : aeval (f τ) (G.map φ) = f (aeval τ G) := by
    rw [aeval_def, eval₂_map, aeval_def,
      show f (eval₂ (algebraMap E K) τ G) = (f : K →+* Ω) (eval₂ (algebraMap E K) τ G) from rfl,
      Polynomial.hom_eval₂]
    rfl
  rw [hcoef, hev, hf, hf, hf] at key
  exact key

end Desingularization.LogResolution.AlgClosedValuedFields.OrthogonalPBasisTaylor

end DistanceToIntermediateField

section TowerDecomposition

open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.OrthogonalPBasisTaylor

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] (v : Valuation K ℝ≥0)
  {p : ℕ} [Fact p.Prime] [CharP K p]

def HasTowerDecompositionAt (E0 : IntermediateField k K) (τ : ℕ → K) (c' : ℝ≥0) (i : ℕ) (g : K) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (J : ι → ℕ → ℕ) (b : ι → K), (∀ t, b t ∈ E0) ∧ (∀ t j, J t j < p) ∧
    g = ∑ t, (∏ j ∈ Finset.range i, τ j ^ J t j) * b t ∧
    ∀ t, v ((∏ j ∈ Finset.range i, τ j ^ J t j) * b t) ≤ c' ^ (i * (p - 1)) * v g

lemma hasTowerDecompositionAt_zero (E0 : IntermediateField k K) (τ : ℕ → K) (c' : ℝ≥0) (g : K) (hg : g ∈ E0) :
    HasTowerDecompositionAt v (p := p) E0 τ c' 0 g :=
  ⟨Unit, inferInstance, fun _ _ => 0, fun _ => g, fun _ => hg,
    fun _ _ => (Fact.out : p.Prime).pos, by simp, fun _ => by simp⟩

lemma hasTowerDecompositionAt_succ (E0 Ei : IntermediateField k K) (τ : ℕ → K) (c' : ℝ≥0) (i : ℕ)
    (hτp : τ i ^ p ∈ Ei)
    (hstep : ∀ G : Polynomial Ei, G.natDegree < p → ∀ j,
      v (G.coeff j : K) * v (τ i) ^ j ≤ c' ^ (p - 1) * v (aeval (τ i) G))
    (IH : ∀ g ∈ Ei, HasTowerDecompositionAt v (p := p) E0 τ c' i g) (g : K) (P : Polynomial Ei)
    (hP : aeval (τ i) P = g) : HasTowerDecompositionAt v (p := p) E0 τ c' (i + 1) g := by
  classical
  have hp := (Fact.out : p.Prime)
  set Q : Polynomial Ei := X ^ p - C ⟨τ i ^ p, hτp⟩
  have hQm : Q.Monic := monic_X_pow_sub_C _ hp.ne_zero
  have hQdeg : Q.natDegree = p := natDegree_X_pow_sub_C _
  have hQ0 : aeval (τ i) Q = 0 := by simp [Q]
  set G := P %ₘ Q
  have hGdeg : G.natDegree < p := by
    rw [← hQdeg]; exact natDegree_modByMonic_lt P hQm (by
      intro h; have := congrArg natDegree h; rw [hQdeg, natDegree_one] at this
      exact hp.ne_zero this)
  have hG : aeval (τ i) G = g := by rw [aeval_modByMonic_eq_self_of_root hQ0, hP]
  have hsum : g = ∑ j ∈ Finset.range p, (G.coeff j : K) * τ i ^ j := by
    rw [← hG, aeval_eq_sum_range' hGdeg]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def]; rfl
  have hdec : ∀ j : Fin p, HasTowerDecompositionAt v (p := p) E0 τ c' i (G.coeff j : K) :=
    fun j => IH _ (G.coeff j).2
  choose ι inst J b hb hJ hsumj hbd using hdec
  have hprod : ∀ (j : Fin p) (t : ι j), ∏ l ∈ Finset.range (i + 1),
      τ l ^ Function.update (J j t) i j l =
      (∏ l ∈ Finset.range i, τ l ^ J j t l) * τ i ^ (j : ℕ) := by
    intro j t
    rw [Finset.prod_range_succ, Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun l hl => ?_
    rw [Function.update_of_ne (Finset.mem_range.mp hl).ne]
  refine ⟨Σ j : Fin p, ι j, inferInstance, fun x => Function.update (J x.1 x.2) i x.1,
    fun x => b x.1 x.2, fun x => hb _ _, ?_, ?_, ?_⟩
  · rintro ⟨j, t⟩ l
    by_cases hl : l = i
    · subst hl; simp
    · simp [Function.update_of_ne hl, hJ]
  · rw [hsum, ← Fin.sum_univ_eq_sum_range, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hsumj j, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [hprod]; ring
  · rintro ⟨j, t⟩
    simp only
    rw [hprod j t]
    have h1 := hbd j t
    have h2 := hstep G hGdeg j
    rw [hG] at h2
    calc v ((∏ l ∈ Finset.range i, τ l ^ J j t l) * τ i ^ (j : ℕ) * b j t)
        = v ((∏ l ∈ Finset.range i, τ l ^ J j t l) * b j t) * v (τ i) ^ (j : ℕ) := by
          rw [map_mul, map_mul, map_mul, map_pow]; ring
      _ ≤ c' ^ (i * (p - 1)) * v (G.coeff j : K) * v (τ i) ^ (j : ℕ) := by gcongr
      _ ≤ c' ^ (i * (p - 1)) * (c' ^ (p - 1) * v g) := by rw [mul_assoc]; gcongr
      _ = c' ^ ((i + 1) * (p - 1)) * v g := by rw [add_mul, one_mul, pow_add]; ring

end Desingularization.LogResolution.AlgClosedValuedFields.OrthogonalPBasisTaylor

end TowerDecomposition

section BoundedTowerExpansion

open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.OrthogonalPBasisTaylor

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] (v : Valuation K ℝ≥0)
  {p : ℕ} [Fact p.Prime] [CharP K p]

lemma hasTowerDecompositionAt_of_le_of_mem (E : ℕ → IntermediateField k K) (τ : ℕ → K) (c' : ℝ≥0) (N : ℕ)
    (hτp : ∀ i < N, τ i ^ p ∈ E i)
    (hstep : ∀ i < N, ∀ G : Polynomial (E i), G.natDegree < p → ∀ j,
      v (G.coeff j : K) * v (τ i) ^ j ≤ c' ^ (p - 1) * v (aeval (τ i) G))
    (hrep : ∀ i < N, ∀ g ∈ E (i + 1), ∃ P : Polynomial (E i), aeval (τ i) P = g) :
    ∀ i ≤ N, ∀ g ∈ E i, HasTowerDecompositionAt v (p := p) (E 0) τ c' i g := by
  intro i
  induction i with
  | zero =>
    intro _ g hg
    exact hasTowerDecompositionAt_zero v (E 0) τ c' g hg
  | succ i ih =>
    intro hi g hg
    obtain ⟨P, hP⟩ := hrep i (by omega) g hg
    exact hasTowerDecompositionAt_succ v (E 0) (E i) τ c' i (hτp i (by omega)) (hstep i (by omega))
      (ih (by omega)) g P hP

lemma exists_bounded_expansion_of_hasTowerDecompositionAt [Desingularization.PerfectBaseField k] (n : ℕ) (τ : ℕ → K) (c' : ℝ≥0) (g : K)
    (hd : HasTowerDecompositionAt v (p := p) (pthPowerField (k := k) p) τ c' n g) :
    ∃ a : (Fin n → Fin p) → K, g = ∑ I, evalMonomial (fun i : Fin n => τ i) I * a I ^ p ∧
      ∀ I, v (evalMonomial (fun i : Fin n => τ i) I * a I ^ p) ≤ c' ^ (n * (p - 1)) * v g := by
  classical
  obtain ⟨ι, _, J, b, hb, hJ, hsum, hbd⟩ := hd
  let κ : ι → (Fin n → Fin p) := fun t i => ⟨J t i, hJ t i⟩
  have hmon : ∀ t, ∏ j ∈ Finset.range n, τ j ^ J t j = evalMonomial (fun i : Fin n => τ i) (κ t) := by
    intro t
    rw [Finset.prod_range]
    rfl
  let s : (Fin n → Fin p) → K := fun I => ∑ t ∈ Finset.univ.filter (fun t => κ t = I), b t
  have hs : ∀ I, s I ∈ pthPowerField (k := k) p := fun I => sum_mem fun t _ => hb t
  choose a ha using fun I => (mem_pthPowerField_iff (k := k) p (s I)).1 (hs I)
  refine ⟨a, ?_, fun I => ?_⟩
  · rw [hsum]
    simp only [hmon, ha, s, Finset.mul_sum]
    rw [← Finset.sum_fiberwise Finset.univ κ]
    refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun t ht => ?_
    rw [(Finset.mem_filter.mp ht).2]
  · rw [ha, Finset.mul_sum]
    apply Valuation.map_sum_le
    intro t ht
    rw [← (Finset.mem_filter.mp ht).2, ← hmon]
    exact hbd t

end Desingularization.LogResolution.AlgClosedValuedFields.OrthogonalPBasisTaylor

end BoundedTowerExpansion

end BoundedTowerExpansion

open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.OrthogonalPBasisTaylor

variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K]

lemma exists_one_lt_pow_le (m : ℕ) (c : ℝ≥0) (hc : 1 < c) : ∃ c' : ℝ≥0, 1 < c' ∧ c' ^ m ≤ c := by
  by_cases hm : m = 0
  · exact ⟨2, one_lt_two, by simp [hm]; exact hc.le⟩
  · refine ⟨c ^ ((m : ℝ)⁻¹), NNReal.one_lt_rpow hc (by positivity), ?_⟩
    rw [NNReal.rpow_inv_natCast_pow c hm]

lemma exists_aeval_eq_of_mem_adjoin_simple (E : IntermediateField k K) (α g : K) (hint : IsIntegral E α)
    (hg : g ∈ E⟮α⟯) : ∃ P : Polynomial E, aeval α P = g := by
  have h1 : g ∈ (E⟮α⟯).toSubalgebra := hg
  rw [adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic,
    Algebra.adjoin_singleton_eq_range_aeval] at h1
  obtain ⟨P, hP⟩ := h1
  exact ⟨P, hP⟩

lemma aeval_sub_comp_X_add_C (E : IntermediateField k K) (α h : K) (hh : h ∈ E) (P : Polynomial E) :
    aeval (α - h) (P.comp (X + C ⟨h, hh⟩)) = aeval α P := by
  rw [aeval_comp]
  congr 1
  simp

lemma distToIntermediateField_le_sub_of_mem (v : Valuation K ℝ≥0) (E : IntermediateField k K) (x h : K) (hh : h ∈ E) :
    distToIntermediateField v E x ≤ distToIntermediateField v E (x - h) := by
  apply le_distToIntermediateField
  intro h' hh'
  rw [sub_sub]
  exact distToIntermediateField_le v E x _ (add_mem hh hh')

lemma distToIntermediateField_pos_of_derivation_eq_one (v : Valuation K ℝ≥0) (E : IntermediateField k K) (x : K)
    (D : Derivation k K K) (C : ℝ≥0) (hC : ∀ g, v (D g) ≤ C * v g) (hE : E ≤ derivationKernel D)
    (hx : D x = 1) : 0 < distToIntermediateField v E x := by
  have hC0 : 0 < C := by
    by_contra h0; push Not at h0
    have := hC x; rw [hx, map_one] at this
    have : (1 : ℝ≥0) ≤ 0 := this.trans (by rw [nonpos_iff_eq_zero.mp h0, zero_mul])
    exact absurd this (by norm_num)
  refine lt_of_lt_of_le (inv_pos.mpr hC0) (le_distToIntermediateField v E x _ fun h hh => ?_)
  have h1 := hC (x - h)
  have hDh : D h = 0 := (mem_derivationKernel_iff D h).mp (hE hh)
  rw [map_sub, hx, hDh, sub_zero, map_one] at h1
  rw [inv_le_iff_one_le_mul₀' hC0]
  exact h1

end Desingularization.LogResolution.AlgClosedValuedFields.OrthogonalPBasisTaylor
