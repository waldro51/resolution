module

public import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.StableToricRefinement
public import Desingularization.LogResolution.ThickLocalUniformization.HenselValuesClosure
public import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.HenselizationSubalgebra
public import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.ChartDescentOfMonomials
public import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.MonomialProperties
public import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.ChartsOfAffineModels
public import Desingularization.LogResolution.ValuationCharts.FFiniteCharts.PointsNearCoordinates

@[expose] public section

section GaussTuples

open IntermediateField
open scoped NNReal
universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts Desingularization.LogResolution.ThickLocalUniformization.henselValues Desingularization.LogResolution.FFiniteRings.SharpClosureProperties
open Desingularization.LogResolution.PushedBall (normValuation adjoinTuple IsGaussTuple)

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
open Polynomial

section
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0} {K : IntermediateField k Ω}

def evalTuple (K : IntermediateField k Ω) {N : ℕ} (a : Fin N → Ω) (P : MvPolynomial (Fin N) K) : Ω := MvPolynomial.eval₂ (K.val : K →+* Ω) a P

theorem exists_eq_evalTuple_div_of_mem_sup_adjoin {N : ℕ} {a : Fin N → Ω} {ψ : Ω} (hψ : ψ ∈ K ⊔ adjoin k (Set.range a)) : ∃ P Q : MvPolynomial (Fin N) K, ψ = evalTuple K a P / evalTuple K a Q := by
  let T : Subalgebra k Ω := ((MvPolynomial.aeval a : MvPolynomial (Fin N) K →ₐ[K] Ω).range).restrictScalars k
  have hT : ∀ x ∈ T, ∃ P : MvPolynomial (Fin N) K, x = evalTuple K a P := by
    rintro x ⟨P, rfl⟩
    exact ⟨P, by show MvPolynomial.aeval a P = _; rw [MvPolynomial.aeval_def]; rfl⟩
  have hle : K ⊔ adjoin k (Set.range a) ≤ IntermediateField.adjoin k (T : Set Ω) := by
    refine sup_le (fun x hx => subset_adjoin k _ ?_) ((IntermediateField.adjoin_le_iff).2 ?_)
    · exact ⟨MvPolynomial.C ⟨x, hx⟩, by simp⟩
    · rintro _ ⟨i, rfl⟩
      exact subset_adjoin k _ ⟨MvPolynomial.X i, by simp⟩
  obtain ⟨g, hg, h, hh, rfl⟩ := AdjoinFractions.mem_adjoin_iff_exists_div.1 (hle hψ)
  obtain ⟨P, rfl⟩ := hT g hg
  obtain ⟨Q, rfl⟩ := hT h hh
  exact ⟨P, Q, rfl⟩

theorem evalTuple_le_of_coeff_le {m : ℕ} {b : Fin m → Ω} (hb : ∀ i, w (b i) = 1) (p : MvPolynomial (Fin m) K) (M : ℝ≥0)
    (h : ∀ d, w ((p.coeff d : K) : Ω) ≤ M) : w (evalTuple K b p) ≤ M := by
  rw [evalTuple, MvPolynomial.eval₂_eq]
  refine Valuation.map_sum_le _ fun d _ => ?_
  rw [map_mul, map_prod]
  simp only [map_pow, hb, one_pow, Finset.prod_const_one, mul_one]
  exact h d

theorem finSuccEquiv_rename_succ {R : Type u} [CommRing R] {n : ℕ} (p : MvPolynomial (Fin n) R) :
    MvPolynomial.finSuccEquiv R n (MvPolynomial.rename Fin.succ p) = Polynomial.C p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.finSuccEquiv_apply]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp => simp only [map_mul, MvPolynomial.rename_X, hp, MvPolynomial.finSuccEquiv_X_succ]

theorem isGaussTuple_tail {N : ℕ} {a : Fin (N + 1) → Ω} (hG : Desingularization.LogResolution.PushedBall.IsGaussTuple w K.val a 1) :
    Desingularization.LogResolution.PushedBall.IsGaussTuple w K.val (Fin.tail a) 1 := by
  refine ⟨fun i => hG.1 i.succ, fun p d => ?_⟩
  have h := hG.2 (MvPolynomial.rename Fin.succ p) (d.mapDomain Fin.succ)
  rw [MvPolynomial.coeff_rename_mapDomain _ (Fin.succ_injective _), MvPolynomial.eval₂_rename] at h
  simp only [Pi.one_apply, one_pow, Finset.prod_const_one, mul_one] at h ⊢
  exact h

theorem isGaussVariable_zero_of_isGaussTuple {N : ℕ} {a : Fin (N + 1) → Ω} (hG : Desingularization.LogResolution.PushedBall.IsGaussTuple w K.val a 1) :
    IsGaussVariable w (K ⊔ adjoin k (Set.range (Fin.tail a))) (a 0) := by
  classical
  have ha0 : w (a 0) = 1 := hG.1 0
  have hta : ∀ i, w (Fin.tail a i) = 1 := fun i => hG.1 i.succ
  refine ⟨fun h => by rw [h, map_zero] at ha0; exact zero_ne_one ha0, fun G hGK i => ?_⟩
  rw [ha0, one_pow, mul_one]
  have key : ∀ j, ∃ P Q : MvPolynomial (Fin N) K, evalTuple K (Fin.tail a) Q ≠ 0 ∧
      G.coeff j = evalTuple K (Fin.tail a) P / evalTuple K (Fin.tail a) Q := by
    intro j
    obtain ⟨P, Q, hPQ⟩ := exists_eq_evalTuple_div_of_mem_sup_adjoin (hGK j)
    by_cases hQ : evalTuple K (Fin.tail a) Q = 0
    · refine ⟨0, 1, by simp [evalTuple], ?_⟩
      rw [hPQ, hQ, div_zero]; simp [evalTuple]
    · exact ⟨P, Q, hQ, hPQ⟩
  choose P Q hQ hPQ using key
  set d := G.natDegree
  by_cases hid : d < i
  · rw [G.coeff_eq_zero_of_natDegree_lt hid, map_zero]; exact bot_le
  push Not at hid
  set T := Finset.range (d + 1) with hT
  have hiT : i ∈ T := Finset.mem_range.2 (Nat.lt_succ_of_le hid)
  set evt := evalTuple K (Fin.tail a) with hevt
  have evt_mul : ∀ p q, evt (p * q) = evt p * evt q := fun p q => by simp [evt, evalTuple]
  have evt_prod : ∀ (s : Finset ℕ) (f : ℕ → MvPolynomial (Fin N) K), evt (∏ j ∈ s, f j) = ∏ j ∈ s, evt (f j) :=
    fun s f => by simp [evt, evalTuple, MvPolynomial.eval₂_prod]
  let Qt := ∏ j ∈ T, Q j
  let Pt : ℕ → MvPolynomial (Fin N) K := fun j => P j * ∏ l ∈ T.erase j, Q l
  have hQt : evt Qt ≠ 0 := by rw [evt_prod]; exact Finset.prod_ne_zero_iff.2 fun j _ => hQ j
  have hcoef : ∀ j ∈ T, G.coeff j * evt Qt = evt (Pt j) := by
    intro j hj
    have hQj := hQ j
    show G.coeff j * evt (∏ l ∈ T, Q l) = evt (P j * ∏ l ∈ T.erase j, Q l)
    rw [evt_mul, evt_prod, evt_prod, ← Finset.mul_prod_erase T (fun l => evt (Q l)) hj, hPQ j]
    field_simp
  let F : MvPolynomial (Fin (N + 1)) K := ∑ j ∈ T, MvPolynomial.rename Fin.succ (Pt j) * MvPolynomial.X 0 ^ j
  have hFev : evalTuple K a F = evt Qt * G.eval (a 0) := by
    rw [eval_eq_sum_range, Finset.mul_sum]
    simp only [F, evalTuple, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_rename,
      MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X]
    refine Finset.sum_congr rfl fun j hj => ?_
    change evt (Pt j) * a 0 ^ j = evt Qt * (G.coeff j * a 0 ^ j)
    rw [← hcoef j hj]; ring
  have hFc : ∀ m : Fin N →₀ ℕ, F.coeff (m.cons i) = (Pt i).coeff m := by
    intro m
    rw [← MvPolynomial.finSuccEquiv_coeff_coeff]
    simp only [F, map_sum, map_mul, map_pow, finSuccEquiv_rename_succ, MvPolynomial.finSuccEquiv_X_zero,
      Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single i (fun j _ hji => if_neg (Ne.symm hji)) (fun h => absurd hiT h), if_pos rfl]
  have hP : w (evt (Pt i)) ≤ w (evalTuple K a F) := by
    refine evalTuple_le_of_coeff_le hta _ _ fun m => ?_
    have := hG.2 F (m.cons i)
    simp only [Pi.one_apply, one_pow, Finset.prod_const_one, mul_one] at this
    rw [← hFc]; exact this
  have hw0 : w (evt Qt) ≠ 0 := (map_ne_zero w).2 hQt
  have h1 : w (G.coeff i) * w (evt Qt) ≤ w (G.eval (a 0)) * w (evt Qt) := by
    rw [← map_mul, hcoef i hiT, ← map_mul, mul_comm, ← hFev]; exact hP
  exact le_of_mul_le_mul_right h1 (pos_iff_ne_zero.2 hw0)

theorem range_append {N M : ℕ} (a : Fin N → Ω) (c : Fin M → Ω) :
    Set.range (Fin.append a c) = Set.range a ∪ Set.range c := by
  ext x; constructor
  · rintro ⟨i, rfl⟩
    induction i using Fin.addCases with
    | left j => left; exact ⟨j, (Fin.append_left a c j).symm⟩
    | right j => right; exact ⟨j, (Fin.append_right a c j).symm⟩
  · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨Fin.castAdd M j, Fin.append_left a c j⟩
    · exact ⟨Fin.natAdd N j, Fin.append_right a c j⟩

theorem range_snoc {n : ℕ} (v : Fin n → Ω) (l : Ω) :
    Set.range (Fin.snoc v l : Fin (n + 1) → Ω) = insert l (Set.range v) := by
  rw [Fin.snoc_eq_cons_rotate]
  rw [show (fun i => (Fin.cons l v : Fin (n + 1) → Ω) (finRotate _ i)) =
    (Fin.cons l v : Fin (n + 1) → Ω) ∘ (finRotate (n + 1)) from rfl,
    (finRotate (n + 1)).surjective.range_comp, Fin.range_cons]

theorem isGaussTuple_comp_equiv {n : ℕ} {u : Fin n → Ω} (hG : Desingularization.LogResolution.PushedBall.IsGaussTuple w K.val u 1) (e : Fin n ≃ Fin n) :
    Desingularization.LogResolution.PushedBall.IsGaussTuple w K.val (u ∘ e) 1 := by
  refine ⟨fun i => hG.1 (e i), fun p d => ?_⟩
  have h := hG.2 (MvPolynomial.rename e p) (d.mapDomain e)
  rw [MvPolynomial.coeff_rename_mapDomain _ e.injective, MvPolynomial.eval₂_rename] at h
  simp only [Pi.one_apply, one_pow, Finset.prod_const_one, mul_one] at h ⊢
  exact h

theorem isGaussTuple_isGaussVariable_of_snoc {n : ℕ} {v : Fin n → Ω} {l : Ω} (hG : Desingularization.LogResolution.PushedBall.IsGaussTuple w K.val (Fin.snoc v l : Fin (n + 1) → Ω) 1) :
    Desingularization.LogResolution.PushedBall.IsGaussTuple w K.val v 1 ∧ IsGaussVariable w (K ⊔ adjoin k (Set.range v)) l ∧ w l = 1 := by
  have hc : (Fin.snoc v l : Fin (n + 1) → Ω) ∘ (finRotate (n + 1)).symm = (Fin.cons l v : Fin (n + 1) → Ω) := by
    funext i
    have := congrFun (Fin.snoc_eq_cons_rotate v l) ((finRotate (n + 1)).symm i)
    rw [Function.comp_apply, this, Equiv.apply_symm_apply]
  have h' := isGaussTuple_comp_equiv hG (finRotate (n + 1)).symm
  rw [hc] at h'
  refine ⟨?_, ?_, ?_⟩
  · have := isGaussTuple_tail h'; rwa [Fin.tail_cons] at this
  · have := isGaussVariable_zero_of_isGaussTuple h'; rwa [Fin.tail_cons, Fin.cons_zero] at this
  · have := h'.1 0; rwa [Fin.cons_zero] at this

theorem sup_adjoin_insert (R₀ : Subalgebra k Ω) (S : Set Ω) (l : Ω) :
    R₀ ⊔ Algebra.adjoin k (insert l S) = R₀ ⊔ Algebra.adjoin k S ⊔ Algebra.adjoin k {l} := by
  apply le_antisymm
  · refine sup_le (le_sup_left.trans le_sup_left) (Algebra.adjoin_le ?_)
    rintro x (rfl | hx)
    · exact (le_sup_right : Algebra.adjoin k {x} ≤ _) (Algebra.subset_adjoin rfl)
    · exact (le_sup_left : R₀ ⊔ Algebra.adjoin k S ≤ _)
        ((le_sup_right : Algebra.adjoin k S ≤ R₀ ⊔ _) (Algebra.subset_adjoin hx))
  · refine sup_le (sup_le le_sup_left ((Algebra.adjoin_mono (Set.subset_insert l S)).trans le_sup_right))
      ((Algebra.adjoin_mono (Set.singleton_subset_iff.2 (Set.mem_insert l S))).trans le_sup_right)

theorem range_aeval_infinite_and_pairwise_sub_eq_one {ω : Ω} (hω : ∀ g : Polynomial k, g ≠ 0 → w (aeval ω g) = 1) :
    (Set.range fun g : Polynomial k => aeval ω g).Infinite ∧
    (∀ s ∈ Set.range (fun g : Polynomial k => aeval ω g), w s ≤ 1) ∧
    ∀ s ∈ Set.range (fun g : Polynomial k => aeval ω g), ∀ s' ∈ Set.range (fun g : Polynomial k => aeval ω g),
      s ≠ s' → w (s - s') = 1 := by
  refine ⟨Set.infinite_range_of_injective fun g g' h => ?_, ?_, ?_⟩
  · by_contra hne
    have h1 := hω (g - g') (sub_ne_zero.2 hne)
    rw [map_sub, h, sub_self, map_zero] at h1; exact zero_ne_one h1
  · rintro _ ⟨g, rfl⟩
    by_cases hg : g = 0
    · simp [hg]
    · exact (hω g hg).le
  · rintro _ ⟨g, rfl⟩ _ ⟨g', rfl⟩ hne
    rw [← map_sub]
    exact hω _ (sub_ne_zero.2 fun h => hne (by rw [h]))

end

end Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization

end GaussTuples

section StabilityCriteria

open IntermediateField
open scoped NNReal
universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts Desingularization.LogResolution.ThickLocalUniformization.henselValues Desingularization.LogResolution.FFiniteRings.SharpClosureProperties
open Desingularization.LogResolution.PushedBall (normValuation adjoinTuple IsGaussTuple)

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
open Polynomial

variable {κ : Subfield Ω} {K : IntermediateField k Ω} [CompleteSpace Ω]

theorem mem_localHenselization_of_mem_closure_adjoinTuple (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) (p : ℕ) [Fact p.Prime] [CharP Ω p] {C : ValuationChart (normValuation Ω) K}
    (hC : C.IsCenterOfFiniteType κ) {ω : Ω} (hω : ∀ g : Polynomial k, g ≠ 0 → normValuation Ω (aeval ω g) = 1) :
    ∀ (M N : ℕ) (a : Fin N → Ω) (c : Fin M → Ω), ω ∈ Set.range a → Desingularization.LogResolution.PushedBall.IsGaussTuple (normValuation Ω) K.val (Fin.append a c) 1 → ∀ z,
      z ∈ localHenselization κ (C.R ⊔ Algebra.adjoin k (Set.range (Fin.append a c))) → z ∈ closure (adjoinTuple K a : Set Ω) →
      z ∈ localHenselization κ (C.R ⊔ Algebra.adjoin k (Set.range a))
  | 0, N, a, c, _, _, z, hz, _ => by
    have : Set.range (Fin.append a c) = Set.range a := by
      rw [range_append, Set.range_eq_empty c, Set.union_empty]
    rwa [this] at hz
  | M + 1, N, a, c, hωa, hG, z, hz, hza => by
    have e : Fin.append a c = Fin.snoc (Fin.append a (Fin.init c)) (c (Fin.last M)) := by
      rw [← Fin.append_snoc, Fin.snoc_init_self]
    have hG2 : Desingularization.LogResolution.PushedBall.IsGaussTuple (normValuation Ω) K.val (Fin.snoc (Fin.append a (Fin.init c)) (c (Fin.last M)) : Fin (N + M + 1) → Ω) 1 := e ▸ hG
    obtain ⟨hGi, hGl, hl1⟩ := isGaussTuple_isGaussVariable_of_snoc hG2
    have hz2 : z ∈ localHenselization κ (C.R ⊔ Algebra.adjoin k
        (Set.range (Fin.snoc (Fin.append a (Fin.init c)) (c (Fin.last M)) : Fin (N + M + 1) → Ω))) := e ▸ hz
    rw [range_snoc, sup_adjoin_insert] at hz2
    have hωv : ω ∈ Set.range (Fin.append a (Fin.init c)) := by rw [range_append]; exact Or.inl hωa
    refine mem_localHenselization_of_mem_closure_adjoinTuple hk p hC hω M N a (Fin.init c) hωa hGi z ?_ hza
    have H := isBoundedAlgebraOverGround_centerRing_sup_adjoin hk p hC hGi
    obtain ⟨h1, -, h3⟩ := range_aeval_infinite_and_pairwise_sub_eq_one hω
    refine LocalHenselization.mem_localHenselizationOver_of_mem_sup_adjoin κ (adjoinTuple K (Fin.append a (Fin.init c))).toSubfield (normValuation Ω) coe_normValuation_eq_norm _ H.le (by rw [centerSubring_eq_centerSubalgebra_toSubring]; exact H.ground_le_centerSubalgebra) (fun x hx => ?_) _
      (le_of_eq (normValuation_eq_one_iff.1 hl1)) (fun P hP i => normValuation_le_iff.1 ?_) _ h1 ?_ (fun s hs s' hs' hn => normValuation_eq_one_iff.1 (h3 s hs s' hs' hn)) hz2
      (closure_mono ?_ hza)
    · have : C.R ⊔ Algebra.adjoin k (Set.range (Fin.append a (Fin.init c))) ≤ (adjoinTuple K (Fin.append a (Fin.init c))).toSubalgebra :=
        sup_le (fun f hf => (le_sup_left : K ≤ adjoinTuple K _) (C.mem_of_mem_centerRing hf))
          (Algebra.adjoin_le fun x hx => (le_sup_right : adjoin k _ ≤ adjoinTuple K _) (subset_adjoin k _ hx))
      exact this hx
    · have := hGl.2 P hP i
      rwa [hl1, one_pow, mul_one] at this
    · rintro _ ⟨g, rfl⟩
      exact (le_sup_right : Algebra.adjoin k _ ≤ _)
        (Algebra.adjoin_mono (Set.singleton_subset_iff.2 hωv) (Polynomial.aeval_mem_adjoin_singleton k ω))
    · refine SetLike.coe_subset_coe.2 (sup_le_sup_left (adjoin.mono _ _ _ ?_) K)
      rw [range_append]; exact Set.subset_union_left

omit [CompleteSpace Ω] in
theorem normValuation_aeval_eq_one (hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1) {F : IntermediateField k Ω}
    {x : Ω} (hG : IsGaussVariable (normValuation Ω) F x) (hx : normValuation Ω x = 1) (g : Polynomial k) (hg : g ≠ 0) : normValuation Ω (aeval x g) = 1 := by
  rw [← eval_map_algebraMap]
  apply le_antisymm
  · rw [eval_eq_sum_range]
    refine Valuation.map_sum_le _ fun i _ => ?_
    rw [map_mul, map_pow, hx, one_pow, mul_one, coeff_map]
    by_cases h : g.coeff i = 0
    · rw [h, map_zero, map_zero]; exact zero_le_one
    · exact (hw _ h).le
  · have h := hG.2 (g.map (algebraMap k Ω)) (fun i => by rw [coeff_map]; exact F.algebraMap_mem _) g.natDegree
    rw [hx, one_pow, mul_one, coeff_map] at h
    rw [show g.coeff g.natDegree = g.leadingCoeff from rfl, hw _ (leadingCoeff_ne_zero.2 hg)] at h
    exact h

theorem stabilityCriteria_of_chartGroundedOfDenOverOrLE [IsAlgClosed Ω] (p : ℕ) [Fact p.Prime] [CharP Ω p] (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω))
    (hD : ChartGroundedOfDenOverOrLE k Ω (normValuation Ω)) : StabilityCriteria k Ω := by
  intro κ K C hC N a g hGa hg hga hl
  have H := isBoundedAlgebraOverGround_centerRing_sup_adjoin hk p hC hGa
  have hin : ∀ f ∈ C.R, f ∈ localHenselization κ (C.R ⊔ Algebra.adjoin k (Set.range a)) := fun f hf =>
    H.mem_henselizationSubalgebra_iff.1 (H.le_henselizationSubalgebra ((le_sup_left : C.R ≤ C.R ⊔ _) hf))
  have h1 : IsStableOnGenerators κ C a g ↔ IsStableOnHenselization κ C a g := by
    simp only [IsStableOnGenerators, centerRingAdjoin, localHenselization_centerSubalgebra]
    constructor
    · rintro ⟨h1, h3⟩
      exact isStableOnHenselization_of_maps_mem C H g hg hga hl (fun f hf => H.mem_henselizationSubalgebra_iff.2 (h1 f hf).1) (fun f hf => H.mem_henselizationSubalgebra_iff.2 (h1 f hf).2)
        (fun i => H.mem_henselizationSubalgebra_iff.2 (h3 i))
    · rintro ⟨hS, h3⟩
      refine ⟨fun f hf => ⟨?_, ?_⟩, h3⟩
      · rw [← hS]; exact ⟨f, hin f hf, rfl⟩
      · have := hin f hf
        rw [← hS] at this
        obtain ⟨y, hy, rfl⟩ := this
        rwa [g.symm_apply_apply]
  refine ⟨h1, fun C' hT hS => ?_, fun M c g' hN hGac hK => ?_⟩
  · obtain ⟨hSt, -⟩ := h1.1 hS
    have H' := isBoundedAlgebraOverGround_centerRing_sup_adjoin hk p ((hD κ K C').2 C hC hT.1) hGa
    simp only [IsStableOnGenerators, centerRingAdjoin, localHenselization_centerSubalgebra] at hS ⊢
    obtain ⟨hs1, hs3⟩ := hS
    have hsub : ∀ z ∈ localHenselization κ (C.R ⊔ Algebra.adjoin k (Set.range a)), z ∈ H'.henselizationSubalgebra := fun z hz =>
      H'.mem_henselizationSubalgebra_iff.2 (localHenselization_mono κ (sup_le_sup_right hT.1.centerRing_le _) hz)
    obtain ⟨hA, hA'⟩ := map_mem_of_isToricRefinement hT H' g hg (fun f hf => hsub _ (hs1 f hf).1) (fun i => hsub _ (hs3 i))
    have h3s : ∀ i, g.symm (C.x i) / C.x i ∈ H'.henselizationSubalgebra := by
      intro i
      have hu1 : ‖g (C.x i) / C.x i‖ = 1 := by rw [norm_div, hg, div_self (norm_ne_zero_iff.2 (C.monomialCoords_ne_zero i))]
      have hui := H.mem_henselizationSubalgebra_iff.1 (H.inv_mem (H.mem_henselizationSubalgebra_iff.2 (hs3 i)) hu1)
      rw [← hSt] at hui
      obtain ⟨y, hy, hyeq⟩ := hui
      have : g.symm (C.x i) / C.x i = y := by
        apply g.injective; rw [hyeq, map_div₀, g.apply_symm_apply, inv_div]
      rw [this]; exact hsub _ hy
    obtain ⟨hB, -⟩ := map_mem_of_isToricRefinement hT H' g.symm (norm_symm_apply_of_isometry hg) (fun f hf => hsub _ (hs1 f hf).2) h3s
    exact ⟨fun f hf => ⟨H'.mem_henselizationSubalgebra_iff.1 (hA f hf), H'.mem_henselizationSubalgebra_iff.1 (hB f hf)⟩, fun j => H'.mem_henselizationSubalgebra_iff.1 (hA' j)⟩
  · have hrange : Set.range a ⊆ Set.range (Fin.append a c) := by
      rw [range_append]; exact Set.subset_union_left
    have hmono := localHenselization_mono κ (sup_le_sup_left (Algebra.adjoin_mono (R := k) hrange) C.R)
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
    have hkey := mem_localHenselization_of_mem_closure_adjoinTuple hk p hC (normValuation_aeval_eq_one (valuation_algebraMap_eq_one p hk) (isGaussVariable_zero_of_isGaussTuple hGa) (hGa.1 0)) M _ a c ⟨0, rfl⟩ hGac
    simp only [IsStableOnGenerators, centerRingAdjoin, localHenselization_centerSubalgebra]
    constructor
    · rintro ⟨h1', h3'⟩
      refine ⟨fun f hf => ⟨?_, ?_⟩, fun i => ?_⟩
      · obtain ⟨he, -, hh, -⟩ := hK f (C.mem_of_mem_centerRing hf)
        refine hkey _ ?_ hh
        rw [← he]; exact (h1' f hf).1
      · obtain ⟨-, he', -, hh'⟩ := hK f (C.mem_of_mem_centerRing hf)
        refine hkey _ ?_ hh'
        rw [← he']; exact (h1' f hf).2
      · have hxK := C.mem_of_mem_centerRing (C.x_mem i).1
        obtain ⟨he, -, hh, -⟩ := hK _ hxK
        refine hkey _ (by rw [← he]; exact h3' i) ?_
        exact map_mem_closure (f := fun z => z / C.x i) (continuous_id.div_const _) hh
          fun y hy => div_mem hy ((le_sup_left : K ≤ adjoinTuple K a) hxK)
    · rintro ⟨h1', h3'⟩
      refine ⟨fun f hf => ?_, fun i => ?_⟩
      · obtain ⟨he, he', -, -⟩ := hK f (C.mem_of_mem_centerRing hf)
        rw [he, he']; exact ⟨hmono (h1' f hf).1, hmono (h1' f hf).2⟩
      · obtain ⟨he, -, -, -⟩ := hK _ (C.mem_of_mem_centerRing (C.x_mem i).1)
        rw [he]; exact hmono (h3' i)

end Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization

end StabilityCriteria

section IntegralFractions

section LaurentMonomialFractions

open IntermediateField
open scoped NNReal
universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts Desingularization.LogResolution.ThickLocalUniformization.henselValues Desingularization.LogResolution.FFiniteRings.SharpClosureProperties
open Desingularization.LogResolution.PushedBall (normValuation adjoinTuple IsGaussTuple)

namespace IntegralFractions
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem norm_add_lt_of_lt {a b : Ω} {c : ℝ} (ha : ‖a‖ < c) (hb : ‖b‖ < c) : ‖a + b‖ < c :=
  lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max a b) (max_lt ha hb)

theorem norm_add_le_of_le {a b : Ω} {c : ℝ} (ha : ‖a‖ ≤ c) (hb : ‖b‖ ≤ c) : ‖a + b‖ ≤ c :=
  (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)

def IsNearOne (z : Ω) : Prop := ‖z - 1‖ < 1

theorem IsNearOne.norm_eq_one {z : Ω} (h : IsNearOne z) : ‖z‖ = 1 := by
  have h1 : ‖(1 : Ω)‖ = 1 := norm_one
  have : z = 1 + (z - 1) := by ring
  rw [this, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [h1]; exact (ne_of_lt h).symm), h1]
  exact max_eq_left h.le

theorem IsNearOne.mul {z z' : Ω} (h : IsNearOne z) (h' : IsNearOne z') : IsNearOne (z * z') := by
  have : z * z' - 1 = z * (z' - 1) + (z - 1) := by ring
  unfold IsNearOne; rw [this]
  exact norm_add_lt_of_lt (by rw [norm_mul, h.norm_eq_one, one_mul]; exact h') h

theorem IsNearOne.inv {z : Ω} (h : IsNearOne z) : IsNearOne z⁻¹ := by
  have hz : z ≠ 0 := by
    intro h0; have := h.norm_eq_one; rw [h0, norm_zero] at this; exact zero_ne_one this
  have : z⁻¹ - 1 = -(z - 1) / z := by field_simp; ring
  unfold IsNearOne; rw [this, norm_div, norm_neg, h.norm_eq_one, div_one]; exact h

theorem IsNearOne.pow {z : Ω} (h : IsNearOne z) (n : ℕ) : IsNearOne (z ^ n) := by
  induction n with
  | zero => unfold IsNearOne; simp
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem IsNearOne.zpow {z : Ω} (h : IsNearOne z) (n : ℤ) : IsNearOne (z ^ n) := by
  rcases n with n | n
  · rw [Int.ofNat_eq_natCast, zpow_natCast]; exact h.pow n
  · rw [zpow_negSucc]; exact (h.pow _).inv

theorem IsNearOne.prod {ι : Type} (s : Finset ι) (f : ι → Ω) (h : ∀ i ∈ s, IsNearOne (f i)) : IsNearOne (∏ i ∈ s, f i) :=
  Finset.prod_induction f IsNearOne (fun _ _ ha hb => ha.mul hb) (by unfold IsNearOne; simp) h

section
variable {R : Subalgebra k Ω} (π : R →ₐ[k] Ω)

def IsFractionDefinedAt (s : Ω) : Prop := ∃ a b : R, π b ≠ 0 ∧ s = (a : Ω) / b

open Classical in
noncomputable def evalFraction (s : Ω) : Ω :=
  if h : IsFractionDefinedAt π s then π h.choose / π h.choose_spec.choose else 0

variable {π}

theorem coe_ne_zero_of_apply_ne_zero {b : R} (hb : π b ≠ 0) : (b : Ω) ≠ 0 := by
  intro h; apply hb; rw [show b = 0 from Subtype.ext h, map_zero]

theorem evalFraction_eq_of_eq_div {s : Ω} {a b : R} (hb : π b ≠ 0) (hs : s = (a : Ω) / b) : evalFraction π s = π a / π b := by
  have hg : IsFractionDefinedAt π s := ⟨a, b, hb, hs⟩
  rw [evalFraction, dif_pos hg]
  obtain ⟨hb', hs'⟩ := hg.choose_spec.choose_spec
  set a' := hg.choose
  set b' := hg.choose_spec.choose
  have h1 : (a : Ω) * b' = a' * b := by
    rw [← div_eq_div_iff (coe_ne_zero_of_apply_ne_zero hb) (coe_ne_zero_of_apply_ne_zero hb'), ← hs, ← hs']
  have h2 : a * b' = a' * b := Subtype.ext h1
  have h3 := congrArg π h2
  rw [map_mul, map_mul] at h3
  rw [div_eq_div_iff hb' hb]; exact h3.symm

theorem isFractionDefinedAt_coe (r : R) : IsFractionDefinedAt π r := ⟨r, 1, by rw [map_one]; exact one_ne_zero, by simp⟩

theorem evalFraction_coe (r : R) : evalFraction π r = π r := by
  rw [evalFraction_eq_of_eq_div (a := r) (b := 1) (by rw [map_one]; exact one_ne_zero) (by simp), map_one, div_one]

theorem isFractionDefinedAt_add {s t : Ω} (hs : IsFractionDefinedAt π s) (ht : IsFractionDefinedAt π t) : IsFractionDefinedAt π (s + t) ∧ evalFraction π (s + t) = evalFraction π s + evalFraction π t := by
  obtain ⟨a, b, hb, rfl⟩ := hs
  obtain ⟨c, d, hd, rfl⟩ := ht
  have hbd : π (b * d) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hb hd
  have he : (a : Ω) / b + c / d = ((a * d + b * c : R) : Ω) / ((b * d : R) : Ω) := by
    push_cast; field_simp [coe_ne_zero_of_apply_ne_zero hb, coe_ne_zero_of_apply_ne_zero hd]
  refine ⟨⟨_, _, hbd, he⟩, ?_⟩
  rw [evalFraction_eq_of_eq_div hbd he, evalFraction_eq_of_eq_div hb rfl, evalFraction_eq_of_eq_div hd rfl]
  simp only [map_add, map_mul]; field_simp

theorem isFractionDefinedAt_mul {s t : Ω} (hs : IsFractionDefinedAt π s) (ht : IsFractionDefinedAt π t) : IsFractionDefinedAt π (s * t) ∧ evalFraction π (s * t) = evalFraction π s * evalFraction π t := by
  obtain ⟨a, b, hb, rfl⟩ := hs
  obtain ⟨c, d, hd, rfl⟩ := ht
  have hbd : π (b * d) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hb hd
  have he : (a : Ω) / b * (c / d) = ((a * c : R) : Ω) / ((b * d : R) : Ω) := by
    push_cast; field_simp [coe_ne_zero_of_apply_ne_zero hb, coe_ne_zero_of_apply_ne_zero hd]
  refine ⟨⟨_, _, hbd, he⟩, ?_⟩
  rw [evalFraction_eq_of_eq_div hbd he, evalFraction_eq_of_eq_div hb rfl, evalFraction_eq_of_eq_div hd rfl]
  simp only [map_mul]; field_simp

theorem isFractionDefinedAt_div {s t : Ω} (hs : IsFractionDefinedAt π s) (ht : IsFractionDefinedAt π t) (h0 : evalFraction π t ≠ 0) :
    IsFractionDefinedAt π (s / t) ∧ evalFraction π (s / t) = evalFraction π s / evalFraction π t := by
  obtain ⟨a, b, hb, rfl⟩ := hs
  obtain ⟨c, d, hd, rfl⟩ := ht
  rw [evalFraction_eq_of_eq_div hd rfl] at h0
  have hc : π c ≠ 0 := fun h => h0 (by rw [h, zero_div])
  have hbc : π (b * c) ≠ 0 := by rw [map_mul]; exact mul_ne_zero hb hc
  have he : (a : Ω) / b / (c / d) = ((a * d : R) : Ω) / ((b * c : R) : Ω) := by
    push_cast; field_simp [coe_ne_zero_of_apply_ne_zero hb, coe_ne_zero_of_apply_ne_zero hd, coe_ne_zero_of_apply_ne_zero hc]
  refine ⟨⟨_, _, hbc, he⟩, ?_⟩
  rw [evalFraction_eq_of_eq_div hbc he, evalFraction_eq_of_eq_div hb rfl, evalFraction_eq_of_eq_div hd rfl]
  simp only [map_mul]; field_simp
end

end IntegralFractions

namespace IntegralFractions
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem prod_zpow_eq_div {r : ℕ} (z : Fin r → Ω) (hz : ∀ j, z j ≠ 0) (a : Fin r → ℤ) :
    ∏ j, z j ^ a j = (∏ j, z j ^ (a j).toNat) / ∏ j, z j ^ (-a j).toNat := by
  rw [← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ (hz j), Int.toNat_sub_toNat_neg]

variable {K : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) K)

def monomialCoord (j : Fin C.r) : C.R := ⟨C.x j, (C.x_mem j).1⟩

noncomputable def monomialNumerator (a : Fin C.r → ℤ) : C.R := ∏ j, monomialCoord C j ^ (a j).toNat

noncomputable def monomialDenominator (a : Fin C.r → ℤ) : C.R := ∏ j, monomialCoord C j ^ (-a j).toNat

theorem coe_monomialNumerator (a : Fin C.r → ℤ) : (monomialNumerator C a : Ω) = ∏ j, C.x j ^ (a j).toNat := by
  simp [monomialNumerator, monomialCoord]

theorem coe_monomialDenominator (a : Fin C.r → ℤ) : (monomialDenominator C a : Ω) = ∏ j, C.x j ^ (-a j).toNat := by
  simp [monomialDenominator, monomialCoord]

theorem laurentMonomial_eq_div (a : Fin C.r → ℤ) : laurentMonomial C.x a = (monomialNumerator C a : Ω) / monomialDenominator C a := by
  rw [coe_monomialNumerator, coe_monomialDenominator, laurentMonomial]; exact prod_zpow_eq_div _ C.monomialCoords_ne_zero a

variable {C} {π : C.R →ₐ[k] Ω}

theorem norm_apply_monomialCoord (hπ : IsValuationPoint C.R C.x π) (j : Fin C.r) : ‖π (monomialCoord C j)‖ = ‖C.x j‖ := hπ.2 j (monomialCoord C j) rfl

theorem apply_monomialCoord_ne_zero (hπ : IsValuationPoint C.R C.x π) (j : Fin C.r) : π (monomialCoord C j) ≠ 0 := by
  intro h; have := norm_apply_monomialCoord hπ j; rw [h, norm_zero] at this
  exact C.monomialCoords_ne_zero j (norm_eq_zero.1 this.symm)

theorem map_prod_monomialCoord_pow (n : Fin C.r → ℕ) : π (∏ j, monomialCoord C j ^ n j) = ∏ j, π (monomialCoord C j) ^ n j := by
  rw [map_prod]; simp only [map_pow]

theorem apply_monomialDenominator_ne_zero (hπ : IsValuationPoint C.R C.x π) (a : Fin C.r → ℤ) : π (monomialDenominator C a) ≠ 0 := by
  rw [monomialDenominator, map_prod_monomialCoord_pow]; exact Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (apply_monomialCoord_ne_zero hπ j)

theorem evalFraction_laurentMonomial (hπ : IsValuationPoint C.R C.x π) (a : Fin C.r → ℤ) :
    IsFractionDefinedAt π (laurentMonomial C.x a) ∧ evalFraction π (laurentMonomial C.x a) = ∏ j, π (monomialCoord C j) ^ a j := by
  refine ⟨⟨monomialNumerator C a, monomialDenominator C a, apply_monomialDenominator_ne_zero hπ a, laurentMonomial_eq_div C a⟩, ?_⟩
  rw [evalFraction_eq_of_eq_div (apply_monomialDenominator_ne_zero hπ a) (laurentMonomial_eq_div C a), prod_zpow_eq_div _ (apply_monomialCoord_ne_zero hπ) a, monomialNumerator, monomialDenominator, map_prod_monomialCoord_pow, map_prod_monomialCoord_pow]

theorem norm_evalFraction_laurentMonomial (hπ : IsValuationPoint C.R C.x π) (a : Fin C.r → ℤ) : ‖evalFraction π (laurentMonomial C.x a)‖ = ‖laurentMonomial C.x a‖ := by
  rw [(evalFraction_laurentMonomial hπ a).2, laurentMonomial, norm_prod, norm_prod]
  simp only [norm_zpow, norm_apply_monomialCoord hπ]

theorem norm_evalFraction_laurentMonomial_sub_lt (hπ : IsValuationPoint C.R C.x π) (hB : ∀ j, ‖π (monomialCoord C j) - C.x j‖ < ‖C.x j‖) (a : Fin C.r → ℤ) :
    ‖evalFraction π (laurentMonomial C.x a) - laurentMonomial C.x a‖ < ‖laurentMonomial C.x a‖ := by
  have hx : ∀ j, C.x j ≠ 0 := C.monomialCoords_ne_zero
  set ρ : Fin C.r → Ω := fun j => π (monomialCoord C j) / C.x j
  have hρ : ∀ j, IsNearOne (ρ j) := fun j => by
    unfold IsNearOne
    have : ρ j - 1 = (π (monomialCoord C j) - C.x j) / C.x j := by simp only [ρ]; field_simp [hx j]
    rw [this, norm_div, div_lt_one (norm_pos_iff.2 (hx j))]; exact hB j
  have hN : IsNearOne (∏ j, ρ j ^ a j) := IsNearOne.prod _ _ fun j _ => (hρ j).zpow (a j)
  have hm0 : laurentMonomial C.x a ≠ 0 := by
    rw [laurentMonomial]; exact Finset.prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ (hx j)
  have he : evalFraction π (laurentMonomial C.x a) - laurentMonomial C.x a = (∏ j, ρ j ^ a j - 1) * laurentMonomial C.x a := by
    rw [(evalFraction_laurentMonomial hπ a).2, sub_mul, one_mul, laurentMonomial, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← mul_zpow]; simp only [ρ]; rw [div_mul_cancel₀ _ (hx j)]
  rw [he, norm_mul]
  exact mul_lt_of_lt_one_left (norm_pos_iff.2 hm0) hN

end IntegralFractions

end Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization

end LaurentMonomialFractions

open IntermediateField
open scoped NNReal
universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts Desingularization.LogResolution.ThickLocalUniformization.henselValues Desingularization.LogResolution.FFiniteRings.SharpClosureProperties
open Desingularization.LogResolution.PushedBall (normValuation adjoinTuple IsGaussTuple)

namespace IntegralFractions
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem norm_eq_of_norm_sub_lt {a b : Ω} (h : ‖a - b‖ < ‖a‖) : ‖b‖ = ‖a‖ := by
  have e : b = a + (b - a) := by ring
  have h' : ‖b - a‖ < ‖a‖ := by rw [norm_sub_rev]; exact h
  rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (ne_of_lt h').symm]
  exact max_eq_left h'.le

theorem norm_lt_of_norm_sub_lt {a b : Ω} {c : ℝ} (ha : ‖a‖ < c) (h : ‖a - b‖ < c) : ‖b‖ < c := by
  have e : b = a + -(a - b) := by ring
  rw [e]; exact norm_add_lt_of_lt ha (by rw [norm_neg]; exact h)

variable {K : IntermediateField k Ω} {C : ValuationChart (normValuation Ω) K} {π : C.R →ₐ[k] Ω}

theorem norm_coe_le_one (r : C.R) : ‖(r : Ω)‖ ≤ 1 := normValuation_le_one_iff.1 (C.valuation_le_one r.2)

theorem norm_apply_eq_one_of_norm_eq_one (hπ : IsValuationPoint C.R C.x π) (r : C.R) (h : ‖(r : Ω)‖ = 1) : ‖π r‖ = 1 := by
  have hi : (r : Ω)⁻¹ ∈ C.R := by
    have := inv_mem_centerSubalgebra (w := normValuation Ω) (B := C.R) (by rw [C.centerSubalgebra_centerRing]; exact r.2) (normValuation_eq_one_iff.2 h)
    rwa [C.centerSubalgebra_centerRing] at this
  have hr0 : (r : Ω) ≠ 0 := by intro h0; rw [h0, norm_zero] at h; exact zero_ne_one h
  have hm : r * ⟨_, hi⟩ = 1 := Subtype.ext (by simp [hr0])
  have h1 := congrArg (fun z => ‖π z‖) hm
  simp only [map_mul, norm_mul, map_one, norm_one] at h1
  have a1 := (hπ.1 r).1
  have a2 := (hπ.1 ⟨_, hi⟩).1
  by_contra hne
  have hlt : ‖π r‖ < 1 := lt_of_le_of_ne a1 hne
  have : ‖π r‖ * ‖π ⟨_, hi⟩‖ < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) a2) hlt
  rw [h1] at this; exact lt_irrefl _ this

variable (π) in
def IsIntegralFractionWithResidue (s : Ω) : Prop := IsFractionDefinedAt π s ∧ ‖s‖ ≤ 1 ∧ ‖evalFraction π s‖ ≤ 1 ∧ ∃ r : C.R, ‖s - r‖ < 1 ∧ ‖evalFraction π s - π r‖ < 1

theorem isIntegralFractionWithResidue_coe (hπ : IsValuationPoint C.R C.x π) (r : C.R) : IsIntegralFractionWithResidue π r :=
  ⟨isFractionDefinedAt_coe r, norm_coe_le_one r, by rw [evalFraction_coe]; exact (hπ.1 r).1, r, by simp, by rw [evalFraction_coe]; simp⟩

theorem isIntegralFractionWithResidue_add {s t : Ω} (hs : IsIntegralFractionWithResidue π s) (ht : IsIntegralFractionWithResidue π t) : IsIntegralFractionWithResidue π (s + t) := by
  obtain ⟨gs, ns, vs, r, hr, hvr⟩ := hs
  obtain ⟨gt, nt, vt, r', hr', hvr'⟩ := ht
  obtain ⟨g, hv⟩ := isFractionDefinedAt_add gs gt
  refine ⟨g, norm_add_le_of_le ns nt, by rw [hv]; exact norm_add_le_of_le vs vt, r + r', ?_, ?_⟩
  · have : s + t - ((r + r' : C.R) : Ω) = (s - r) + (t - r') := by push_cast; ring
    rw [this]; exact norm_add_lt_of_lt hr hr'
  · have : evalFraction π (s + t) - π (r + r') = (evalFraction π s - π r) + (evalFraction π t - π r') := by rw [hv, map_add]; ring
    rw [this]; exact norm_add_lt_of_lt hvr hvr'

theorem isIntegralFractionWithResidue_mul (hπ : IsValuationPoint C.R C.x π) {s t : Ω} (hs : IsIntegralFractionWithResidue π s) (ht : IsIntegralFractionWithResidue π t) : IsIntegralFractionWithResidue π (s * t) := by
  obtain ⟨gs, ns, vs, r, hr, hvr⟩ := hs
  obtain ⟨gt, nt, vt, r', hr', hvr'⟩ := ht
  obtain ⟨g, hv⟩ := isFractionDefinedAt_mul gs gt
  refine ⟨g, by rw [norm_mul]; exact mul_le_one₀ ns (norm_nonneg _) nt,
    by rw [hv, norm_mul]; exact mul_le_one₀ vs (norm_nonneg _) vt, r * r', ?_, ?_⟩
  · have : s * t - ((r * r' : C.R) : Ω) = s * (t - r') + (r' : Ω) * (s - r) := by push_cast; ring
    rw [this]
    refine norm_add_lt_of_lt ?_ ?_
    · rw [norm_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ns) hr'
    · rw [norm_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (norm_coe_le_one r')) hr
  · have : evalFraction π (s * t) - π (r * r') = evalFraction π s * (evalFraction π t - π r') + π r' * (evalFraction π s - π r) := by
      rw [hv, map_mul]; ring
    rw [this]
    refine norm_add_lt_of_lt ?_ ?_
    · rw [norm_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) vs) hvr'
    · rw [norm_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (hπ.1 r').1) hvr

variable (π) in
def integralFractionSubalgebra (hπ : IsValuationPoint C.R C.x π) : Subalgebra k Ω where
  carrier := {s | IsIntegralFractionWithResidue π s}
  mul_mem' := fun hs ht => isIntegralFractionWithResidue_mul hπ hs ht
  add_mem' := fun hs ht => isIntegralFractionWithResidue_add hs ht
  algebraMap_mem' := fun c => isIntegralFractionWithResidue_coe hπ (algebraMap k C.R c)

end IntegralFractions

namespace IntegralFractions
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {C : ValuationChart (normValuation Ω) K} {π : C.R →ₐ[k] Ω}

theorem sup_adjoin_le_integralFractionSubalgebra (hπ : IsValuationPoint C.R C.x π) (C' : ValuationChart (normValuation Ω) K) (hx : ∀ i, ∃ a, C'.x i = laurentMonomial C.x a) :
    C.R ⊔ Algebra.adjoin k (Set.range C'.x) ≤ integralFractionSubalgebra π hπ := by
  refine sup_le (fun r hr => isIntegralFractionWithResidue_coe hπ ⟨r, hr⟩) (Algebra.adjoin_le (Set.range_subset_iff.2 fun i => ?_))
  obtain ⟨a, ha⟩ := hx i
  have h1 : ‖C'.x i‖ < 1 := normValuation_lt_one_iff.1 (C'.x_mem i).2
  show IsIntegralFractionWithResidue π (C'.x i)
  rw [ha] at h1 ⊢
  have hv := norm_evalFraction_laurentMonomial hπ a
  refine ⟨(evalFraction_laurentMonomial hπ a).1, h1.le, by rw [hv]; exact h1.le, 0, by simpa using h1, ?_⟩
  simp only [map_zero, sub_zero]; rw [hv]; exact h1

theorem isFractionDefinedAt_and_norm_evalFraction_le_one (hπ : IsValuationPoint C.R C.x π) {S : Subalgebra k Ω} (hS : S ≤ integralFractionSubalgebra π hπ) {f : Ω} (hf : f ∈ centerLocalization (normValuation Ω) S) :
    IsFractionDefinedAt π f ∧ ‖evalFraction π f‖ ≤ 1 ∧ (‖f‖ < 1 → ‖evalFraction π f‖ < 1) ∧
      ((∀ r : C.R, ‖π r - r‖ < 1) → ‖evalFraction π f - f‖ < 1) := by
  obtain ⟨g, hg, h, hh, hh1, rfl⟩ := hf
  obtain ⟨gg, ng, vg, rg, hrg, hvrg⟩ := hS hg
  obtain ⟨gh, nh, vh, rh, hrh, hvrh⟩ := hS hh
  have hh1' : ‖h‖ = 1 := normValuation_eq_one_iff.1 hh1
  have hrh1 : ‖(rh : Ω)‖ = 1 := by rw [norm_eq_of_norm_sub_lt (by rw [hh1']; exact hrh), hh1']
  have hprh := norm_apply_eq_one_of_norm_eq_one hπ rh hrh1
  have hvh1 : ‖evalFraction π h‖ = 1 := by
    rw [norm_eq_of_norm_sub_lt (a := π rh) (by rw [norm_sub_rev, hprh]; exact hvrh), hprh]
  have hvh0 : evalFraction π h ≠ 0 := by intro h0; rw [h0, norm_zero] at hvh1; exact zero_ne_one hvh1
  obtain ⟨gf, hvf⟩ := isFractionDefinedAt_div gg gh hvh0
  refine ⟨gf, by rw [hvf, norm_div, hvh1, div_one]; exact vg, fun hlt => ?_, fun hB => ?_⟩
  · rw [norm_div, hh1', div_one] at hlt
    have hrg1 : ‖(rg : Ω)‖ < 1 := norm_lt_of_norm_sub_lt hlt hrg
    have hp : ‖π rg‖ < 1 := (hπ.1 rg).2 hrg1
    rw [hvf, norm_div, hvh1, div_one]
    have e : evalFraction π g = (evalFraction π g - π rg) + π rg := by ring
    rw [e]; exact norm_add_lt_of_lt hvrg hp
  · have near : ∀ (s : Ω) (r : C.R), ‖s - r‖ < 1 → ‖evalFraction π s - π r‖ < 1 → ‖evalFraction π s - s‖ < 1 := by
      intro s r h1 h2
      have e : evalFraction π s - s = (evalFraction π s - π r) + ((π r - r) + -(s - r)) := by ring
      rw [e]; exact norm_add_lt_of_lt h2 (norm_add_lt_of_lt (hB r) (by rw [norm_neg]; exact h1))
    have hg' := near g rg hrg hvrg
    have hh' := near h rh hrh hvrh
    have hh0 : h ≠ 0 := by intro h0; rw [h0, norm_zero] at hh1'; exact zero_ne_one hh1'
    have e : evalFraction π (g / h) - g / h = ((evalFraction π g - g) * h + -(g * (evalFraction π h - h))) / (evalFraction π h * h) := by
      rw [hvf]; field_simp; ring
    rw [e, norm_div, norm_mul, hvh1, hh1', mul_one, div_one]
    refine norm_add_lt_of_lt ?_ ?_
    · rw [norm_mul, hh1', mul_one]; exact hg'
    · rw [norm_neg, norm_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ng) hh'

end IntegralFractions

open Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization.IntegralFractions

theorem pointsLiftAlongToricRefinement_of_uniformlyClose {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    (p : ℕ) [Fact p.Prime] [CharP Ω p] (hD : ChartGroundedOfDenOverOrLE k Ω (normValuation Ω)) (hU : UniformlyCloseOfGroundClose k Ω (normValuation Ω)) : PointsLiftAlongToricRefinement k Ω := by
  intro K C C' hle hT π hπ
  obtain ⟨hLE, hx, -, -, hR⟩ := hT
  have hST := sup_adjoin_le_integralFractionSubalgebra hπ C' hx
  have hq : ∀ f : C'.R, _ := fun f =>
    isFractionDefinedAt_and_norm_evalFraction_le_one hπ hST (show (f : Ω) ∈ centerLocalization (normValuation Ω) _ from (SetLike.ext_iff.1 hR (f : Ω)).1 f.2)
  let π' : C'.R →ₐ[k] Ω :=
    { toFun := fun f => evalFraction π f
      map_one' := by
        have := evalFraction_coe (π := π) 1
        simp only [OneMemClass.coe_one, map_one] at this; exact this
      map_mul' := fun f g => (isFractionDefinedAt_mul (hq f).1 (hq g).1).2
      map_zero' := by
        have := evalFraction_coe (π := π) 0
        simp only [ZeroMemClass.coe_zero, map_zero] at this; exact this
      map_add' := fun f g => (isFractionDefinedAt_add (hq f).1 (hq g).1).2
      commutes' := fun c => by
        have := evalFraction_coe (π := π) (algebraMap k C.R c)
        rw [AlgHom.commutes] at this; exact this }
  have hπ'f : ∀ f : C'.R, π' f = evalFraction π f := fun _ => rfl
  have hxv : ∀ i, ‖evalFraction π (C'.x i)‖ = ‖C'.x i‖ := fun i => by
    obtain ⟨a, ha⟩ := hx i; rw [ha]; exact norm_evalFraction_laurentMonomial hπ a
  refine ⟨π', ⟨fun f => ⟨(hq f).2.1, (hq f).2.2.1⟩, fun i f hf => by rw [hπ'f, hf]; exact hxv i⟩,
    AlgHom.ext fun r => ?_, fun hB => ⟨?_, fun i f hf => ?_⟩⟩
  · show evalFraction π (r : Ω) = π r
    exact evalFraction_coe r
  · obtain ⟨θ, hθ, hB1⟩ := hB.1
    obtain ⟨κ, B, hB'⟩ := C.aff
    have hG : C.IsCenterOfFiniteType κ := ⟨B, hB'⟩
    have H : IsBoundedAlgebraOverGround p κ C.R := isBoundedAlgebraOverGround_centerRing hG
    have h0 : 0 ≤ θ := (norm_nonneg _).trans (hB1 0)
    obtain ⟨θ', h1, h2⟩ := hU κ K C' ((hD κ K C').2 C hG hLE) Ω (normValuation Ω) C'.R.val π'
      (fun f => ⟨C'.valuation_le_one f.2, fun h => h⟩) (fun f => normValuation_lt_one_iff.2 ((hq f).2.2.2 fun r => (hB1 r).trans_lt hθ))
      ⟨⟨θ, h0⟩, hθ, fun f hf => by
        have := hB1 ⟨f, H.gr _ hf⟩
        rw [← evalFraction_coe (π := π)] at this; exact this⟩
    exact ⟨θ', h1, fun f => h2 f⟩
  · obtain ⟨a, ha⟩ := hx i
    have hB2 : ∀ j, ‖π (monomialCoord C j) - C.x j‖ < ‖C.x j‖ := fun j => hB.2 j (monomialCoord C j) rfl
    rw [hπ'f, hf, ha]
    exact norm_evalFraction_laurentMonomial_sub_lt hπ hB2 a

end Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization

end IntegralFractions

open IntermediateField
open scoped NNReal
universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts Desingularization.LogResolution.ThickLocalUniformization.henselValues Desingularization.LogResolution.FFiniteRings.SharpClosureProperties
open Desingularization.LogResolution.PushedBall (normValuation adjoinTuple IsGaussTuple)

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

theorem existsChartDescent_and_properties_of_isNormSurjective [CompleteSpace Ω] [IsAlgClosed Ω] (p : ℕ) [Fact p.Prime] [CharP Ω p]
    (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) (ho : IsNormSurjective Ω) :
    HenselizationClosureProperties k Ω ∧ HenselizationPointExtension k Ω ∧ PresentedFunctionMemHenselization k Ω ∧ PointsLiftAlongToricRefinement k Ω ∧ HenselizationEventuallyInChart k Ω ∧ ToricMonomializationOnBall k Ω ∧ ExistsStableToricRefinementOfBounds k Ω ∧ ExistsToricRefinementStableAt k Ω ∧
      StabilityCriteria k Ω ∧ ExistsChartDescent k Ω := by
  have hT : ExistsToricRefinement k Ω (normValuation Ω) := existsToricRefinement_of_charP p hk
  have hD : ChartGroundedOfDenOverOrLE k Ω (normValuation Ω) := chartGroundedOfDenOverOrLE_of_charP p hk
  exact ⟨henselizationClosureProperties p, henselizationPointExtension_of_charP p hk, presentedFunctionMemHenselization p, pointsLiftAlongToricRefinement_of_uniformlyClose p hD uniformlyClose_of_groundClose,
    henselizationEventuallyInChart p hk (localUniformizationIffMonomialCharts_of_chartGroundedOfDenOverOrLE p hk hD), toricMonomializationOnBall p hk ho hT,
    existsStableToricRefinementOfBounds p hk ho hT hD (existsChartAdjoinGaussUnits p hk),
    existsToricRefinementStableAt p hk ho hT hD, stabilityCriteria_of_chartGroundedOfDenOverOrLE p hk hD, existsChartDescent_of_monomialProperties p hk (monomialProperties_of_charP p hk)⟩

end Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization
