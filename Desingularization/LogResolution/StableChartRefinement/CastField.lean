module

public import Desingularization.LogResolution.StableChartRefinement.TranslationFromCoordinates
public import Desingularization.LogResolution.StableChartRefinement.FlowExtension
public import Desingularization.LogResolution.StableChartRefinement.TorusInvariantField
public import Desingularization.LogResolution.StableChartRefinement.GaussTupleHeadTail
public import Desingularization.LogResolution.StableChartRefinement.AppendExponents
public import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.GaussTuples.ThickLocalMonomialization

@[expose] public section

section GaussTupleProductBound

open IntermediateField Polynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalMonomialization.AdjoinFractions Desingularization.LogResolution.LocalUniformizationCharts Desingularization.LogResolution.LocalUniformizationCharts.ProductChart Desingularization.LogResolution.PushedBall.GaussTupleHead
namespace WeightedGaussTupleHead
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}
  {K : IntermediateField k Ω}

theorem evalAt_le_of_coeff_mul_prod_le {m : ℕ} {b : Fin m → Ω} {r : Fin m → ℝ≥0} (hb : ∀ i, w (b i) = r i) (p : MvPolynomial (Fin m) K)
    (M : ℝ≥0) (h : ∀ d, w ((p.coeff d : K) : Ω) * ∏ i, r i ^ d i ≤ M) : w (evalAt K b p) ≤ M := by
  rw [evalAt, MvPolynomial.eval₂_eq']
  refine Valuation.map_sum_le _ fun d _ => ?_
  rw [map_mul, map_prod]
  simp only [map_pow, hb]
  exact h d

theorem evalAt_mul_le_of_coeff_mul_prod_mul_le {m : ℕ} {b : Fin m → Ω} {r : Fin m → ℝ≥0} (hb : ∀ i, w (b i) = r i) (p : MvPolynomial (Fin m) K)
    (M c : ℝ≥0) (hc : c ≠ 0) (h : ∀ d, (w ((p.coeff d : K) : Ω) * ∏ i, r i ^ d i) * c ≤ M) :
    w (evalAt K b p) * c ≤ M := by
  rw [← le_div_iff₀ (pos_iff_ne_zero.2 hc)]
  exact evalAt_le_of_coeff_mul_prod_le hb p _ fun d => (le_div_iff₀ (pos_iff_ne_zero.2 hc)).2 (h d)

theorem isGaussTuple_tail {N : ℕ} {a : Fin (N + 1) → Ω} {r : Fin (N + 1) → ℝ≥0} (hG : IsGaussTuple w K.val a r) :
    IsGaussTuple w K.val (Fin.tail a) (Fin.tail r) := by
  refine ⟨fun i => hG.1 i.succ, fun p d => ?_⟩
  have h := hG.2 (MvPolynomial.rename Fin.succ p) (d.mapDomain Fin.succ)
  rw [MvPolynomial.coeff_rename_mapDomain _ (Fin.succ_injective _), MvPolynomial.eval₂_rename,
    Fin.prod_univ_succ, Finsupp.mapDomain_of_notMem_range _ _ (by simp)] at h
  simp only [Finsupp.mapDomain_apply_of_injective (Fin.succ_injective _), pow_zero, one_mul] at h
  exact h

theorem isGaussVariable_head_of_ne_zero {N : ℕ} {a : Fin (N + 1) → Ω} {r : Fin (N + 1) → ℝ≥0} (hG : IsGaussTuple w K.val a r)
    (hr0 : r 0 ≠ 0) : IsGaussVariable w (K ⊔ adjoin k (Set.range (Fin.tail a))) (a 0) := by
  classical
  have ha0 : w (a 0) = r 0 := hG.1 0
  have hta : ∀ i, w (Fin.tail a i) = Fin.tail r i := fun i => hG.1 i.succ
  refine ⟨fun h => by rw [h, map_zero] at ha0; exact hr0 ha0.symm, fun G hGK i => ?_⟩
  rw [ha0]
  have key : ∀ j, ∃ P Q : MvPolynomial (Fin N) K, evalAt K (Fin.tail a) Q ≠ 0 ∧
      G.coeff j = evalAt K (Fin.tail a) P / evalAt K (Fin.tail a) Q := by
    intro j
    obtain ⟨P, Q, hPQ⟩ := exists_eq_evalAt_div_evalAt_of_mem_adjoinRange (hGK j)
    by_cases hQ : evalAt K (Fin.tail a) Q = 0
    · refine ⟨0, 1, by simp [evalAt], ?_⟩
      rw [hPQ, hQ, div_zero]; simp [evalAt]
    · exact ⟨P, Q, hQ, hPQ⟩
  choose P Q hQ hPQ using key
  set d := G.natDegree
  by_cases hid : d < i
  · rw [G.coeff_eq_zero_of_natDegree_lt hid, map_zero, zero_mul]; exact bot_le
  push Not at hid
  set T := Finset.range (d + 1) with hT
  have hiT : i ∈ T := Finset.mem_range.2 (Nat.lt_succ_of_le hid)
  set evt := evalAt K (Fin.tail a) with hevt
  have evt_mul : ∀ p q, evt (p * q) = evt p * evt q := fun p q => by simp [evt, evalAt]
  have evt_prod : ∀ (s : Finset ℕ) (f : ℕ → MvPolynomial (Fin N) K), evt (∏ j ∈ s, f j) = ∏ j ∈ s, evt (f j) :=
    fun s f => by simp [evt, evalAt, MvPolynomial.eval₂_prod]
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
  have hFev : evalAt K a F = evt Qt * G.eval (a 0) := by
    rw [eval_eq_sum_range, Finset.mul_sum]
    simp only [F, evalAt, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_rename,
      MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X]
    refine Finset.sum_congr rfl fun j hj => ?_
    change evt (Pt j) * a 0 ^ j = evt Qt * (G.coeff j * a 0 ^ j)
    rw [← hcoef j hj]; ring
  have hFc : ∀ m : Fin N →₀ ℕ, F.coeff (m.cons i) = (Pt i).coeff m := by
    intro m
    rw [← MvPolynomial.finSuccEquiv_coeff_coeff]
    simp only [F, map_sum, map_mul, map_pow, GaussTupleHead.finSuccEquiv_rename_succ, MvPolynomial.finSuccEquiv_X_zero,
      Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single i (fun j _ hji => if_neg (Ne.symm hji)) (fun h => absurd hiT h), if_pos rfl]
  have hP : w (evt (Pt i)) * r 0 ^ i ≤ w (evalAt K a F) := by
    refine evalAt_mul_le_of_coeff_mul_prod_mul_le hta _ _ _ (pow_ne_zero _ hr0) fun m => ?_
    have := hG.2 F (m.cons i)
    rw [Fin.prod_univ_succ, Finsupp.cons_zero] at this
    simp only [Finsupp.cons_succ] at this
    rw [← hFc]
    calc (w ((F.coeff (m.cons i) : K) : Ω) * ∏ j, Fin.tail r j ^ m j) * r 0 ^ i
        = w (K.val (F.coeff (m.cons i))) * (r 0 ^ i * ∏ j : Fin N, r j.succ ^ m j) := by
          show _ = w ((F.coeff (m.cons i) : K) : Ω) * _
          simp only [Fin.tail]; ring
      _ ≤ _ := this
  have hw0 : w (evt Qt) ≠ 0 := (map_ne_zero w).2 hQt
  have h1 : w (G.coeff i) * r 0 ^ i * w (evt Qt) ≤ w (G.eval (a 0)) * w (evt Qt) := by
    rw [mul_right_comm, ← map_mul, hcoef i hiT, ← map_mul, mul_comm (G.eval (a 0)), ← hFev]; exact hP
  exact le_of_mul_le_mul_right h1 (pos_iff_ne_zero.2 hw0)

end WeightedGaussTupleHead
end Desingularization.LogResolution.PushedBall

end GaussTupleProductBound

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartCast
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

theorem range_append {j m : ℕ} (T : Fin j → Ω) (u : Fin m → Ω) :
    Set.range (Fin.append T u) = Set.range T ∪ Set.range u := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · exact Or.inl ⟨i, by simp⟩
    · exact Or.inr ⟨i, by simp⟩
  · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨Fin.castAdd m i, by simp⟩
    · exact ⟨Fin.natAdd j i, by simp⟩

theorem adjoinTuple_adjoinTuple (K₀ : IntermediateField k Ω) {j m : ℕ} (T : Fin j → Ω) (u : Fin m → Ω) :
    adjoinTuple (adjoinTuple K₀ T) u = adjoinTuple K₀ (Fin.append T u) := by
  simp only [adjoinTuple]
  rw [sup_assoc, ← IntermediateField.adjoin_union, range_append]

theorem adjoinTuple_append_adjoinTuple (K₀ : IntermediateField k Ω) {j m s : ℕ} (T : Fin j → Ω) (b : Fin m → Ω) (u : Fin s → Ω) :
    adjoinTuple (adjoinTuple K₀ (Fin.append T b)) u = adjoinTuple (adjoinTuple K₀ T) (Fin.append b u) := by
  rw [← adjoinTuple_adjoinTuple, adjoinTuple_adjoinTuple (adjoinTuple K₀ T)]

theorem mem_adjoinTuple_of_mem (K : IntermediateField k Ω) {N : ℕ} (a : Fin N → Ω) {x : Ω} (hx : x ∈ K) : x ∈ adjoinTuple K a :=
  (le_sup_left : K ≤ adjoinTuple K a) hx

theorem apply_mem_adjoinTuple (K : IntermediateField k Ω) {N : ℕ} (a : Fin N → Ω) (i : Fin N) : a i ∈ adjoinTuple K a :=
  (le_sup_right : adjoin k (Set.range a) ≤ adjoinTuple K a) (subset_adjoin k _ ⟨i, rfl⟩)

theorem adjoinTuple_mono {K K' : IntermediateField k Ω} (h : K ≤ K') {N : ℕ} (a : Fin N → Ω) : adjoinTuple K a ≤ adjoinTuple K' a :=
  sup_le_sup_right h _

theorem adjoinTuple_le {K L : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} (hK : K ≤ L) (ha : ∀ i, a i ∈ L) :
    adjoinTuple K a ≤ L :=
  sup_le hK ((adjoin_le_iff).2 (by rintro _ ⟨i, rfl⟩; exact ha i))

def FamilyFieldCast.castField {K K' : IntermediateField k Ω} (h : K = K') {N : ℕ} {a : Fin N → Ω} (Φ : AutomorphismFamily κg K a) : AutomorphismFamily κg K' a :=
  ⟨Φ.g, Φ.iso, Φ.apply_param_eq, h ▸ Φ.hens_eq, Φ.linked⟩

@[simp] theorem FamilyFieldCast.castField_toAlgEquiv {K K' : IntermediateField k Ω} (h : K = K') {N : ℕ} {a : Fin N → Ω} (Φ : AutomorphismFamily κg K a) :
    (FamilyFieldCast.castField h Φ).g = Φ.g := rfl

theorem of_forall_of_full_of_mem {K₀ : IntermediateField k Ω} (hκ : ∀ c ∈ κg, c ∈ K₀) (hF : IsFull (normValuation Ω) K₀)
    (h : HasLocalMonomializationAtThick κg (normValuation Ω) K₀) : HasLocalMonomialization κg (normValuation Ω) K₀ :=
  Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.GaussTupleMonomialization.hasLocalMonomialization_of_hasLocalMonomializationAtThick hκ hF h

theorem semi_of_toAlgEquiv_apply_eq_self {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} (Φ : AutomorphismFamily κg K a) {z : Ω} (h : Φ.g z = z) :
    Φ.IsSemiInvariant z :=
  ⟨1, one_mem _, by rw [h, mul_one]⟩

section
variable {L : IntermediateField k Ω}

theorem coeff_zero (A : FormalFlow L) (f : L) : A.coeff 0 f = f := by
  show ((PowerSeries.coeff 0 (A.τ f) : L) : Ω) = f
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, A.τ0]

theorem coeff_of_expansion_eq_C (A : FormalFlow L) {f : L} (h : A.τ f = PowerSeries.C f) (e : ℕ) :
    A.coeff e f = if e = 0 then (f : Ω) else 0 := by
  show ((PowerSeries.coeff e (A.τ f) : L) : Ω) = _
  rw [h, PowerSeries.coeff_C]
  split_ifs <;> simp

theorem coeffBoundedAtRadius_zero (A : FormalFlow L) : A.NormNonincreasingOnDisc 0 := by
  intro f e
  rcases e with _ | e
  · rw [coeff_zero]; simp
  · simp

theorem coeffBoundedAtRadius_of_le (A : FormalFlow L) {s t : ℝ≥0} (hst : s ≤ t) (h : A.NormNonincreasingOnDisc t) : A.NormNonincreasingOnDisc s := fun f e =>
  (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le hst e) zero_le).trans (h f e)

theorem radius_le_of_not_coeffBoundedAtRadius (A : FormalFlow L) {t : ℝ≥0} (h : ¬ A.NormNonincreasingOnDisc t) : A.radius ≤ t := by
  refine (min_le_right _ _).trans (csSup_le ⟨0, zero_le, coeffBoundedAtRadius_zero A⟩ fun s hs => ?_)
  by_contra hlt
  push Not at hlt
  exact h (coeffBoundedAtRadius_of_le A hlt.le hs.2)

theorem toAlgEquiv_apply_eq_of_isFlowFamily {N : ℕ} {a : Fin N → Ω} {A : FormalFlow L} {z : Ω} {j : Fin N} {Φ : AutomorphismFamily κg L a}
    (hΦ : IsFlowFamily A z j Φ) {f : L} (hS : (f : Ω) ∈ A.Sg) (hf : A.τ f = PowerSeries.C f) : Φ.g f = f := by
  have h1 := hΦ.1 f hS
  have h2 : HasSum (fun e => A.coeff e f * (z * a j) ^ e) (f : Ω) := by
    have : (fun e => A.coeff e f * (z * a j) ^ e) = fun e => if e = 0 then (f : Ω) else 0 := by
      funext e; rw [coeff_of_expansion_eq_C A hf]; split_ifs with he <;> simp [he]
    rw [this]
    exact hasSum_ite_eq 0 (f : Ω)
  exact h1.unique h2

end
end ChartCast
end Desingularization.LogResolution.PushedBall
