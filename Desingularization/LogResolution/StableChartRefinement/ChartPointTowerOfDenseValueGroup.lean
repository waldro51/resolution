module

public import Desingularization.LogResolution.StableChartRefinement.DominatedChartInclusions
public import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionCompositionSubtraction
public import Desingularization.LogResolution.StableChartRefinement.LetterWords
public import Desingularization.LogResolution.HahnFieldEmbeddings.LetterExtension
public import Desingularization.LogResolution.StableChartRefinement.TowerDatumPropositions

@[expose] public section

section CommutatorCloseness

section LowerTermsPolynomials

open MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.ChartPointTower
open Desingularization.LogResolution.PushedBall.PointExtension Desingularization.LogResolution.LocalMonomialization

variable {k Ω : Type u} [Field k] [NormedField Ω] {κg : Subfield Ω} [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → AutomorphismFamily κg K a}
  {nA : ℕ} {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {e : ℕ} {Θ Θi : ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e} {p : ℕ}

def familyPairIndex (n nA : ℕ) (t : Fin n) : Fin (1 + n + n + nA) := Fin.castAdd nA (Fin.castAdd n (Fin.natAdd 1 t))
def familyInversePairIndex (n nA : ℕ) (t : Fin n) : Fin (1 + n + n + nA) := Fin.castAdd nA (Fin.natAdd (1 + n) t)

theorem nearLowerTerms_familyPairIndex (TH : ShiftLetterData k Ω p K a FF Θ Θi) (t : Fin n) : nearLowerTerms (nA := nA) TH (familyPairIndex n nA t) = familyLowerTerms TH t := by
  simp [nearLowerTerms, familyPairIndex, Fin.append_left, Fin.append_right]
theorem nearLowerTerms_familyInversePairIndex (TH : ShiftLetterData k Ω p K a FF Θ Θi) (t : Fin n) : nearLowerTerms (nA := nA) TH (familyInversePairIndex n nA t) = familyLowerTerms TH t := by
  simp [nearLowerTerms, familyInversePairIndex, Fin.append_left, Fin.append_right]

namespace ChartTower
variable {S : ProductChartAtlas κg K a} {TH : ShiftLetterData k Ω p K a FF Θ Θi} {Lt : ExtendedLetters K a FF ℓA Θ Θi} (D : ChartTower S TH Lt)

noncomputable def coeffInRing (t : Fin n) (l : Fin e) (jj : Fin e ⊕ Fin e) (i : ℕ) : S.𝒜.R (D.j 5) :=
  Classical.choose (D.ψR t l jj i)

theorem coe_coeffInRing (t : Fin n) (l : Fin e) (jj : Fin e ⊕ Fin e) (i : ℕ) :
    (((D.coeffInRing t l jj i : S.𝒜.R (D.j 5)) : adjoinTuple K a) : Ω) = (TH.ψ t l jj).coeff i :=
  Classical.choose_spec (D.ψR t l jj i)

noncomputable def lowerTerms (t : Fin n) (l : Fin e) : MvPolynomial (Fin e) (MvPolynomial (Fin (e + e)) (S.𝒜.R (D.j 5))) :=
  ∑ j : Fin e, ∑ i ∈ Finset.range (TH.D + 1),
    (C (C (D.coeffInRing t l (Sum.inl j) i) * X (Fin.castAdd e j) ^ (p ^ i)) +
      if j = l ∧ i = TH.D then 0 else C (C (D.coeffInRing t l (Sum.inr j) i)) * X j ^ (p ^ i))

theorem inclusion_coeffInRing (t : Fin n) (l : Fin e) (jj : Fin e ⊕ Fin e) (i : ℕ) :
    Subring.inclusion (S.𝒜.R_le (D.j 5)) (D.coeffInRing t l jj i) = coeffInteger TH t l jj i :=
  Subtype.ext (Subtype.ext (D.coe_coeffInRing t l jj i))

theorem map_map_lowerTerms (t : Fin n) (l : Fin e) :
    MvPolynomial.map (MvPolynomial.map (Subring.inclusion (S.𝒜.R_le (D.j 5)))) (D.lowerTerms t l) = familyLowerTerms TH t l := by
  simp only [lowerTerms, familyLowerTerms, map_sum, map_add, map_mul, map_pow, map_C, map_X, inclusion_coeffInRing, apply_ite, map_zero]

theorem map_map_inclusion_injective : Function.Injective (MvPolynomial.map (σ := Fin e)
    (MvPolynomial.map (σ := Fin (e + e)) (Subring.inclusion (S.𝒜.R_le (D.j 5))))) :=
  MvPolynomial.map_injective _ (MvPolynomial.map_injective _ (Subring.inclusion_injective _))

theorem lowerTermsPoly_familyPairIndex (t : Fin n) (l : Fin e) : D.Lo' (familyPairIndex n nA t) l = D.lowerTerms t l :=
  D.map_map_inclusion_injective (by rw [D.hLo, nearLowerTerms_familyPairIndex, D.map_map_lowerTerms])
theorem lowerTermsPoly_familyInversePairIndex (t : Fin n) (l : Fin e) : D.Lo' (familyInversePairIndex n nA t) l = D.lowerTerms t l :=
  D.map_map_inclusion_injective (by rw [D.hLo, nearLowerTerms_familyInversePairIndex, D.map_map_lowerTerms])

theorem sum_sum_range_eq_add_ite {M : Type*} [AddCommMonoid M] (B : Fin e → ℕ → M) (l : Fin e) (Dd : ℕ) :
    ∑ j : Fin e, ∑ i ∈ Finset.range (Dd + 1), B j i =
      B l Dd + ∑ j : Fin e, ∑ i ∈ Finset.range (Dd + 1), (if j = l ∧ i = Dd then 0 else B j i) := by
  have h1 : ∀ j i, B j i = (if j = l ∧ i = Dd then B j i else 0) + (if j = l ∧ i = Dd then 0 else B j i) := by
    intro j i; split_ifs <;> simp
  have h2 : ∑ j : Fin e, ∑ i ∈ Finset.range (Dd + 1), (if j = l ∧ i = Dd then B j i else 0) = B l Dd := by
    simp only [ite_and]
    rw [Finset.sum_eq_single l]
    · rw [Finset.sum_eq_single Dd]
      · simp
      · intro i _ hi; simp [hi]
      · intro h; simp at h
    · intro j _ hj; simp [hj]
    · intro h; simp at h
  conv_lhs => rw [show (∑ j : Fin e, ∑ i ∈ Finset.range (Dd + 1), B j i) =
    ∑ j : Fin e, ∑ i ∈ Finset.range (Dd + 1), ((if j = l ∧ i = Dd then B j i else 0) +
      (if j = l ∧ i = Dd then 0 else B j i)) from by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => h1 j i]
  rw [← h2]
  simp only [Finset.sum_add_distrib]

end ChartTower
end Desingularization.LogResolution.PushedBall.ChartPointTower

end LowerTermsPolynomials

section LowerTermsAdditiveSystem

open MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.ChartPointTower
open Desingularization.LogResolution.PushedBall.PointExtension Desingularization.LogResolution.LocalMonomialization

variable {k Ω : Type u} [Field k] [NormedField Ω] {κg : Subfield Ω} [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → AutomorphismFamily κg K a}
  {nA : ℕ} {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {e : ℕ} {Θ Θi : ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e} {p : ℕ}

namespace ChartTower
variable {S : ProductChartAtlas κg K a} {TH : ShiftLetterData k Ω p K a FF Θ Θi} {Lt : ExtendedLetters K a FF ℓA Θ Θi} (D : ChartTower S TH Lt)

theorem coeffInRing_eq_zero {t : Fin n} {l : Fin e} {jj : Fin e ⊕ Fin e} {i : ℕ} (h : (TH.ψ t l jj).coeff i = 0) :
    D.coeffInRing t l jj i = 0 :=
  Subtype.ext (Subtype.ext (by rw [D.coe_coeffInRing, h]; rfl))

theorem coeffInRing_eq_one {t : Fin n} {l : Fin e} {jj : Fin e ⊕ Fin e} {i : ℕ} (h : (TH.ψ t l jj).coeff i = 1) :
    D.coeffInRing t l jj i = 1 :=
  Subtype.ext (Subtype.ext (by rw [D.coe_coeffInRing, h]; rfl))

theorem comparisonPolynomials_sum_eq_sum_range (t : Fin n) (l : Fin e) (jj : Fin e ⊕ Fin e) (π5 : S.𝒜.R (D.j 5) →+* Ω) (c : Ω → Ω)
    (hc : ∀ i ≤ TH.D, c ((TH.ψ t l jj).coeff i) = π5 (D.coeffInRing t l jj i)) (x : Ω) :
    (TH.ψ t l jj).sum (fun i z => c z * x ^ p ^ i) =
      ∑ i ∈ Finset.range (TH.D + 1), π5 (D.coeffInRing t l jj i) * x ^ p ^ i := by
  rw [Polynomial.sum_def]
  have hsub : (TH.ψ t l jj).support ⊆ Finset.range (TH.D + 1) := by
    intro i hi
    have h1 := Polynomial.le_natDegree_of_mem_supp i hi
    have h2 := TH.ψ_deg t l jj
    rw [Finset.mem_range]
    omega
  rw [Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [hc i (by rw [Finset.mem_range] at hi; omega)]
  · intro i hi hns
    rw [Polynomial.notMem_support_iff] at hns
    have hi' : i ≤ TH.D := by rw [Finset.mem_range] at hi; omega
    rw [hns]
    have hci := hc i hi'
    rw [hns] at hci
    rw [hci, D.coeffInRing_eq_zero hns, map_zero, zero_mul]

theorem pow_add_eval₂_lowerTerms_eq_additiveSystemValue (t : Fin n) (l : Fin e) (π5 : S.𝒜.R (D.j 5) →+* Ω) (c : Ω → Ω)
    (hc : ∀ jj, ∀ i ≤ TH.D, c ((TH.ψ t l jj).coeff i) = π5 (D.coeffInRing t l jj i))
    (z : Fin (e + e) → Ω) (s s' : Fin e → Ω) (hz : ∀ j, z (Fin.castAdd e j) = s j) :
    s' l ^ (p ^ TH.D) + eval₂ (Desingularization.HenselianFunctions.evalPoint π5 z) s' (D.lowerTerms t l) = additiveSystemValue p (TH.ψ t l) c s s' := by
  have hL : eval₂ (Desingularization.HenselianFunctions.evalPoint π5 z) s' (D.lowerTerms t l) = ∑ j : Fin e, ∑ i ∈ Finset.range (TH.D + 1),
      (π5 (D.coeffInRing t l (Sum.inl j) i) * s j ^ p ^ i +
        if j = l ∧ i = TH.D then 0 else π5 (D.coeffInRing t l (Sum.inr j) i) * s' j ^ p ^ i) := by
    rw [lowerTerms, eval₂_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [eval₂_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [eval₂_add]
    congr 1
    · simp [Desingularization.HenselianFunctions.evalPoint, hz]
    · split_ifs <;> simp [Desingularization.HenselianFunctions.evalPoint]
  have hR : additiveSystemValue p (TH.ψ t l) c s s' = ∑ j : Fin e, ∑ i ∈ Finset.range (TH.D + 1),
      π5 (D.coeffInRing t l (Sum.inl j) i) * s j ^ p ^ i + ∑ j : Fin e, ∑ i ∈ Finset.range (TH.D + 1),
      π5 (D.coeffInRing t l (Sum.inr j) i) * s' j ^ p ^ i := by
    rw [additiveSystemValue, Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      exact D.comparisonPolynomials_sum_eq_sum_range t l (Sum.inl j) π5 c (hc _) (s j)
    · refine Finset.sum_congr rfl fun j _ => ?_
      exact D.comparisonPolynomials_sum_eq_sum_range t l (Sum.inr j) π5 c (hc _) (s' j)
  have h1 : D.coeffInRing t l (Sum.inr l) TH.D = 1 := D.coeffInRing_eq_one (by rw [(TH.ψ_lead t).1 l l]; simp)
  have hsp := ChartTower.sum_sum_range_eq_add_ite (fun j i => π5 (D.coeffInRing t l (Sum.inr j) i) * s' j ^ p ^ i) l TH.D
  simp only [h1, map_one, one_mul] at hsp
  rw [hL, hR, hsp]
  have e2 : ∀ j : Fin e, ∑ i ∈ Finset.range (TH.D + 1), (π5 (D.coeffInRing t l (Sum.inl j) i) * s j ^ p ^ i +
        if j = l ∧ i = TH.D then 0 else π5 (D.coeffInRing t l (Sum.inr j) i) * s' j ^ p ^ i) =
      ∑ i ∈ Finset.range (TH.D + 1), π5 (D.coeffInRing t l (Sum.inl j) i) * s j ^ p ^ i +
        ∑ i ∈ Finset.range (TH.D + 1), (if j = l ∧ i = TH.D then 0 else π5 (D.coeffInRing t l (Sum.inr j) i) * s' j ^ p ^ i) :=
    fun j => Finset.sum_add_distrib
  rw [Finset.sum_congr rfl fun j _ => e2 j, Finset.sum_add_distrib]
  abel

end ChartTower
end Desingularization.LogResolution.PushedBall.ChartPointTower

end LowerTermsAdditiveSystem

section ConstrainedExtension

open MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.ChartPointTower
open Desingularization.LogResolution.PushedBall.PointExtension Desingularization.LogResolution.LocalMonomialization

variable {k Ω : Type u} [Field k] [NormedField Ω] {κg : Subfield Ω} [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → AutomorphismFamily κg K a}
  {nA : ℕ} {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {e : ℕ} {Θ Θi : ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e} {p : ℕ}
  [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω]

theorem ProductChartAtlas.centerSubalgebraAdjoin_mono (_S : ProductChartAtlas κg K a) {C C' : ValuationChart (normValuation Ω) K} (h : C.IsDominatedBy C') : centerSubalgebraSupAdjoin C a ≤ centerSubalgebraSupAdjoin C' a :=
  centerSubalgebra_mono (sup_le_sup_right h.centerRing_le _)

namespace ChartTower
variable {S : ProductChartAtlas κg K a} {TH : ShiftLetterData k Ω p K a FF Θ Θi} {Lt : ExtendedLetters K a FF ℓA Θ Θi} (D : ChartTower S TH Lt)

def ExtendsSatisfyingConstraint (t : Fin n) (Q : centerSubalgebraSupAdjoin D.baseChart a →ₐ[k] Ω) (s s' : Fin e → Ω) : Prop :=
  ∃ π5 ∈ S.𝒜.centredPoints Ω (D.j 5), ∃ h : S.𝒜.R (D.j 0) ≤ S.𝒜.R (D.j 5), π5.comp (Subring.inclusion h) = ringHomOfAlgHom D.hasSameElements_base Q ∧
    ∀ l, s' l ^ (p ^ TH.D) + eval₂ (Desingularization.HenselianFunctions.evalPoint π5 (Fin.append s 0)) s' (D.Lo' (familyPairIndex n nA t) l) = 0

theorem ringHomOfAlgHom_eq_comp_inclusion {C : ValuationChart (normValuation Ω) K} [Fact (C.IsCenterOfFiniteType κg)] (hC : D.Ctop.IsDominatedBy C) (S' : Subalgebra k Ω) (hCS : centerSubalgebraSupAdjoin C a ≤ S')
    (h : centerSubalgebraSupAdjoin D.baseChart a ≤ S') (π : S' →ₐ[k] Ω) {l : ℕ} (hl : l ≤ 31) (h0l : S.𝒜.R (D.j 0) ≤ S.𝒜.R (D.j l)) :
    ringHomOfAlgHom D.hasSameElements_base (π.comp (Subalgebra.inclusion h)) =
      ((ringHomOfAlgHom (S.chartRing_index_eq_centerSubalgebraAdjoin C) (π.comp (Subalgebra.inclusion hCS))).comp
        (Subring.inclusion (S.𝒜.le_R _ _ (D.chartIndex_le_index_of_isDominatedBy hC hl)))).comp (Subring.inclusion h0l) := by
  rw [algHom_comp_inclusion_eq_comp_comp π (D.mem_centerSubalgebraAdjoin_of_isDominatedBy hC) hCS h,
    ringHomOfAlgHom_comp_inclusion D.hasSameElements_base (S.chartRing_index_eq_centerSubalgebraAdjoin C) (D.mem_centerSubalgebraAdjoin_of_isDominatedBy hC) (S.𝒜.le_R _ _ (D.chartIndex_le_index_of_isDominatedBy hC (Nat.zero_le 31))), ringHom_comp_inclusion_comp_inclusion]

theorem ringHomOfAlgHom_comp_inclusion_apply {C : ValuationChart (normValuation Ω) K} [Fact (C.IsCenterOfFiniteType κg)] (hC : D.Ctop.IsDominatedBy C) (S' : Subalgebra k Ω) (hCS : centerSubalgebraSupAdjoin C a ≤ S')
    (π : S' →ₐ[k] Ω) {l : ℕ} (hl : l ≤ 31) (f : S.𝒜.R (D.j l)) (hf : ((f : adjoinTuple K a) : Ω) ∈ S') :
    ((ringHomOfAlgHom (S.chartRing_index_eq_centerSubalgebraAdjoin C) (π.comp (Subalgebra.inclusion hCS))).comp
        (Subring.inclusion (S.𝒜.le_R _ _ (D.chartIndex_le_index_of_isDominatedBy hC hl)))) f = π ⟨_, hf⟩ := by
  simp only [RingHom.comp_apply, ringHomOfAlgHom_apply, AlgHom.comp_apply]
  exact congrArg π (Subtype.ext rfl)

theorem extendsSatisfyingConstraint_of_additiveSystemValue_eq_zero : ∀ C : ValuationChart (normValuation Ω) K, D.Ctop.IsDominatedBy C → ∀ (S' : Subalgebra k Ω) (h : centerSubalgebraSupAdjoin D.baseChart a ≤ S'),
    (S' : Set Ω) = localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin C a) → ∀ π, IsCentredPoint S' C.x π →
    ∀ t s s' (c : Ω → Ω), (∀ f : S', c f = π f) →
      ((∀ l, additiveSystemValue p (TH.ψ t l) c s s' = 0) → D.ExtendsSatisfyingConstraint t (π.comp (Subalgebra.inclusion h)) s s') ∧
      ((∀ l, additiveSystemValue p (TH.ψ t l) (fun z => c ((FF t).g.symm z)) s s' = 0) →
        D.ExtendsSatisfyingConstraint t (D.familyAction false t (π.comp (Subalgebra.inclusion h))) s s') := by
  intro C hC S' h hS' π hπ t s s' c hc
  haveI : Fact (C.IsCenterOfFiniteType κg) := ⟨D.isCenterOfFiniteType_of_isDominatedBy hC⟩
  have hCS := centerSubalgebraAdjoin_le_of_eq_localHenselization S' hS'
  have hp := S.ringHomOfAlgHom_mem_centredPoints S' hCS π hπ
  have h05 : S.𝒜.R (D.j 0) ≤ S.𝒜.R (D.j 5) := S.𝒜.le_R _ _ (D.le_index_of_le (by norm_num))
  have h06 : S.𝒜.R (D.j 0) ≤ S.𝒜.R (D.j (5 + 1)) := S.𝒜.le_R _ _ (D.le_index_of_le (by norm_num))
  have hz : ∀ j, (Fin.append s (0 : Fin e → Ω)) (Fin.castAdd e j) = s j := fun j => Fin.append_left _ _ _
  have hmemC : ∀ {l : ℕ}, l ≤ 31 → ∀ f : S.𝒜.R (D.j l), ((f : adjoinTuple K a) : Ω) ∈ S' := fun hl f =>
    hCS (((S.chartRing_index_eq_centerSubalgebraAdjoin C).mem _).1 (S.𝒜.le_R _ _ (D.chartIndex_le_index_of_isDominatedBy hC hl) f.2))
  constructor
  · intro hpsi
    refine ⟨_, comp_inclusion_mem_centredPoints S.𝒜 (D.chartIndex_le_index_of_isDominatedBy hC (l := 5) (by norm_num)) hp, h05,
      (D.ringHomOfAlgHom_eq_comp_inclusion hC S' hCS h π (by norm_num) h05).symm, fun l => ?_⟩
    rw [D.lowerTermsPoly_familyPairIndex, D.pow_add_eval₂_lowerTerms_eq_additiveSystemValue t l _ c ?_ _ s s' hz]
    · exact hpsi l
    · intro jj i _
      rw [D.ringHomOfAlgHom_comp_inclusion_apply hC S' hCS π (by norm_num) _ (hmemC (by norm_num) _), ← hc]
      rw [D.coe_coeffInRing]
  · intro hpsi
    have hle6 := D.chartIndex_le_index_of_isDominatedBy hC (l := 5 + 1) (by norm_num)
    set π6 := (ringHomOfAlgHom (S.chartRing_index_eq_centerSubalgebraAdjoin C) (π.comp (Subalgebra.inclusion hCS))).comp (Subring.inclusion (S.𝒜.le_R _ _ hle6))
    have hπ6 : π6 ∈ S.𝒜.centredPoints Ω (D.j (5 + 1)) := comp_inclusion_mem_centredPoints S.𝒜 hle6 hp
    obtain ⟨ν, T, hT, -, -, hm⟩ := D.ind (phiLetterIndex n nA false t) 5 (by norm_num)
    rw [letterOfIndex_automorphismIndex] at hT
    have hm' := hm h06 h05 π6 hπ6 (fun _ => 0) (fun _ => by simp)
    have e0 : (fun l : Fin e => π6 ν * (fun _ : Fin e => (0 : Ω)) l) = 0 := by funext l; simp
    rw [e0] at hm'
    have eQ : ringHomOfAlgHom D.hasSameElements_base (π.comp (Subalgebra.inclusion h)) = π6.comp (Subring.inclusion h06) :=
      D.ringHomOfAlgHom_eq_comp_inclusion hC S' hCS h π (by norm_num) h06
    have hQ : ringHomOfAlgHom D.hasSameElements_base (π.comp (Subalgebra.inclusion h)) ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j (5 + 1)) :=
      ⟨h06, π6, hπ6, eQ.symm⟩
    obtain ⟨e1, -⟩ := D.ringHomOfAlgHom_automorphismMap (b := false) (t := t) (by norm_num) hQ
    refine ⟨T (Desingularization.HenselianFunctions.evalPoint π6 0), hT.2.1 π6 hπ6 0 (fun _ => by simp), h05, ?_, fun l => ?_⟩
    · rw [e1, eQ, hm']
    · rw [D.lowerTermsPoly_familyPairIndex, D.pow_add_eval₂_lowerTerms_eq_additiveSystemValue t l _ (fun z => c ((FF t).g.symm z)) ?_ _ s s' hz]
      · exact hpsi l
      · intro jj i _
        have hg : (FF t).g.symm ((TH.ψ t l jj).coeff i) ∈ S' := by
          change _ ∈ (S' : Set Ω); rw [hS']
          exact LocalHenselization.localHenselization_mono (S.centerSubalgebraAdjoin_mono (S.isDominatedBy_trans (S.isDominatedBy_refl _) hC)) (D.ψ_mem t l jj i).2
        have key := letterExtension_evalPoint_zero_eq_of_isCentredPoint D.hB D.hG S Lt false t hT (S.𝒜.le_R _ _ hle6) S' hCS hS' π hπ (D.coeffInRing t l jj i)
          ⟨_, hg⟩ (by simp [D.coe_coeffInRing])
        rw [key]; exact hc ⟨_, hg⟩

end ChartTower
end Desingularization.LogResolution.PushedBall.ChartPointTower

end ConstrainedExtension

section ClosenessOnLevels

open MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.ChartPointTower
open Desingularization.LogResolution.PushedBall.PointExtension Desingularization.LogResolution.LocalMonomialization

variable {k Ω : Type u} [Field k] [NormedField Ω] {κg : Subfield Ω} [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → AutomorphismFamily κg K a}
  {nA : ℕ} {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {e : ℕ} {Θ Θi : ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e} {p : ℕ}
  [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω]

theorem append_addNat {X : Type*} (u : Fin e → X) (v : Fin e → X) (i : Fin e) :
    Fin.append u v (Fin.addNat i e) = v i := by
  have hi : Fin.addNat i e = Fin.natAdd e i := Fin.ext (by simp [add_comm])
  rw [hi, Fin.append_right]

def thetaPairIndex (n nA : ℕ) : Fin (1 + n + n + nA) := Fin.castAdd nA (Fin.castAdd n (Fin.castAdd n 0))
def letterPairIndex (n nA : ℕ) (l : Fin nA) : Fin (1 + n + n + nA) := Fin.natAdd (1 + n + n) l

namespace ChartTower
variable {S : ProductChartAtlas κg K a} {TH : ShiftLetterData k Ω p K a FF Θ Θi} {Lt : ExtendedLetters K a FF ℓA Θ Θi} (D : ChartTower S TH Lt)

def IsClose (Q Q' : centerSubalgebraSupAdjoin D.baseChart a →ₐ[k] Ω) : Prop := (∃ θu : ℝ, θu < 1 ∧ ∀ f, ‖Q' f - Q f‖ ≤ θu) ∧
    (∀ i (f : centerSubalgebraSupAdjoin D.baseChart a), (f : Ω) = D.baseChart.coords i → ‖Q' f - Q f‖₊ ≤ D.θ * ‖D.baseChart.logNormalizer i‖₊) ∧
    ∀ i (f : centerSubalgebraSupAdjoin D.baseChart a), (f : Ω) = a i → Q' f = Q f

open Classical in
theorem close_and_close_of_isCloseOnChart (Q Q' : centerSubalgebraSupAdjoin D.baseChart a →ₐ[k] Ω)
    (hC : IsCloseOnChart S.𝒜 (D.j 0) (D.tt.subtype _) D.θ (ringHomOfAlgHom D.hasSameElements_base Q) (ringHomOfAlgHom D.hasSameElements_base Q'))
    (ha : ∀ i (f : centerSubalgebraSupAdjoin D.baseChart a), (f : Ω) = a i → Q' f = Q f) : D.IsClose Q Q' ∧ D.IsClose Q' Q := by
  obtain ⟨⟨θu, hθu, h1⟩, h2, h3⟩ := hC
  have c1 : ∀ f, ‖Q' f - Q f‖ ≤ θu := fun f => by
    have := h1 (D.hasSameElements_base.ringEquiv.symm f); simpa using this
  have c2 : ∀ i (f : centerSubalgebraSupAdjoin D.baseChart a), (f : Ω) = D.baseChart.coords i → ‖Q' f - Q f‖₊ ≤ D.θ * ‖D.baseChart.logNormalizer i‖₊ := by
    intro i f hf
    rcases i with i | i
    · have hx : (D.hasSameElements_base.ringEquiv.symm f : adjoinTuple K a) ∈ S.𝒜.X (D.j 0) :=
        (S.mem_coordSet_iff _ _).2 ⟨i, by simpa [ValuationChart.coords] using hf.symm⟩
      have := h3 _ hx
      have e1 : (⟨_, (S.𝒜.X_mem _ _ hx).1⟩ : S.𝒜.R (D.j 0)) = D.hasSameElements_base.ringEquiv.symm f := rfl
      rw [e1] at this
      simp only [ringHomOfAlgHom_apply, RingEquiv.apply_symm_apply] at this
      have e2 : adjoinValuation K a (D.hasSameElements_base.ringEquiv.symm f : adjoinTuple K a) = ‖D.baseChart.logNormalizer (Sum.inl i)‖₊ := by
        change ‖(f : Ω)‖₊ = _; rw [hf]; rfl
      rwa [e2] at this
    · have ht : D.hasSameElements_base.ringEquiv.symm f ∈ D.tt.subtype _ := by
        rw [Finset.mem_subtype]; exact D.tt_mem i _ (by simpa [ValuationChart.coords] using hf)
      have := h2 _ ht
      simp only [ringHomOfAlgHom_apply, RingEquiv.apply_symm_apply] at this
      have e2 : ‖D.baseChart.logNormalizer (Sum.inr i)‖₊ = 1 := by simp [ValuationChart.logNormalizer]
      rw [e2, mul_one]; exact this
  refine ⟨⟨⟨θu, hθu, c1⟩, c2, ha⟩, ⟨⟨θu, hθu, fun f => by rw [norm_sub_rev]; exact c1 f⟩,
    fun i f hf => by rw [← nnnorm_neg, neg_sub]; exact c2 i f hf,
    fun i f hf => (ha i f hf).symm⟩⟩

theorem lowerTermsPoly_eq_zero {r : Fin (1 + n + n + nA)} (h : nearLowerTerms TH r = fun _ => 0) (l : Fin e) : D.Lo' r l = 0 :=
  D.map_map_inclusion_injective (by rw [D.hLo, h, map_zero])

theorem exists_centredPoint_level_five_of_mem {Q : centerSubalgebraSupAdjoin D.baseChart a →ₐ[k] Ω} {l : ℕ} (hQ : Q ∈ D.level l) (hl : 1 ≤ l) :
    ∃ h π, π ∈ S.𝒜.centredPoints Ω (D.j 5) ∧ π.comp (Subring.inclusion h) = ringHomOfAlgHom D.hasSameElements_base Q := by
  obtain ⟨h, π, hπ, e⟩ := D.atlasLevel_subset_of_le (l := 5) (l' := 5 * l) (by omega) hQ
  exact ⟨h, π, hπ, e⟩

theorem nnnorm_append_le_radius {s c : Fin e → Ω} (hs : ∀ i, ‖s i‖₊ ≤ D.ρ) (hc : ∀ i, ‖c i‖₊ ≤ D.ρ) :
    ∀ x, ‖(Fin.append s c) x‖₊ ≤ D.ρ := by
  intro x
  induction x using Fin.addCases with
  | left i => rw [Fin.append_left]; exact hs i
  | right i => rw [Fin.append_right]; exact hc i

theorem nnnorm_add_le_radius {s c : Fin e → Ω} (hs : ∀ i, ‖s i‖₊ ≤ D.ρ) (hc : ∀ i, ‖c i‖₊ ≤ D.ρ) :
    ∀ i, ‖(s + c) i‖₊ ≤ D.ρ := by
  intro i
  have h : ‖s i + c i‖ ≤ max ‖s i‖ ‖c i‖ := IsUltrametricDist.norm_add_le_max _ _
  have h' : ‖s i + c i‖₊ ≤ max ‖s i‖₊ ‖c i‖₊ := by exact_mod_cast h
  exact h'.trans (max_le (hs i) (hc i))

end ChartTower
end Desingularization.LogResolution.PushedBall.ChartPointTower

end ClosenessOnLevels

section WordEvaluationIndices

open MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.ChartPointTower
open Desingularization.LogResolution.PushedBall.PointExtension Desingularization.LogResolution.LocalMonomialization

section
variable {Ω : Type u} [Field Ω] {X : Type*} {n nA e : ℕ} (m : Fin (numLetters n nA) → (Fin e → Ω) → X → X)
  (s c z' : Fin e → Ω) (Q : X)

theorem sum_intCast_mul_eq_comp {M : ℕ} (f : Fin e → Fin M) (z : Fin M → Ω) :
    (fun i => ∑ j, ((paramForm e M f i j : ℤ) : Ω) * z j) = fun i => z (f i) := by
  funext i; simp [paramForm]

theorem evalWord_lhs_addIndex : evalWord m (nearWordsLeft n nA e (thetaPairIndex n nA)) (Fin.append (Fin.append s c) z') Q =
    m (thetaLetterIndex n nA true) c (m (thetaLetterIndex n nA true) s Q) := by
  simp [nearWordsLeft, thetaPairIndex, evalWord, nearPairForm, secondParamForm, sum_intCast_mul_eq_comp, Fin.append_left, Fin.append_right, append_addNat]

theorem evalWord_rhs_addIndex : evalWord m (nearWordsRight n nA e (thetaPairIndex n nA)) (Fin.append (Fin.append s c) z') Q =
    m (thetaLetterIndex n nA true) (s + c) Q := by
  simp [nearWordsRight, thetaPairIndex, evalWord, nearPairForm, secondParamForm, paramForm, Finset.sum_add_distrib, add_mul, Fin.append_left, Fin.append_right, append_addNat]
  rfl

theorem evalWord_lhs_familyPairIndex (t : Fin n) : evalWord m (nearWordsLeft n nA e (familyPairIndex n nA t)) (Fin.append (Fin.append s c) z') Q =
    m (thetaLetterIndex n nA true) s (m (phiLetterIndex n nA true t) (fun _ => 0) Q) := by
  simp [nearWordsLeft, familyPairIndex, evalWord, nearPairForm, sum_intCast_mul_eq_comp, Fin.append_left, Fin.append_right]

theorem evalWord_rhs_familyPairIndex (t : Fin n) : evalWord m (nearWordsRight n nA e (familyPairIndex n nA t)) (Fin.append (Fin.append s c) z') Q =
    m (phiLetterIndex n nA true t) (fun _ => 0) (m (thetaLetterIndex n nA true) z' Q) := by
  simp [nearWordsRight, familyPairIndex, evalWord, paramFormLastBlock, sum_intCast_mul_eq_comp, Fin.append_left, Fin.append_right]

theorem evalWord_lhs_familyInversePairIndex (t : Fin n) : evalWord m (nearWordsLeft n nA e (familyInversePairIndex n nA t)) (Fin.append (Fin.append s c) z') Q =
    m (thetaLetterIndex n nA false) z' (m (phiLetterIndex n nA false t) (fun _ => 0) (m (thetaLetterIndex n nA true) s (m (phiLetterIndex n nA true t) (fun _ => 0) Q))) := by
  simp [nearWordsLeft, familyInversePairIndex, evalWord, nearPairForm, paramFormLastBlock, sum_intCast_mul_eq_comp, Fin.append_left, Fin.append_right]

theorem evalWord_rhs_familyInversePairIndex (t : Fin n) : evalWord m (nearWordsRight n nA e (familyInversePairIndex n nA t)) (Fin.append (Fin.append s c) z') Q = Q := by
  simp [nearWordsRight, familyInversePairIndex, evalWord, Fin.append_left, Fin.append_right]

theorem evalWord_lhs_commuteIndex (l : Fin nA) : evalWord m (nearWordsLeft n nA e (letterPairIndex n nA l)) (Fin.append (Fin.append s c) z') Q =
    m (thetaLetterIndex n nA true) s (m (letterIndex n nA l) c Q) := by
  simp [nearWordsLeft, letterPairIndex, evalWord, nearPairForm, secondParamForm, sum_intCast_mul_eq_comp, Fin.append_left, Fin.append_right, append_addNat]

theorem evalWord_rhs_commuteIndex (l : Fin nA) : evalWord m (nearWordsRight n nA e (letterPairIndex n nA l)) (Fin.append (Fin.append s c) z') Q =
    m (letterIndex n nA l) c (m (thetaLetterIndex n nA true) s Q) := by
  simp [nearWordsRight, letterPairIndex, evalWord, nearPairForm, secondParamForm, sum_intCast_mul_eq_comp, Fin.append_left, Fin.append_right, append_addNat]

end
end Desingularization.LogResolution.PushedBall.ChartPointTower

end WordEvaluationIndices

section CommutatorCloseness

open MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.ChartPointTower
open Desingularization.LogResolution.PushedBall.PointExtension Desingularization.LogResolution.LocalMonomialization

variable {k Ω : Type u} [Field k] [NormedField Ω] {κg : Subfield Ω} [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → AutomorphismFamily κg K a}
  {nA : ℕ} {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {e : ℕ} {Θ Θi : ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e} {p : ℕ}
  [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω]

namespace ChartTower
variable {S : ProductChartAtlas κg K a} {TH : ShiftLetterData k Ω p K a FF Θ Θi} {Lt : ExtendedLetters K a FF ℓA Θ Θi} (D : ChartTower S TH Lt)

theorem ringHomOfAlgHom_mem_extendablePoints_of_mem_level {Q : centerSubalgebraSupAdjoin D.baseChart a →ₐ[k] Ω} {l : ℕ} (hQ : Q ∈ D.level l) {L : ℕ} (hL : L + 1 = 5 * l) :
    ringHomOfAlgHom D.hasSameElements_base Q ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j (L + 1)) := by
  have := hQ; simp only [level, Set.mem_ofPred_eq] at this; rw [hL]; exact this

theorem zero_pow_add_eval₂_lowerTermsPoly_eq_zero (hq : 0 < p ^ TH.D) {r : Fin (1 + n + n + nA)} (h : nearLowerTerms TH r = fun _ => 0) (π : S.𝒜.R (D.j 5) →+* Ω)
    (z : Fin (e + e) → Ω) : ∀ l, (0 : Fin e → Ω) l ^ (p ^ TH.D) + eval₂ (Desingularization.HenselianFunctions.evalPoint π z) 0 (D.Lo' r l) = 0 := by
  intro l
  rw [D.lowerTermsPoly_eq_zero h l]
  simp [zero_pow hq.ne']

theorem close_shiftAction_add (hq : 0 < p ^ TH.D) : ∀ Q ∈ D.level 3, ∀ s c, (∀ i, ‖s i‖₊ ≤ D.ρ) → (∀ i, ‖c i‖₊ ≤ D.ρ) →
    D.IsClose (D.thetaAction true c (D.thetaAction true s Q)) (D.thetaAction true (s + c) Q) := by
  intro Q hQ s c hs hc
  have hQExt14 := D.ringHomOfAlgHom_mem_extendablePoints_of_mem_level hQ (L := 14) (by norm_num)
  obtain ⟨e1, h1⟩ := D.ringHomOfAlgHom_shiftMap (b := true) (by norm_num) hQExt14 hs
  have h1' : ringHomOfAlgHom D.hasSameElements_base (D.thetaAction true s Q) ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j (13 + 1)) := h1
  obtain ⟨e2, -⟩ := D.ringHomOfAlgHom_shiftMap (b := true) (s := c) (by norm_num) h1' hc
  obtain ⟨e3, -⟩ := D.ringHomOfAlgHom_shiftMap (b := true) (s := s + c) (by norm_num) hQExt14 (D.nnnorm_add_le_radius hs hc)
  obtain ⟨h, π, hπ, hπQ⟩ := D.exists_centredPoint_level_five_of_mem hQ (by norm_num)
  have hnear := D.near h π hπ (thetaPairIndex n nA) (Fin.append s c) 0 (D.nnnorm_append_le_radius hs hc) (fun _ => by simp)
    (D.zero_pow_add_eval₂_lowerTermsPoly_eq_zero hq (by funext l; simp [nearLowerTerms, thetaPairIndex, Fin.append_left]) π _)
  rw [evalWord_lhs_addIndex, evalWord_rhs_addIndex, hπQ] at hnear
  refine (D.close_and_close_of_isCloseOnChart _ _ ?_ ?_).1
  · rw [e2, e1, e3]; exact hnear
  · intro i f hf
    have hQ1 : Q ∈ D.level 1 := D.level_succ_subset 1 (D.level_succ_subset 2 hQ)
    have hsQ : D.thetaAction true s Q ∈ D.level 1 := D.level_succ_subset 1 ((D.letterMaps_mem_level_of_mem_level_succ 2 (by norm_num) Q hQ).1 true s hs)
    rw [((D.letterMaps_apply_tuple_eq_of_mem_level_one Q hQ1 i f hf).1 true (s + c) (D.nnnorm_add_le_radius hs hc)),
      ((D.letterMaps_apply_tuple_eq_of_mem_level_one _ hsQ i f hf).1 true c hc), ((D.letterMaps_apply_tuple_eq_of_mem_level_one Q hQ1 i f hf).1 true s hs)]

theorem isClose_thetaAction_familyAction_comm : ∀ Q ∈ D.level 3, ∀ t s s', (∀ i, ‖s i‖₊ ≤ D.ρ) → (∀ i, ‖s' i‖₊ ≤ D.ρ) → D.ExtendsSatisfyingConstraint t Q s s' →
    D.IsClose (D.thetaAction true s (D.familyAction true t Q)) (D.familyAction true t (D.thetaAction true s' Q)) := by
  intro Q hQ t s s' hs hs' hP
  obtain ⟨π, hπ, h, hπQ, hcon⟩ := hP
  have hQExt14 := D.ringHomOfAlgHom_mem_extendablePoints_of_mem_level hQ (L := 14) (by norm_num)
  obtain ⟨e1, h1⟩ := D.ringHomOfAlgHom_automorphismMap (b := true) (t := t) (by norm_num) hQExt14
  have h1' : ringHomOfAlgHom D.hasSameElements_base (D.familyAction true t Q) ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j (13 + 1)) := h1
  obtain ⟨e2, -⟩ := D.ringHomOfAlgHom_shiftMap (b := true) (s := s) (by norm_num) h1' hs
  obtain ⟨e3, h3⟩ := D.ringHomOfAlgHom_shiftMap (b := true) (s := s') (by norm_num) hQExt14 hs'
  have h3' : ringHomOfAlgHom D.hasSameElements_base (D.thetaAction true s' Q) ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j (13 + 1)) := h3
  obtain ⟨e4, -⟩ := D.ringHomOfAlgHom_automorphismMap (b := true) (t := t) (by norm_num) h3'
  have hnear := D.near h π hπ (familyPairIndex n nA t) (Fin.append s 0) s' (D.nnnorm_append_le_radius hs (fun _ => by simp)) hs' hcon
  rw [evalWord_lhs_familyPairIndex, evalWord_rhs_familyPairIndex, hπQ] at hnear
  refine (D.close_and_close_of_isCloseOnChart _ _ ?_ ?_).1
  · rw [e2, e1, e4, e3]; exact hnear
  · intro i f hf
    have hQ1 : Q ∈ D.level 1 := D.level_succ_subset 1 (D.level_succ_subset 2 hQ)
    have hφQ : D.familyAction true t Q ∈ D.level 1 := D.level_succ_subset 1 ((D.letterMaps_mem_level_of_mem_level_succ 2 (by norm_num) Q hQ).2.1 true t)
    have hΘQ : D.thetaAction true s' Q ∈ D.level 1 := D.level_succ_subset 1 ((D.letterMaps_mem_level_of_mem_level_succ 2 (by norm_num) Q hQ).1 true s' hs')
    rw [((D.letterMaps_apply_tuple_eq_of_mem_level_one _ hΘQ i f hf).2.1 true t), ((D.letterMaps_apply_tuple_eq_of_mem_level_one Q hQ1 i f hf).1 true s' hs'),
      ((D.letterMaps_apply_tuple_eq_of_mem_level_one _ hφQ i f hf).1 true s hs), ((D.letterMaps_apply_tuple_eq_of_mem_level_one Q hQ1 i f hf).2.1 true t)]

theorem isClose_familyAction_thetaAction_commutator : ∀ Q ∈ D.level 5, ∀ t s s', (∀ i, ‖s i‖₊ ≤ D.ρ) → (∀ i, ‖s' i‖₊ ≤ D.ρ) → D.ExtendsSatisfyingConstraint t Q s s' →
    D.IsClose Q (D.thetaAction false s' (D.familyAction false t (D.thetaAction true s (D.familyAction true t Q)))) := by
  intro Q hQ t s s' hs hs' hP
  obtain ⟨π, hπ, h, hπQ, hcon⟩ := hP
  have hQExt24 := D.ringHomOfAlgHom_mem_extendablePoints_of_mem_level hQ (L := 24) (by norm_num)
  obtain ⟨e1, h1⟩ := D.ringHomOfAlgHom_automorphismMap (b := true) (t := t) (by norm_num) hQExt24
  have h1' : ringHomOfAlgHom D.hasSameElements_base (D.familyAction true t Q) ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j (23 + 1)) := h1
  obtain ⟨e2, h2⟩ := D.ringHomOfAlgHom_shiftMap (b := true) (s := s) (by norm_num) h1' hs
  have h2' : ringHomOfAlgHom D.hasSameElements_base (D.thetaAction true s (D.familyAction true t Q)) ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j (22 + 1)) := h2
  obtain ⟨e3, h3⟩ := D.ringHomOfAlgHom_automorphismMap (b := false) (t := t) (by norm_num) h2'
  have h3' : ringHomOfAlgHom D.hasSameElements_base (D.familyAction false t (D.thetaAction true s (D.familyAction true t Q))) ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j (21 + 1)) := h3
  obtain ⟨e4, -⟩ := D.ringHomOfAlgHom_shiftMap (b := false) (s := s') (by norm_num) h3' hs'
  have hcon' : ∀ l, s' l ^ (p ^ TH.D) + eval₂ (Desingularization.HenselianFunctions.evalPoint π (Fin.append s 0)) s' (D.Lo' (familyInversePairIndex n nA t) l) = 0 := by
    intro l; rw [D.lowerTermsPoly_familyInversePairIndex, ← D.lowerTermsPoly_familyPairIndex]; exact hcon l
  have hnear := D.near h π hπ (familyInversePairIndex n nA t) (Fin.append s 0) s' (D.nnnorm_append_le_radius hs (fun _ => by simp)) hs' hcon'
  rw [evalWord_lhs_familyInversePairIndex, evalWord_rhs_familyInversePairIndex, hπQ] at hnear
  refine (D.close_and_close_of_isCloseOnChart _ _ ?_ ?_).2
  · rw [e4, e3, e2, e1]; exact hnear
  · intro i f hf
    have hQ4 := (D.letterMaps_mem_level_of_mem_level_succ 4 (by norm_num) Q hQ)
    have hA := hQ4.2.1 true t
    have hB := (D.letterMaps_mem_level_of_mem_level_succ 3 (by norm_num) _ hA).1 true s hs
    have hC := (D.letterMaps_mem_level_of_mem_level_succ 2 (by norm_num) _ hB).2.1 false t
    have hQ1 : Q ∈ D.level 1 := D.level_succ_subset 1 (D.level_succ_subset 2 (D.level_succ_subset 3 (D.level_succ_subset 4 hQ)))
    have hA1 : D.familyAction true t Q ∈ D.level 1 := D.level_succ_subset 1 (D.level_succ_subset 2 (D.level_succ_subset 3 hA))
    have hB1 : D.thetaAction true s (D.familyAction true t Q) ∈ D.level 1 := D.level_succ_subset 1 (D.level_succ_subset 2 hB)
    have hC1 : D.familyAction false t (D.thetaAction true s (D.familyAction true t Q)) ∈ D.level 1 := D.level_succ_subset 1 hC
    rw [((D.letterMaps_apply_tuple_eq_of_mem_level_one _ hC1 i f hf).1 false s' hs'), ((D.letterMaps_apply_tuple_eq_of_mem_level_one _ hB1 i f hf).2.1 false t),
      ((D.letterMaps_apply_tuple_eq_of_mem_level_one _ hA1 i f hf).1 true s hs), ((D.letterMaps_apply_tuple_eq_of_mem_level_one Q hQ1 i f hf).2.1 true t)]

theorem close_shiftAction_comm (hq : 0 < p ^ TH.D) : ∀ Q ∈ D.level 3, ∀ l s c, (∀ i, ‖s i‖₊ ≤ D.ρ) → ‖c‖₊ ≤ D.ρ →
    D.IsClose (D.thetaAction true s (D.extraLetterAction l c Q)) (D.extraLetterAction l c (D.thetaAction true s Q)) := by
  intro Q hQ l s c hs hc
  have hQExt14 := D.ringHomOfAlgHom_mem_extendablePoints_of_mem_level hQ (L := 14) (by norm_num)
  obtain ⟨e1, h1⟩ := D.ringHomOfAlgHom_axisMap (l := l) (by norm_num) hQExt14 hc
  have h1' : ringHomOfAlgHom D.hasSameElements_base (D.extraLetterAction l c Q) ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j (13 + 1)) := h1
  obtain ⟨e2, -⟩ := D.ringHomOfAlgHom_shiftMap (b := true) (s := s) (by norm_num) h1' hs
  obtain ⟨e3, h3⟩ := D.ringHomOfAlgHom_shiftMap (b := true) (s := s) (by norm_num) hQExt14 hs
  have h3' : ringHomOfAlgHom D.hasSameElements_base (D.thetaAction true s Q) ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j (13 + 1)) := h3
  obtain ⟨e4, -⟩ := D.ringHomOfAlgHom_axisMap (l := l) (by norm_num) h3' hc
  obtain ⟨h, π, hπ, hπQ⟩ := D.exists_centredPoint_level_five_of_mem hQ (by norm_num)
  have hnear := D.near h π hπ (letterPairIndex n nA l) (Fin.append s fun _ => c) 0 (D.nnnorm_append_le_radius hs fun _ => hc) (fun _ => by simp)
    (D.zero_pow_add_eval₂_lowerTermsPoly_eq_zero hq (by funext l'; simp [nearLowerTerms, letterPairIndex, Fin.append_right]) π _)
  rw [evalWord_lhs_commuteIndex, evalWord_rhs_commuteIndex, hπQ] at hnear
  refine (D.close_and_close_of_isCloseOnChart _ _ ?_ ?_).1
  · rw [e2, e1, e4, e3]; exact hnear
  · intro i f hf
    have hQ1 : Q ∈ D.level 1 := D.level_succ_subset 1 (D.level_succ_subset 2 hQ)
    have hAQ : D.extraLetterAction l c Q ∈ D.level 1 := D.level_succ_subset 1 ((D.letterMaps_mem_level_of_mem_level_succ 2 (by norm_num) Q hQ).2.2 l c hc)
    have hΘQ : D.thetaAction true s Q ∈ D.level 1 := D.level_succ_subset 1 ((D.letterMaps_mem_level_of_mem_level_succ 2 (by norm_num) Q hQ).1 true s hs)
    rw [((D.letterMaps_apply_tuple_eq_of_mem_level_one _ hΘQ i f hf).2.2 l c hc), ((D.letterMaps_apply_tuple_eq_of_mem_level_one Q hQ1 i f hf).1 true s hs),
      ((D.letterMaps_apply_tuple_eq_of_mem_level_one _ hAQ i f hf).1 true s hs), ((D.letterMaps_apply_tuple_eq_of_mem_level_one Q hQ1 i f hf).2.2 l c hc)]

end ChartTower
end Desingularization.LogResolution.PushedBall.ChartPointTower

end CommutatorCloseness

end CommutatorCloseness

section PaddedLetters

open MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.ChartPointTower
open Desingularization.LogResolution.PushedBall.PointExtension Desingularization.LogResolution.LocalMonomialization

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

section
variable {L : Type u} [Field L] [Algebra k L] {v : Valuation L ℝ≥0} [CompleteSpace Ω] [IsAlgClosed Ω]

noncomputable def padLetter {e : ℕ} (i₀ : Fin e) (A : ParametrizedPointMap k v Ω 1) : ParametrizedPointMap k v Ω e where
  act P s := A.act P ![s i₀]
  gr := A.gr
  gr_ok := A.gr_ok
  lnk P s hP hs := A.lnk P ![s i₀] hP (fun i => by fin_cases i; simpa using hs i₀)
  hf f hf0 := by
    obtain ⟨c, hc, g, hg, hact⟩ := A.hf f hf0
    let ρ : MvPolynomial (Fin 1) v.integer →+* MvPolynomial (Fin e) v.integer := (rename fun _ => i₀).toRingHom
    have hρ : ∀ x ∈ Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer 1, ρ x ∈ Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer e := by
      intro x hx
      have : Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer 1 ≤ (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer e).comap ρ := by
        rw [Desingularization.HenselianFunctions.maximalIdealMvPolynomial, Ideal.span_le]
        rintro _ ⟨r, hr, rfl⟩
        show ρ (C r) ∈ Desingularization.HenselianFunctions.maximalIdealMvPolynomial v v.integer e
        simp only [ρ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_C]
        exact Ideal.subset_span ⟨r, hr, rfl⟩
      exact this hx
    refine ⟨c, hc, fun π => g (π.comp ρ), ?_, fun P s hP hs => ?_⟩
    · have hle : A.gr.toSubring ≤ v.integer := fun c hc => A.gr_ok.2 c hc
      have := isPresentedFunctionWithResidue_comp ρ hρ (IsPresentedFunction.isGround_groundPolynomial_of_map_C hle le_rfl ρ fun r => by simp [ρ]; rfl) hg
      simpa [ρ, rename_C] using this
    · have e1 : (Desingularization.HenselianFunctions.evalPoint (restrictPoint P v.integer) s).comp ρ = Desingularization.HenselianFunctions.evalPoint (restrictPoint P v.integer) ![s i₀] := by
        apply MvPolynomial.ringHom_ext
        · intro r; simp [ρ, Desingularization.HenselianFunctions.evalPoint]
        · intro l; fin_cases l; simp [ρ, Desingularization.HenselianFunctions.evalPoint]
      simp only
      rw [e1]
      exact hact P ![s i₀] hP (fun i => by fin_cases i; simpa using hs i₀)

theorem padLetter_act {e : ℕ} (i₀ : Fin e) (A : ParametrizedPointMap k v Ω 1) (P : L →ₐ[k] Ω) (s : Fin e → Ω) :
    (padLetter i₀ A).act P s = A.act P ![s i₀] := rfl

end

variable {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω}

theorem preservesValuation_of_isIsometricPoint {L : IntermediateField k Ω} {P : L →ₐ[k] Ω} (hP : IsIsometricPoint (Desingularization.restrict (normValuation Ω) L) P) : PreservesValuation (normValuation Ω) P :=
  fun f => hP f

theorem isIsometricPoint_of_preservesValuation {L : IntermediateField k Ω} {P : L →ₐ[k] Ω} (hP : PreservesValuation (normValuation Ω) P) : IsIsometricPoint (Desingularization.restrict (normValuation Ω) L) P :=
  fun f => hP f

theorem nonempty_extendedLetters [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω] (hB : IsLargeHahnField k Ω)
    (hV : IsValuedFunctionFieldOverGround κg K) (hG : IsGaussTuple (normValuation Ω) K.val a 1) {n : ℕ} (FF : Fin n → AutomorphismFamily κg K a)
    {nA : ℕ} (ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1) (hLet : ∀ l, ∃ t j, IsLetterOfFamily (FF t) j (ℓA l))
    {e : ℕ} (he : 1 ≤ e) (Θ Θi : ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e)
    (hgr : Desingularization.LogResolution.PushedBall.IsLeadingTermTrivial k Ω Θ ∧ Desingularization.LogResolution.PushedBall.IsLeadingTermTrivial k Ω Θi)
    (hgΘ : Θ.gr = groundComapSubfield κg K ∧ Θi.gr = groundComapSubfield κg K) : Nonempty (ExtendedLetters K a FF ℓA Θ Θi) := by
  have hLE := Desingularization.LogResolution.AdditiveWords.letterExtendsToAdjoin k Ω κg hB K N a hV.1 hG
  have hFL := Desingularization.LogResolution.AdditiveWords.familyDefinesLetter k Ω κg hB K N a hV hG
  have hΘ : ∀ b : Bool, ∃ ℓ' : ParametrizedPointMap k (adjoinValuation K a) Ω e, ℓ'.gr = groundComapSubfield κg (adjoinTuple K a) ∧ ∀ P s, PreservesValuation (normValuation Ω) P → (∀ i, ‖s i‖ ≤ 1) →
      (∀ f : K, ℓ'.act P s (baseInclusion K a f) = (if b then Θ else Θi).act (P.comp (baseInclusion K a)) s f) ∧
      ∀ i (f : adjoinTuple K a), (f : Ω) = a i → ℓ'.act P s f = P f := by
    intro b
    refine hLE e (if b then Θ else Θi) (fun P s hP hs f hf => ?_) (by cases b; exacts [hgΘ.2, hgΘ.1])
    cases b
    · exact hgr.2 P s (isIsometricPoint_of_preservesValuation hP) hs f hf
    · exact hgr.1 P s (isIsometricPoint_of_preservesValuation hP) hs f hf
  have hA : ∀ l, ∃ ℓ' : ParametrizedPointMap k (adjoinValuation K a) Ω 1, ℓ'.gr = groundComapSubfield κg (adjoinTuple K a) ∧ ∀ P s, PreservesValuation (normValuation Ω) P → (∀ i, ‖s i‖ ≤ 1) →
      (∀ f : K, ℓ'.act P s (baseInclusion K a f) = (ℓA l).act (P.comp (baseInclusion K a)) s f) ∧
      ∀ i (f : adjoinTuple K a), (f : Ω) = a i → ℓ'.act P s f = P f := by
    intro l
    obtain ⟨t, j, hl⟩ := hLet l
    exact hLE 1 (ℓA l) hl.2.1 hl.2.2.2
  choose Θ' gΘ hΘ' using hΘ
  choose A₁ gA hA₁ using hA
  choose φ' gφ hφ' using fun (b : Bool) (t : Fin n) => hFL (FF t) e b
  have he' : 0 < e := he
  refine ⟨{ he := he', Θ' := Θ', φ' := φ', A' := fun l => padLetter ⟨0, he'⟩ (A₁ l), hΘ := ?_, hA := ?_, hφ := ?_, gr := ⟨gΘ, gφ, gA⟩ }⟩
  · intro b P s hP hs
    exact hΘ' b P s (preservesValuation_of_isIsometricPoint hP) hs
  · intro l P s hP hs
    have hs' : ∀ i, ‖(![s ⟨0, he'⟩] : Fin 1 → Ω) i‖ ≤ 1 := fun i => by fin_cases i; simpa using hs _
    obtain ⟨h1, h2⟩ := hA₁ l P ![s ⟨0, he'⟩] (preservesValuation_of_isIsometricPoint hP) hs'
    exact ⟨fun f => by rw [padLetter_act]; exact h1 f, fun i f hf => by rw [padLetter_act]; exact h2 i f hf⟩
  · intro b t P s j hj hjP f
    exact hφ' b t P s j hj hjP f

end Desingularization.LogResolution.PushedBall.ChartPointTower

end PaddedLetters

open MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.ChartPointTower
open Desingularization.LogResolution.PushedBall.PointExtension Desingularization.LogResolution.LocalMonomialization

section
variable {k Ω : Type u} [Field k] [NormedField Ω] {κg : Subfield Ω} [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → AutomorphismFamily κg K a}
  {nA : ℕ} {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {e : ℕ} {Θ Θi : ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e} {p : ℕ}
  [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω]
  {S : ProductChartAtlas κg K a} {TH : ShiftLetterData k Ω p K a FF Θ Θi} {Lt : ExtendedLetters K a FF ℓA Θ Θi}

noncomputable def tower (hM : LetterMapsEqTowerExtensions.{u}) (hq : 0 < p ^ TH.D) (D : ChartTower S TH Lt) :
    ChartPointTower k Ω p K a FF ℓA Θ Θi D.baseChart where
  ρ := D.ρ
  ρ_gt := D.ρ_gt
  θ := D.θ
  Ctop := D.Ctop
  top_le := S.isDominatedBy_trans ((S.chartIndex_le_iff_isDominatedBy _ _).1 (D.le_index_of_le (Nat.zero_le 31))) D.top
  Lev := D.level
  lev_anti := D.level_succ_subset
  lev_pt := D.isPoint_of_mem_level_zero
  lev_top := D.comp_inclusion_mem_level_six
  mΘ := D.thetaAction
  mφ := D.familyAction
  mA := D.extraLetterAction
  m_lev := D.letterMaps_mem_level_of_mem_level_succ
  moves_apply_generator_eq := D.letterMaps_apply_tuple_eq_of_mem_level_one
  m_inv := D.letterMaps_not_comp_self_of_mem_level_two
  mΘ_eq := (hM D).1
  mA_eq := (hM D).2
  g_mem := D.g_mem
  mφ_eq := D.familyAction_apply_eq_of_isCentredPoint
  D := TH.D
  ψ := TH.ψ
  ψ_mem := D.ψ_mem
  ψ_deg := TH.ψ_deg
  ψ_lead := TH.ψ_lead
  Psi := D.ExtendsSatisfyingConstraint
  psi_def := D.extendsSatisfyingConstraint_of_additiveSystemValue_eq_zero
  Close := D.IsClose
  close_def := fun _ _ => Iff.rfl
  close_add := D.close_shiftAction_add hq
  close_φ := D.isClose_thetaAction_familyAction_comm
  close_k := D.isClose_familyAction_thetaAction_commutator
  close_A := D.close_shiftAction_comm hq

end

theorem existsChartPointTower_of_henselization_valueGroupDense {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    (hM : LetterMapsEqTowerExtensions.{u}) (hT : ExistsTowerDatumAdaptedToAffine.{u}) (hHenselizationInProductCharts : HenselizationInProductCharts k Ω) (hDV : ValueGroupDense k Ω) : ExistsChartPointTower k Ω := by
  intro κg p _ _ _ _ _ hB K hV hE hF hPC N a hG n FF nA ℓA hLet e Θ Θi hTH A hA S₁ hS₁ θ₀ hθ₀
  obtain ⟨TH⟩ := hTH
  obtain ⟨S⟩ := nonempty_setup hV hE hF hG
  obtain ⟨Lt⟩ := nonempty_extendedLetters hB hV hG FF ℓA hLet TH.e_pos Θ Θi TH.gr TH.grΘ
  obtain ⟨D, hDen, hSees, hθ1, hθ2⟩ :=
    hT p hB hHenselizationInProductCharts hDV K hV hE hF hPC N a hG n FF nA ℓA hLet e Θ Θi TH Lt S A hA S₁ hS₁ θ₀ hθ₀
  have hq : 0 < p ^ TH.D := pow_pos (Fact.out : p.Prime).pos _
  exact ⟨D.baseChart, tower hM hq D, hDen, hSees, hθ1, hθ2⟩

end Desingularization.LogResolution.PushedBall.ChartPointTower
