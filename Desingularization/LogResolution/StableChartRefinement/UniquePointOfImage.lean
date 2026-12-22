module

public import Desingularization.LogResolution.StableChartRefinement.GaussTupleAlgHomExtension
public import Desingularization.LogResolution.StableChartRefinement.PushedEmbedding
public import Desingularization.LogResolution.HahnFieldEmbeddings.GaussTupleCriteria
public import Desingularization.LogResolution.StableChartRefinement.PushforwardHypotheses
public import Desingularization.LogResolution.StableChartRefinement.HenselizationSubalgebra
public import Desingularization.LogResolution.StableChartRefinement.ChartTowerGround

@[expose] public section

section SupAdjoinEvaluation

open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]

theorem mem_of_mem_centerRing {K : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) K) {f : Ω} (hf : f ∈ C.R) : f ∈ K := by
  obtain ⟨_, B, hB, hR⟩ := C.aff
  have hf' : f ∈ centerLocalization (normValuation Ω) B := by rw [← hR]; exact hf
  obtain ⟨g, hg, h, hh, -, rfl⟩ := hf'
  exact (hB.2.2 _).2 ⟨g, hg, h, hh, rfl⟩

theorem exists_mvPolynomial_eval₂_eq_of_mem_sup_adjoin {K : IntermediateField k Ω} (Ch : ValuationChart (normValuation Ω) K) {N : ℕ} (a : Fin N → Ω) {g : Ω}
    (hg : g ∈ Ch.R ⊔ Algebra.adjoin k (range a)) :
    ∃ p : MvPolynomial (Fin N) K, (∀ d, ((p.coeff d : K) : Ω) ∈ Ch.R) ∧ g = eval₂ (K.val : K →+* Ω) a p := by
  classical
  let G : Subalgebra k Ω :=
    { carrier := {g | ∃ p : MvPolynomial (Fin N) K, (∀ d, ((p.coeff d : K) : Ω) ∈ Ch.R) ∧ g = eval₂ (K.val : K →+* Ω) a p}
      mul_mem' := by
        rintro _ _ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
        refine ⟨p * q, fun d => ?_, by rw [eval₂_mul]⟩
        rw [coeff_mul]
        push_cast
        exact Subalgebra.sum_mem _ fun x _ => Subalgebra.mul_mem _ (hp _) (hq _)
      add_mem' := by
        rintro _ _ ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
        refine ⟨p + q, fun d => ?_, by rw [eval₂_add]⟩
        rw [MvPolynomial.coeff_add]; push_cast
        exact Subalgebra.add_mem _ (hp _) (hq _)
      algebraMap_mem' := fun c => by
        refine ⟨C (algebraMap k K c), fun d => ?_, by simp⟩
        rw [coeff_C]
        split_ifs
        · simpa using Ch.R.algebraMap_mem c
        · simpa using Ch.R.zero_mem }
  have h1 : Ch.R ≤ G := fun f hf =>
    ⟨MvPolynomial.C ⟨f, mem_of_mem_centerRing Ch hf⟩, fun d => by
      rw [coeff_C]; split_ifs
      · exact hf
      · simpa using Ch.R.zero_mem, by simp⟩
  have h2 : Algebra.adjoin k (range a) ≤ G := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    refine ⟨X i, fun d => ?_, by simp⟩
    rw [coeff_X]; split_ifs
    · simpa using Ch.R.one_mem
    · simpa using Ch.R.zero_mem
  exact (sup_le h1 h2) hg

theorem norm_eval₂_le_one {L : IntermediateField k Ω} (φ : L →ₐ[k] Ω) {N : ℕ} {a : Fin N → Ω} (ha : ∀ i, ‖a i‖ ≤ 1)
    (p : MvPolynomial (Fin N) L) (hp : ∀ d, ‖φ (p.coeff d)‖ ≤ 1) : ‖eval₂ (φ : L →+* Ω) a p‖ ≤ 1 := by
  rw [Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation.eval₂_eq_sum_support]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun d _ => ?_
  rw [norm_mul, norm_prod]
  exact mul_le_one₀ (hp d) (Finset.prod_nonneg fun _ _ => norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    fun i _ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (ha i))

theorem norm_eval₂_lt_one {L : IntermediateField k Ω} (φ : L →ₐ[k] Ω) {N : ℕ} {a : Fin N → Ω} (ha : ∀ i, ‖a i‖ ≤ 1)
    (p : MvPolynomial (Fin N) L) (hp : ∀ d, ‖φ (p.coeff d)‖ < 1) : ‖eval₂ (φ : L →+* Ω) a p‖ < 1 := by
  rw [Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation.eval₂_eq_sum_support]
  refine norm_sum_lt_of_forall_lt _ _ zero_lt_one fun d _ => ?_
  rw [norm_mul, norm_prod]
  calc ‖φ (p.coeff d)‖ * ∏ i, ‖a i ^ d i‖ ≤ ‖φ (p.coeff d)‖ * 1 :=
        mul_le_mul_of_nonneg_left (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
          fun i _ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (ha i)) (norm_nonneg _)
    _ < 1 := by rw [mul_one]; exact hp d

end
end Desingularization.LogResolution.PushedBall.PushedFamilies

end SupAdjoinEvaluation

section ImageOnBase

open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation Desingularization.LogResolution.AdditiveWords.GaussTupleAppend

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

noncomputable def imageOnBase (Y : PushedValuation X) : K →ₐ[k] Ω := Y.Q.comp (IntermediateField.inclusion le_sup_left)

theorem apply_mem_adjoinTuple (i : Fin N) : a i ∈ adjoinTuple K a :=
  (le_sup_right : adjoin k (range a) ≤ adjoinTuple K a) (subset_adjoin k _ ⟨i, rfl⟩)

theorem isGaussTuple_imageOnBase (Y : PushedValuation X) (hg1 : IsGaussTuple (normValuation Ω) Y.Q.fieldRange.val (Fin.append a Y.c) 1) :
    IsGaussTuple (normValuation Ω) (imageOnBase Y) a 1 := by
  have h := isGaussTuple_of_forall_mem (φ := imageOnBase Y) (M := Y.Q.fieldRange) (fun x => ⟨_, rfl⟩) hg1
  have h2 := isGaussTuple_comp_of_injective h (Fin.castAdd_injective N X.e)
  simp only [Function.comp_def, Fin.append_left] at h2
  exact h2

theorem exists_algHom_adjoinTuple_extending_imageOnBase (Y : PushedValuation X) (hg1 : IsGaussTuple (normValuation Ω) Y.Q.fieldRange.val (Fin.append a Y.c) 1)
    (hga : IsGaussTuple (normValuation Ω) K.val a 1) :
    ∃ Qa : adjoinTuple K a →ₐ[k] Ω, (∀ f : K, Qa (IntermediateField.inclusion le_sup_left f) = imageOnBase Y f) ∧
      (∀ i, Qa ⟨a i, apply_mem_adjoinTuple i⟩ = a i) ∧
      ∀ q : MvPolynomial (Fin N) K, Qa (evalTupleHom le_sup_left apply_mem_adjoinTuple q) = eval₂ (imageOnBase Y : K →+* Ω) a q :=
  exists_algHom_extension_of_isGaussTuple le_sup_left apply_mem_adjoinTuple le_rfl (fun _ => zero_lt_one) hga (isGaussTuple_imageOnBase Y hg1)

theorem norm_imageOnBase_of_mem_thirdChart (Y : PushedValuation X) (hY : PushedHasSmallerCorank Y) (f : K) (hf : (f : Ω) ∈ X.C₃.R) :
    ‖imageOnBase Y f‖ ≤ 1 ∧ (‖(f : Ω)‖ < 1 → ‖imageOnBase Y f‖ < 1) ∧ ‖imageOnBase Y f - f‖ < 1 :=
  hY.1 (IntermediateField.inclusion le_sup_left f) hf

theorem secondChart_centerRing_le_thirdChart (X : ChartTower p K a FF ℓA) : X.C₂.R ≤ X.C₃.R := (X.h₃ true).le.1.1

theorem norm_algHom_of_mem_secondChart_sup_adjoin (Y : PushedValuation X) (hY : PushedHasSmallerCorank Y) (hg1 : IsGaussTuple (normValuation Ω) Y.Q.fieldRange.val (Fin.append a Y.c) 1)
    (hga : IsGaussTuple (normValuation Ω) K.val a 1) (Qa : adjoinTuple K a →ₐ[k] Ω)
    (hQa : ∀ q : MvPolynomial (Fin N) K, Qa (evalTupleHom le_sup_left apply_mem_adjoinTuple q) = eval₂ (imageOnBase Y : K →+* Ω) a q)
    (g : adjoinTuple K a) (hg : (g : Ω) ∈ X.C₂.R ⊔ Algebra.adjoin k (range a)) :
    ‖Qa g‖ ≤ 1 ∧ (‖(g : Ω)‖ < 1 → ‖Qa g‖ < 1) ∧ (‖(g : Ω)‖ = 1 → ‖Qa g‖ = 1) := by
  obtain ⟨q, hq, hgq⟩ := exists_mvPolynomial_eval₂_eq_of_mem_sup_adjoin X.C₂ a hg
  have hg' : g = evalTupleHom le_sup_left apply_mem_adjoinTuple q := Subtype.ext (by rw [coe_evalTupleHom, hgq])
  have ha1 : ∀ i, ‖a i‖ ≤ 1 := fun i => ((norm_eq_and_le_of_isGaussTuple hga).1 i).le
  have hc := fun d => norm_imageOnBase_of_mem_thirdChart Y hY (q.coeff d) (secondChart_centerRing_le_thirdChart X (hq d))
  have hGK := (norm_eq_and_le_of_isGaussTuple hga).2 q
  have hGQ := (norm_eq_and_le_of_isGaussTuple (isGaussTuple_imageOnBase Y hg1)).2 q
  have hmon : ∀ d : Fin N →₀ ℕ, ‖∏ i, a i ^ d i‖ = 1 := fun d => by
    rw [norm_prod]; exact Finset.prod_eq_one fun i _ => by rw [norm_pow, (norm_eq_and_le_of_isGaussTuple hga).1 i]; simp
  rw [hg', hQa]
  have hgv : ((evalTupleHom le_sup_left apply_mem_adjoinTuple q : adjoinTuple K a) : Ω) = eval₂ (K.val : K →+* Ω) a q := by
    rw [coe_evalTupleHom]
  rw [hgv]
  refine ⟨norm_eval₂_le_one _ ha1 q fun d => (hc d).1, fun hlt => ?_, fun h1 => ?_⟩
  · refine norm_eval₂_lt_one _ ha1 q fun d => (hc d).2.1 ?_
    have h3 := hGK d
    rw [hmon, mul_one] at h3
    exact lt_of_le_of_lt h3 hlt
  · refine le_antisymm (norm_eval₂_le_one _ ha1 q fun d => (hc d).1) ?_
    by_contra hcon
    push Not at hcon
    have hex : ∃ d, ‖((q.coeff d : K) : Ω)‖ = 1 := by
      by_contra hno
      push Not at hno
      have hlt : ∀ d, ‖K.val (q.coeff d)‖ < 1 := fun d => by
        have h2 := hGK d
        rw [hmon, mul_one] at h2
        exact lt_of_le_of_ne (h2.trans h1.le) (hno d)
      have h4 := norm_eval₂_lt_one K.val ha1 q hlt
      rw [h1] at h4
      exact lt_irrefl _ h4
    obtain ⟨d, hd⟩ := hex
    have hQd : ‖imageOnBase Y (q.coeff d)‖ = 1 := by
      rw [← hd]; exact norm_eq_of_norm_sub_lt (by rw [hd]; exact (hc d).2.2)
    have h5 := hGQ d
    rw [hmon, mul_one, hQd] at h5
    exact absurd h5 (not_le.2 hcon)

end
end Desingularization.LogResolution.PushedBall.PushedFamilies

end ImageOnBase

section CompatibleFamilyCriterion

open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace PushedFamilies

section
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {p : ℕ} {K : IntermediateField k Ω} {N n nA : ℕ}
  {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

def IsPointOfImage (Y : PushedValuation X) (S : Subalgebra k (Ω)) (π : S →ₐ[k] Ω) : Prop :=
  IsCentredPoint S X.C₂.x π ∧
  (∀ (f : adjoinTuple (K) ![Y.u]) (f' : S), (f : Ω) ∈ X.C₂.R → (f : Ω) = f' → π f' = Y.Q f) ∧
  (∀ i (f' : S), (f' : Ω) = a i → π f' = a i)

def ExistsUniquePoint (Y : PushedValuation X) : Prop := ∀ (S : Subalgebra k (Ω)), (S : Set (Ω)) = localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin X.C₂ a) →
  (∃ π, IsPointOfImage Y S π) ∧ ∀ π π', IsPointOfImage Y S π → IsPointOfImage Y S π' → π = π'

def FixesParameterAndMatchesPoints (Y : PushedValuation X) (t : Fin n) (Φ₁ : AutomorphismFamily Y.pushedGround Y.Q.fieldRange (Fin.append a Y.c)) : Prop :=
  Φ₁.g Y.u = Y.u ∧
  (∀ (S : Subalgebra k (Ω)), (S : Set (Ω)) = localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin X.C₂ a) → ∀ π, IsCentredPoint S X.C₂.x π →
    (∀ (f : adjoinTuple (K) ![Y.u]) (f' : S), (f : Ω) ∈ X.C₂.R → (f : Ω) = f' → π f' = Y.Q f) →
    (∀ i (f' : S), (f' : Ω) = a i → π f' = a i) →
    ∀ (f : adjoinTuple (K) ![Y.u]), (f : Ω) ∈ X.C₁.R → ∀ f' : S,
      ((f' : Ω) = (FF t).g f → Φ₁.g (Y.Q f) = π f') ∧ ((f' : Ω) = (FF t).g.symm f → Φ₁.g.symm (Y.Q f) = π f')) ∧
  (∀ (Qa : adjoinTuple (adjoinTuple (K) ![Y.u]) a →ₐ[k] Ω),
    (∀ (f : adjoinTuple (K) ![Y.u]) (f' : adjoinTuple (adjoinTuple (K) ![Y.u]) a), (f : Ω) = f' → Qa f' = Y.Q f) →
    (∀ i (f' : adjoinTuple (adjoinTuple (K) ![Y.u]) a), (f' : Ω) = a i → Qa f' = a i) →
    ∀ (f : adjoinTuple (K) ![Y.u]) (h : adjoinTuple (adjoinTuple (K) ![Y.u]) a), (f : Ω) ∈ K →
      (FF t).g f = h → Φ₁.g (Y.Q f) = Qa h)

end

section
variable {k κ : Type u} [Field k] [Field κ] [Algebra k κ]
variable {κg : Subfield (Desingularization.AbsorbingWords.RealHahnSeries κ)}
variable {p : ℕ} {K₀ : IntermediateField k (Desingularization.AbsorbingWords.RealHahnSeries κ)} {j : ℕ} {T : Fin j → Desingularization.AbsorbingWords.RealHahnSeries κ} {N n nA : ℕ}
  {a : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ} {FF : Fin n → AutomorphismFamily κg (adjoinTuple K₀ T) a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation _) (adjoinTuple K₀ T)) (Desingularization.AbsorbingWords.RealHahnSeries κ) 1} {X : ChartTower p (adjoinTuple K₀ T) a FF ℓA}

theorem isCompatibleFamily_of_fixesParameterAndMatchesPoints {Y : PushedValuation X} {t : Fin n} {Φ₁ : AutomorphismFamily Y.pushedGround Y.Q.fieldRange (Fin.append a Y.c)} (h : FixesParameterAndMatchesPoints Y t Φ₁)
    (hg : Φ₁.HasGroupLaw) : IsCompatibleFamily Y t Φ₁ := ⟨h.1, h.2.1, h.2.2, hg⟩
end
end PushedFamilies
end Desingularization.LogResolution.PushedBall

end CompatibleFamilyCriterion

section CenterSubalgebraAdjoinTuple

open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation Desingularization.LogResolution.AdditiveWords.GaussTupleAppend

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem secondChart_sup_adjoin_le_adjoinTuple (X : ChartTower p K a FF ℓA) : X.C₂.R ⊔ Algebra.adjoin k (range a) ≤ (adjoinTuple K a).toSubalgebra :=
  sup_le (fun f hf => (le_sup_left : K ≤ adjoinTuple K a) (mem_of_mem_centerRing X.C₂ hf))
    (Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact apply_mem_adjoinTuple i))

theorem centerSubalgebraAdjoin_le_adjoinTuple (X : ChartTower p K a FF ℓA) : centerSubalgebraSupAdjoin X.C₂ a ≤ (adjoinTuple K a).toSubalgebra := by
  rintro _ ⟨g, hg, h, hh, -, rfl⟩
  exact (adjoinTuple K a).div_mem (secondChart_sup_adjoin_le_adjoinTuple X hg) (secondChart_sup_adjoin_le_adjoinTuple X hh)

theorem mem_centerSubalgebraAdjoin_of_mem_ground {C : ValuationChart (normValuation Ω) K} (hG : C.IsCenterOfFiniteType κg) {M : ℕ} (b : Fin M → Ω) : ∀ c ∈ κg, c ∈ centerSubalgebraSupAdjoin C b :=
  fun c hc => le_centerSubalgebra _ ((le_sup_left : C.R ≤ _) (mem_centerRing_of_isCenterOfFiniteType hG c hc))

theorem mem_localHenselization_of_mem_centerSubalgebraAdjoin [Desingularization.LogResolution.IsPerfectPrimeField k] (X : ChartTower p K a FF ℓA) {M : ℕ} {b : Fin M → Ω} {z : Ω} (hz : z ∈ centerSubalgebraSupAdjoin X.C₂ b) :
    z ∈ localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin X.C₂ b) := LocalHenselization.mem_localHenselization (mem_centerSubalgebraAdjoin_of_mem_ground X.secondChart_isCenterOfFiniteType b) hz

theorem norm_eq_one_of_normValuation_eq_one {h : Ω} (h1 : normValuation Ω h = 1) : ‖h‖ = 1 := by
  have := congrArg (fun x : ℝ≥0 => (x : ℝ)) h1
  simpa [normValuation, NormedField.valuation_apply] using this

theorem isCenteredPoint_comp_inclusion (Y : PushedValuation X) (hY : PushedHasSmallerCorank Y) (hg1 : IsGaussTuple (normValuation Ω) Y.Q.fieldRange.val (Fin.append a Y.c) 1)
    (hga : IsGaussTuple (normValuation Ω) K.val a 1) (Qa : adjoinTuple K a →ₐ[k] Ω)
    (hQa : ∀ q : MvPolynomial (Fin N) K, Qa (evalTupleHom le_sup_left apply_mem_adjoinTuple q) = eval₂ (imageOnBase Y : K →+* Ω) a q) :
    IsCentredPoint (centerSubalgebraSupAdjoin X.C₂ a) ![] (Qa.comp (Subalgebra.inclusion (centerSubalgebraAdjoin_le_adjoinTuple X))) := by
  refine ⟨fun f => ?_, fun i => Fin.elim0 i⟩
  obtain ⟨g, hg, h, hh, h1, hf⟩ := f.2
  have hgA := secondChart_sup_adjoin_le_adjoinTuple X hg
  have hhA := secondChart_sup_adjoin_le_adjoinTuple X hh
  have e : (Subalgebra.inclusion (centerSubalgebraAdjoin_le_adjoinTuple X) f : adjoinTuple K a) = (⟨g, hgA⟩ : adjoinTuple K a) / (⟨h, hhA⟩ : adjoinTuple K a) :=
    Subtype.ext (by
      simp only [Subalgebra.coe_inclusion]; rw [hf]; rfl)
  have Ng := norm_algHom_of_mem_secondChart_sup_adjoin Y hY hg1 hga Qa hQa ⟨g, hgA⟩ hg
  have Nh := norm_algHom_of_mem_secondChart_sup_adjoin Y hY hg1 hga Qa hQa ⟨h, hhA⟩ hh
  have hh1 : ‖h‖ = 1 := norm_eq_one_of_normValuation_eq_one h1
  have hQh : ‖Qa ⟨h, hhA⟩‖ = 1 := Nh.2.2 hh1
  simp only [AlgHom.comp_apply, e, map_div₀, norm_div, hQh, div_one]
  refine ⟨Ng.1, fun hlt => Ng.2.1 ?_⟩
  have : ‖(f : Ω)‖ = ‖g‖ := by rw [hf, norm_div, hh1, div_one]
  rw [← this]; exact hlt

theorem norm_imageOnBase_monomialCoords (Y : PushedValuation X) (hY : PushedHasSmallerCorank Y) (i : Fin X.C₂.r) (f : K) (hf : (f : Ω) = X.C₂.x i) :
    ‖imageOnBase Y f‖ = ‖(f : Ω)‖ := by
  obtain ⟨e, he, he1, m, hm⟩ := (X.h₃ true).le.2 i
  have heK : e ∈ K := mem_of_mem_centerRing X.C₃ he
  have hxK : ∀ l, X.C₃.x l ∈ K := fun l => mem_of_mem_centerRing X.C₃ (X.C₃.x_mem l).1
  have hfe : f = ⟨e, heK⟩ * ∏ l, (⟨X.C₃.x l, hxK l⟩ : K) ^ m l := Subtype.ext (by
    rw [hf, hm]; push_cast; rfl)
  have hQe : ‖imageOnBase Y ⟨e, heK⟩‖ = 1 := by
    have h1 : ‖e‖ = 1 := norm_eq_one_of_normValuation_eq_one he1
    have := (norm_imageOnBase_of_mem_thirdChart Y hY ⟨e, heK⟩ he).2.2
    rw [← h1]; exact norm_eq_of_norm_sub_lt (by rw [h1]; exact this)
  have hQx : ∀ l, ‖imageOnBase Y ⟨X.C₃.x l, hxK l⟩‖ = ‖X.C₃.x l‖ := fun l =>
    hY.2.1 l (IntermediateField.inclusion le_sup_left ⟨X.C₃.x l, hxK l⟩) rfl
  rw [hfe, map_mul, map_prod, norm_mul, norm_prod, hQe, one_mul]
  simp only [map_zpow₀, norm_zpow, hQx]
  rw [show ((⟨e, heK⟩ * ∏ l, (⟨X.C₃.x l, hxK l⟩ : K) ^ m l : K) : Ω) = e * ∏ l, X.C₃.x l ^ m l by
    push_cast; rfl]
  rw [norm_mul, norm_eq_one_of_normValuation_eq_one he1, one_mul, norm_prod]
  simp only [norm_zpow]

end
end Desingularization.LogResolution.PushedBall.PushedFamilies

end CenterSubalgebraAdjoinTuple

section UniquePointOfImage

open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation Desingularization.LogResolution.AdditiveWords.GaussTupleAppend

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem mem_centerSubalgebraAdjoin_of_mem_sup_adjoin (X : ChartTower p K a FF ℓA) {z : Ω} (hz : z ∈ X.C₂.R ⊔ Algebra.adjoin k (range a)) : z ∈ centerSubalgebraSupAdjoin X.C₂ a :=
  ⟨z, hz, 1, Subalgebra.one_mem _, by simp, by simp⟩

theorem apply_eq_of_isPointOfImage (Y : PushedValuation X) (hY : PushedHasSmallerCorank Y) (hg1 : IsGaussTuple (normValuation Ω) Y.Q.fieldRange.val (Fin.append a Y.c) 1)
    (hga : IsGaussTuple (normValuation Ω) K.val a 1) (Qa : adjoinTuple K a →ₐ[k] Ω)
    (hQK : ∀ f : K, Qa (IntermediateField.inclusion le_sup_left f) = imageOnBase Y f) (hQa_a : ∀ i, Qa ⟨a i, apply_mem_adjoinTuple i⟩ = a i)
    (hQa : ∀ q : MvPolynomial (Fin N) K, Qa (evalTupleHom le_sup_left apply_mem_adjoinTuple q) = eval₂ (imageOnBase Y : K →+* Ω) a q)
    (S : Subalgebra k Ω) (hRS : ∀ z ∈ centerSubalgebraSupAdjoin X.C₂ a, z ∈ S) (π' : S →ₐ[k] Ω) (hπ : IsPointOfImage Y S π') :
    ∀ z (hz : z ∈ centerSubalgebraSupAdjoin X.C₂ a), π' ⟨z, hRS z hz⟩ = Qa ⟨z, centerSubalgebraAdjoin_le_adjoinTuple X hz⟩ := by
  let E' : Subalgebra k Ω :=
    { carrier := {z | ∃ (h1 : z ∈ S) (h2 : z ∈ adjoinTuple K a), π' ⟨z, h1⟩ = Qa ⟨z, h2⟩}
      mul_mem' := by
        rintro x y ⟨h1, h2, e⟩ ⟨h1', h2', e'⟩
        refine ⟨S.mul_mem h1 h1', (adjoinTuple K a).mul_mem h2 h2', ?_⟩
        show π' (⟨x, h1⟩ * ⟨y, h1'⟩) = Qa (⟨x, h2⟩ * ⟨y, h2'⟩)
        rw [map_mul, map_mul, e, e']
      add_mem' := by
        rintro x y ⟨h1, h2, e⟩ ⟨h1', h2', e'⟩
        refine ⟨S.add_mem h1 h1', (adjoinTuple K a).add_mem h2 h2', ?_⟩
        show π' (⟨x, h1⟩ + ⟨y, h1'⟩) = Qa (⟨x, h2⟩ + ⟨y, h2'⟩)
        rw [map_add, map_add, e, e']
      algebraMap_mem' := fun c => by
        refine ⟨S.algebraMap_mem c, (adjoinTuple K a).algebraMap_mem c, ?_⟩
        show π' (algebraMap k S c) = Qa (algebraMap k (adjoinTuple K a) c)
        rw [AlgHom.commutes, AlgHom.commutes] }
  have hC2 : X.C₂.R ≤ E' := fun z hz => by
    have zK := mem_of_mem_centerRing X.C₂ hz
    have hzB : z ∈ X.C₂.R ⊔ Algebra.adjoin k (range a) := (le_sup_left : X.C₂.R ≤ _) hz
    refine ⟨hRS z (mem_centerSubalgebraAdjoin_of_mem_sup_adjoin X hzB), secondChart_sup_adjoin_le_adjoinTuple X hzB, ?_⟩
    rw [hπ.2.1 (IntermediateField.inclusion le_sup_left ⟨z, zK⟩) _ hz rfl]
    have : (⟨z, secondChart_sup_adjoin_le_adjoinTuple X hzB⟩ : adjoinTuple K a) = IntermediateField.inclusion le_sup_left ⟨z, zK⟩ := rfl
    rw [this, hQK]; rfl
  have hA : Algebra.adjoin k (range a) ≤ E' := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    have hzB : a i ∈ X.C₂.R ⊔ Algebra.adjoin k (range a) :=
      (le_sup_right : Algebra.adjoin k (range a) ≤ _) (Algebra.subset_adjoin ⟨i, rfl⟩)
    refine ⟨hRS _ (mem_centerSubalgebraAdjoin_of_mem_sup_adjoin X hzB), apply_mem_adjoinTuple i, ?_⟩
    rw [hπ.2.2 i _ rfl, hQa_a]
  have hB : X.C₂.R ⊔ Algebra.adjoin k (range a) ≤ E' := sup_le hC2 hA
  intro z hz
  obtain ⟨g, hg, h, hh, h1, rfl⟩ := hz
  obtain ⟨hgS, hgA, eg⟩ := hB hg
  obtain ⟨hhS, hhA, eh⟩ := hB hh
  have hQh : Qa ⟨h, hhA⟩ ≠ 0 := by
    intro h0
    have := (norm_algHom_of_mem_secondChart_sup_adjoin Y hY hg1 hga Qa hQa ⟨h, hhA⟩ hh).2.2 (norm_eq_one_of_normValuation_eq_one h1)
    rw [h0, norm_zero] at this; exact zero_ne_one this
  have hh0 : h ≠ 0 := by rintro rfl; simp at h1
  have e1 : (⟨g / h, hRS _ ⟨g, hg, h, hh, h1, rfl⟩⟩ : S) * ⟨h, hhS⟩ = ⟨g, hgS⟩ :=
    Subtype.ext (by simp [div_mul_cancel₀ _ hh0])
  have e2 : (⟨g / h, centerSubalgebraAdjoin_le_adjoinTuple X ⟨g, hg, h, hh, h1, rfl⟩⟩ : adjoinTuple K a) = ⟨g, hgA⟩ / ⟨h, hhA⟩ := Subtype.ext (by simp)
  have e3 := congrArg π' e1
  rw [map_mul, eg, eh] at e3
  rw [e2, map_div₀, ← e3, mul_div_cancel_right₀ _ hQh]

theorem existsUniquePoint_of_isGaussTuple [Desingularization.LogResolution.IsPerfectPrimeField k] (hP1 : ExistsProductChart k Ω) (hLH : PointsExtendToHenselization k Ω) (Y : PushedValuation X) (hY : PushedHasSmallerCorank Y)
    (hg1 : IsGaussTuple (normValuation Ω) Y.Q.fieldRange.val (Fin.append a Y.c) 1) (hga : IsGaussTuple (normValuation Ω) K.val a 1) : ExistsUniquePoint Y := by
  intro S hS
  obtain ⟨C', hC'R, -, hG', -⟩ := hP1 K X.C₂ N a hga
  have hRS : ∀ z ∈ centerSubalgebraSupAdjoin X.C₂ a, z ∈ S := fun z hz => by
    rw [← SetLike.mem_coe, hS]; exact mem_localHenselization_of_mem_centerSubalgebraAdjoin X hz
  have hS' : (S : Set Ω) = localHenselization κg (normValuation Ω) C'.R := by rw [hS, hC'R]
  have hle : C'.R ≤ S := fun z hz => hRS z (by rw [← hC'R]; exact hz)
  obtain ⟨hex, -, -⟩ := hLH κg (adjoinTuple K a) C' (hG' _ X.secondChart_isCenterOfFiniteType) (X.isFull_adjoinTuple (fun _ => zero_lt_one) hga) S hle hS'
  obtain ⟨Qa, hQK, hQa_a, hQa⟩ := exists_algHom_adjoinTuple_extending_imageOnBase Y hg1 hga
  have hC'Ra : C'.R ≤ centerSubalgebraSupAdjoin X.C₂ a := hC'R.le
  let π₀ : C'.R →ₐ[k] Ω := (Qa.comp (Subalgebra.inclusion (centerSubalgebraAdjoin_le_adjoinTuple X))).comp (Subalgebra.inclusion hC'Ra)
  have hpt0 : IsCentredPoint C'.R ![] π₀ :=
    ⟨fun f => (isCenteredPoint_comp_inclusion Y hY hg1 hga Qa hQa).1 (Subalgebra.inclusion hC'Ra f), fun i => Fin.elim0 i⟩
  obtain ⟨π, ⟨hπpt, hπc⟩, huniq⟩ := hex π₀ hpt0
  have hval : ∀ (f' : S) (hf : (f' : Ω) ∈ centerSubalgebraSupAdjoin X.C₂ a), π f' = Qa ⟨f', centerSubalgebraAdjoin_le_adjoinTuple X hf⟩ := by
    intro f' hf
    have hf' : (f' : Ω) ∈ C'.R := by rw [hC'R]; exact hf
    have h2 : π (Subalgebra.inclusion hle ⟨f', hf'⟩) = π₀ ⟨f', hf'⟩ := by rw [← AlgHom.comp_apply, hπc]
    rw [show Subalgebra.inclusion hle ⟨f', hf'⟩ = f' from Subtype.ext rfl] at h2
    rw [h2]; rfl
  have hC2Ra : ∀ z ∈ X.C₂.R, z ∈ centerSubalgebraSupAdjoin X.C₂ a := fun z hz => mem_centerSubalgebraAdjoin_of_mem_sup_adjoin X ((le_sup_left : X.C₂.R ≤ _) hz)
  have hK : ∀ z (hz : z ∈ X.C₂.R) (f' : S) (e : (f' : Ω) = z),
      π f' = imageOnBase Y ⟨z, mem_of_mem_centerRing X.C₂ hz⟩ := by
    intro z hz f' e
    rw [hval f' (e ▸ hC2Ra z hz), ← hQK]
    congr 1; exact Subtype.ext e
  have hptq : IsPointOfImage Y S π := by
    refine ⟨⟨hπpt.1, fun i f hf => ?_⟩, fun f f' hf hff' => ?_, fun i f' hf' => ?_⟩
    · have hxR := (X.C₂.x_mem i).1
      rw [hK _ hxR f hf, norm_imageOnBase_monomialCoords Y hY i _ rfl]
    · rw [hK _ hf f' hff'.symm]
      show Y.Q _ = Y.Q f
      congr 1
    · have ha : (f' : Ω) ∈ centerSubalgebraSupAdjoin X.C₂ a := by
        rw [hf']; exact mem_centerSubalgebraAdjoin_of_mem_sup_adjoin X ((le_sup_right : Algebra.adjoin k (range a) ≤ _) (Algebra.subset_adjoin ⟨i, rfl⟩))
      rw [hval f' ha, ← hQa_a i]
      congr 1; exact Subtype.ext hf'
  refine ⟨⟨π, hptq⟩, fun π₁ π₂ h₁ h₂ => ?_⟩
  have hc : ∀ π', IsPointOfImage Y S π' → π'.comp (Subalgebra.inclusion hle) = π₀ := fun π' h' => by
    ext f
    have hf : (f : Ω) ∈ centerSubalgebraSupAdjoin X.C₂ a := by rw [← hC'R]; exact f.2
    exact apply_eq_of_isPointOfImage Y hY hg1 hga Qa hQK hQa_a hQa S hRS π' h' f hf
  have p1 := huniq π₁ ⟨⟨h₁.1.1, fun i => Fin.elim0 i⟩, hc π₁ h₁⟩
  have p2 := huniq π₂ ⟨⟨h₂.1.1, fun i => Fin.elim0 i⟩, hc π₂ h₂⟩
  rw [p1, p2]

end
end Desingularization.LogResolution.PushedBall.PushedFamilies

end UniquePointOfImage
