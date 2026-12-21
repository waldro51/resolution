module

public import Desingularization.LogResolution.StableChartRefinement.PointCompAutomorphismExtension
public import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.HenselizationOver

@[expose] public section

section HenselizationOverGaussTuple

open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation Desingularization.LogResolution.AdditiveWords.GaussTupleAppend

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {κg : Subfield Ω}

theorem mem_of_mem_henselizationOver_of_isGaussTuple [CompleteSpace Ω] {L : IntermediateField k Ω} {u : Ω} {ru : ℝ≥0} (hru : 0 < ru)
    (hG : IsGaussTuple (normValuation Ω) L.val ![u] ![ru]) {z : Ω} (hz : z ∈ L ⊔ adjoin k (range ![u]))
    (hzh : z ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) L) : z ∈ L := by
  classical
  let E := RelativeHenselization.sharpClosureIntermediateField κg L
  have hLE : L ≤ E := RelativeHenselization.le_sharpClosureIntermediateField
  have hGE : IsGaussTuple (normValuation Ω) E.val ![u] ![ru] := by
    refine isGaussTuple_of_dense hG fun y hy ε hε => ?_
    obtain ⟨c, hc, hlt⟩ := Metric.mem_closure_iff.1 (RelativeHenselization.mem_closure_of_mem_henselizationOver (RelativeHenselization.mem_sharpClosureIntermediateField_iff.1 hy)) ε hε
    exact ⟨c, hc, by rwa [dist_eq_norm] at hlt⟩
  let M : IntermediateField k Ω := L ⊔ adjoin k (range ![u])
  have hM2 : ∀ i, (![u] : Fin 1 → Ω) i ∈ M := fun i => (le_sup_right : adjoin k (range ![u]) ≤ M)
    (subset_adjoin k _ ⟨i, rfl⟩)
  obtain ⟨P, R, hPR⟩ := exists_eq_evalTupleHom_div (le_sup_left : L ≤ M) hM2 le_rfl ⟨z, hz⟩
  have hv := congrArg Subtype.val hPR
  simp only [IntermediateField.coe_div, coe_evalTupleHom] at hv
  by_cases hR : eval₂ (L.val : L →+* Ω) ![u] R = 0
  · rw [hR, div_zero] at hv; rw [hv]; exact zero_mem L
  have hinj := injective_eval₂Hom_of_isGaussTuple hGE (fun i => by fin_cases i; simpa using hru)
  let ι : L →+* E := ((IntermediateField.inclusion hLE : L →ₐ[k] E) : L →+* E)
  have hι : (E.val : E →+* Ω).comp ι = (L.val : L →+* Ω) := by ext; rfl
  have key : MvPolynomial.map ι P = C ⟨z, hzh⟩ * MvPolynomial.map ι R := by
    apply hinj
    simp only [coe_eval₂Hom, eval₂_map, eval₂_mul, eval₂_C, hι]
    show _ = z * _
    rw [hv, div_mul_cancel₀ _ hR]
  have hR0 : R ≠ 0 := by rintro rfl; exact hR (by simp)
  obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 hR0
  have hc := congrArg (fun q => ((q.coeff d : E) : Ω)) key
  simp only [coeff_map, coeff_C_mul] at hc
  change ((P.coeff d : L) : Ω) = z * ((R.coeff d : L) : Ω) at hc
  have hd' : ((R.coeff d : L) : Ω) ≠ 0 := fun h0 => hd (Subtype.ext h0)
  have : z = ((P.coeff d : L) : Ω) / ((R.coeff d : L) : Ω) := by rw [hc, mul_div_cancel_right₀ _ hd']
  rw [this]
  exact L.div_mem (P.coeff d).2 (R.coeff d).2

theorem exists_eq_div_of_mem_adjoinTuple {K : IntermediateField k Ω} {N : ℕ} (a : Fin N → Ω) (C : ValuationChart (normValuation Ω) K) :
    ∀ x ∈ adjoinTuple K a, ∃ y ∈ C.R ⊔ Algebra.adjoin k (range a), ∃ z ∈ C.R ⊔ Algebra.adjoin k (range a),
      z ≠ 0 ∧ x = y / z := by
  classical
  let B' : Subalgebra k Ω := C.R ⊔ Algebra.adjoin k (range a)
  let F' : IntermediateField k Ω :=
    { carrier := {x | ∃ y ∈ B', ∃ z ∈ B', z ≠ 0 ∧ x = y / z}
      mul_mem' := by
        rintro _ _ ⟨y, hy, z, hz, hz0, rfl⟩ ⟨y', hy', z', hz', hz0', rfl⟩
        exact ⟨y * y', mul_mem hy hy', z * z', mul_mem hz hz', mul_ne_zero hz0 hz0', by rw [div_mul_div_comm]⟩
      one_mem' := ⟨1, one_mem _, 1, one_mem _, one_ne_zero, by simp⟩
      add_mem' := by
        rintro _ _ ⟨y, hy, z, hz, hz0, rfl⟩ ⟨y', hy', z', hz', hz0', rfl⟩
        exact ⟨y * z' + z * y', add_mem (mul_mem hy hz') (mul_mem hz hy'), z * z', mul_mem hz hz',
          mul_ne_zero hz0 hz0', by rw [div_add_div _ _ hz0 hz0']⟩
      zero_mem' := ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, by simp⟩
      algebraMap_mem' := fun c => ⟨algebraMap k Ω c, Subalgebra.algebraMap_mem _ c, 1, one_mem _, one_ne_zero, by simp⟩
      inv_mem' := by
        rintro _ ⟨y, hy, z, hz, hz0, rfl⟩
        by_cases hy0 : y = 0
        · exact ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, by simp [hy0]⟩
        · exact ⟨z, hz, y, hy, hy0, by rw [inv_div]⟩ }
  have hK : K ≤ F' := by
    intro x hx
    obtain ⟨_, B, hB, hR⟩ := C.aff
    obtain ⟨g, hg, h, hh, rfl⟩ := (hB.2.2 x).1 hx
    have hBR : ∀ y ∈ B, y ∈ B' := fun y hy => (le_sup_left : C.R ≤ B') (by
      rw [← SetLike.mem_coe, hR]; exact ⟨y, hy, 1, B.one_mem, by simp, by simp⟩)
    by_cases h0 : h = 0
    · exact ⟨0, zero_mem _, 1, one_mem _, one_ne_zero, by simp [h0]⟩
    · exact ⟨g, hBR g hg, h, hBR h hh, h0, rfl⟩
  have ha : adjoin k (range a) ≤ F' := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact ⟨a i, (le_sup_right : Algebra.adjoin k (range a) ≤ B') (Algebra.subset_adjoin ⟨i, rfl⟩), 1, one_mem _,
      one_ne_zero, by simp⟩
  intro x hx
  exact sup_le hK ha hx

end
end Desingularization.LogResolution.PushedBall.PushedFamilies

end HenselizationOverGaussTuple

section EmbeddingMapOfAlgEquiv

open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {κg : Subfield Ω} [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem map_embedding_eq_of_toAlgEquiv_apply (Y : PushedValuation X) (hY : PushedHasSmallerCorank Y) (hg1 : IsGaussTuple (normValuation Ω) Y.Q.fieldRange.val (Fin.append a Y.c) 1)
    (hga : IsGaussTuple (normValuation Ω) K.val a 1) (t : Fin n) (S : Subalgebra k Ω)
    (hS : (S : Set Ω) = localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin X.C₂ a)) (hSinv : ∀ f ∈ S, normValuation Ω f = 1 → f⁻¹ ∈ S)
    (π : S →ₐ[k] Ω) (hπ : IsPointOfImage Y S π) (Qa : adjoinTuple K a →ₐ[k] Ω)
    (hQK : ∀ f : K, Qa (IntermediateField.inclusion le_sup_left f) = imageOnBase Y f) (hQa_a : ∀ i, Qa ⟨a i, apply_mem_adjoinTuple i⟩ = a i)
    (hQa : ∀ q : MvPolynomial (Fin N) K, Qa (evalTupleHom le_sup_left apply_mem_adjoinTuple q) = eval₂ (imageOnBase Y : K →+* Ω) a q)
    (σ₁ : adjoinTuple K a →ₐ[k] Ω) (hσR : ∀ z : firstChartRingAdjoin X, σ₁ ⟨z, mem_adjoinTuple_of_mem_firstChartRingAdjoin X z z.2⟩ = pointCompAutomorphism X t S hS π z)
    (g₁ : Ω ≃ₐ[k] Ω) (hg₁ : ∀ x, g₁ (Qa x) = σ₁ x) :
    ∀ (Qa' : adjoinTuple (adjoinTuple K ![Y.u]) a →ₐ[k] Ω),
      (∀ (f : adjoinTuple K ![Y.u]) (f' : adjoinTuple (adjoinTuple K ![Y.u]) a), (f : Ω) = f' → Qa' f' = Y.Q f) →
      (∀ i (f' : adjoinTuple (adjoinTuple K ![Y.u]) a), (f' : Ω) = a i → Qa' f' = a i) →
      ∀ (f : adjoinTuple K ![Y.u]) (h : adjoinTuple (adjoinTuple K ![Y.u]) a), (f : Ω) ∈ K → (FF t).g f = h → g₁ (Y.Q f) = Qa' h := by
  intro Qa' hQ1 hQ2 f h hfK hfh
  have hle : adjoinTuple K a ≤ adjoinTuple (adjoinTuple K ![Y.u]) a := sup_le (le_sup_left.trans le_sup_left) le_sup_right
  have hQQ : Qa'.comp (IntermediateField.inclusion hle) = Qa := by
    refine algHom_ext_of_eq_on_tuple (le_sup_left : K ≤ adjoinTuple K a) apply_mem_adjoinTuple le_rfl (fun x => ?_) (fun i => ?_)
    · rw [AlgHom.comp_apply, hQK]
      exact hQ1 (IntermediateField.inclusion le_sup_left x) _ rfl
    · rw [AlgHom.comp_apply, hQa_a]
      exact hQ2 i _ rfl
  have hu : IsGaussTuple (normValuation Ω) (adjoinTuple K a).val ![Y.u] ![Y.ru] := by
    have := Desingularization.LogResolution.AdditiveWords.GaussTupleAppend.isGaussTuple_comp_of_injective Y.gauss (Fin.castAdd_injective 1 (X.e + X.e))
    simp only [Function.comp_def, Fin.append_left] at this
    exact this
  have hh : (h : Ω) ∈ Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.henselizationOver κg (normValuation Ω) (adjoinTuple K a) := by
    rw [← hfh, ← (FF t).hens_eq]
    exact ⟨f, RelativeHenselization.mem_henselizationOver_of_mem ((le_sup_left : K ≤ adjoinTuple K a) hfK), rfl⟩
  have hz : (h : Ω) ∈ adjoinTuple K a ⊔ adjoin k (range ![Y.u]) :=
    (sup_le (sup_le (le_sup_left.trans le_sup_left) le_sup_right) (le_sup_right.trans le_sup_left) :
      adjoinTuple (adjoinTuple K ![Y.u]) a ≤ adjoinTuple K a ⊔ adjoin k (range ![Y.u])) h.2
  have hKa : (h : Ω) ∈ adjoinTuple K a := mem_of_mem_henselizationOver_of_isGaussTuple Y.ru_pos hu hz hh
  have e2 : Qa' h = Qa ⟨h, hKa⟩ := by rw [← hQQ]; rfl
  have e1 : Y.Q f = Qa (IntermediateField.inclusion le_sup_left (⟨f, hfK⟩ : K)) := by
    rw [hQK]; exact congrArg Y.Q (Subtype.ext rfl)
  rw [e1, hg₁, e2]
  have hfa : (f : Ω) ∈ adjoinTuple K a := (le_sup_left : K ≤ adjoinTuple K a) hfK
  obtain ⟨y, hy, z, hzR, hz0, hfyz⟩ := exists_eq_div_of_mem_firstChartRingAdjoin X f hfa
  have ex0 : IntermediateField.inclusion le_sup_left (⟨f, hfK⟩ : K) = (⟨f, hfa⟩ : adjoinTuple K a) := rfl
  have ex1 : (⟨f, hfa⟩ : adjoinTuple K a) * ⟨z, mem_adjoinTuple_of_mem_firstChartRingAdjoin X z hzR⟩ = ⟨y, mem_adjoinTuple_of_mem_firstChartRingAdjoin X y hy⟩ := Subtype.ext (by
    rw [IntermediateField.coe_mul]; show (f : Ω) * z = y; rw [hfyz, div_mul_cancel₀ _ hz0])
  rw [ex0]
  have hσy : σ₁ ⟨y, mem_adjoinTuple_of_mem_firstChartRingAdjoin X y hy⟩ = π ⟨(FF t).g y, toAlgEquiv_mem_of_mem_firstChartRingAdjoin X t S hS y hy⟩ := hσR ⟨y, hy⟩
  have hσz : σ₁ ⟨z, mem_adjoinTuple_of_mem_firstChartRingAdjoin X z hzR⟩ = π ⟨(FF t).g z, toAlgEquiv_mem_of_mem_firstChartRingAdjoin X t S hS z hzR⟩ := hσR ⟨z, hzR⟩
  have E1 : σ₁ ⟨f, hfa⟩ * π ⟨(FF t).g z, toAlgEquiv_mem_of_mem_firstChartRingAdjoin X t S hS z hzR⟩ = π ⟨(FF t).g y, toAlgEquiv_mem_of_mem_firstChartRingAdjoin X t S hS y hy⟩ := by
    rw [← hσz, ← hσy, ← map_mul, ex1]
  obtain ⟨P, hP, Q', hQ', hQ0, hPQ⟩ := exists_eq_div_of_mem_adjoinTuple a X.C₂ (h : Ω) hKa
  have hRS : ∀ z ∈ centerSubalgebraSupAdjoin X.C₂ a, z ∈ S := fun z hz => by
    rw [← SetLike.mem_coe, hS]; exact mem_localHenselization_of_mem_centerSubalgebraAdjoin X hz
  have hPRa : P ∈ centerSubalgebraSupAdjoin X.C₂ a := ⟨P, hP, 1, one_mem _, by simp, by simp⟩
  have hQRa : Q' ∈ centerSubalgebraSupAdjoin X.C₂ a := ⟨Q', hQ', 1, one_mem _, by simp, by simp⟩
  have agP := apply_eq_of_isPointOfImage Y hY hg1 hga Qa hQK hQa_a hQa S hRS π hπ P hPRa
  have agQ := apply_eq_of_isPointOfImage Y hY hg1 hga Qa hQK hQa_a hQa S hRS π hπ Q' hQRa
  have eh1 : (⟨h, hKa⟩ : adjoinTuple K a) * ⟨Q', centerSubalgebraAdjoin_le_adjoinTuple X hQRa⟩ = ⟨P, centerSubalgebraAdjoin_le_adjoinTuple X hPRa⟩ := Subtype.ext (by
    rw [IntermediateField.coe_mul]; show (h : Ω) * Q' = P; rw [hPQ, div_mul_cancel₀ _ hQ0])
  have E2 : Qa ⟨h, hKa⟩ * π ⟨Q', hRS Q' hQRa⟩ = π ⟨P, hRS P hPRa⟩ := by
    rw [agQ, agP, ← map_mul, eh1]
  have hgz0 : (FF t).g z ≠ 0 := fun h0 => hz0 ((map_eq_zero_iff _ (FF t).g.injective).1 h0)
  have hhz : (h : Ω) * (FF t).g z = (FF t).g y := by
    rw [← hfh, hfyz, map_div₀, div_mul_cancel₀ _ hgz0]
  have heq : Q' * (FF t).g y = P * (FF t).g z := by
    rw [← hhz, hPQ]; field_simp
  have hS' : (⟨Q', hRS Q' hQRa⟩ : S) * ⟨(FF t).g y, toAlgEquiv_mem_of_mem_firstChartRingAdjoin X t S hS y hy⟩ =
      ⟨P, hRS P hPRa⟩ * ⟨(FF t).g z, toAlgEquiv_mem_of_mem_firstChartRingAdjoin X t S hS z hzR⟩ :=
    Subtype.ext (by rw [Subalgebra.coe_mul, Subalgebra.coe_mul]; exact heq)
  have E3 := congrArg π hS'
  rw [map_mul, map_mul] at E3
  have hπz : π ⟨(FF t).g z, toAlgEquiv_mem_of_mem_firstChartRingAdjoin X t S hS z hzR⟩ ≠ 0 := by
    rw [← hσz]; intro h0
    exact hz0 (congrArg Subtype.val ((map_eq_zero_iff σ₁ (RingHom.injective (σ₁ : adjoinTuple K a →+* Ω))).1 h0))
  have hπQ : π ⟨Q', hRS Q' hQRa⟩ ≠ 0 := by
    rw [agQ]; intro h0
    exact hQ0 (congrArg Subtype.val ((map_eq_zero_iff Qa (RingHom.injective (Qa : adjoinTuple K a →+* Ω))).1 h0))
  have key : (σ₁ ⟨f, hfa⟩ - Qa ⟨h, hKa⟩) * (π ⟨(FF t).g z, toAlgEquiv_mem_of_mem_firstChartRingAdjoin X t S hS z hzR⟩ * π ⟨Q', hRS Q' hQRa⟩) = 0 := by
    linear_combination π ⟨Q', hRS Q' hQRa⟩ * E1 - π ⟨(FF t).g z, toAlgEquiv_mem_of_mem_firstChartRingAdjoin X t S hS z hzR⟩ * E2 + E3
  rcases mul_eq_zero.1 key with h0 | h0
  · exact sub_eq_zero.1 h0
  · exact absurd h0 (mul_ne_zero hπz hπQ)

end
end Desingularization.LogResolution.PushedBall.PushedFamilies

end EmbeddingMapOfAlgEquiv
