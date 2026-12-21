module

public import Desingularization.LogResolution.StableChartRefinement.FieldRangeEquiv

@[expose] public section

section PushedPointData

open IntermediateField MvPolynomial Set
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation Desingularization.LogResolution.AdditiveWords.GaussTupleAppend
namespace PushedPoint
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1}

structure PushedPointData (X : ChartTower p K a FF ℓA) (L : IntermediateField k Ω) where
  Y : PushedValuation X
  τ : Fin X.e → Ω
  Q₀ : K →ₐ[k] Ω
  hs' : ∀ i, Y.s' i = Y.u * τ i
  hτc : IsGaussTuple (normValuation Ω) L.val (Fin.append τ Y.c) (Fin.append (fun _ => Y.ru⁻¹) 1)
  hQ₀ : ∀ b : centerSubring X.C₃, Q₀ (b : K) = X.T₄ (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (centerSubring X.C₄)) (fun i => ((X.ν₄ : K) : Ω) * τ i)) b
  point_apply_base : ∀ x : K, Y.Q (IntermediateField.inclusion le_sup_left x) = Q₀ x
  hu : IsGaussTuple (normValuation Ω) (L ⊔ adjoin k (range (Fin.append τ Y.c)) ⊔ Q₀.fieldRange).val ![Y.u] ![Y.ru]
  hLa : adjoinTuple K a ≤ L
  hgauss : IsGaussTuple (normValuation Ω) L.val (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) (Fin.append ![Y.ru] 1)

theorem fourthScale_ne_zero (X : ChartTower p K a FF ℓA) : ((X.ν₄ : K) : Ω) ≠ 0 := by
  obtain ⟨e, -, he, α, hα⟩ := X.h₄.mono
  rw [hα]
  refine mul_ne_zero (fun h0 => by rw [h0, map_zero] at he; exact zero_ne_one he) ?_
  exact Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (X.C₄.valIndep.1 i)

theorem isTrivialOn_normValuation_of_isLargeHahnField (hB : IsLargeHahnField k Ω) : Henselization.IsTrivialOn k Ω (normValuation Ω) := fun c hc => by
  have := hB.triv c hc
  ext; simpa using this

theorem nonempty_pushedPointData_sup_adjoinTuple [CompleteSpace Ω] [Desingularization.LogResolution.IsPerfectPrimeField k] [IsAlgClosed Ω] (hB : IsLargeHahnField k Ω) (hT : PresentedFunctionTateExpansion.{u})
    (hG : RestrictedPowerSeriesGaussNorm.{u}) (hL : HenselianFunctionValuesMemHenselization k Ω) (X : ChartTower p K a FF ℓA) (hK : IsValuedFunctionFieldOverGround κg K)
    (M : IntermediateField k Ω) (hM : IsSmall M) : Nonempty (PushedPointData X (M ⊔ adjoinTuple K a)) := by
  have hw := isTrivialOn_normValuation_of_isLargeHahnField hB
  obtain ⟨ru, hru0, hru1, hρ, hind⟩ := exists_radius_pow_ne_nnnorm hw hK X.ρ_gt
  have hLfin : IsSmall (M ⊔ adjoinTuple K a : IntermediateField k Ω) :=
    hM.sup (hK.1.2.adjoinTuple a)
  obtain ⟨tc, htc⟩ := hB.gauss (M ⊔ adjoinTuple K a) hLfin (X.e + X.e) (Fin.append (fun _ => ru⁻¹) 1)
    (fun i => Fin.addCases (fun _ => by simp [hru0]) (fun j => by rw [Fin.append_right]; simp) i)
  set τ : Fin X.e → Ω := fun i => tc (Fin.castAdd X.e i) with hτdef
  set c : Fin X.e → Ω := fun i => tc (Fin.natAdd X.e i) with hcdef
  have htc' : Fin.append τ c = tc := Fin.append_castAdd_natAdd
  rw [← htc'] at htc
  have hKL : K ≤ M ⊔ adjoinTuple K a := le_sup_left.trans le_sup_right
  have hτG : IsGaussTuple (normValuation Ω) K.val τ (fun _ => ru⁻¹) := by
    have h1 := isGaussTuple_comp_of_injective htc (Fin.castAdd_injective X.e X.e)
    have e1 : (Fin.append τ c ∘ Fin.castAdd X.e) = τ := by funext i; simp
    have e2 : (Fin.append (fun _ : Fin X.e => ru⁻¹) (1 : Fin X.e → ℝ≥0) ∘ Fin.castAdd X.e) = fun _ : Fin X.e => ru⁻¹ := by
      funext i; simp
    rw [e1, e2] at h1
    exact isGaussTuple_mono hKL h1
  have hν0 := fourthScale_ne_zero X
  have hσG : IsGaussTuple (normValuation Ω) K.val (fun i => ((X.ν₄ : K) : Ω) * τ i) (fun _ => ru⁻¹ * ‖((X.ν₄ : K) : Ω)‖₊) := by
    have := isGaussTuple_mul hτG (fun _ => (X.ν₄ : K))
    simpa [mul_comm] using this
  have hr0 : 0 < ru⁻¹ * ‖((X.ν₄ : K) : Ω)‖₊ := mul_pos (inv_pos.2 hru0) (nnnorm_pos.2 hν0)
  have hr1 : ru⁻¹ * ‖((X.ν₄ : K) : Ω)‖₊ ≤ 1 := by
    have h1 := X.ν_le.2.2
    have hρ0 : 0 < X.ρ := zero_lt_one.trans X.ρ_gt
    have h2 : ‖((X.ν₄ : K) : Ω)‖₊ < ru := by
      have : X.ρ * ‖((X.ν₄ : K) : Ω)‖₊ < X.ρ * ru := h1.trans_lt hρ
      exact (mul_lt_mul_iff_right₀ hρ0).1 this
    calc ru⁻¹ * ‖((X.ν₄ : K) : Ω)‖₊ ≤ ru⁻¹ * ru := by gcongr
      _ = 1 := inv_mul_cancel₀ hru0.ne'
  have hσ1 : ∀ i, ‖((X.ν₄ : K) : Ω) * τ i‖ ≤ 1 := fun i => by
    rw [(norm_eq_and_le_of_isGaussTuple hσG).1 i]; exact_mod_cast hr1
  have hinj := fourthPointMap_evalPoint_injective_of_isGaussTuple hT hG hL X hr0 hr1 hσG
  obtain ⟨Q₀, hQ₀⟩ := exists_algHom_eq_fourthPointMap_of_injective X hσ1 hinj
  have hL'fin : IsSmall ((M ⊔ adjoinTuple K a) ⊔ adjoin k (range (Fin.append τ c)) ⊔ Q₀.fieldRange :
      IntermediateField k Ω) := by
    exact (hLfin.sup_adjoin (finite_range _)).sup (hK.1.2.fieldRange Q₀)
  obtain ⟨uu, huu⟩ := hB.gauss _ hL'fin 1 ![ru] (fun i => by fin_cases i; simp [hru0])
  have huu' : uu = ![uu 0] := by funext i; fin_cases i; rfl
  rw [huu'] at huu
  set u := uu 0 with hudef
  have hun : ‖u‖ = ru := by have := (norm_eq_and_le_of_isGaussTuple huu).1 0; simpa using this
  have hu0 : u ≠ 0 := fun h => by
    rw [h, norm_zero] at hun; exact hru0.ne' (by exact_mod_cast hun.symm)
  have hrpos : ∀ i : Fin 1, 0 < (![ru] : Fin 1 → ℝ≥0) i := fun i => by fin_cases i; simpa using hru0
  have hgauss := isGaussTuple_append_gaussVariable_mul hru0 htc le_sup_left huu
  have h1 : Function.Injective (eval₂Hom (K.val : K →+* Ω) ![u]) :=
    eval₂Hom_injective_of_isGaussTuple (isGaussTuple_mono (hKL.trans (le_sup_left.trans le_sup_left)) huu) hrpos
  have h2 := eval₂Hom_injective_of_isGaussTuple_fieldRange Q₀ (isGaussTuple_mono le_sup_right huu) hrpos
  obtain ⟨Q, hQK, hQX⟩ := exists_extend_algHom_adjoinTuple_of_injective Q₀ h1 h2
  have hQu : ∀ f : adjoinTuple K ![u], (f : Ω) = u → Q f = u := by
    intro f hf
    have : f = ⟨(![u] : Fin 1 → Ω) 0, mem_adjoinTuple K ![u] 0⟩ := Subtype.ext (by simpa using hf)
    rw [this, hQX 0]; simp
  have hQeq : ∀ (b : centerSubring X.C₃) (f : adjoinTuple K ![u]), (f : Ω) = ((b : K) : Ω) →
      Q f = X.T₄ (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (centerSubring X.C₄)) fun i => ((X.ν₄ : K) : Ω) * ((u * τ i) / u)) b := by
    intro b f hf
    have : f = IntermediateField.inclusion le_sup_left (b : K) := Subtype.ext hf
    rw [this, hQK, hQ₀]
    have e : (fun i => ((X.ν₄ : K) : Ω) * ((u * τ i) / u)) = fun i => ((X.ν₄ : K) : Ω) * τ i := by
      funext i; rw [mul_div_cancel_left₀ _ hu0]
    rw [e]
  exact ⟨
    { Y :=
        { u := u
          ru := ru
          s' := fun i => u * τ i
          c := c
          ru_pos := hru0
          ru_lt := hru1
          ru_gt := hρ
          indep := hind
          gauss := isGaussTuple_mono le_sup_right hgauss
          Q := Q
          Q_u := hQu
          Q_eq := hQeq }
      τ := τ
      Q₀ := Q₀
      hs' := fun i => rfl
      hτc := htc
      hQ₀ := hQ₀
      point_apply_base := hQK
      hu := huu
      hLa := le_sup_right
      hgauss := hgauss }⟩

end PushedPoint
end Desingularization.LogResolution.PushedBall

end PushedPointData

section GaussRadiusBounds

open IntermediateField MvPolynomial Set
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation Desingularization.LogResolution.AdditiveWords.GaussTupleAppend
namespace PushedPoint
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {L : IntermediateField k Ω}

theorem norm_eq_of_norm_sub_lt {a b : Ω} (h : ‖a - b‖ < ‖b‖) : ‖a‖ = ‖b‖ := by
  apply le_antisymm
  · have h1 := IsUltrametricDist.norm_add_le_max (a - b) b
    rw [sub_add_cancel] at h1
    exact h1.trans (max_le h.le le_rfl)
  · have h2 := IsUltrametricDist.norm_add_le_max a (-(a - b))
    rw [norm_neg, show a + -(a - b) = b by ring] at h2
    rcases le_max_iff.1 h2 with h3 | h3
    · exact h3
    · exact absurd h3 (not_le.2 h)

theorem norm_tau (D : PushedPointData X L) (i : Fin X.e) : ‖D.τ i‖ = D.Y.ru⁻¹ := by
  have h := (norm_eq_and_le_of_isGaussTuple D.hτc).1 (Fin.castAdd X.e i)
  simpa using h

theorem gaussRadius_pos (D : PushedPointData X L) : 0 < D.Y.ru := D.Y.ru_pos

theorem nnnorm_fourthScale_lt_gaussRadius (D : PushedPointData X L) : ‖((X.ν₄ : K) : Ω)‖₊ < D.Y.ru := by
  have h1 := X.ν_le.2.2
  have hρ0 : 0 < X.ρ := zero_lt_one.trans X.ρ_gt
  have h2 : X.ρ * ‖((X.ν₄ : K) : Ω)‖₊ < X.ρ * D.Y.ru := h1.trans_lt D.Y.ru_gt
  exact (mul_lt_mul_iff_right₀ hρ0).1 h2

theorem norm_fourthScale_mul_tau_le_one (D : PushedPointData X L) (i : Fin X.e) : ‖((X.ν₄ : K) : Ω) * D.τ i‖ ≤ 1 := by
  rw [norm_mul, norm_tau]
  have h := nnnorm_fourthScale_lt_gaussRadius D
  have h0 := gaussRadius_pos D
  have h3 : ‖((X.ν₄ : K) : Ω)‖ < D.Y.ru := by exact_mod_cast h
  rw [NNReal.coe_inv]
  rw [mul_inv_le_iff₀ (by exact_mod_cast h0), one_mul]
  exact h3.le

theorem presentedFunctionRingOps (A : Type u) [CommRing A] [CompleteSpace Ω] [IsAlgClosed Ω] {g : Subring A} (I : Ideal A) : PresentedFunctionRingOps A Ω g I :=
  presentedFunctionBasics.2.1 A Ω g I

theorem norm_baseEmbedding_sub_lt_one_and_le_one [CompleteSpace Ω] [IsAlgClosed Ω] (D : PushedPointData X L) (b : centerSubring X.C₃) :
    ‖D.Q₀ (b : K) - ((b : K) : Ω)‖ < 1 ∧ ‖D.Q₀ (b : K)‖ ≤ 1 := by
  rw [D.hQ₀]
  have hf := X.h₄.hf b (liftToFinerChart X b) rfl
  have h := (presentedFunctionRingOps _ _).2.2.2.2.1 _ _ hf _ (isAdmissible_evalPoint X.C₄ (norm_fourthScale_mul_tau_le_one D))
  simpa [Desingularization.HenselianFunctions.evalPoint, restrictPoint_apply, liftToFinerChart] using h

theorem exists_baseEmbedding_monomialCoords_eq_mul [CompleteSpace Ω] [IsAlgClosed Ω] (D : PushedPointData X L) (i : Fin X.C₃.r) :
    ∃ hx : X.C₃.x i ∈ K, ∃ ε : Ω, ‖ε - 1‖ < 1 ∧ D.Q₀ ⟨X.C₃.x i, hx⟩ = X.C₃.x i * ε := by
  have hx : X.C₃.x i ∈ K := mem_of_mem_centerRing X.C₃ (X.C₃.x_mem i).1
  refine ⟨hx, ?_⟩
  let b : centerSubring X.C₃ := ⟨⟨X.C₃.x i, hx⟩, (X.C₃.x_mem i).1⟩
  have hmono : X.C₃.IsMonomial ((b : K) : Ω) := ⟨1, one_mem _, by simp, Pi.single i 1, by
    simp [b, Pi.single_apply, Finset.prod_ite_eq']⟩
  obtain ⟨y, hy, hyT⟩ := X.h₄.unit b (liftToFinerChart X b) rfl hmono
  have hadm := isAdmissible_evalPoint X.C₄ (norm_fourthScale_mul_tau_le_one D)
  have h := (presentedFunctionRingOps _ _).2.2.2.2.1 _ _ hy _ hadm
  refine ⟨y (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (centerSubring X.C₄)) fun i => ((X.ν₄ : K) : Ω) * D.τ i), by simpa using h.1, ?_⟩
  have hq := D.hQ₀ b
  rw [hyT _ hadm] at hq
  simpa [Desingularization.HenselianFunctions.evalPoint, restrictPoint_apply, liftToFinerChart, b] using hq

end PushedPoint
end Desingularization.LogResolution.PushedBall

end GaussRadiusBounds

section DominantTermExpansion

open IntermediateField MvPolynomial Set Filter Topology
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation Desingularization.LogResolution.AdditiveWords.GaussTupleAppend
namespace PushedPoint
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {L : IntermediateField k Ω}

theorem exists_mem_norm_eq_of_mem_closure {c : Ω} (hc : c ∈ closure (K : Set Ω)) (h0 : c ≠ 0) : ∃ h ∈ K, ‖h‖ = ‖c‖ := by
  obtain ⟨h, hK, hd⟩ := Metric.mem_closure_iff.1 hc ‖c‖ (norm_pos_iff.2 h0)
  refine ⟨h, hK, norm_eq_of_norm_sub_lt ?_⟩
  rw [dist_eq_norm] at hd
  rwa [← norm_neg, neg_sub]

noncomputable def radius (D : PushedPointData X L) : ℝ≥0 := D.Y.ru⁻¹ * ‖((X.ν₄ : K) : Ω)‖₊

theorem le_of_pushedPointData (D : PushedPointData X L) : K ≤ L := le_sup_left.trans D.hLa

theorem isGaussTuple_fourthScale_mul_tau (D : PushedPointData X L) :
    IsGaussTuple (normValuation Ω) K.val (fun i => ((X.ν₄ : K) : Ω) * D.τ i) (fun _ => radius D) := by
  have h1 := isGaussTuple_comp_of_injective D.hτc (Fin.castAdd_injective X.e X.e)
  have e1 : (Fin.append D.τ D.Y.c ∘ Fin.castAdd X.e) = D.τ := by funext i; simp
  have e2 : (Fin.append (fun _ : Fin X.e => D.Y.ru⁻¹) (1 : Fin X.e → ℝ≥0) ∘ Fin.castAdd X.e) =
      fun _ : Fin X.e => D.Y.ru⁻¹ := by funext i; simp
  rw [e1, e2] at h1
  have := isGaussTuple_mul (isGaussTuple_mono (le_of_pushedPointData D) h1) (fun _ => (X.ν₄ : K))
  simpa [mul_comm, radius] using this

theorem radius_pos (D : PushedPointData X L) : 0 < radius D := mul_pos (inv_pos.2 D.Y.ru_pos) (nnnorm_pos.2 (fourthScale_ne_zero X))

theorem radius_le_one (D : PushedPointData X L) : radius D ≤ 1 := by
  have h2 := nnnorm_fourthScale_lt_gaussRadius D
  calc radius D ≤ D.Y.ru⁻¹ * D.Y.ru := by unfold radius; gcongr
    _ = 1 := inv_mul_cancel₀ D.Y.ru_pos.ne'

theorem exists_hasSum_baseEmbedding_dominant_term [CompleteSpace Ω] [Desingularization.LogResolution.IsPerfectPrimeField k] [IsAlgClosed Ω] (hT : PresentedFunctionTateExpansion.{u}) (hG : RestrictedPowerSeriesGaussNorm.{u}) (hL : HenselianFunctionValuesMemHenselization k Ω) (D : PushedPointData X L)
    (b : centerSubring X.C₃) :
    ∃ c : (Fin X.e →₀ ℕ) → Ω, (∀ d, ‖c d‖ ≤ 1) ∧ Tendsto c cofinite (𝓝 0) ∧
      (∀ d, c d ∈ closure (K : Set Ω)) ∧
      (∀ s : Fin X.e → Ω, (∀ i, ‖s i‖ ≤ 1) →
        HasSum (fun d => c d * ∏ i, s i ^ d i) (X.T₄ (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (centerSubring X.C₄)) s) b)) ∧
      HasSum (fun d => c d * ∏ i, (((X.ν₄ : K) : Ω) * D.τ i) ^ d i) (D.Q₀ (b : K)) ∧
      ∃ d₀, ‖D.Q₀ (b : K)‖ = ‖c d₀‖ * (radius D : ℝ) ^ d₀.degree ∧
        ∀ d, ‖c d‖ * (radius D : ℝ) ^ d.degree ≤ ‖c d₀‖ * (radius D : ℝ) ^ d₀.degree := by
  obtain ⟨c, hc1, hc2, hc3, hc4⟩ := exists_hasSum_fourthPointMap_expansion hT hL X b
  have hs := hc4 _ (norm_fourthScale_mul_tau_le_one D)
  rw [← D.hQ₀] at hs
  have hσn : ∀ i, ‖((X.ν₄ : K) : Ω) * D.τ i‖ = radius D := (norm_eq_and_le_of_isGaussTuple (isGaussTuple_fourthScale_mul_tau D)).1
  obtain ⟨d₀, h1, h2⟩ := hG Ω K.toSubfield X.e _ (radius D) (by exact_mod_cast radius_pos D)
    (by exact_mod_cast radius_le_one D) (isGaussTupleOver_of_isGaussTuple (isGaussTuple_fourthScale_mul_tau D)) (fun i => (hσn i).le) c hc2 hc3
  rw [hs.tsum_eq] at h1
  exact ⟨c, hc1, hc2, hc3, hc4, hs, d₀, h1, h2⟩

end PushedPoint
end Desingularization.LogResolution.PushedBall

end DominantTermExpansion

section GaussVariableNorm

open IntermediateField MvPolynomial Set Filter Topology
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation Desingularization.LogResolution.AdditiveWords.GaussTupleAppend
namespace PushedPoint
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {L : IntermediateField k Ω}

theorem isGaussTuple_fieldRange_gaussVariable (D : PushedPointData X L) : IsGaussTuple (normValuation Ω) D.Q₀.fieldRange.val ![D.Y.u] ![D.Y.ru] :=
  isGaussTuple_mono le_sup_right D.hu

theorem norm_gaussVariable (D : PushedPointData X L) : ‖D.Y.u‖ = D.Y.ru := by
  have := (norm_eq_and_le_of_isGaussTuple (isGaussTuple_fieldRange_gaussVariable D)).1 0; simpa using this

theorem gaussVariable_ne_zero (D : PushedPointData X L) : D.Y.u ≠ 0 := fun h => by
  have := norm_gaussVariable D; rw [h, norm_zero] at this; exact D.Y.ru_pos.ne' (by exact_mod_cast this.symm)

theorem eval₂_baseEmbedding_eq_eval₂_fieldRange (D : PushedPointData X L) (q : MvPolynomial (Fin 1) K) :
    eval₂ (D.Q₀ : K →+* Ω) ![D.Y.u] q =
      eval₂ (D.Q₀.fieldRange.val : D.Q₀.fieldRange →+* Ω) ![D.Y.u] (map (toFieldRange D.Q₀ : K →+* D.Q₀.fieldRange) q) := by
  rw [eval₂_map]; rfl

theorem exists_norm_eval₂_baseEmbedding_eq_coeff (D : PushedPointData X L) (q : MvPolynomial (Fin 1) K) (hq : q ≠ 0) :
    ∃ d ∈ q.support, ‖eval₂ (D.Q₀ : K →+* Ω) ![D.Y.u] q‖ = ‖D.Q₀ (q.coeff d)‖ * (D.Y.ru : ℝ) ^ (d 0) := by
  classical
  obtain ⟨d, hd, hmax⟩ := q.support.exists_max_image (fun d => ‖D.Q₀ (q.coeff d)‖ * (D.Y.ru : ℝ) ^ (d 0))
    (support_nonempty.2 hq)
  refine ⟨d, hd, le_antisymm ?_ ?_⟩
  · rw [eval₂_eq_sum_support D.Q₀]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun d' hd' => ?_
    refine le_trans (le_of_eq ?_) (hmax d' hd')
    simp [norm_mul, norm_gaussVariable D]
  · have h := (norm_eq_and_le_of_isGaussTuple (isGaussTuple_fieldRange_gaussVariable D)).2 (map (toFieldRange D.Q₀ : K →+* D.Q₀.fieldRange) q) d
    rw [← eval₂_baseEmbedding_eq_eval₂_fieldRange, coeff_map] at h
    refine le_trans (le_of_eq ?_) h
    simp [norm_gaussVariable D, toFieldRange_apply]

theorem embedding_evalTupleHom (D : PushedPointData X L) (q : MvPolynomial (Fin 1) K) :
    D.Y.Q (evalTupleHom le_sup_left (mem_adjoinTuple K ![D.Y.u]) q) = eval₂ (D.Q₀ : K →+* Ω) ![D.Y.u] q := by
  rw [map_evalTupleHom]
  have h1 : D.Y.Q.comp (IntermediateField.inclusion le_sup_left) = D.Q₀ := AlgHom.ext D.point_apply_base
  have h2 : (fun i => D.Y.Q ⟨(![D.Y.u] : Fin 1 → Ω) i, mem_adjoinTuple K ![D.Y.u] i⟩) = ![D.Y.u] := by
    funext i; fin_cases i; exact D.Y.Q_u _ rfl
  rw [h1, h2]

theorem exists_norm_baseEmbedding_centerSubring_eq_mul_zpow [CompleteSpace Ω] [Desingularization.LogResolution.IsPerfectPrimeField k] [IsAlgClosed Ω] (hT : PresentedFunctionTateExpansion.{u}) (hG : RestrictedPowerSeriesGaussNorm.{u}) (hL : HenselianFunctionValuesMemHenselization k Ω) (D : PushedPointData X L)
    (b : centerSubring X.C₃) (hb : (b : K) ≠ 0) :
    ∃ h ∈ K, h ≠ 0 ∧ ∃ m : ℤ, ‖D.Q₀ (b : K)‖ = ‖h‖ * (D.Y.ru : ℝ) ^ m := by
  obtain ⟨c, -, -, hc3, -, -, d₀, h1, -⟩ := exists_hasSum_baseEmbedding_dominant_term hT hG hL D b
  have hQ0 : D.Q₀ (b : K) ≠ 0 := (map_ne_zero _).2 hb
  have hc0 : c d₀ ≠ 0 := fun h0 => by
    rw [h0, norm_zero, zero_mul] at h1; exact hQ0 (norm_eq_zero.1 h1)
  obtain ⟨h', hh'K, hh'⟩ := exists_mem_norm_eq_of_mem_closure (hc3 d₀) hc0
  have hν0 := fourthScale_ne_zero X
  have hh'0 : h' ≠ 0 := fun h0 => by rw [h0, norm_zero] at hh'; exact hc0 (norm_eq_zero.1 hh'.symm)
  refine ⟨h' * ((X.ν₄ : K) : Ω) ^ d₀.degree, mul_mem hh'K (pow_mem (X.ν₄ : K).2 _),
    mul_ne_zero hh'0 (pow_ne_zero _ hν0), -(d₀.degree : ℤ), ?_⟩
  rw [h1, ← hh', radius, NNReal.coe_mul, NNReal.coe_inv, coe_nnnorm, mul_pow, norm_mul, norm_pow, zpow_neg,
    zpow_natCast, inv_pow]
  ring

theorem exists_norm_baseEmbedding_eq_mul_gaussRadius_zpow [CompleteSpace Ω] [Desingularization.LogResolution.IsPerfectPrimeField k] [IsAlgClosed Ω] (hT : PresentedFunctionTateExpansion.{u}) (hG : RestrictedPowerSeriesGaussNorm.{u}) (hL : HenselianFunctionValuesMemHenselization k Ω) (D : PushedPointData X L)
    (x : K) (hx : x ≠ 0) :
    ∃ h ∈ K, h ≠ 0 ∧ ∃ m : ℤ, ‖D.Q₀ x‖ = ‖h‖ * (D.Y.ru : ℝ) ^ m := by
  have := isFractionRing_centerSubring X.C₃
  obtain ⟨b₁, b₂, hb₂, rfl⟩ := IsFractionRing.div_surjective (A := centerSubring X.C₃) x
  have hb₂0 : (b₂ : K) ≠ 0 := fun h0 => by
    have : b₂ = 0 := Subtype.ext h0
    exact nonZeroDivisors.ne_zero hb₂ this
  have hb₁0 : (b₁ : K) ≠ 0 := fun h0 => hx (by
    show algebraMap (centerSubring X.C₃) K b₁ / algebraMap (centerSubring X.C₃) K b₂ = 0
    rw [show algebraMap (centerSubring X.C₃) K b₁ = (b₁ : K) from rfl, h0, zero_div])
  obtain ⟨h₁, hh₁, hh₁0, m₁, e₁⟩ := exists_norm_baseEmbedding_centerSubring_eq_mul_zpow hT hG hL D b₁ hb₁0
  obtain ⟨h₂, hh₂, hh₂0, m₂, e₂⟩ := exists_norm_baseEmbedding_centerSubring_eq_mul_zpow hT hG hL D b₂ hb₂0
  have hru : (D.Y.ru : ℝ) ≠ 0 := by exact_mod_cast D.Y.ru_pos.ne'
  refine ⟨h₁ / h₂, div_mem hh₁ hh₂, div_ne_zero hh₁0 hh₂0, m₁ - m₂, ?_⟩
  rw [map_div₀, norm_div, show algebraMap (centerSubring X.C₃) K b₁ = (b₁ : K) from rfl,
    show algebraMap (centerSubring X.C₃) K b₂ = (b₂ : K) from rfl, e₁, e₂, norm_div, zpow_sub₀ hru]
  have : ‖h₂‖ ≠ 0 := norm_ne_zero_iff.2 hh₂0
  field_simp

theorem exists_norm_embedding_eq_mul_gaussRadius_zpow [CompleteSpace Ω] [Desingularization.LogResolution.IsPerfectPrimeField k] [IsAlgClosed Ω] (hT : PresentedFunctionTateExpansion.{u}) (hG : RestrictedPowerSeriesGaussNorm.{u}) (hL : HenselianFunctionValuesMemHenselization k Ω) (D : PushedPointData X L)
    (f : adjoinTuple K ![D.Y.u]) (hf : D.Y.Q f ≠ 0) :
    ∃ h ∈ K, h ≠ 0 ∧ ∃ m : ℤ, ‖D.Y.Q f‖ = ‖h‖ * (D.Y.ru : ℝ) ^ m := by
  obtain ⟨q₁, q₂, rfl⟩ := exists_eq_evalTupleHom_div le_sup_left (mem_adjoinTuple K ![D.Y.u]) le_rfl f
  rw [map_div₀, embedding_evalTupleHom, embedding_evalTupleHom] at hf ⊢
  have hn : eval₂ (D.Q₀ : K →+* Ω) ![D.Y.u] q₁ ≠ 0 := fun h0 => hf (by rw [h0, zero_div])
  have hd : eval₂ (D.Q₀ : K →+* Ω) ![D.Y.u] q₂ ≠ 0 := fun h0 => hf (by rw [h0, div_zero])
  have hq₁ : q₁ ≠ 0 := fun h0 => hn (by rw [h0, eval₂_zero])
  have hq₂ : q₂ ≠ 0 := fun h0 => hd (by rw [h0, eval₂_zero])
  obtain ⟨d₁, hd₁, e₁⟩ := exists_norm_eval₂_baseEmbedding_eq_coeff D q₁ hq₁
  obtain ⟨d₂, hd₂, e₂⟩ := exists_norm_eval₂_baseEmbedding_eq_coeff D q₂ hq₂
  obtain ⟨h₁, hh₁, hh₁0, m₁, f₁⟩ := exists_norm_baseEmbedding_eq_mul_gaussRadius_zpow hT hG hL D _ (mem_support_iff.1 hd₁)
  obtain ⟨h₂, hh₂, hh₂0, m₂, f₂⟩ := exists_norm_baseEmbedding_eq_mul_gaussRadius_zpow hT hG hL D _ (mem_support_iff.1 hd₂)
  have hru : (D.Y.ru : ℝ) ≠ 0 := by exact_mod_cast D.Y.ru_pos.ne'
  refine ⟨h₁ / h₂, div_mem hh₁ hh₂, div_ne_zero hh₁0 hh₂0, (m₁ + d₁ 0) - (m₂ + d₂ 0), ?_⟩
  rw [norm_div, e₁, e₂, f₁, f₂, norm_div, zpow_sub₀ hru, zpow_add₀ hru, zpow_add₀ hru, zpow_natCast, zpow_natCast]
  have : ‖h₂‖ ≠ 0 := norm_ne_zero_iff.2 hh₂0
  field_simp

end PushedPoint
end Desingularization.LogResolution.PushedBall

end GaussVariableNorm
