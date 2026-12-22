module

public import Desingularization.LogResolution.StableChartRefinement.UniquePointOfImage
public import Desingularization.LogResolution.StableChartRefinement.LogNormalizer

@[expose] public section

section ContractionBound

section ImageOnBaseExtension

open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies.GroupLaw
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation Desingularization.LogResolution.AdditiveWords.GaussTupleAppend

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {M : ℕ}

theorem apply_mem_adjoinTuple (b : Fin M → Ω) (i : Fin M) : b i ∈ adjoinTuple K b :=
  (le_sup_right : adjoin k (range b) ≤ adjoinTuple K b) (subset_adjoin k _ ⟨i, rfl⟩)

theorem exists_algHom_extending_imageOnBase (Y : PushedValuation X) {b b' : Fin M → Ω} (hgb : IsGaussTuple (normValuation Ω) K.val b 1)
    (hgb' : IsGaussTuple (normValuation Ω) (imageOnBase Y) b' 1) :
    ∃ Qb : adjoinTuple K b →ₐ[k] Ω, (∀ f : K, Qb (IntermediateField.inclusion le_sup_left f) = imageOnBase Y f) ∧
      (∀ i, Qb ⟨b i, apply_mem_adjoinTuple b i⟩ = b' i) ∧
      ∀ q : MvPolynomial (Fin M) K, Qb (evalTupleHom le_sup_left (apply_mem_adjoinTuple b) q) = eval₂ (imageOnBase Y : K →+* Ω) b' q :=
  exists_algHom_extension_of_isGaussTuple le_sup_left (apply_mem_adjoinTuple b) le_rfl (fun _ => zero_lt_one) hgb hgb'

theorem norm_extension_le_one_and_lt_and_eq (Y : PushedValuation X) (hY : PushedHasSmallerCorank Y) {b b' : Fin M → Ω} (hgb : IsGaussTuple (normValuation Ω) K.val b 1)
    (hgb' : IsGaussTuple (normValuation Ω) (imageOnBase Y) b' 1) (Qb : adjoinTuple K b →ₐ[k] Ω)
    (hQb : ∀ q : MvPolynomial (Fin M) K, Qb (evalTupleHom le_sup_left (apply_mem_adjoinTuple b) q) = eval₂ (imageOnBase Y : K →+* Ω) b' q)
    (g : adjoinTuple K b) (hg : (g : Ω) ∈ X.C₂.R ⊔ Algebra.adjoin k (range b)) :
    ‖Qb g‖ ≤ 1 ∧ (‖(g : Ω)‖ < 1 → ‖Qb g‖ < 1) ∧ (‖(g : Ω)‖ = 1 → ‖Qb g‖ = 1) := by
  obtain ⟨q, hq, hgq⟩ := exists_mvPolynomial_eval₂_eq_of_mem_sup_adjoin X.C₂ b hg
  have hg' : g = evalTupleHom le_sup_left (apply_mem_adjoinTuple b) q := Subtype.ext (by rw [coe_evalTupleHom, hgq])
  have hb1 : ∀ i, ‖b' i‖ ≤ 1 := fun i => ((norm_eq_and_le_of_isGaussTuple hgb').1 i).le
  have hb1K : ∀ i, ‖b i‖ ≤ 1 := fun i => ((norm_eq_and_le_of_isGaussTuple hgb).1 i).le
  have hc := fun d => norm_imageOnBase_of_mem_thirdChart Y hY (q.coeff d) (secondChart_centerRing_le_thirdChart X (hq d))
  have hGK := (norm_eq_and_le_of_isGaussTuple hgb).2 q
  have hGQ := (norm_eq_and_le_of_isGaussTuple hgb').2 q
  have hmon : ∀ d : Fin M →₀ ℕ, ‖∏ i, b i ^ d i‖ = 1 := fun d => by
    rw [norm_prod]; exact Finset.prod_eq_one fun i _ => by rw [norm_pow, (norm_eq_and_le_of_isGaussTuple hgb).1 i]; simp
  have hmon' : ∀ d : Fin M →₀ ℕ, ‖∏ i, b' i ^ d i‖ = 1 := fun d => by
    rw [norm_prod]; exact Finset.prod_eq_one fun i _ => by rw [norm_pow, (norm_eq_and_le_of_isGaussTuple hgb').1 i]; simp
  rw [hg', hQb]
  have hgv : ((evalTupleHom le_sup_left (apply_mem_adjoinTuple b) q : adjoinTuple K b) : Ω) = eval₂ (K.val : K →+* Ω) b q := by
    rw [coe_evalTupleHom]
  rw [hgv]
  refine ⟨norm_eval₂_le_one _ hb1 q fun d => (hc d).1, fun hlt => ?_, fun h1 => ?_⟩
  · refine norm_eval₂_lt_one _ hb1 q fun d => (hc d).2.1 ?_
    have := hGK d; rw [hmon, mul_one] at this; exact lt_of_le_of_lt this hlt
  · refine le_antisymm (norm_eval₂_le_one _ hb1 q fun d => (hc d).1) ?_
    by_contra hcon
    push Not at hcon
    have : ∃ d, ‖((q.coeff d : K) : Ω)‖ = 1 := by
      by_contra hno
      push Not at hno
      have hlt : ∀ d, ‖K.val (q.coeff d)‖ < 1 := fun d => by
        have h2 := hGK d; rw [hmon, mul_one] at h2
        exact lt_of_le_of_ne (h2.trans h1.le) (hno d)
      have := norm_eval₂_lt_one K.val hb1K q hlt
      rw [h1] at this; exact lt_irrefl _ this
    obtain ⟨d, hd⟩ := this
    have hQd : ‖imageOnBase Y (q.coeff d)‖ = 1 := by
      rw [← hd]; exact norm_eq_of_norm_sub_lt (by rw [hd]; exact (hc d).2.2)
    have := hGQ d
    rw [hmon', mul_one, hQd] at this
    exact absurd this (not_le.2 hcon)

theorem centerRing_sup_adjoin_le_adjoinTuple (X : ChartTower p K a FF ℓA) (b : Fin M → Ω) :
    X.C₂.R ⊔ Algebra.adjoin k (range b) ≤ (adjoinTuple K b).toSubalgebra :=
  sup_le (fun f hf => (le_sup_left : K ≤ adjoinTuple K b) (mem_of_mem_centerRing X.C₂ hf))
    (Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact apply_mem_adjoinTuple b i))

theorem centerSubalgebraAdjoin_le_adjoinTuple (X : ChartTower p K a FF ℓA) (b : Fin M → Ω) : centerSubalgebraSupAdjoin X.C₂ b ≤ (adjoinTuple K b).toSubalgebra := by
  rintro _ ⟨g, hg, h, hh, -, rfl⟩
  exact (adjoinTuple K b).div_mem (centerRing_sup_adjoin_le_adjoinTuple X b hg) (centerRing_sup_adjoin_le_adjoinTuple X b hh)

theorem isCentredPoint_extension_of_isGaussTuple (Y : PushedValuation X) (hY : PushedHasSmallerCorank Y) {b b' : Fin M → Ω} (hgb : IsGaussTuple (normValuation Ω) K.val b 1)
    (hgb' : IsGaussTuple (normValuation Ω) (imageOnBase Y) b' 1) (Qb : adjoinTuple K b →ₐ[k] Ω)
    (hQb : ∀ q : MvPolynomial (Fin M) K, Qb (evalTupleHom le_sup_left (apply_mem_adjoinTuple b) q) = eval₂ (imageOnBase Y : K →+* Ω) b' q) :
    IsCentredPoint (centerSubalgebraSupAdjoin X.C₂ b) ![] (Qb.comp (Subalgebra.inclusion (centerSubalgebraAdjoin_le_adjoinTuple X b))) := by
  refine ⟨fun f => ?_, fun i => Fin.elim0 i⟩
  obtain ⟨g, hg, h, hh, h1, hf⟩ := f.2
  have hgA := centerRing_sup_adjoin_le_adjoinTuple X b hg
  have hhA := centerRing_sup_adjoin_le_adjoinTuple X b hh
  have e : (Subalgebra.inclusion (centerSubalgebraAdjoin_le_adjoinTuple X b) f : adjoinTuple K b) = (⟨g, hgA⟩ : adjoinTuple K b) / (⟨h, hhA⟩ : adjoinTuple K b) :=
    Subtype.ext (by simp only [Subalgebra.coe_inclusion]; rw [hf]; rfl)
  have Ng := norm_extension_le_one_and_lt_and_eq Y hY hgb hgb' Qb hQb ⟨g, hgA⟩ hg
  have Nh := norm_extension_le_one_and_lt_and_eq Y hY hgb hgb' Qb hQb ⟨h, hhA⟩ hh
  have hh1 : ‖h‖ = 1 := norm_eq_one_of_normValuation_eq_one h1
  have hQh : ‖Qb ⟨h, hhA⟩‖ = 1 := Nh.2.2 hh1
  simp only [AlgHom.comp_apply, e, map_div₀, norm_div, hQh, div_one]
  refine ⟨Ng.1, fun hlt => Ng.2.1 ?_⟩
  have : ‖(f : Ω)‖ = ‖g‖ := by rw [hf, norm_div, hh1, div_one]
  rw [← this]; exact hlt

end
end Desingularization.LogResolution.PushedBall.PushedFamilies.GroupLaw

end ImageOnBaseExtension

section CenteredPointsInLocalHenselization

open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies.GroupLaw
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation Desingularization.LogResolution.AdditiveWords.GaussTupleAppend

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {κg : Subfield Ω} [Desingularization.LogResolution.IsPerfectPrimeField k]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {M : ℕ}

theorem mem_centerSubalgebraAdjoin_of_mem_sup (C : ValuationChart (normValuation Ω) K) (b : Fin M → Ω) {z : Ω} (hz : z ∈ C.R ⊔ Algebra.adjoin k (range b)) :
    z ∈ centerSubalgebraSupAdjoin C b := ⟨z, hz, 1, Subalgebra.one_mem _, by simp, by simp⟩

theorem mem_centerSubalgebraAdjoin_of_mem_centerRing (C : ValuationChart (normValuation Ω) K) (b : Fin M → Ω) {z : Ω} (hz : z ∈ C.R) : z ∈ centerSubalgebraSupAdjoin C b :=
  mem_centerSubalgebraAdjoin_of_mem_sup C b ((le_sup_left : C.R ≤ _) hz)

theorem apply_mem_centerSubalgebraAdjoin (C : ValuationChart (normValuation Ω) K) (b : Fin M → Ω) (i : Fin M) : b i ∈ centerSubalgebraSupAdjoin C b :=
  mem_centerSubalgebraAdjoin_of_mem_sup C b ((le_sup_right : Algebra.adjoin k (range b) ≤ _) (Algebra.subset_adjoin ⟨i, rfl⟩))

theorem exists_isCentredPoint_localHenselization_extending (hP1 : ExistsProductChart k Ω) (hLH : PointsExtendToHenselization k Ω) (Y : PushedValuation X) (hY : PushedHasSmallerCorank Y) {b b' : Fin M → Ω}
    (hgb : IsGaussTuple (normValuation Ω) K.val b 1) (hgb' : IsGaussTuple (normValuation Ω) (imageOnBase Y) b' 1) (S : Subalgebra k Ω)
    (hS : (S : Set Ω) = localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin X.C₂ b)) :
    ∃ Pt : S →ₐ[k] Ω, IsCentredPoint S ![] Pt ∧ (∀ (f : K) (f' : S), (f : Ω) ∈ X.C₂.R → (f' : Ω) = f → Pt f' = imageOnBase Y f) ∧
      ∀ i (f' : S), (f' : Ω) = b i → Pt f' = b' i := by
  obtain ⟨C', hC'R, -, hG', -⟩ := hP1 K X.C₂ M b hgb
  have hRS : ∀ z ∈ centerSubalgebraSupAdjoin X.C₂ b, z ∈ S := fun z hz => by
    rw [← SetLike.mem_coe, hS]; exact mem_localHenselization_of_mem_centerSubalgebraAdjoin X hz
  have hS' : (S : Set Ω) = localHenselization κg (normValuation Ω) C'.R := by rw [hS, hC'R]
  have hle : C'.R ≤ S := fun z hz => hRS z (by rw [← hC'R]; exact hz)
  obtain ⟨hex, -, -⟩ := hLH κg (adjoinTuple K b) C' (hG' _ X.secondChart_isCenterOfFiniteType) (X.isFull_adjoinTuple (fun _ => zero_lt_one) hgb) S hle hS'
  obtain ⟨Qb, hQK, hQb_b, hQb⟩ := exists_algHom_extending_imageOnBase Y hgb hgb'
  have hC'Ra : C'.R ≤ centerSubalgebraSupAdjoin X.C₂ b := hC'R.le
  let π₀ : C'.R →ₐ[k] Ω := (Qb.comp (Subalgebra.inclusion (centerSubalgebraAdjoin_le_adjoinTuple X b))).comp (Subalgebra.inclusion hC'Ra)
  have hpt0 : IsCentredPoint C'.R ![] π₀ :=
    ⟨fun f => (isCentredPoint_extension_of_isGaussTuple Y hY hgb hgb' Qb hQb).1 (Subalgebra.inclusion hC'Ra f), fun i => Fin.elim0 i⟩
  obtain ⟨π, ⟨hπpt, hπc⟩, -⟩ := hex π₀ hpt0
  have hval : ∀ (f' : S) (hf : (f' : Ω) ∈ centerSubalgebraSupAdjoin X.C₂ b), π f' = Qb ⟨f', centerSubalgebraAdjoin_le_adjoinTuple X b hf⟩ := by
    intro f' hf
    have hf' : (f' : Ω) ∈ C'.R := by rw [hC'R]; exact hf
    have h2 : π (Subalgebra.inclusion hle ⟨f', hf'⟩) = π₀ ⟨f', hf'⟩ := by rw [← AlgHom.comp_apply, hπc]
    rw [show Subalgebra.inclusion hle ⟨f', hf'⟩ = f' from Subtype.ext rfl] at h2
    rw [h2]; rfl
  refine ⟨π, hπpt, fun f f' hf e => ?_, fun i f' hf' => ?_⟩
  · have hz : (f' : Ω) ∈ centerSubalgebraSupAdjoin X.C₂ b := by rw [e]; exact mem_centerSubalgebraAdjoin_of_mem_centerRing X.C₂ b hf
    rw [hval f' hz, ← hQK]
    congr 1; exact Subtype.ext e
  · have hz : (f' : Ω) ∈ centerSubalgebraSupAdjoin X.C₂ b := by rw [hf']; exact apply_mem_centerSubalgebraAdjoin X.C₂ b i
    rw [hval f' hz, ← hQb_b i]
    congr 1; exact Subtype.ext hf'

theorem algHom_eq_of_isCentredPoint_of_agree (hP1 : ExistsProductChart k Ω) (hLH : PointsExtendToHenselization k Ω) (C : ValuationChart (normValuation Ω) K) (hG : C.IsCenterOfFiniteType κg) (hF : IsFull (normValuation Ω) K) {b : Fin M → Ω}
    (hgb : IsGaussTuple (normValuation Ω) K.val b 1) (S : Subalgebra k Ω) (hS : (S : Set Ω) = localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin C b))
    (π₁ π₂ : S →ₐ[k] Ω) (h₁ : IsCentredPoint S ![] π₁) (h₂ : IsCentredPoint S ![] π₂)
    (hR : ∀ f : S, (f : Ω) ∈ C.R → π₁ f = π₂ f) (hb : ∀ i (f : S), (f : Ω) = b i → π₁ f = π₂ f) :
    π₁ = π₂ := by
  obtain ⟨C', hC'R, -, hG', -⟩ := hP1 K C M b hgb
  have hRS : ∀ z ∈ centerSubalgebraSupAdjoin C b, z ∈ S := fun z hz => by
    rw [← SetLike.mem_coe, hS]; exact LocalHenselization.mem_localHenselization (mem_centerSubalgebraAdjoin_of_mem_ground hG b) hz
  have hS' : (S : Set Ω) = localHenselization κg (normValuation Ω) C'.R := by rw [hS, hC'R]
  have hle : C'.R ≤ S := fun z hz => hRS z (by rw [← hC'R]; exact hz)
  obtain ⟨hex, -, -⟩ := hLH κg (adjoinTuple K b) C' (hG' _ hG)
    ((isFull_iff_isFull_adjoinTuple ⟨_, hG.choose_spec.1⟩ (fun _ => zero_lt_one) hgb).1 hF) S hle hS'
  let E : Subalgebra k Ω :=
    { carrier := {z | ∃ h : z ∈ S, π₁ ⟨z, h⟩ = π₂ ⟨z, h⟩}
      mul_mem' := by
        rintro x y ⟨h1, e⟩ ⟨h1', e'⟩
        refine ⟨S.mul_mem h1 h1', ?_⟩
        show π₁ (⟨x, h1⟩ * ⟨y, h1'⟩) = π₂ (⟨x, h1⟩ * ⟨y, h1'⟩)
        rw [map_mul, map_mul, e, e']
      add_mem' := by
        rintro x y ⟨h1, e⟩ ⟨h1', e'⟩
        refine ⟨S.add_mem h1 h1', ?_⟩
        show π₁ (⟨x, h1⟩ + ⟨y, h1'⟩) = π₂ (⟨x, h1⟩ + ⟨y, h1'⟩)
        rw [map_add, map_add, e, e']
      algebraMap_mem' := fun c => by
        refine ⟨S.algebraMap_mem c, ?_⟩
        show π₁ (algebraMap k S c) = π₂ (algebraMap k S c)
        rw [AlgHom.commutes, AlgHom.commutes] }
  have hB : C.R ⊔ Algebra.adjoin k (range b) ≤ E := by
    refine sup_le (fun z hz => ⟨hRS z (mem_centerSubalgebraAdjoin_of_mem_centerRing C b hz), hR _ hz⟩) ?_
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact ⟨hRS _ (apply_mem_centerSubalgebraAdjoin C b i), hb i _ rfl⟩
  have hRa : ∀ z (hz : z ∈ centerSubalgebraSupAdjoin C b), π₁ ⟨z, hRS z hz⟩ = π₂ ⟨z, hRS z hz⟩ := by
    intro z hz
    obtain ⟨g, hg, h, hh, h1, rfl⟩ := hz
    obtain ⟨hgS, eg⟩ := hB hg
    obtain ⟨hhS, eh⟩ := hB hh
    have hh0 : h ≠ 0 := by rintro rfl; simp at h1
    have hinv : h⁻¹ ∈ S := hRS _ ⟨1, Subalgebra.one_mem _, h, hh, h1, by rw [one_div]⟩
    have hu : (⟨h, hhS⟩ : S) * ⟨h⁻¹, hinv⟩ = 1 := Subtype.ext (by simp [hh0])
    have hne : π₁ ⟨h, hhS⟩ ≠ 0 := by
      intro h0; have := congrArg π₁ hu; rw [map_mul, h0, zero_mul, map_one] at this; exact zero_ne_one this
    have e1 : (⟨g / h, hRS _ ⟨g, hg, h, hh, h1, rfl⟩⟩ : S) * ⟨h, hhS⟩ = ⟨g, hgS⟩ :=
      Subtype.ext (by simp [div_mul_cancel₀ _ hh0])
    have a1 := congrArg π₁ e1
    have a2 := congrArg π₂ e1
    rw [map_mul] at a1 a2
    have : π₁ ⟨g / h, hRS _ ⟨g, hg, h, hh, h1, rfl⟩⟩ * π₁ ⟨h, hhS⟩ =
        π₂ ⟨g / h, hRS _ ⟨g, hg, h, hh, h1, rfl⟩⟩ * π₁ ⟨h, hhS⟩ := by
      rw [a1, eg, ← a2, eh]
    exact mul_right_cancel₀ hne this
  let π₀ : C'.R →ₐ[k] Ω := π₁.comp (Subalgebra.inclusion hle)
  have hpt0 : IsCentredPoint C'.R ![] π₀ := ⟨fun f => h₁.1 (Subalgebra.inclusion hle f), fun i => Fin.elim0 i⟩
  obtain ⟨π, -, huniq⟩ := hex π₀ hpt0
  have e1 := huniq π₁ ⟨h₁, rfl⟩
  have e2 := huniq π₂ ⟨h₂, by
    ext f
    have hf : (f : Ω) ∈ centerSubalgebraSupAdjoin C b := by rw [← hC'R]; exact f.2
    exact (hRa f hf).symm⟩
  rw [e1, e2]

omit [Desingularization.LogResolution.IsPerfectPrimeField k] in
theorem map_mem_localHenselization_of_isUniformlyNearId [CompleteSpace Ω] {B B' : Subalgebra k Ω} (H : LocalHenselization.HenselizationSubalgebra κg (normValuation Ω) B') (g : Ω ≃ₐ[k] Ω)
    (hg : ∀ z, ‖g z‖ = ‖z‖) (hl : IsUniformlyNearId κg g)
    (hB : ∀ f ∈ B, g f ∈ H.S) {f : Ω} (hf : f ∈ localHenselization κg (normValuation Ω) B) : g f ∈ localHenselization κg (normValuation Ω) B' :=
  H.map_mem_localHenselization g (fun z => NNReal.eq (hg z)) hl hB hf

end
end Desingularization.LogResolution.PushedBall.PushedFamilies.GroupLaw

end CenteredPointsInLocalHenselization

section ImageInFieldOfHenselization

open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies.GroupLaw
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation Desingularization.LogResolution.AdditiveWords.GaussTupleAppend

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {M : ℕ}

theorem nonempty_henselizationSubalgebra_centerRing_sup_adjoin (hP1 : ExistsProductChart k Ω) (hLF : ChartHenselizationClosed k Ω (normValuation Ω)) (C : ValuationChart (normValuation Ω) K) (hG : C.IsCenterOfFiniteType κg) {b : Fin M → Ω}
    (hgb : IsGaussTuple (normValuation Ω) K.val b 1) : Nonempty (LocalHenselization.HenselizationSubalgebra κg (normValuation Ω) (C.R ⊔ Algebra.adjoin k (range b))) := by
  obtain ⟨C', hC'R, -, hG', -⟩ := hP1 K C M b hgb
  exact LocalHenselization.nonempty_henselizationSubalgebra hLF C' (hG' _ hG) hC'R

theorem coe_subalgebra_eq_localHenselization {C : ValuationChart (normValuation Ω) K} {b : Fin M → Ω} (H : LocalHenselization.HenselizationSubalgebra κg (normValuation Ω) (C.R ⊔ Algebra.adjoin k (range b))) :
    (H.S : Set Ω) = localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin C b) := by
  rw [H.coe, centerSubalgebraSupAdjoin, LocalHenselization.localHenselization_centerSubalgebra]

noncomputable def imageInField (Y : PushedValuation X) (x : K) : Y.Q.fieldRange := ⟨imageOnBase Y x, AlgHom.mem_fieldRange.2 ⟨_, rfl⟩⟩

theorem toAlgEquiv_imageOnBase_eq_of_isPointOfImage (Y : PushedValuation X) {t : Fin n} {Φ₁ : AutomorphismFamily Y.pushedGround Y.Q.fieldRange (Fin.append a Y.c)} (hC : FixesParameterAndMatchesPoints Y t Φ₁)
    (S : Subalgebra k Ω) (hS : (S : Set Ω) = localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin X.C₂ a)) (π : S →ₐ[k] Ω) (hπ : IsPointOfImage Y S π)
    (z : K) (z' : S) (hz : (z' : Ω) = (FF t).g z) : Φ₁.g (imageOnBase Y z) = π z' := by
  obtain ⟨_, B, hBaff, hRB⟩ := X.C₁.aff
  obtain ⟨n₀, hn, d₀, hd, hzd⟩ := (hBaff.2.2 (z : Ω)).1 z.2
  have hcen : ∀ y ∈ B, y ∈ X.C₁.R := fun y hy => by
    rw [← SetLike.mem_coe, hRB]; exact ⟨y, hy, 1, B.one_mem, by simp, by simp⟩
  have hn1 := hcen n₀ hn
  have hd1 := hcen d₀ hd
  have hSm : ∀ y ∈ X.C₁.R, (FF t).g y ∈ S := fun y hy => by
    rw [← SetLike.mem_coe, hS]; exact (X.g_mem t y hy).1
  have key : ∀ (y : K) (hy : (y : Ω) ∈ X.C₁.R), Φ₁.g (imageOnBase Y y) = π ⟨(FF t).g y, hSm _ hy⟩ := fun y hy =>
    (hC.2.1 S hS π hπ.1 hπ.2.1 hπ.2.2 (IntermediateField.inclusion le_sup_left y) hy ⟨(FF t).g y, hSm _ hy⟩).1 rfl
  by_cases hd0 : d₀ = 0
  · have hz0 : z = 0 := Subtype.ext (by rw [hzd, hd0, div_zero]; rfl)
    have hz0' : z' = 0 := Subtype.ext (by rw [hz, hz0]; simp)
    simp [hz0, hz0']
  · let nK : K := ⟨n₀, mem_of_mem_centerRing X.C₁ hn1⟩
    let dK : K := ⟨d₀, mem_of_mem_centerRing X.C₁ hd1⟩
    have hzK : z * dK = nK := Subtype.ext (by simp [nK, dK, hzd, div_mul_cancel₀ _ hd0])
    have hdK : dK ≠ 0 := fun h => hd0 (congrArg Subtype.val h)
    have e1 : z' * ⟨(FF t).g d₀, hSm _ hd1⟩ = ⟨(FF t).g n₀, hSm _ hn1⟩ := Subtype.ext (by
      simp only [Subalgebra.coe_mul]; rw [hz, ← map_mul]; congr 1; exact congrArg Subtype.val hzK)
    have a1 := congrArg π e1
    rw [map_mul] at a1
    have kn := key nK hn1
    have kd := key dK hd1
    have hne : Φ₁.g (imageOnBase Y dK) ≠ 0 := by
      rw [Ne, map_eq_zero_iff _ Φ₁.g.injective]
      exact fun h => hdK ((map_eq_zero_iff (imageOnBase Y) (RingHom.injective (imageOnBase Y : K →+* Ω))).1 h)
    have : Φ₁.g (imageOnBase Y z) * Φ₁.g (imageOnBase Y dK) = π z' * Φ₁.g (imageOnBase Y dK) := by
      rw [← map_mul, ← map_mul, hzK, kn, kd]; exact a1.symm
    exact mul_right_cancel₀ hne this

end
end Desingularization.LogResolution.PushedBall.PushedFamilies.GroupLaw

end ImageInFieldOfHenselization

section LeadingPartsEmbedding

open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies.GroupLaw
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation Desingularization.LogResolution.AdditiveWords.GaussTupleAppend

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {M : ℕ}

theorem map_mem_subalgebra_of_mem_localHenselization [CompleteSpace Ω] {C : ValuationChart (normValuation Ω) K} {b : Fin M → Ω} {B' : Subalgebra k Ω} (H : LocalHenselization.HenselizationSubalgebra κg (normValuation Ω) B')
    (σ : Ω ≃ₐ[k] Ω) (hσ : ∀ z, ‖σ z‖ = ‖z‖) (hl : IsUniformlyNearId κg σ) (hR : ∀ f ∈ C.R, σ f ∈ H.S) (hb : ∀ i, σ (b i) ∈ H.S) :
    ∀ y ∈ localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin C b), σ y ∈ H.S := by
  intro y hy
  have hy' : y ∈ localHenselization κg (normValuation Ω) (C.R ⊔ Algebra.adjoin k (range b)) := by
    rw [← LocalHenselization.localHenselization_centerSubalgebra]; exact hy
  have hB : C.R ⊔ Algebra.adjoin k (range b) ≤ H.S.comap (σ : Ω →ₐ[k] Ω) :=
    sup_le (fun f hf => hR f hf) (Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact hb i))
  have := map_mem_localHenselization_of_isUniformlyNearId H σ hσ hl (fun f hf => hB hf) hy'
  rw [← H.coe] at this; exact this

theorem isCentredPoint_comp_isometry {S : Subalgebra k Ω} {r : ℕ} {x : Fin r → Ω} {π : S →ₐ[k] Ω} (h : IsCentredPoint S x π)
    (j : Ω ≃ₐ[k] Ω) (hj : ∀ z, ‖j z‖ = ‖z‖) : IsCentredPoint S ![] ((j : Ω →ₐ[k] Ω).comp π) := by
  refine ⟨fun f => ?_, fun i => Fin.elim0 i⟩
  have e : ((j : Ω →ₐ[k] Ω).comp π) f = j (π f) := rfl
  rw [e, hj]; exact h.1 f

theorem isCentredPoint_comp_of_norm_eq {S T : Subalgebra k Ω} {Pt : T →ₐ[k] Ω} (hPt : IsCentredPoint T ![] Pt) (σ : S →ₐ[k] T)
    (hσ : ∀ f : S, ‖((σ f : T) : Ω)‖ = ‖(f : Ω)‖) : IsCentredPoint S ![] (Pt.comp σ) := by
  refine ⟨fun f => ?_, fun i => Fin.elim0 i⟩
  have h := hPt.1 (σ f)
  refine ⟨h.1, fun hf => h.2 ?_⟩
  rw [hσ]; exact hf

noncomputable def restrictEquiv (S T : Subalgebra k Ω) (σ : Ω ≃ₐ[k] Ω) (h : ∀ y ∈ S, σ y ∈ T) : S →ₐ[k] T :=
  ((σ : Ω →ₐ[k] Ω).comp S.val).codRestrict T (fun y => h y y.2)

theorem coe_restrictEquiv_apply (S T : Subalgebra k Ω) (σ : Ω ≃ₐ[k] Ω) (h : ∀ y ∈ S, σ y ∈ T) (y : S) :
    ((restrictEquiv S T σ h y : T) : Ω) = σ y := rfl

def leadingPartsEmbedding (N e : ℕ) : Fin (N + N) → Fin ((N + e) + (N + e)) :=
  Fin.append (fun i => Fin.castAdd (N + e) (Fin.castAdd e i)) (fun i => Fin.natAdd (N + e) (Fin.castAdd e i))

theorem leadingPartsEmbedding_injective (N e : ℕ) : Function.Injective (leadingPartsEmbedding N e) := by
  intro i j h
  induction i using Fin.addCases <;> induction j using Fin.addCases <;>
    simp only [leadingPartsEmbedding, Fin.append_left, Fin.append_right, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd] at h ⊢ <;> omega

theorem isGaussTuple_imageOnBase_append_castAdd (Y : PushedValuation X) {e : ℕ} (a' a'' : Fin (N + e) → Ω)
    (hG : IsGaussTuple (normValuation Ω) Y.Q.fieldRange.val (Fin.append a' a'') 1) :
    IsGaussTuple (normValuation Ω) (imageOnBase Y) (Fin.append (fun i => a' (Fin.castAdd e i)) (fun i => a'' (Fin.castAdd e i))) 1 := by
  have h := isGaussTuple_comp_of_injective hG (leadingPartsEmbedding_injective N e)
  have e1 : Fin.append a' a'' ∘ leadingPartsEmbedding N e = Fin.append (fun i => a' (Fin.castAdd e i)) (fun i => a'' (Fin.castAdd e i)) := by
    funext i
    induction i using Fin.addCases <;> simp only [Function.comp_apply, leadingPartsEmbedding, Fin.append_left, Fin.append_right]
  have e2 : (1 : Fin ((N + e) + (N + e)) → ℝ≥0) ∘ leadingPartsEmbedding N e = 1 := by funext i; simp
  rw [e1, e2] at h
  exact isGaussTuple_of_forall_mem (φ := imageOnBase Y) (M := Y.Q.fieldRange) (fun x => ⟨_, rfl⟩) h

end
end Desingularization.LogResolution.PushedBall.PushedFamilies.GroupLaw

end LeadingPartsEmbedding

section MatchingCenteredPoint

open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies.GroupLaw
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation Desingularization.LogResolution.AdditiveWords.GaussTupleAppend

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {κg : Subfield Ω} [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem exists_isCentredPoint_matching_movesTo (hP1 : ExistsProductChart k Ω) (hLH : PointsExtendToHenselization k Ω) (hLF : ChartHenselizationClosed k Ω (normValuation Ω))
    (Y : PushedValuation X) (hY : PushedHasSmallerCorank Y) (hga : IsGaussTuple (normValuation Ω) K.val a 1)
    (hg1 : IsGaussTuple (normValuation Ω) Y.Q.fieldRange.val (Fin.append a Y.c) 1)
    {t : Fin n} {Φ₁ : AutomorphismFamily Y.pushedGround Y.Q.fieldRange (Fin.append a Y.c)} (hC : FixesParameterAndMatchesPoints Y t Φ₁)
    (c : Fin N → K) (a'₀ a''₀ : Fin N → Ω) (P₁ P₂ P₃ : K →ₐ[k] Ω) (C : ValuationChart (normValuation Ω) K)
    (j' j'' jm : Ω ≃ₐ[k] Ω)
    (hcR : ∀ i, (c i : Ω) ∈ X.C₁.R) (hgs : IsGaussTuple (normValuation Ω) K.val (Fin.append a'₀ a''₀) 1) (hCG : C.IsCenterOfFiniteType κg) (hCC2 : C.IsDominatedBy X.C₂)
    (hiso : ∀ z, ‖j' z‖ = ‖z‖ ∧ ‖j'' z‖ = ‖z‖ ∧ ‖jm z‖ = ‖z‖) (hfix : ∀ f ∈ K, j' f = f ∧ jm f = f)
    (hj'' : ∀ f : K, j'' f = P₁ f)
    (hja : ∀ i, j' (a i) = a'₀ i ∧ j'' (a i) = a''₀ i ∧ jm (a i) = a'₀ i + a''₀ i + c i * a'₀ i * a''₀ i)
    (hQ0 : ∀ f : K, P₁ f = j' ((FF t).g f) ∧ P₂ f = j'' ((FF t).g f) ∧ P₃ f = jm ((FF t).g f))
    (hgC1 : ∀ f ∈ X.C₁.R, (FF t).g f ∈ localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin C a))
    (hgC : ∀ f ∈ C.R, (FF t).g f ∈ localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin X.C₂ a))
    (a' a'' : Fin (N + X.e) → Ω) (hG : IsGaussTuple (normValuation Ω) Y.Q.fieldRange.val (Fin.append a' a'') 1)
    (Q₁ Q₂ Q₃ : Y.Q.fieldRange →ₐ[k] Ω) (h1 : Φ₁.MovesTo true a' Y.Q.fieldRange.val Q₁) (h2 : Φ₁.MovesTo true a'' Q₁ Q₂)
    (h3 : Φ₁.MovesTo true (fun i => a' i + a'' i +
      ((Fin.append (fun i => imageInField Y (c i)) 0 : Fin (N + X.e) → Y.Q.fieldRange) i : Ω) * a' i * a'' i)
      Y.Q.fieldRange.val Q₃) :
    ∃ (S' : Subalgebra k Ω) (Pt : S' →ₐ[k] Ω), (S' : Set Ω) = localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin X.C₂ (Fin.append a'₀ a''₀)) ∧
      IsCentredPoint S' ![] Pt ∧ (∀ (f : K) (f' : S'), (f : Ω) ∈ X.C₂.R → (f' : Ω) = f → Pt f' = imageOnBase Y f) ∧
      ∀ x : K, (x : Ω) ∈ X.C₁.R → ∃ y₂ y₃ : S', (y₂ : Ω) = P₂ x ∧ (y₃ : Ω) = P₃ x ∧
        Q₂ (imageInField Y x) = Pt y₂ ∧ Q₃ (imageInField Y x) = Pt y₃ := by
  classical
  obtain ⟨H'⟩ := nonempty_henselizationSubalgebra_centerRing_sup_adjoin hP1 hLF X.C₂ X.secondChart_isCenterOfFiniteType hgs
  obtain ⟨H⟩ := nonempty_henselizationSubalgebra_centerRing_sup_adjoin hP1 hLF X.C₂ X.secondChart_isCenterOfFiniteType hga
  obtain ⟨HC⟩ := nonempty_henselizationSubalgebra_centerRing_sup_adjoin hP1 hLF C hCG hga
  have hgb' := isGaussTuple_imageOnBase_append_castAdd Y a' a'' hG
  obtain ⟨Pt, hPt, hPtK, hPtb⟩ := exists_isCentredPoint_localHenselization_extending hP1 hLH Y hY hgs hgb' H'.S (coe_subalgebra_eq_localHenselization H')
  obtain ⟨π, hπ⟩ := (existsUniquePoint_of_isGaussTuple hP1 hLH Y hY hg1 hga H.S (coe_subalgebra_eq_localHenselization H)).1
  obtain ⟨j₁, hj₁i, hj₁K, hj₁a, hQ₁⟩ := h1
  obtain ⟨j₂, hj₂i, hj₂K, hj₂a, hQ₂⟩ := h2
  obtain ⟨j₃, hj₃i, hj₃K, hj₃a, hQ₃⟩ := h3
  have hQ₁' : ∀ f, Q₁ f = j₁ (Φ₁.g f) := fun f => by rw [hQ₁ f]; simp
  have hQ₂' : ∀ f, Q₂ f = j₂ (Φ₁.g f) := fun f => by rw [hQ₂ f]; simp
  have hQ₃' : ∀ f, Q₃ f = j₃ (Φ₁.g f) := fun f => by rw [hQ₃ f]; simp
  have hC12 : X.C₁.R ≤ X.C₂.R := (X.h₂ true).le.1.1
  have hCC : C.R ≤ X.C₂.R := hCC2.1.1
  have hR' : ∀ f ∈ X.C₂.R, f ∈ H'.S := fun f hf => H'.le_subalgebra ((le_sup_left : X.C₂.R ≤ _) hf)
  have hb' : ∀ i, Fin.append a'₀ a''₀ i ∈ H'.S := fun i =>
    H'.le_subalgebra ((le_sup_right : Algebra.adjoin k (range (Fin.append a'₀ a''₀)) ≤ _) (Algebra.subset_adjoin ⟨i, rfl⟩))
  have ha'₀ : ∀ i, a'₀ i ∈ H'.S := fun i => by have h := hb' (Fin.castAdd N i); rw [Fin.append_left] at h; exact h
  have ha''₀ : ∀ i, a''₀ i ∈ H'.S := fun i => by have h := hb' (Fin.natAdd N i); rw [Fin.append_right] at h; exact h
  have hSmem : ∀ y, y ∈ H.S ↔ y ∈ localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin X.C₂ a) := fun y => by rw [← SetLike.mem_coe, coe_subalgebra_eq_localHenselization H]
  have hCmem : ∀ y, y ∈ HC.S ↔ y ∈ localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin C a) := fun y => by rw [← SetLike.mem_coe, coe_subalgebra_eq_localHenselization HC]
  have hlj' : IsUniformlyNearId κg j' := isUniformlyNearId_of_forall_eq fun c hc => (hfix c (X.mem_of_mem_ground c hc)).1
  have hjmS : ∀ y ∈ H.S, jm y ∈ H'.S := fun y hy =>
    map_mem_subalgebra_of_mem_localHenselization H' jm (fun z => (hiso z).2.2) (isUniformlyNearId_of_forall_eq fun c hc => (hfix c (X.mem_of_mem_ground c hc)).2)
      (fun f hf => by rw [(hfix f (mem_of_mem_centerRing X.C₂ hf)).2]; exact hR' f hf)
      (fun i => by
        rw [(hja i).2.2]
        exact add_mem (add_mem (ha'₀ i) (ha''₀ i)) (mul_mem (mul_mem (hR' _ (hC12 (hcR i))) (ha'₀ i)) (ha''₀ i)))
      y ((hSmem y).1 hy)
  have hj'S : ∀ y ∈ H.S, j' y ∈ H'.S := fun y hy =>
    map_mem_subalgebra_of_mem_localHenselization H' j' (fun z => (hiso z).1) hlj'
      (fun f hf => by rw [(hfix f (mem_of_mem_centerRing X.C₂ hf)).1]; exact hR' f hf)
      (fun i => by rw [(hja i).1]; exact ha'₀ i) y ((hSmem y).1 hy)
  have hCS : ∀ y ∈ HC.S, y ∈ H.S := fun y hy =>
    (hSmem y).2 (LocalHenselization.localHenselization_mono (centerSubalgebra_mono (sup_le_sup_right hCC _)) ((hCmem y).1 hy))
  have hj''S : ∀ y ∈ HC.S, j'' y ∈ H'.S := fun y hy =>
    map_mem_subalgebra_of_mem_localHenselization H' j'' (fun z => (hiso z).2.1)
      ((IsUniformlyNearId.comp hlj' (FF t).isUniformlyNearId_toAlgEquiv fun z => (hiso z).1).congr fun c hc =>
        (hj'' ⟨c, X.mem_of_mem_ground c hc⟩).trans (hQ0 ⟨c, X.mem_of_mem_ground c hc⟩).1)
      (fun f hf => by
        have fK := mem_of_mem_centerRing C hf
        rw [show j'' f = j' ((FF t).g f) from (hj'' ⟨f, fK⟩).trans (hQ0 ⟨f, fK⟩).1]
        exact hj'S _ ((hSmem _).2 (hgC f hf)))
      (fun i => by rw [(hja i).2.1]; exact ha''₀ i) y ((hCmem y).1 hy)
  let jmS := restrictEquiv H.S H'.S jm hjmS
  let j'S := restrictEquiv H.S H'.S j' hj'S
  let j''S := restrictEquiv HC.S H'.S j'' hj''S
  let incl : HC.S →ₐ[k] H.S := Subalgebra.inclusion (fun y hy => hCS y hy)
  have hπpt := hπ.1
  have e3 : (j₃ : Ω →ₐ[k] Ω).comp π = Pt.comp jmS := by
    apply algHom_eq_of_isCentredPoint_of_agree hP1 hLH X.C₂ X.secondChart_isCenterOfFiniteType X.full hga H.S (coe_subalgebra_eq_localHenselization H) _ _ (isCentredPoint_comp_isometry hπpt j₃ hj₃i)
      (isCentredPoint_comp_of_norm_eq hPt jmS (fun f => (hiso f).2.2))
    · intro y hy
      have yK := mem_of_mem_centerRing X.C₂ hy
      show j₃ (π y) = Pt (jmS y)
      have e1' : π y = Y.Q (IntermediateField.inclusion le_sup_left ⟨(y : Ω), yK⟩) := hπ.2.1 _ y hy rfl
      have e2' : jmS y = ⟨y, hR' y hy⟩ := Subtype.ext ((hfix y yK).2)
      rw [e1', e2', hPtK ⟨y, yK⟩ _ hy rfl]
      exact hj₃K (imageInField Y ⟨y, yK⟩)
    · intro i y hy
      show j₃ (π y) = Pt (jmS y)
      rw [hπ.2.2 i y hy]
      have h3a := hj₃a (Fin.castAdd X.e i)
      rw [Fin.append_left] at h3a
      rw [h3a]
      have e2' : jmS y = ⟨a'₀ i, ha'₀ i⟩ + ⟨a''₀ i, ha''₀ i⟩ +
          ⟨(c i : Ω), hR' _ (hC12 (hcR i))⟩ * ⟨a'₀ i, ha'₀ i⟩ * ⟨a''₀ i, ha''₀ i⟩ :=
        Subtype.ext (by rw [coe_restrictEquiv_apply, hy, (hja i).2.2]; rfl)
      rw [e2', map_add, map_add, map_mul, map_mul, hPtK (c i) ⟨(c i : Ω), hR' _ (hC12 (hcR i))⟩ (hC12 (hcR i)) rfl,
        hPtb (Fin.castAdd N i) ⟨a'₀ i, ha'₀ i⟩ (by rw [Fin.append_left]),
        hPtb (Fin.natAdd N i) ⟨a''₀ i, ha''₀ i⟩ (by rw [Fin.append_right])]
      simp only [Fin.append_left, Fin.append_right, imageInField]
  have e1 : (j₁ : Ω →ₐ[k] Ω).comp π = Pt.comp j'S := by
    apply algHom_eq_of_isCentredPoint_of_agree hP1 hLH X.C₂ X.secondChart_isCenterOfFiniteType X.full hga H.S (coe_subalgebra_eq_localHenselization H) _ _ (isCentredPoint_comp_isometry hπpt j₁ hj₁i)
      (isCentredPoint_comp_of_norm_eq hPt j'S (fun f => (hiso f).1))
    · intro y hy
      have yK := mem_of_mem_centerRing X.C₂ hy
      show j₁ (π y) = Pt (j'S y)
      have e1' : π y = Y.Q (IntermediateField.inclusion le_sup_left ⟨(y : Ω), yK⟩) := hπ.2.1 _ y hy rfl
      have e2' : j'S y = ⟨y, hR' y hy⟩ := Subtype.ext ((hfix y yK).1)
      rw [e1', e2', hPtK ⟨y, yK⟩ _ hy rfl]
      exact hj₁K (imageInField Y ⟨y, yK⟩)
    · intro i y hy
      show j₁ (π y) = Pt (j'S y)
      rw [hπ.2.2 i y hy]
      have h1a := hj₁a (Fin.castAdd X.e i)
      rw [Fin.append_left] at h1a
      rw [h1a]
      have e2' : j'S y = ⟨a'₀ i, ha'₀ i⟩ := Subtype.ext (by rw [coe_restrictEquiv_apply, hy, (hja i).1])
      rw [e2', hPtb (Fin.castAdd N i) ⟨a'₀ i, ha'₀ i⟩ (by rw [Fin.append_left]), Fin.append_left]
  have e2 : ((j₂ : Ω →ₐ[k] Ω).comp π).comp incl = Pt.comp j''S := by
    apply algHom_eq_of_isCentredPoint_of_agree hP1 hLH C hCG X.full hga HC.S (coe_subalgebra_eq_localHenselization HC) _ _
      (isCentredPoint_comp_of_norm_eq (isCentredPoint_comp_isometry hπpt j₂ hj₂i) incl (fun f => rfl)) (isCentredPoint_comp_of_norm_eq hPt j''S (fun f => (hiso f).2.1))
    · intro y hy
      have yK := mem_of_mem_centerRing C hy
      show j₂ (π (incl y)) = Pt (j''S y)
      have e1' : π (incl y) = Y.Q (IntermediateField.inclusion le_sup_left ⟨(y : Ω), yK⟩) :=
        hπ.2.1 _ (incl y) (hCC hy) rfl
      have hgyS : (FF t).g y ∈ H.S := (hSmem _).2 (hgC y hy)
      have cf := toAlgEquiv_imageOnBase_eq_of_isPointOfImage Y hC H.S (coe_subalgebra_eq_localHenselization H) π hπ ⟨y, yK⟩ ⟨_, hgyS⟩ rfl
      have k2 := hj₂K (imageInField Y ⟨y, yK⟩)
      have ee := congrArg (fun φ => φ ⟨(FF t).g y, hgyS⟩) e1
      simp only [AlgHom.comp_apply] at ee
      rw [e1']
      refine (k2.trans ((hQ₁' _).trans ?_))
      change j₁ (Φ₁.g (imageOnBase Y ⟨y, yK⟩)) = _
      rw [cf]
      refine ee.trans ?_
      congr 1; apply Subtype.ext
      rw [coe_restrictEquiv_apply, coe_restrictEquiv_apply]; exact ((hj'' ⟨y, yK⟩).trans (hQ0 ⟨y, yK⟩).1).symm
    · intro i y hy
      show j₂ (π (incl y)) = Pt (j''S y)
      rw [hπ.2.2 i (incl y) hy]
      have h2a := hj₂a (Fin.castAdd X.e i)
      rw [Fin.append_left] at h2a
      rw [h2a]
      have e2' : j''S y = ⟨a''₀ i, ha''₀ i⟩ := Subtype.ext (by rw [coe_restrictEquiv_apply, hy, (hja i).2.1])
      rw [e2', hPtb (Fin.natAdd N i) ⟨a''₀ i, ha''₀ i⟩ (by rw [Fin.append_right]), Fin.append_right]
  refine ⟨H'.S, Pt, coe_subalgebra_eq_localHenselization H', hPt, hPtK, fun x hx => ?_⟩
  have hgx : (FF t).g x ∈ H.S := (hSmem _).2 (X.g_mem t x hx).1
  have hgxC : (FF t).g x ∈ HC.S := (hCmem _).2 (hgC1 x hx)
  have cf := toAlgEquiv_imageOnBase_eq_of_isPointOfImage Y hC H.S (coe_subalgebra_eq_localHenselization H) π hπ x ⟨_, hgx⟩ rfl
  refine ⟨j''S ⟨_, hgxC⟩, jmS ⟨_, hgx⟩, by rw [coe_restrictEquiv_apply, (hQ0 x).2.1], by rw [coe_restrictEquiv_apply, (hQ0 x).2.2], ?_, ?_⟩
  · rw [hQ₂']
    change j₂ (Φ₁.g (imageOnBase Y x)) = _
    rw [cf]
    exact congrArg (fun φ => φ ⟨(FF t).g x, hgxC⟩) e2
  · rw [hQ₃']
    change j₃ (Φ₁.g (imageOnBase Y x)) = _
    rw [cf]
    exact congrArg (fun φ => φ ⟨(FF t).g x, hgx⟩) e3

end
end Desingularization.LogResolution.PushedBall.PushedFamilies.GroupLaw

end MatchingCenteredPoint

section ContractionBound

open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies.GroupLaw
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation Desingularization.LogResolution.AdditiveWords.GaussTupleAppend

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem norm_imageOnBase_monomial (Y : PushedValuation X) (hY : PushedHasSmallerCorank Y) (e : Ω) (he : e ∈ X.C₂.R) (he1 : normValuation Ω e = 1)
    (β : Fin X.C₂.r → ℤ) (f : K) (hf : (f : Ω) = e * ∏ j, X.C₂.x j ^ β j) : ‖imageOnBase Y f‖ = ‖(f : Ω)‖ := by
  have heK : e ∈ K := mem_of_mem_centerRing X.C₂ he
  have hxK : ∀ l, X.C₂.x l ∈ K := fun l => mem_of_mem_centerRing X.C₂ (X.C₂.x_mem l).1
  have hfe : f = ⟨e, heK⟩ * ∏ l, (⟨X.C₂.x l, hxK l⟩ : K) ^ β l :=
    Subtype.ext (by rw [hf]; push_cast; rfl)
  have hQe : ‖imageOnBase Y ⟨e, heK⟩‖ = 1 := by
    have h1 : ‖e‖ = 1 := norm_eq_one_of_normValuation_eq_one he1
    have := (norm_imageOnBase_of_mem_thirdChart Y hY ⟨e, heK⟩ (secondChart_centerRing_le_thirdChart X he)).2.2
    rw [← h1]; exact norm_eq_of_norm_sub_lt (by rw [h1]; exact this)
  have hQx : ∀ l, ‖imageOnBase Y ⟨X.C₂.x l, hxK l⟩‖ = ‖X.C₂.x l‖ := fun l => norm_imageOnBase_monomialCoords Y hY l _ rfl
  rw [hfe, map_mul, map_prod, norm_mul, norm_prod, hQe, one_mul]
  simp only [map_zpow₀, norm_zpow, hQx]
  rw [show ((⟨e, heK⟩ * ∏ l, (⟨X.C₂.x l, hxK l⟩ : K) ^ β l : K) : Ω)
      = e * ∏ l, X.C₂.x l ^ β l by push_cast; rfl]
  rw [norm_mul, norm_eq_one_of_normValuation_eq_one he1, one_mul, norm_prod]
  simp only [norm_zpow]

theorem logNormalizer_mem_centerRing_and_ne_zero (C : ValuationChart (normValuation Ω) K) (i : C.CoordinateIndex) : C.logNormalizer i ∈ C.R ∧ C.logNormalizer i ≠ 0 := by
  rcases i with i | i
  · exact ⟨(C.x_mem i).1, C.monomialCoords_ne_zero i⟩
  · exact ⟨by simp [ValuationChart.logNormalizer], by simp [ValuationChart.logNormalizer]⟩

theorem coords_mem_centerRing (C : ValuationChart (normValuation Ω) K) (i : C.CoordinateIndex) : C.coords i ∈ C.R := by
  rcases i with i | i | i
  · exact (C.x_mem i).1
  · exact (C.y_mem i).1
  · exact C.W_mem i

theorem norm_isCentredPoint_apply_le_contractionBound_mul [Desingularization.LogResolution.IsPerfectPrimeField k] (Y : PushedValuation X) (hY : PushedHasSmallerCorank Y) {M : ℕ} {b : Fin M → Ω} (S' : Subalgebra k Ω) (Pt : S' →ₐ[k] Ω)
    (hS' : (S' : Set Ω) = localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin X.C₂ b)) (hPt : IsCentredPoint S' ![] Pt)
    (hPtK : ∀ (f : K) (f' : S'), (f : Ω) ∈ X.C₂.R → (f' : Ω) = f → Pt f' = imageOnBase Y f)
    (ϖ : Ω) (hϖ : X.C₂.IsMonomial ϖ) (hϖθ : ‖ϖ‖₊ ≤ X.θ) (i : X.C₁.CoordinateIndex) (ν : K) (hν : (ν : Ω) = X.C₁.logNormalizer i) (D : S')
    (hD : (D : Ω) / (ϖ * X.C₁.logNormalizer i) ∈ localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin X.C₂ b)) :
    ‖Pt D‖ ≤ X.θ * ‖imageOnBase Y ν‖ := by
  obtain ⟨e, he, he1, α, hα⟩ := hϖ
  have hC12 : X.C₁.R ≤ X.C₂.R := (X.h₂ true).le.1.1
  have hx0 : ∀ j, X.C₂.x j ≠ 0 := X.C₂.monomialCoords_ne_zero
  have he0 : e ≠ 0 := by rintro rfl; simp at he1
  have hϖ0 : ϖ ≠ 0 := by
    rw [hα]; exact mul_ne_zero he0 (Finset.prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ (hx0 j))
  obtain ⟨hνR, hν0⟩ := logNormalizer_mem_centerRing_and_ne_zero X.C₁ i
  set q : Ω := ∏ j, X.C₂.x j ^ (-α j).toNat with hqdef
  have hq : q ∈ X.C₂.R := prod_mem fun j _ => pow_mem (X.C₂.x_mem j).1 _
  have hq0 : q ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (hx0 j)
  have hϖq : ϖ * q = e * ∏ j, X.C₂.x j ^ (α j).toNat := by
    rw [hα, hqdef, mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (hx0 j)]
    congr 1
    have := Int.toNat_sub_toNat_neg (α j)
    omega
  have hϖqR : ϖ * q ∈ X.C₂.R := by
    rw [hϖq]; exact mul_mem he (prod_mem fun j _ => pow_mem (X.C₂.x_mem j).1 _)
  have hR' : ∀ z ∈ X.C₂.R, z ∈ S' := fun z hz => by
    rw [← SetLike.mem_coe, hS']; exact mem_localHenselization_of_mem_centerSubalgebraAdjoin X (mem_centerSubalgebraAdjoin_of_mem_centerRing X.C₂ b hz)
  have hh : (D : Ω) / (ϖ * X.C₁.logNormalizer i) ∈ S' := by rw [← SetLike.mem_coe, hS']; exact hD
  have eq : D * ⟨q, hR' q hq⟩ = ⟨_, hh⟩ * ⟨ϖ * q, hR' _ hϖqR⟩ * ⟨X.C₁.logNormalizer i, hR' _ (hC12 hνR)⟩ :=
    Subtype.ext (by
      simp only [Subalgebra.coe_mul]
      field_simp)
  have eqn := congrArg (fun z => ‖Pt z‖) eq
  simp only [map_mul, norm_mul] at eqn
  have hqK : q ∈ K := mem_of_mem_centerRing X.C₂ hq
  have hϖK : ϖ ∈ K := by
    have : ϖ = (ϖ * q) / q := by field_simp
    rw [this]; exact K.div_mem (mem_of_mem_centerRing X.C₂ hϖqR) hqK
  have p1 : Pt ⟨q, hR' q hq⟩ = imageOnBase Y ⟨q, hqK⟩ := hPtK ⟨q, hqK⟩ _ hq rfl
  have p2 : Pt ⟨ϖ * q, hR' _ hϖqR⟩ = imageOnBase Y ⟨ϖ, hϖK⟩ * imageOnBase Y ⟨q, hqK⟩ := by
    rw [← map_mul]; exact hPtK (⟨ϖ, hϖK⟩ * ⟨q, hqK⟩) ⟨ϖ * q, hR' _ hϖqR⟩ hϖqR rfl
  have p3 : Pt ⟨X.C₁.logNormalizer i, hR' _ (hC12 hνR)⟩ = imageOnBase Y ν := hPtK ν _ (hν ▸ hC12 hνR) hν.symm
  have nq : ‖imageOnBase Y ⟨q, hqK⟩‖ = ‖q‖ :=
    norm_imageOnBase_monomial Y hY 1 X.C₂.R.one_mem (by simp) (fun j => ((-α j).toNat : ℤ)) _ (by
      show q = 1 * ∏ j, X.C₂.x j ^ (((-α j).toNat : ℕ) : ℤ)
      rw [one_mul, hqdef]; simp only [zpow_natCast])
  have nϖ : ‖imageOnBase Y ⟨ϖ, hϖK⟩‖ = ‖ϖ‖ := norm_imageOnBase_monomial Y hY e he he1 α _ hα
  rw [p1, p2, p3, norm_mul, nq, nϖ] at eqn
  have hqn : 0 < ‖q‖ := norm_pos_iff.2 hq0
  have key : ‖Pt D‖ = ‖Pt ⟨_, hh⟩‖ * ‖ϖ‖ * ‖imageOnBase Y ν‖ := by
    have := eqn
    field_simp at this ⊢
    nlinarith [this]
  rw [key]
  have h1 : ‖Pt ⟨_, hh⟩‖ ≤ 1 := (hPt.1 _).1
  have h2 : ‖ϖ‖ ≤ X.θ := by exact_mod_cast hϖθ
  calc ‖Pt ⟨_, hh⟩‖ * ‖ϖ‖ * ‖imageOnBase Y ν‖ ≤ 1 * X.θ * ‖imageOnBase Y ν‖ := by gcongr
    _ = X.θ * ‖imageOnBase Y ν‖ := by ring

end
end Desingularization.LogResolution.PushedBall.PushedFamilies.GroupLaw

end ContractionBound

end ContractionBound

open Set MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies.GroupLaw
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation Desingularization.LogResolution.AdditiveWords.GaussTupleAppend

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem adjoinTuple_empty_le (K : IntermediateField k Ω) (u : Ω) : adjoinTuple (adjoinTuple K ![u]) (![] : Fin 0 → Ω) ≤ adjoinTuple K ![u] := by
  intro x hx
  have h : IntermediateField.adjoin k (Set.range (![] : Fin 0 → Ω)) = ⊥ := by
    rw [Set.range_eq_empty, IntermediateField.adjoin_empty]
  have : adjoinTuple (adjoinTuple K ![u]) (![] : Fin 0 → Ω) = adjoinTuple K ![u] := by
    show adjoinTuple K ![u] ⊔ IntermediateField.adjoin k (Set.range (![] : Fin 0 → Ω)) = _
    rw [h, sup_bot_eq]
  rw [this] at hx
  exact hx

noncomputable def imageOnEmptyAdjoin (Y : PushedValuation X) : adjoinTuple (adjoinTuple K ![Y.u]) (![] : Fin 0 → Ω) →ₐ[k] Ω :=
  Y.Q.comp (IntermediateField.inclusion (adjoinTuple_empty_le K Y.u))

theorem imageOnEmptyAdjoin_apply (Y : PushedValuation X) (f' : adjoinTuple (adjoinTuple K ![Y.u]) (![] : Fin 0 → Ω)) :
    imageOnEmptyAdjoin Y f' = Y.Q (IntermediateField.inclusion (adjoinTuple_empty_le K Y.u) f') := rfl

theorem imageOnEmptyAdjoin_eq_embedding (Y : PushedValuation X) : ∀ (f : adjoinTuple K ![Y.u]) (f' : adjoinTuple (adjoinTuple K ![Y.u]) (![] : Fin 0 → Ω)),
    (f : Ω) = f' → imageOnEmptyAdjoin Y f' = Y.Q f := by
  intro f f' e
  rw [imageOnEmptyAdjoin_apply]
  congr 1
  apply Subtype.ext
  rw [IntermediateField.coe_inclusion]
  exact e.symm

theorem fieldRange_imageOnEmptyAdjoin (Y : PushedValuation X) : (imageOnEmptyAdjoin Y).fieldRange = Y.Q.fieldRange := by
  ext z
  simp only [AlgHom.mem_fieldRange]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨y, rfl⟩
    exact ⟨⟨y, (le_sup_left : adjoinTuple K ![Y.u] ≤ _) y.2⟩, imageOnEmptyAdjoin_eq_embedding Y y _ rfl⟩

theorem movedGround_imageOnEmptyAdjoin (Y : PushedValuation X) : movedGround κg (imageOnEmptyAdjoin Y) = Y.pushedGround :=
  movedGround_congr (fun c hc => (le_sup_left : K ≤ _) (X.mem_of_mem_ground c hc))
    (fun c hc => (le_sup_left : adjoinTuple K ![Y.u] ≤ _) ((le_sup_left : K ≤ _) (X.mem_of_mem_ground c hc)))
    fun f f' _ e => imageOnEmptyAdjoin_eq_embedding Y f f' e

theorem isGaussTuple_empty {L : IntermediateField k Ω} (φ : L →ₐ[k] Ω) (r : Fin 0 → ℝ≥0) :
    IsGaussTuple (normValuation Ω) φ (![] : Fin 0 → Ω) r := by
  refine ⟨fun i => Fin.elim0 i, fun p d => ?_⟩
  have hd : d = 0 := Subsingleton.elim _ _
  subst hd
  conv_rhs => rw [MvPolynomial.eq_C_of_isEmpty p]
  simp

theorem norm_gaussVariable_le_one (Y : PushedValuation X) : ‖Y.u‖ ≤ 1 := by
  have h := Y.gauss.1 (Fin.castAdd (X.e + X.e) 0)
  rw [Fin.append_left, Fin.append_left] at h
  simp only [Matrix.cons_val_zero] at h
  have : ‖Y.u‖₊ = Y.ru := h
  have h2 : ‖Y.u‖₊ ≤ 1 := by rw [this]; exact Y.ru_lt.le
  exact_mod_cast h2

theorem isAffineModel_map_imageOnEmptyAdjoin (hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1) (Y : PushedValuation X) (hY : PushedHasSmallerCorank Y)
    (A₁ : Subalgebra k Ω) (hA₁ : IsAffineModel κg (normValuation Ω) K A₁) (hA₁R : (X.C₁.R : Set Ω) = centerLocalization (normValuation Ω) A₁) :
    IsAffineModel Y.pushedGround (normValuation Ω) (imageOnEmptyAdjoin Y).fieldRange (((A₁ ⊔ Algebra.adjoin k (insert Y.u (Set.range (![] : Fin 0 → Ω)))).comap
      (adjoinTuple (adjoinTuple K ![Y.u]) (![] : Fin 0 → Ω)).val).map (imageOnEmptyAdjoin Y)) := by
  have hins : insert Y.u (Set.range (![] : Fin 0 → Ω)) = (({Y.u} : Finset Ω) : Set Ω) := by simp
  rw [hins]
  have hu1 : ∀ z ∈ ({Y.u} : Finset Ω), normValuation Ω z ≤ 1 := fun z hz => by
    rw [Finset.mem_singleton] at hz
    subst hz
    change ‖Y.u‖₊ ≤ 1
    exact_mod_cast norm_gaussVariable_le_one Y
  have hB₀ := hA₁.sup_adjoin hw {Y.u} hu1
  have hLeq : adjoinTuple (adjoinTuple K ![Y.u]) (![] : Fin 0 → Ω) = K ⊔ IntermediateField.adjoin k (({Y.u} : Finset Ω) : Set Ω) := by
    apply le_antisymm
    · refine sup_le (sup_le le_sup_left ?_) ?_
      · rw [IntermediateField.adjoin_le_iff]
        rintro _ ⟨i, rfl⟩
        fin_cases i
        exact (le_sup_right : IntermediateField.adjoin k _ ≤ _) (IntermediateField.subset_adjoin k _ (by simp))
      · rw [IntermediateField.adjoin_le_iff]
        rintro x ⟨i, -⟩
        exact Fin.elim0 i
    · refine sup_le (le_sup_left.trans le_sup_left) ?_
      rw [IntermediateField.adjoin_le_iff]
      intro x hx
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx
      subst hx
      exact (le_sup_left : adjoinTuple K ![Y.u] ≤ _) ((le_sup_right : IntermediateField.adjoin k _ ≤ adjoinTuple K ![Y.u])
        (IntermediateField.subset_adjoin k _ ⟨0, rfl⟩))
  rw [← hLeq] at hB₀
  set L₀ := adjoinTuple (adjoinTuple K ![Y.u]) (![] : Fin 0 → Ω) with hL₀
  set B₀ := A₁ ⊔ Algebra.adjoin k (({Y.u} : Finset Ω) : Set Ω) with hB₀def
  have hBL : ∀ x ∈ B₀, x ∈ L₀ := fun x hx => (hB₀.2.2 x).2 ⟨x, hx, 1, one_mem _, by simp⟩
  let T : Subalgebra k Ω :=
    { carrier := {x | ∃ h : x ∈ L₀, ‖imageOnEmptyAdjoin Y ⟨x, h⟩‖ ≤ 1}
      mul_mem' := by
        rintro x y ⟨hx, nx⟩ ⟨hy, ny⟩
        refine ⟨L₀.mul_mem hx hy, ?_⟩
        show ‖imageOnEmptyAdjoin Y (⟨x, hx⟩ * ⟨y, hy⟩)‖ ≤ 1
        rw [map_mul, norm_mul]
        exact mul_le_one₀ nx (norm_nonneg _) ny
      add_mem' := by
        rintro x y ⟨hx, nx⟩ ⟨hy, ny⟩
        refine ⟨L₀.add_mem hx hy, ?_⟩
        show ‖imageOnEmptyAdjoin Y (⟨x, hx⟩ + ⟨y, hy⟩)‖ ≤ 1
        rw [map_add]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le nx ny)
      algebraMap_mem' := fun c => by
        refine ⟨L₀.algebraMap_mem c, ?_⟩
        show ‖imageOnEmptyAdjoin Y (algebraMap k L₀ c)‖ ≤ 1
        rw [AlgHom.commutes]
        by_cases hc : c = 0
        · simp [hc]
        · exact (norm_eq_one_of_normValuation_eq_one (hw c hc)).le }
  have hBT : B₀ ≤ T := by
    refine sup_le (fun x hx => ?_) (Algebra.adjoin_le ?_)
    · have hxR : x ∈ X.C₁.R := by
        rw [← SetLike.mem_coe, hA₁R]
        exact ⟨x, hx, 1, one_mem _, by simp, by simp⟩
      have hxK : x ∈ K := mem_of_mem_centerRing X.C₁ hxR
      refine ⟨hBL x ((le_sup_left : A₁ ≤ B₀) hx), ?_⟩
      rw [imageOnEmptyAdjoin_eq_embedding Y (IntermediateField.inclusion le_sup_left ⟨x, hxK⟩) _ rfl]
      exact (hY.1 _ (MonomialElements.firstChart_centerRing_le_thirdChart X hxR)).1
    · intro x hx
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx
      subst hx
      have hu : Y.u ∈ adjoinTuple K ![Y.u] := (le_sup_right : IntermediateField.adjoin k _ ≤ adjoinTuple K ![Y.u])
        (IntermediateField.subset_adjoin k _ ⟨0, rfl⟩)
      refine ⟨(le_sup_left : adjoinTuple K ![Y.u] ≤ L₀) hu, ?_⟩
      rw [imageOnEmptyAdjoin_eq_embedding Y ⟨Y.u, hu⟩ _ rfl, Y.Q_u ⟨Y.u, hu⟩ rfl]
      exact norm_gaussVariable_le_one Y
  rw [← movedGround_imageOnEmptyAdjoin Y]
  exact isAffineModel_map (imageOnEmptyAdjoin Y) hB₀ fun f hf => (hBT hf).2

end
end Desingularization.LogResolution.PushedBall.PushedFamilies.GroupLaw
