module

public import Desingularization.LogResolution.StableChartRefinement.ChartPointTowerOfDenseValueGroup
public import Desingularization.LogResolution.StableChartRefinement.MonomialDenominatorCharts
public import Desingularization.LogResolution.StableChartRefinement.IsometricGaussPoints
public import Desingularization.LogResolution.StableChartRefinement.DominatedChartInclusions
public import Desingularization.LogResolution.StableChartRefinement.TowerDatumPropositions

@[expose] public section

section AffineAdaptedTowerDatum

open MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.ChartPointTower
namespace AdaptedTowerDatum
open Desingularization.LogResolution.PushedBall.PointExtension Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall.DominatingCharts

theorem le_of_forall_le_succ {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0} {𝒜 : ChartAtlas k K v}
    {j : ℕ → 𝒜.ι} (hj : ∀ l, 𝒜.le (j l) (j (l+1))) {l l' : ℕ} (h : l ≤ l') : 𝒜.le (j l) (j l') := by
  induction l', h using Nat.le_induction with
  | base => exact 𝒜.le_refl _
  | succ l' _ ih => exact 𝒜.le_trans _ _ _ ih (hj l')

theorem existsTowerDatumAdaptedToAffine : ExistsTowerDatumAdaptedToAffine.{u} := by
  classical
  intro k Ω _ _ κg _ _ p _ _ _ _ _ hB hHenselProductCharts hDV K hV hE hF hPC N a hG n FF nA ℓA hℓ e Θ Θi TH Lt S A hA S₁ hS₁ θ₀ hθ₀
  have hw : Henselization.IsTrivialOn k Ω (normValuation Ω) := normValuation_algebraMap_eq_one hB
  have hK : IsSmallFiniteTypeOverGround κg K := hV.1
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hq : 0 < p ^ TH.D := pos_of_ne_zero (pow_ne_zero _ (by omega))
  obtain ⟨hEx, hLo, θW, hθW, z₀, hz₀, hN⟩ := wordsHoldForAll k Ω κg p hB K hV N a hG n FF nA ℓA hℓ e Θ Θi TH Lt
  obtain ⟨C₁, hDen, hSees, hEps⟩ := exists_valuationChart_hasMonomialDenominators hw hE hF hA S₁ hS₁ (max_lt hθ₀ hθW)
  obtain ⟨θ', hθ'1, hθ'2⟩ := exists_between hEps
  haveI : Fact (C₁.IsCenterOfFiniteType κg) := ⟨isCenterOfFiniteType_of_hasMonomialDenominators hA hDen⟩
  have hLarge : HasIsometricGaussPoints k (adjoinValuation K a) Ω := LeadingTermTrivialLetterExtends.hasIsometricGaussPoints_of_isLargeHahnField hB (adjoinTuple K a) (hK.2.adjoinTuple a)
  have hdense : ∀ x y : ℝ≥0, x < y → y ≤ 1 → ∃ r : adjoinTuple K a, x < adjoinValuation K a r ∧ adjoinValuation K a r < y := by
    intro x y hxy hy
    obtain ⟨r, hr, h1, h2⟩ := hDV κg hB K hV hE hF hPC x y hxy hy
    exact ⟨⟨r, (le_sup_left : K ≤ adjoinTuple K a) hr⟩, h1, h2⟩
  obtain ⟨tt, htt⟩ : ∃ tt : Finset (adjoinTuple K a), ∀ i (f : adjoinTuple K a), (f : Ω) = Sum.elim C₁.y C₁.W i → f ∈ tt := by
    have hyW : ∀ i, Sum.elim C₁.y C₁.W i ∈ adjoinTuple K a := by
      rintro (i | i)
      · exact (le_sup_left : K ≤ adjoinTuple K a) (mem_of_mem_centerRing C₁ _ (C₁.y_mem i).1)
      · exact (le_sup_left : K ≤ adjoinTuple K a) (mem_of_mem_centerRing C₁ _ (C₁.W_mem i))
    exact ⟨Finset.univ.image fun i => (⟨Sum.elim C₁.y C₁.W i, hyW i⟩ : adjoinTuple K a),
      fun i f hf => Finset.mem_image.2 ⟨i, Finset.mem_univ _, Subtype.ext hf.symm⟩⟩
  obtain ⟨ψs, hψs0, hψs⟩ : ∃ ψs : Finset (adjoinTuple K a), (0 : adjoinTuple K a) ∉ ψs ∧ ∀ t l jj i,
      (TH.ψ t l jj).coeff i ≠ 0 → (⟨(TH.ψ t l jj).coeff i, (TH.ψ_mem t l jj i).1⟩ : adjoinTuple K a) ∈ ψs := by
    refine ⟨(Finset.univ.biUnion fun x : Fin n × Fin e × (Fin e ⊕ Fin e) =>
      (Finset.range (TH.D + 1)).image fun i =>
        (⟨(TH.ψ x.1 x.2.1 x.2.2).coeff i, (TH.ψ_mem x.1 x.2.1 x.2.2 i).1⟩ : adjoinTuple K a)).filter (· ≠ 0),
      by simp, fun t l jj i h0 => ?_⟩
    have hi : i ≤ TH.D := (Polynomial.le_natDegree_of_ne_zero h0).trans (TH.ψ_deg t l jj)
    refine Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨(t, l, jj), Finset.mem_univ _,
      Finset.mem_image.2 ⟨i, Finset.mem_range.2 (by omega), rfl⟩⟩, fun h => h0 ?_⟩
    exact congrArg (fun y : adjoinTuple K a => (y : Ω)) h
  obtain ⟨j, ρ, m, hj0, hρ, hj, hind, hΨ, hex, Lo', hLo', hnear⟩ :=
    wordRelations_liftToTower k (adjoinTuple K a) (adjoinValuation K a) Ω S.𝒜 (numLetters n nA) e (e + e) e 4 (wordSystem TH Lt hq hEx hLo θW hθW z₀ hz₀ hN)
      (fun c => by rw [S.groundField_eq]; exact letterOfIndex_groundField Lt c) hLarge hdense (S.index C₁) tt θ' (lt_of_le_of_lt (le_max_right _ _) hθ'1) 31 (fun _ _ => ψs)
      (by norm_num) (fun _ _ => hψs0)
  have hC1 : S.chart (j 0) = C₁ := by rw [hj0, S.chart_index]
  subst hC1
  have ψR : ∀ t l jj i, ∃ f : S.𝒜.R (j 5), ((f : adjoinTuple K a) : Ω) = (TH.ψ t l jj).coeff i := by
    intro t l jj i
    by_cases h0 : (TH.ψ t l jj).coeff i = 0
    · exact ⟨0, by simp [h0]⟩
    · have h1 : adjoinValuation K a ⟨(TH.ψ t l jj).coeff i, (TH.ψ_mem t l jj i).1⟩ ≤ 1 := by
        change ‖(TH.ψ t l jj).coeff i‖₊ ≤ 1
        exact_mod_cast (TH.ψ_mem t l jj i).2
      exact ⟨⟨_, (hΨ 4 (by norm_num) _ (hψs t l jj i h0)).1 h1⟩, rfl⟩
  obtain ⟨Ctop, htop, hg, hψg⟩ := exists_isDominatedBy_mem_localHenselization hw hHenselProductCharts hV hE hG TH (S.chart (j 0)) (S.chart (j 31)) (S.isCenterOfFiniteType_chart _) (S.isCenterOfFiniteType_chart _)
  have h5 : (S.chart (j 5)).IsDominatedBy Ctop :=
    ValuationChart.IsDominatedBy.trans ((S.chartIndex_le_iff_isDominatedBy _ _).1 (le_of_forall_le_succ hj (by norm_num : 5 ≤ 31))) htop
  refine ⟨
    { hB := hB
      hK := hK
      hG := hG
      hL := hLarge
      grA := fun l => by obtain ⟨t, j', h⟩ := hℓ l; exact h.2.2.2
      j := j
      ρ := ρ
      ρ_gt := hρ
      m := m
      hj := hj
      ind := hind
      ex := hex
      θ := θ'
      tt := tt
      tt_mem := htt
      Lo' := Lo'
      hLo := hLo'
      near := hnear
      ψR := ψR
      Ctop := Ctop
      top := htop
      g_mem := hg
      ψ_mem := fun t l jj i => ⟨?_, hψg t l jj i⟩ },
    hDen, hSees, lt_of_le_of_lt (le_max_left _ _) hθ'1, hθ'2⟩
  obtain ⟨f, hf⟩ := ψR t l jj i
  rw [← hf]
  exact centerSubalgebraAdjoin_mono h5 a (((S.chartRing_eq_centerSubalgebraAdjoin (j 5)).mem f).1 f.2)

end AdaptedTowerDatum

theorem existsTowerDatumAdaptedToAffine : ExistsTowerDatumAdaptedToAffine.{u} := Desingularization.LogResolution.PushedBall.ChartPointTower.AdaptedTowerDatum.existsTowerDatumAdaptedToAffine

end Desingularization.LogResolution.PushedBall.ChartPointTower

end AffineAdaptedTowerDatum

section PolynomialPullback

open MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.ChartPointTower
namespace LevelZeroAtlas
open Desingularization.LogResolution.PushedBall.PointExtension Desingularization.LogResolution.LocalMonomialization

section
variable {L L' : Type u} [Field L] [Field L'] {F : Type u} [NormedField F]

noncomputable def pullPolynomial {R : Subring L} {R' : Subring L'} (ι : R →+* R') {e e' : ℕ} (idx : Fin e' → Fin e)
    (r : R') : MvPolynomial (Fin e') R →+* MvPolynomial (Fin e) R' :=
  eval₂Hom (C.comp ι) fun i => C r * X (idx i)

theorem evalPoint_comp_pullPolynomial {R : Subring L} {R' : Subring L'} (ι : R →+* R') {e e' : ℕ} (idx : Fin e' → Fin e)
    (r : R') (π : R' →+* F) (t : Fin e → F) :
    (Desingularization.HenselianFunctions.evalPoint π t).comp (pullPolynomial ι idx r) = Desingularization.HenselianFunctions.evalPoint (π.comp ι) fun i => π r * t (idx i) := by
  apply MvPolynomial.ringHom_ext
  · intro x
    simp [pullPolynomial, Desingularization.HenselianFunctions.evalPoint]
  · intro i
    simp [pullPolynomial, Desingularization.HenselianFunctions.evalPoint]

theorem pullPolynomial_mem_maximalIdealMvPolynomial {R : Subring L} {R' : Subring L'} (ι : R →+* R') {e e' : ℕ} (idx : Fin e' → Fin e) (r : R')
    (v : Valuation L ℝ≥0) (v' : Valuation L' ℝ≥0) (hι : ∀ x : R, v (x : L) < 1 → v' (ι x : L') < 1) :
    ∀ x ∈ Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R e', pullPolynomial ι idx r x ∈ Desingularization.HenselianFunctions.maximalIdealMvPolynomial v' R' e := by
  intro x hx
  have hle : Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R e' ≤ (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v' R' e).comap (pullPolynomial ι idx r) := by
    rw [Desingularization.HenselianFunctions.maximalIdealMvPolynomial, Ideal.span_le]
    rintro _ ⟨y, hy, rfl⟩
    show pullPolynomial ι idx r (C y) ∈ Desingularization.HenselianFunctions.maximalIdealMvPolynomial v' R' e
    simp only [pullPolynomial, eval₂Hom_C, RingHom.comp_apply]
    exact Ideal.subset_span ⟨ι y, hι y hy, rfl⟩
  exact hle hx

end

section
variable {R : Type u} [CommRing R] [Nontrivial R] {F : Type u} [NormedField F]

theorem exists_common_factor_of_norm_le (π : R →+* F) {e : ℕ} (ν ν₀ : R) (s : Fin e → F)
    (hb : ∀ l, ‖π ν * s l‖ ≤ 1) (hb₀ : ∀ l, ‖π ν₀ * s l‖ ≤ 1)
    (hs₀ : ν₀ ≠ 0 → ‖π ν‖ ≤ ‖π ν₀‖ → ∃ r, r * ν₀ = ν) (hs : ν ≠ 0 → ‖π ν₀‖ ≤ ‖π ν‖ → ∃ r, r * ν = ν₀) :
    ∃ μ r₀ r₁ : R, μ ≠ 0 ∧ r₀ * μ = ν₀ ∧ r₁ * μ = ν ∧ ∃ t : Fin e → F, (∀ l, ‖t l‖ ≤ 1) ∧
      (∀ l, π r₀ * t l = π ν₀ * s l) ∧ ∀ l, π r₁ * t l = π ν * s l := by
  by_cases h0 : ν₀ = 0
  · by_cases h1 : ν = 0
    · refine ⟨1, 0, 0, one_ne_zero, by simp [h0], by simp [h1], 0, fun l => by simp,
        fun l => by simp [h0], fun l => by simp [h1]⟩
    · obtain ⟨r, hr⟩ := hs h1 (by simp [h0])
      refine ⟨ν, r, 1, h1, hr, one_mul _, fun l => π ν * s l, hb, fun l => ?_, fun l => by simp⟩
      rw [← hr, map_mul, mul_assoc]
  · by_cases hle : ‖π ν‖ ≤ ‖π ν₀‖
    · obtain ⟨r, hr⟩ := hs₀ h0 hle
      refine ⟨ν₀, 1, r, h0, one_mul _, hr, fun l => π ν₀ * s l, hb₀, fun l => by simp, fun l => ?_⟩
      rw [← hr, map_mul, mul_assoc]
    · have h1 : ν ≠ 0 := by
        rintro rfl
        simp at hle
      obtain ⟨r, hr⟩ := hs h1 (le_of_lt (not_le.1 hle))
      refine ⟨ν, r, 1, h1, hr, one_mul _, fun l => π ν * s l, hb, fun l => ?_, fun l => by simp⟩
      rw [← hr, map_mul, mul_assoc]

end

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {κg : Subfield Ω}

section
variable {L : IntermediateField k Ω}

theorem norm_apply_eq_one_of_nnnorm_eq_one {B : Subalgebra k Ω} {C : ValuationChart (normValuation Ω) L} (hB : C.R ≤ B) (π : B →ₐ[k] Ω)
    (hπ : ∀ f : B, ‖π f‖ ≤ 1) {e : Ω} (he : e ∈ C.R) (h1 : ‖e‖₊ = 1) : ‖π ⟨e, hB he⟩‖ = 1 := by
  have hi := C.inv_mem he h1
  have he0 : e ≠ 0 := by
    rintro rfl
    simp at h1
  have hm : (⟨e, hB he⟩ : B) * ⟨e⁻¹, hB hi⟩ = 1 := Subtype.ext (by simp [he0])
  have h := congrArg (fun z => ‖π z‖) hm
  simp only [map_mul, norm_mul, map_one, norm_one] at h
  have h2 := hπ ⟨e⁻¹, hB hi⟩
  have h3 := hπ ⟨e, hB he⟩
  nlinarith [norm_nonneg (π ⟨e, hB he⟩), norm_nonneg (π ⟨e⁻¹, hB hi⟩)]

theorem norm_apply_eq_of_isMonomial {B : Subalgebra k Ω} {C : ValuationChart (normValuation Ω) L} (hB : C.R ≤ B) (π : B →ₐ[k] Ω)
    (hπ : IsCentredPoint B C.x π) (f : B) (hf : C.IsMonomial (f : Ω)) : ‖π f‖ = ‖(f : Ω)‖ := by
  obtain ⟨e, he, he1, a, hfe⟩ := hf
  let xB : Fin C.r → B := fun i => ⟨C.x i, hB (C.x_mem i).1⟩
  let D : B := ∏ i, xB i ^ (-a i).toNat
  let Nn : B := ⟨e, hB he⟩ * ∏ i, xB i ^ (a i).toNat
  have hx : ∀ i, ‖π (xB i)‖ = ‖C.x i‖ := fun i => (hπ.2 i (xB i) rfl)
  have hDc : (D : Ω) = ∏ i, C.x i ^ (-a i).toNat := by simp [D, xB]
  have hNc : (Nn : Ω) = e * ∏ i, C.x i ^ (a i).toNat := by simp [Nn, xB]
  have he' : ‖e‖ = 1 := by
    rw [← coe_nnnorm, show ‖e‖₊ = 1 from he1]
    rfl
  have hFD : f * D = Nn := by
    apply Subtype.ext
    rw [Subalgebra.coe_mul, hDc, hNc, hfe, mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (C.monomialCoords_ne_zero i)]
    congr 1
    omega
  have hD : ‖π D‖ = ‖(D : Ω)‖ := by
    rw [hDc]
    simp only [D, map_prod, map_pow, norm_prod, norm_pow, hx]
  have hN : ‖π Nn‖ = ‖(Nn : Ω)‖ := by
    rw [hNc]
    simp only [Nn, map_mul, map_prod, map_pow, norm_mul, norm_prod, norm_pow, hx,
      norm_apply_eq_one_of_nnnorm_eq_one hB π (fun g => (hπ.1 g).1) he he1, he']
  have hD0 : ‖(D : Ω)‖ ≠ 0 := by
    rw [hDc, norm_prod]
    exact Finset.prod_ne_zero_iff.2 fun i _ => by
      rw [norm_pow]
      exact pow_ne_zero _ (norm_ne_zero_iff.2 (C.monomialCoords_ne_zero i))
  have h1 : ‖π f‖ * ‖(D : Ω)‖ = ‖(f : Ω)‖ * ‖(D : Ω)‖ := by
    calc ‖π f‖ * ‖(D : Ω)‖ = ‖π f‖ * ‖π D‖ := by rw [hD]
      _ = ‖π Nn‖ := by rw [← norm_mul, ← map_mul, hFD]
      _ = ‖(Nn : Ω)‖ := hN
      _ = ‖(f : Ω)‖ * ‖(D : Ω)‖ := by rw [← hFD, Subalgebra.coe_mul, norm_mul]
  exact mul_right_cancel₀ hD0 h1

end

theorem coe_mem_centerSubalgebraAdjoin (C : ValuationChart (normValuation Ω) K) (x : centerSubring C) : ((x : K) : Ω) ∈ centerSubalgebraSupAdjoin C a :=
  centerRing_le_centerSubalgebraAdjoin C (show ((x : K) : Ω) ∈ C.R from x.2)

def toAtlasRing (S : ProductChartAtlas κg K a) (C : ValuationChart (normValuation Ω) K) [Fact (C.IsCenterOfFiniteType κg)] : centerSubring C →+* S.𝒜.R (S.index C) where
  toFun x := ⟨⟨((x : K) : Ω), mem_adjoinTuple_of_mem_centerSubalgebraAdjoin C _ (coe_mem_centerSubalgebraAdjoin C x)⟩, ((S.chartRing_index_eq_centerSubalgebraAdjoin C).mem _).2 (coe_mem_centerSubalgebraAdjoin C x)⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem coe_toAtlasRing (S : ProductChartAtlas κg K a) (C : ValuationChart (normValuation Ω) K) [Fact (C.IsCenterOfFiniteType κg)] (x : centerSubring C) :
    (((toAtlasRing S C x : S.𝒜.R (S.index C)) : adjoinTuple K a) : Ω) = ((x : K) : Ω) := rfl

end LevelZeroAtlas
end Desingularization.LogResolution.PushedBall.ChartPointTower

end PolynomialPullback

section CenterSubringRestriction

section LevelZeroMaps

open MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.ChartPointTower
namespace LevelZeroAtlas
open Desingularization.LogResolution.PushedBall.PointExtension Desingularization.LogResolution.LocalMonomialization

variable {k Ω : Type u} [Field k] [NormedField Ω] {κg : Subfield Ω} [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → AutomorphismFamily κg K a}
  {nA : ℕ} {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {e : ℕ} {Θ Θi : ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e} {p : ℕ}

variable {S : ProductChartAtlas κg K a} {TH : ShiftLetterData k Ω p K a FF Θ Θi} {Lt : ExtendedLetters K a FF ℓA Θ Θi} (D : ChartTower S TH Lt)

noncomputable def levelZeroElement (c : Fin (numLetters n nA)) : S.𝒜.R (D.j 1) := Classical.choose (D.ind c 0 (by norm_num))

noncomputable def levelZeroMap (c : Fin (numLetters n nA)) :
    (MvPolynomial (Fin e) (S.𝒜.R (D.j 1)) →+* Ω) → (S.𝒜.R (D.j 0) →+* Ω) :=
  Classical.choose (Classical.choose_spec (D.ind c 0 (by norm_num)))

theorem isLetterExtension_levelZeroMap_and_action_eq (c : Fin (numLetters n nA)) : IsLetterExtension S.𝒜 (letters Lt c) (D.j 0) (D.j 1) (levelZeroElement D c) (levelZeroMap D c) ∧
    D.ρ * adjoinValuation K a (levelZeroElement D c : adjoinTuple K a) ≤ 1 ∧
    (∀ π ∈ S.𝒜.centredPoints Ω (D.j 1), ‖π (levelZeroElement D c)‖₊ = adjoinValuation K a (levelZeroElement D c : adjoinTuple K a)) ∧
    ∀ (h : S.𝒜.R (D.j 0) ≤ S.𝒜.R (D.j 1)) (h' : S.𝒜.R (D.j 0) ≤ S.𝒜.R (D.j 0)), ∀ π ∈ S.𝒜.centredPoints Ω (D.j 1),
      ∀ s : Fin e → Ω, (∀ i, ‖s i‖₊ ≤ D.ρ) →
      D.m c s (π.comp (Subring.inclusion h)) =
        (levelZeroMap D c (Desingularization.HenselianFunctions.evalPoint π fun i => π (levelZeroElement D c) * s i)).comp (Subring.inclusion h') :=
  Classical.choose_spec (Classical.choose_spec (D.ind c 0 (by norm_num)))

theorem exists_chart_ratio_mem_centerSubalgebraAdjoin (ν : K) : ∃ Cν : ValuationChart (normValuation Ω) K, D.Ctop.IsDominatedBy Cν ∧ ∀ C : ValuationChart (normValuation Ω) K, Cν.IsDominatedBy C →
    ∀ c : Fin (numLetters n nA),
      ((((levelZeroElement D c : adjoinTuple K a) : Ω) ≠ 0 → ‖(ν : Ω)‖ ≤ ‖((levelZeroElement D c : adjoinTuple K a) : Ω)‖ →
        (ν : Ω) / ((levelZeroElement D c : adjoinTuple K a) : Ω) ∈ centerSubalgebraSupAdjoin C a) ∧
      ((ν : Ω) ≠ 0 → ‖((levelZeroElement D c : adjoinTuple K a) : Ω)‖ ≤ ‖(ν : Ω)‖ →
        ((levelZeroElement D c : adjoinTuple K a) : Ω) / (ν : Ω) ∈ centerSubalgebraSupAdjoin C a)) := by
  classical
  set Ψ : Finset (adjoinTuple K a) := (Finset.univ.biUnion fun c : Fin (numLetters n nA) =>
    ({baseInclusion K a ν / (levelZeroElement D c : adjoinTuple K a), (levelZeroElement D c : adjoinTuple K a) / baseInclusion K a ν} : Finset (adjoinTuple K a))).filter (· ≠ 0)
    with hΨ
  haveI : Fact (D.Ctop.IsCenterOfFiniteType κg) := ⟨D.isCenterOfFiniteType_dominantChart⟩
  obtain ⟨j, hle, hj⟩ := S.𝒜.elu (S.index D.Ctop) Ψ (by simp [hΨ])
  refine ⟨S.chart j, ?_, ?_⟩
  · have := (S.chartIndex_le_iff_isDominatedBy _ _).1 hle; rwa [S.chart_index] at this
  intro C hC c
  haveI : Fact (C.IsCenterOfFiniteType κg) := ⟨S.gLE _ _ (S.isCenterOfFiniteType_chart j) hC⟩
  have hjC : S.𝒜.le j (S.index C) := S.le_of_isDominatedBy (by rw [S.chart_index]; exact hC)
  have key : ∀ x ∈ Ψ, ‖(x : Ω)‖₊ ≤ 1 → (x : Ω) ∈ centerSubalgebraSupAdjoin C a := fun x hx hv =>
    ((S.chartRing_index_eq_centerSubalgebraAdjoin C).mem x).1 (S.𝒜.le_R _ _ hjC ((hj x hx).1 hv))
  have hne : ∀ {x y : Ω}, x ≠ 0 → y ≠ 0 → x / y ≠ 0 := fun hx hy => div_ne_zero hx hy
  have hnorm : ∀ {x y : Ω}, y ≠ 0 → ‖x‖ ≤ ‖y‖ → ‖x / y‖₊ ≤ 1 := by
    intro x y hy hxy
    rw [nnnorm_div]
    refine div_le_one_of_le₀ ?_ (by positivity)
    rw [← NNReal.coe_le_coe, coe_nnnorm, coe_nnnorm]; exact hxy
  constructor
  · intro h0 hle'
    by_cases hν0 : (ν : Ω) = 0
    · rw [hν0, zero_div]; exact zero_mem _
    · have hx : baseInclusion K a ν / (levelZeroElement D c : adjoinTuple K a) ∈ Ψ := by
        refine Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨c, Finset.mem_univ _, Finset.mem_insert_self _ _⟩, ?_⟩
        intro h
        exact hne hν0 h0 (congrArg Subtype.val h)
      exact key _ hx (hnorm h0 hle')
  · intro hν0 hle'
    by_cases h0 : ((levelZeroElement D c : adjoinTuple K a) : Ω) = 0
    · rw [h0, zero_div]; exact zero_mem _
    · have hx : (levelZeroElement D c : adjoinTuple K a) / baseInclusion K a ν ∈ Ψ := by
        refine Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨c, Finset.mem_univ _,
          Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩, ?_⟩
        intro h
        exact hne h0 hν0 (congrArg Subtype.val h)
      exact key _ hx (hnorm hν0 hle')

end LevelZeroAtlas
end Desingularization.LogResolution.PushedBall.ChartPointTower

end LevelZeroMaps

section CenterSubringRestriction

open MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.ChartPointTower
namespace LevelZeroAtlas
open Desingularization.LogResolution.PushedBall.PointExtension Desingularization.LogResolution.LocalMonomialization

variable {k Ω : Type u} [Field k] [NormedField Ω] {κg : Subfield Ω} [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → AutomorphismFamily κg K a}
  {nA : ℕ} {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {e : ℕ} {Θ Θi : ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e} {p : ℕ}

variable [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω]
variable {S : ProductChartAtlas κg K a} {TH : ShiftLetterData k Ω p K a FF Θ Θi} {Lt : ExtendedLetters K a FF ℓA Θ Θi}

theorem isIsometricPoint_restrict_val : IsIsometricPoint (Desingularization.restrict (normValuation Ω) K) K.val := fun _ => rfl

theorem restrictToCenterSubring_action_eq_of_common_factor (D : ChartTower S TH Lt) (c : Fin (numLetters n nA)) {e' : ℕ} (idx : Fin e' → Fin e)
    (ℓ : ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e') (hℓ : ℓ.gr = groundComapSubfield κg K)
    (hag : ∀ s₀ : Fin e → Ω, (∀ l, ‖s₀ l‖ ≤ 1) → ∀ f : K,
      (letters Lt c).act (adjoinTuple K a).val s₀ (baseInclusion K a f) = ℓ.act K.val (fun i => s₀ (idx i)) f)
    {C : ValuationChart (normValuation Ω) K} [Fact (C.IsCenterOfFiniteType κg)] (hC : D.Ctop.IsDominatedBy C) (ν : centerSubring C)
    {T : (MvPolynomial (Fin e') (centerSubring C) →+* Ω) → (centerSubring D.baseChart →+* Ω)} (hT : IsHenselianLetterExtension ℓ D.baseChart C ν T)
    (h : centerSubalgebraSupAdjoin D.baseChart a ≤ centerSubalgebraSupAdjoin C a) (h₁ : D.baseChart.R ≤ centerSubalgebraSupAdjoin D.baseChart a) (h₂ : C.R ≤ centerSubalgebraSupAdjoin C a) (π : centerSubalgebraSupAdjoin C a →ₐ[k] Ω)
    (hπ : IsCentredPoint (centerSubalgebraSupAdjoin C a) C.x π) (s : Fin e → Ω) (hs : ∀ i, ‖s i‖₊ ≤ D.ρ)
    (hR1 : S.𝒜.R (D.j 1) ≤ S.𝒜.R (S.index C))
    (μ r₀ r₁ : S.𝒜.R (S.index C)) (hμ : ((μ : adjoinTuple K a)) ≠ 0)
    (e₀ : r₀ * μ = Subring.inclusion hR1 (levelZeroElement D c)) (e₁ : r₁ * μ = toAtlasRing S C ν)
    (t : Fin e → Ω) (ht : ∀ l, ‖t l‖ ≤ 1)
    (ht₀ : ∀ l, ringHomOfAlgHom (S.chartRing_index_eq_centerSubalgebraAdjoin C) π r₀ * t l = ringHomOfAlgHom (S.chartRing_index_eq_centerSubalgebraAdjoin C) π (Subring.inclusion hR1 (levelZeroElement D c)) * s l)
    (ht₁ : ∀ l, ringHomOfAlgHom (S.chartRing_index_eq_centerSubalgebraAdjoin C) π r₁ * t l = ringHomOfAlgHom (S.chartRing_index_eq_centerSubalgebraAdjoin C) π (toAtlasRing S C ν) * s l) :
    restrictToCenterSubring D.baseChart h₁ (algHomOfRingHomOrDefault D.hasSameElements_base (D.m c s (ringHomOfAlgHom D.hasSameElements_base (π.comp (Subalgebra.inclusion h))))
      (π.comp (Subalgebra.inclusion h))) = T (Desingularization.HenselianFunctions.evalPoint (restrictToCenterSubring C h₂ π) fun i => restrictToCenterSubring C h₂ π ν * s (idx i)) := by
  have hπC : ringHomOfAlgHom (S.chartRing_index_eq_centerSubalgebraAdjoin C) π ∈ S.𝒜.centredPoints Ω (S.index C) :=
    (S.mem_points_iff_isPoint_of_range_eq _ (S.chartRing_index_eq_centerSubalgebraAdjoin C) C.x (S.mem_coordSet_index_iff C) π).2 hπ
  have hC1 : S.𝒜.le (D.j 1) (S.index C) := D.chartIndex_le_index_of_isDominatedBy hC (by norm_num)
  set π₁ := (ringHomOfAlgHom (S.chartRing_index_eq_centerSubalgebraAdjoin C) π).comp (Subring.inclusion hR1) with hπ₁def
  have hπ₁ : π₁ ∈ S.𝒜.centredPoints Ω (D.j 1) := comp_inclusion_mem_centredPoints S.𝒜 hC1 hπC
  have h01 : S.𝒜.R (D.j 0) ≤ S.𝒜.R (D.j 1) := S.𝒜.le_R _ _ (D.hj 0)
  have hR0 : S.𝒜.R (D.j 0) ≤ S.𝒜.R (S.index C) := S.𝒜.le_R _ _ (D.chartIndex_le_index_of_isDominatedBy hC (Nat.zero_le 31))
  have eQ : ringHomOfAlgHom D.hasSameElements_base (π.comp (Subalgebra.inclusion h)) = π₁.comp (Subring.inclusion h01) := by
    rw [ringHomOfAlgHom_comp_inclusion D.hasSameElements_base (S.chartRing_index_eq_centerSubalgebraAdjoin C) h hR0, hπ₁def, ringHom_comp_inclusion_comp_inclusion]
  obtain ⟨hT₀, hρν, hπν, hm⟩ := isLetterExtension_levelZeroMap_and_action_eq D c
  have hm' := hm h01 le_rfl π₁ hπ₁ s hs
  have hb : ∀ l, ‖π₁ (levelZeroElement D c) * s l‖ ≤ 1 := fun l => D.norm_mul_le_one (hπν π₁ hπ₁) hρν (hs l)
  have hlev : D.m c s (ringHomOfAlgHom D.hasSameElements_base (π.comp (Subalgebra.inclusion h))) ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j 0) := by
    rw [eQ, hm']; exact ⟨le_rfl, _, hT₀.2.1 π₁ hπ₁ _ hb, rfl⟩
  have hM := ringHomOfAlgHom_algHomOfRingHomWithDefault D.hasSameElements_base (D.compatible_of_mem_level hlev) (π.comp (Subalgebra.inclusion h))
  refine RingHom.ext fun f => ?_
  set g : S.𝒜.R (D.j 0) := D.hasSameElements_base.ringEquiv.symm ⟨((f : K) : Ω), h₁ f.2⟩ with hg
  have hL : restrictToCenterSubring D.baseChart h₁ (algHomOfRingHomOrDefault D.hasSameElements_base (D.m c s (ringHomOfAlgHom D.hasSameElements_base (π.comp (Subalgebra.inclusion h))))
      (π.comp (Subalgebra.inclusion h))) f = D.m c s (ringHomOfAlgHom D.hasSameElements_base (π.comp (Subalgebra.inclusion h))) g := by
    have h2 := congrArg (fun φ => φ g) hM
    simp only [hg, ringHomOfAlgHom_apply, RingEquiv.apply_symm_apply] at h2
    exact h2
  rw [hL, eQ, hm']
  obtain ⟨⟨τ, hτ1, -, hτ3, -⟩, -, hact⟩ := hT₀
  obtain ⟨cc, hc⟩ := hτ3 g
  have hF₀ := isPresentedFunctionWithResidue_comp (pullPolynomial (Subring.inclusion hR1) id r₀)
    (pullPolynomial_mem_maximalIdealMvPolynomial _ _ _ (adjoinValuation K a) (adjoinValuation K a) (fun x hx => hx))
    (isGround_groundPolynomial_of_map S.𝒜 (S.index C) _ (by
      rintro _ ⟨r, hr, rfl⟩; exact ⟨Subring.inclusion hR1 r, hr, by simp [pullPolynomial]⟩)) (hτ1 g (MvPolynomial.C cc) hc.symm)
  have hF₁ := isPresentedFunctionWithResidue_comp (pullPolynomial (toAtlasRing S C) idx r₁)
    (pullPolynomial_mem_maximalIdealMvPolynomial _ _ _ (Desingularization.restrict (normValuation Ω) K) (adjoinValuation K a) (fun x hx => hx))
    (isGround_groundPolynomial_of_map S.𝒜 (S.index C) _ (by
      rintro _ ⟨r, hr, rfl⟩
      have hr' : (r : K) ∈ ℓ.gr := hr
      rw [hℓ] at hr'
      exact ⟨toAtlasRing S C r, (S.gr_iff _).2 hr', by simp [pullPolynomial]⟩))
    (hT.hf f ⟨(f : K), hT.le.centerRing_le (show ((f : K) : Ω) ∈ D.baseChart.R from f.2)⟩ rfl)
  obtain ⟨-, hL2⟩ := D.hL
  obtain ⟨s₀, hs₀⟩ := hL2 (adjoinTuple K a).val isIsometricPoint_val e
  have hid := eq_of_eq_at_isGaussPoint S.𝒜 (S.index C) μ hμ isIsometricPoint_val hs₀ hF₀ hF₁ ?_ (Desingularization.HenselianFunctions.evalPoint (ringHomOfAlgHom (S.chartRing_index_eq_centerSubalgebraAdjoin C) π) t)
    (isAdmissible_evalPoint_of_mem_centredPoints S.𝒜 hπC t ht)
  · have e1 : (fun i => ringHomOfAlgHom (S.chartRing_index_eq_centerSubalgebraAdjoin C) π r₀ * t (id i)) = fun i => π₁ (levelZeroElement D c) * s i := funext fun i => ht₀ i
    have e2 : (fun i => ringHomOfAlgHom (S.chartRing_index_eq_centerSubalgebraAdjoin C) π r₁ * t (idx i)) = fun i => restrictToCenterSubring C h₂ π ν * s (idx i) :=
      funext fun i => ht₁ (idx i)
    have e3 : (ringHomOfAlgHom (S.chartRing_index_eq_centerSubalgebraAdjoin C) π).comp (toAtlasRing S C) = restrictToCenterSubring C h₂ π := RingHom.ext fun x => rfl
    simp only [evalPoint_comp_pullPolynomial] at hid
    rw [e1, e2, e3] at hid
    exact hid
  · simp only [evalPoint_comp_pullPolynomial]
    have e4 : (restrictPoint (adjoinTuple K a).val (S.𝒜.R (S.index C))).comp (Subring.inclusion hR1) =
        restrictPoint (adjoinTuple K a).val (S.𝒜.R (D.j 1)) := RingHom.ext fun x => rfl
    have e5 : (restrictPoint (adjoinTuple K a).val (S.𝒜.R (S.index C))).comp (toAtlasRing S C) = restrictPoint K.val (centerSubring C) :=
      RingHom.ext fun x => rfl
    have e6 : (fun i => restrictPoint (adjoinTuple K a).val (S.𝒜.R (S.index C)) r₀ * ((adjoinTuple K a).val (μ : adjoinTuple K a) * s₀ (id i))) =
        fun i => (adjoinTuple K a).val (levelZeroElement D c : adjoinTuple K a) * s₀ i := by
      funext i
      rw [← mul_assoc]
      have : (adjoinTuple K a).val (r₀ : adjoinTuple K a) * (adjoinTuple K a).val (μ : adjoinTuple K a) = (adjoinTuple K a).val (levelZeroElement D c : adjoinTuple K a) := by
        rw [← map_mul]; congr 1; exact congrArg Subtype.val e₀
      exact congrArg (· * s₀ i) this
    have e7 : (fun i => restrictPoint (adjoinTuple K a).val (S.𝒜.R (S.index C)) r₁ * ((adjoinTuple K a).val (μ : adjoinTuple K a) * s₀ (idx i))) =
        fun i => K.val (ν : K) * s₀ (idx i) := by
      funext i
      rw [← mul_assoc]
      have : (adjoinTuple K a).val (r₁ : adjoinTuple K a) * (adjoinTuple K a).val (μ : adjoinTuple K a) = K.val (ν : K) := by
        rw [← map_mul]; exact congrArg (fun z : S.𝒜.R (S.index C) => ((z : adjoinTuple K a) : Ω)) e₁
      exact congrArg (· * s₀ (idx i)) this
    rw [e4, e5, e6, e7, hact (adjoinTuple K a).val s₀ isIsometricPoint_val hs₀.1]
    have h3 := hT.act K.val (fun i => s₀ (idx i)) isIsometricPoint_restrict_val (fun l => hs₀.1 (idx l))
    rw [h3]
    exact hag s₀ hs₀.1 (f : K)
end LevelZeroAtlas
end Desingularization.LogResolution.PushedBall.ChartPointTower

end CenterSubringRestriction

end CenterSubringRestriction

section LetterMapsAsTowerExtensions

open MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.ChartPointTower
open Desingularization.LogResolution.PushedBall.PointExtension Desingularization.LogResolution.LocalMonomialization

namespace LevelZeroAtlas
variable {k Ω : Type u} [Field k] [NormedField Ω] {κg : Subfield Ω} [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → AutomorphismFamily κg K a}
  {nA : ℕ} {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {e : ℕ} {Θ Θi : ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e} {p : ℕ}

variable [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω]
variable {S : ProductChartAtlas κg K a} {TH : ShiftLetterData k Ω p K a FF Θ Θi} {Lt : ExtendedLetters K a FF ℓA Θ Θi}

theorem restrictToCenterSubring_action_eq_of_ratio_mem (D : ChartTower S TH Lt) (c : Fin (numLetters n nA)) {e' : ℕ} (idx : Fin e' → Fin e)
    (ℓ : ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e') (hℓ : ℓ.gr = groundComapSubfield κg K)
    (hag : ∀ s₀ : Fin e → Ω, (∀ l, ‖s₀ l‖ ≤ 1) → ∀ f : K,
      (letters Lt c).act (adjoinTuple K a).val s₀ (baseInclusion K a f) = ℓ.act K.val (fun i => s₀ (idx i)) f)
    (ν : K) {Cν : ValuationChart (normValuation Ω) K} (hCν : D.Ctop.IsDominatedBy Cν) {C : ValuationChart (normValuation Ω) K} (hC : Cν.IsDominatedBy C)
    (hsee : (((levelZeroElement D c : adjoinTuple K a) : Ω) ≠ 0 → ‖(ν : Ω)‖ ≤ ‖((levelZeroElement D c : adjoinTuple K a) : Ω)‖ →
        (ν : Ω) / ((levelZeroElement D c : adjoinTuple K a) : Ω) ∈ centerSubalgebraSupAdjoin C a) ∧
      ((ν : Ω) ≠ 0 → ‖((levelZeroElement D c : adjoinTuple K a) : Ω)‖ ≤ ‖(ν : Ω)‖ →
        ((levelZeroElement D c : adjoinTuple K a) : Ω) / (ν : Ω) ∈ centerSubalgebraSupAdjoin C a))
    (hν : ν ∈ centerSubring C) {T : (MvPolynomial (Fin e') (centerSubring C) →+* Ω) → (centerSubring D.baseChart →+* Ω)} (hT : IsHenselianLetterExtension ℓ D.baseChart C ⟨ν, hν⟩ T)
    (h : centerSubalgebraSupAdjoin D.baseChart a ≤ centerSubalgebraSupAdjoin C a) (h₁ : D.baseChart.R ≤ centerSubalgebraSupAdjoin D.baseChart a) (h₂ : C.R ≤ centerSubalgebraSupAdjoin C a) (π : centerSubalgebraSupAdjoin C a →ₐ[k] Ω)
    (hπ : IsCentredPoint (centerSubalgebraSupAdjoin C a) C.x π) (s : Fin e → Ω) (hs : ∀ i, ‖s i‖₊ ≤ D.ρ)
    (hsν : ∀ i, ‖s i‖₊ * ‖(ν : Ω)‖₊ ≤ 1) :
    restrictToCenterSubring D.baseChart h₁ (algHomOfRingHomOrDefault D.hasSameElements_base (D.m c s (ringHomOfAlgHom D.hasSameElements_base (π.comp (Subalgebra.inclusion h))))
      (π.comp (Subalgebra.inclusion h))) = T (Desingularization.HenselianFunctions.evalPoint (restrictToCenterSubring C h₂ π) fun i => restrictToCenterSubring C h₂ π ⟨ν, hν⟩ * s (idx i)) := by
  have hCt : D.Ctop.IsDominatedBy C := S.isDominatedBy_trans hCν hC
  haveI : Fact (C.IsCenterOfFiniteType κg) := ⟨D.isCenterOfFiniteType_of_isDominatedBy hCt⟩
  have hC1 : S.𝒜.le (D.j 1) (S.index C) := D.chartIndex_le_index_of_isDominatedBy hCt (by norm_num)
  have hR1 : S.𝒜.R (D.j 1) ≤ S.𝒜.R (S.index C) := S.𝒜.le_R _ _ hC1
  have hπC : ringHomOfAlgHom (S.chartRing_index_eq_centerSubalgebraAdjoin C) π ∈ S.𝒜.centredPoints Ω (S.index C) :=
    (S.mem_points_iff_isPoint_of_range_eq _ (S.chartRing_index_eq_centerSubalgebraAdjoin C) C.x (S.mem_coordSet_index_iff C) π).2 hπ
  have hπ₁ : (ringHomOfAlgHom (S.chartRing_index_eq_centerSubalgebraAdjoin C) π).comp (Subring.inclusion hR1) ∈ S.𝒜.centredPoints Ω (D.j 1) := comp_inclusion_mem_centredPoints S.𝒜 hC1 hπC
  obtain ⟨-, hρν, hπν, -⟩ := isLetterExtension_levelZeroMap_and_action_eq D c
  have hn' : ‖ringHomOfAlgHom (S.chartRing_index_eq_centerSubalgebraAdjoin C) π (toAtlasRing S C ⟨ν, hν⟩)‖ = ‖(ν : Ω)‖ :=
    norm_apply_eq_of_isMonomial h₂ π hπ ⟨(ν : Ω), h₂ hν⟩ hT.mono
  have hn₀ : ‖ringHomOfAlgHom (S.chartRing_index_eq_centerSubalgebraAdjoin C) π (Subring.inclusion hR1 (levelZeroElement D c))‖ = ‖((levelZeroElement D c : adjoinTuple K a) : Ω)‖ := by
    have h5 := hπν _ hπ₁
    have h6 : adjoinValuation K a (levelZeroElement D c : adjoinTuple K a) = ‖((levelZeroElement D c : adjoinTuple K a) : Ω)‖₊ := rfl
    rw [h6] at h5
    have h7 := congrArg (fun x : ℝ≥0 => (x : ℝ)) h5
    simpa using h7
  have hb' : ∀ l, ‖ringHomOfAlgHom (S.chartRing_index_eq_centerSubalgebraAdjoin C) π (toAtlasRing S C ⟨ν, hν⟩) * s l‖ ≤ 1 := by
    intro l
    rw [norm_mul, hn']
    have := hsν l
    rw [← NNReal.coe_le_coe, NNReal.coe_mul, coe_nnnorm, coe_nnnorm, NNReal.coe_one] at this
    linarith [mul_comm ‖(ν : Ω)‖ ‖s l‖]
  have hb₀ : ∀ l, ‖ringHomOfAlgHom (S.chartRing_index_eq_centerSubalgebraAdjoin C) π (Subring.inclusion hR1 (levelZeroElement D c)) * s l‖ ≤ 1 :=
    fun l => D.norm_mul_le_one (hπν _ hπ₁) hρν (hs l)
  have hs₀ : Subring.inclusion hR1 (levelZeroElement D c) ≠ 0 →
      ‖ringHomOfAlgHom (S.chartRing_index_eq_centerSubalgebraAdjoin C) π (toAtlasRing S C ⟨ν, hν⟩)‖ ≤ ‖ringHomOfAlgHom (S.chartRing_index_eq_centerSubalgebraAdjoin C) π (Subring.inclusion hR1 (levelZeroElement D c))‖ →
      ∃ r, r * Subring.inclusion hR1 (levelZeroElement D c) = toAtlasRing S C ⟨ν, hν⟩ := by
    intro h0 hle
    rw [hn', hn₀] at hle
    have h0' : ((levelZeroElement D c : adjoinTuple K a) : Ω) ≠ 0 := fun h' => h0 (Subtype.ext (Subtype.ext h'))
    have hm := hsee.1 h0' hle
    refine ⟨(S.chartRing_index_eq_centerSubalgebraAdjoin C).ringEquiv.symm ⟨_, hm⟩, Subtype.ext (Subtype.ext ?_)⟩
    show (ν : Ω) / ((levelZeroElement D c : adjoinTuple K a) : Ω) * ((levelZeroElement D c : adjoinTuple K a) : Ω) = (ν : Ω)
    exact div_mul_cancel₀ _ h0'
  have hs' : toAtlasRing S C ⟨ν, hν⟩ ≠ 0 →
      ‖ringHomOfAlgHom (S.chartRing_index_eq_centerSubalgebraAdjoin C) π (Subring.inclusion hR1 (levelZeroElement D c))‖ ≤ ‖ringHomOfAlgHom (S.chartRing_index_eq_centerSubalgebraAdjoin C) π (toAtlasRing S C ⟨ν, hν⟩)‖ →
      ∃ r, r * toAtlasRing S C ⟨ν, hν⟩ = Subring.inclusion hR1 (levelZeroElement D c) := by
    intro h0 hle
    rw [hn', hn₀] at hle
    have h0' : (ν : Ω) ≠ 0 := fun h' => h0 (Subtype.ext (Subtype.ext h'))
    have hm := hsee.2 h0' hle
    refine ⟨(S.chartRing_index_eq_centerSubalgebraAdjoin C).ringEquiv.symm ⟨_, hm⟩, Subtype.ext (Subtype.ext ?_)⟩
    show ((levelZeroElement D c : adjoinTuple K a) : Ω) / (ν : Ω) * (ν : Ω) = ((levelZeroElement D c : adjoinTuple K a) : Ω)
    exact div_mul_cancel₀ _ h0'
  obtain ⟨μ, r₀, r₁, hμ, e₀, e₁, t, ht, ht₀, ht₁⟩ := exists_common_factor_of_norm_le _ _ _ s hb' hb₀ hs₀ hs'
  exact restrictToCenterSubring_action_eq_of_common_factor D c idx ℓ hℓ hag hCt ⟨ν, hν⟩ hT h h₁ h₂ π hπ s hs hR1 μ r₀ r₁ (fun h' => hμ (Subtype.ext h'))
    e₀ e₁ t ht ht₀ ht₁

theorem val_comp_baseInclusion : (adjoinTuple K a).val.comp (baseInclusion K a) = K.val := AlgHom.ext fun _ => rfl

end LevelZeroAtlas

open Desingularization.LogResolution.PushedBall.ChartPointTower.LevelZeroAtlas in
theorem letterMapsEqTowerExtensions : LetterMapsEqTowerExtensions.{u} := by
  intro k Ω _ _ κg _ _ _ _ _ K N a n FF nA ℓA e Θ Θi p S TH Lt D
  refine ⟨fun ν _ => ?_, fun ν _ => ?_⟩
  · obtain ⟨Cν, hCν, hsee⟩ := exists_chart_ratio_mem_centerSubalgebraAdjoin D ν
    refine ⟨Cν, hCν, fun C hC hν T hT h h₁ h₂ π hπ b s hs hsν => ?_⟩
    have hag : ∀ s₀ : Fin e → Ω, (∀ l, ‖s₀ l‖ ≤ 1) → ∀ f : K,
        (letters Lt (thetaLetterIndex n nA b)).act (adjoinTuple K a).val s₀ (baseInclusion K a f) =
          (if b then Θ else Θi).act K.val (fun i => s₀ (id i)) f := by
      intro s₀ hs₀ f
      rw [letterOfIndex_shiftIndex]
      have := (Lt.hΘ b _ s₀ isIsometricPoint_val hs₀).1 f
      rw [val_comp_baseInclusion] at this
      exact this
    exact restrictToCenterSubring_action_eq_of_ratio_mem D (thetaLetterIndex n nA b) id _ (by cases b; exacts [TH.grΘ.2, TH.grΘ.1]) hag ν hCν hC (hsee C hC _) hν (hT b) h h₁ h₂ π hπ s hs hsν
  · obtain ⟨Cν, hCν, hsee⟩ := exists_chart_ratio_mem_centerSubalgebraAdjoin D ν
    refine ⟨Cν, hCν, fun C hC hν T hT h h₁ h₂ π hπ l c hc hcν => ?_⟩
    have hag : ∀ s₀ : Fin e → Ω, (∀ l, ‖s₀ l‖ ≤ 1) → ∀ f : K,
        (letters Lt (letterIndex n nA l)).act (adjoinTuple K a).val s₀ (baseInclusion K a f) =
          (ℓA l).act K.val (fun _ : Fin 1 => s₀ ⟨0, Lt.he⟩) f := by
      intro s₀ hs₀ f
      rw [letterOfIndex_axisIndex]
      have := (Lt.hA l _ s₀ isIsometricPoint_val hs₀).1 f
      rw [val_comp_baseInclusion] at this
      have e1 : (![s₀ ⟨0, Lt.he⟩] : Fin 1 → Ω) = fun _ => s₀ ⟨0, Lt.he⟩ := by
        funext i; fin_cases i; rfl
      rw [this, e1]
    exact restrictToCenterSubring_action_eq_of_ratio_mem D (letterIndex n nA l) (fun _ : Fin 1 => (⟨0, Lt.he⟩ : Fin e)) _ (D.grA l) hag ν hCν hC (hsee C hC _) hν (hT l)
      h h₁ h₂ π hπ (fun _ => c) (fun _ => hc) (fun _ => hcν)

end Desingularization.LogResolution.PushedBall.ChartPointTower

end LetterMapsAsTowerExtensions

open scoped NNReal

universe u

namespace Desingularization.LogResolution.PushedBall

theorem existsChartPointTower {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
    (hHenselizationInProductCharts : HenselizationInProductCharts k Ω) (hDV : ValueGroupDense k Ω) : ExistsChartPointTower k Ω :=
  ChartPointTower.existsChartPointTower_of_henselization_valueGroupDense ChartPointTower.letterMapsEqTowerExtensions ChartPointTower.existsTowerDatumAdaptedToAffine hHenselizationInProductCharts hDV

end Desingularization.LogResolution.PushedBall
