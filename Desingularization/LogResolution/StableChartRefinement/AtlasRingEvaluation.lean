module

public import Desingularization.LogResolution.StableChartRefinement.ChartTowerLevels
public import Desingularization.LogResolution.StableChartRefinement.HenselizationInProductCharts

@[expose] public section

section LetterIndices

open MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.ChartPointTower
open Desingularization.LogResolution.PushedBall.PointExtension Desingularization.LogResolution.LocalMonomialization

variable {k Ω : Type u} [Field k] [NormedField Ω] {κg : Subfield Ω} [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → AutomorphismFamily κg K a}
  {nA : ℕ} {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {e : ℕ} {Θ Θi : ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e} {p : ℕ}

section
variable (Lt : ExtendedLetters K a FF ℓA Θ Θi)

@[simp] theorem letterOfIndex_shiftIndex (b : Bool) : letters Lt (thetaLetterIndex n nA b) = Lt.Θ' b := by
  cases b <;> simp [letters, thetaLetterIndex, Fin.append_left]

@[simp] theorem letterOfIndex_automorphismIndex (b : Bool) (t : Fin n) : letters Lt (phiLetterIndex n nA b t) = Lt.φ' b t := by
  cases b <;> simp [letters, phiLetterIndex, Fin.append_left, Fin.append_right]

@[simp] theorem letterOfIndex_axisIndex (l : Fin nA) : letters Lt (letterIndex n nA l) = Lt.A' l := by
  simp [letters, letterIndex, Fin.append_right]

theorem letterOfIndex_groundField (c : Fin (numLetters n nA)) : (letters Lt c).gr = groundComapSubfield κg (adjoinTuple K a) := by
  unfold letters
  induction c using Fin.addCases with
  | left c =>
    induction c using Fin.addCases with
    | left c =>
      induction c using Fin.addCases with
      | left c => simp only [Fin.append_left]; exact Lt.gr.1 _
      | right t => simp only [Fin.append_left, Fin.append_right]; exact Lt.gr.2.1 _ _
    | right t => simp only [Fin.append_left, Fin.append_right]; exact Lt.gr.2.1 _ _
  | right l => simp only [Fin.append_right]; exact Lt.gr.2.2 _

theorem sum_selectionMatrix_mul {M : ℕ} (f : Fin e → Fin M) (z : Fin M → Ω) (i : Fin e) :
    ∑ m, ((paramForm e M f i m : ℤ) : Ω) * z m = z (f i) := by
  simp [paramForm]

end

namespace ProductChartAtlas
variable (S : ProductChartAtlas κg K a)

theorem mem_points_iff_isPoint_of_range_eq (i : S.𝒜.ι) {B : Subalgebra k Ω} (hS : HasSameElements (S.𝒜.R i) B) {r : ℕ} (x : Fin r → Ω)
    (hX : ∀ y : adjoinTuple K a, y ∈ S.𝒜.X i ↔ (y : Ω) ∈ Set.range x) (Q : B →ₐ[k] Ω) :
    ringHomOfAlgHom hS Q ∈ S.𝒜.centredPoints Ω i ↔ IsCentredPoint B x Q := by
  constructor
  · rintro ⟨-, h2, h3⟩
    refine ⟨fun f => ?_, fun l f hf => ?_⟩
    · have := h2 (hS.ringEquiv.symm f)
      refine ⟨this.1, fun hf1 => this.2 ?_⟩
      change ‖(f : Ω)‖₊ < 1; exact_mod_cast hf1
    · have hx : (hS.ringEquiv.symm f : adjoinTuple K a) ∈ S.𝒜.X i := (hX _).2 ⟨l, hf.symm⟩
      have := h3 _ hx
      have e : (⟨_, (S.𝒜.X_mem i _ hx).1⟩ : S.𝒜.R i) = hS.ringEquiv.symm f := rfl
      rw [e, ringHomOfAlgHom_apply, RingEquiv.apply_symm_apply] at this
      have h5 : adjoinValuation K a (hS.ringEquiv.symm f : adjoinTuple K a) = ‖(f : Ω)‖₊ := rfl
      rw [← hf]
      have h6 := congrArg (fun r : ℝ≥0 => (r : ℝ)) (this.trans h5)
      simpa using h6
  · rintro ⟨h1, h2⟩
    refine ⟨fun c => ?_, fun f => ?_, fun y hy => ?_⟩
    · exact compatible_ringHomOfAlgHom hS Q c _ (by simp)
    · have := h1 (hS.ringEquiv f)
      refine ⟨this.1, fun hf1 => this.2 ?_⟩
      have : ‖((f : adjoinTuple K a) : Ω)‖₊ < 1 := hf1
      exact_mod_cast this
    · obtain ⟨l, hl⟩ := (hX y).1 hy
      have := h2 l (hS.ringEquiv ⟨y, (S.𝒜.X_mem i y hy).1⟩) (by simp [hl])
      rw [ringHomOfAlgHom_apply]
      change ‖Q _‖₊ = ‖(y : Ω)‖₊
      rw [← hl]; exact NNReal.eq (by simpa using this)

end ProductChartAtlas

theorem ringHomOfAlgHom_comp_inclusion {L : IntermediateField k Ω} {R₀ R : Subring L} {B₀ B : Subalgebra k Ω} (h₀ : HasSameElements R₀ B₀)
    (hS : HasSameElements R B) (h : B₀ ≤ B) (hR : R₀ ≤ R) (π : B →ₐ[k] Ω) :
    ringHomOfAlgHom h₀ (π.comp (Subalgebra.inclusion h)) = (ringHomOfAlgHom hS π).comp (Subring.inclusion hR) := by
  ext f; rfl

namespace ChartTower
variable {S : ProductChartAtlas κg K a} {TH : ShiftLetterData k Ω p K a FF Θ Θi} {Lt : ExtendedLetters K a FF ℓA Θ Θi} (D : ChartTower S TH Lt)

theorem isPoint_of_mem_level_zero : ∀ Q ∈ D.level 0, IsCentredPoint (centerSubalgebraSupAdjoin D.baseChart a) D.baseChart.x Q := by
  rintro Q ⟨h, π, hπ, hQ⟩
  have e : π = ringHomOfAlgHom D.hasSameElements_base Q := by rw [← hQ]; ext f; rfl
  rw [e] at hπ
  exact (S.mem_points_iff_isPoint (D.j 0) Q).1 hπ

theorem comp_inclusion_mem_level_six : ∀ C : ValuationChart (normValuation Ω) K, D.Ctop.IsDominatedBy C → ∀ (h : centerSubalgebraSupAdjoin D.baseChart a ≤ centerSubalgebraSupAdjoin C a) π, IsCentredPoint (centerSubalgebraSupAdjoin C a) C.x π →
    π.comp (Subalgebra.inclusion h) ∈ D.level 6 := by
  intro C hC h π hπ
  haveI : Fact (C.IsCenterOfFiniteType κg) := ⟨D.isCenterOfFiniteType_of_isDominatedBy hC⟩
  have hSameElements := S.chartRing_index_eq_centerSubalgebraAdjoin C
  have hp : ringHomOfAlgHom hSameElements π ∈ S.𝒜.centredPoints Ω (S.index C) := (S.mem_points_iff_isPoint_of_range_eq _ hSameElements C.x (S.mem_coordSet_index_iff C) π).2 hπ
  have hle : S.𝒜.le (D.j 30) (S.index C) := by
    refine S.𝒜.le_trans _ _ _ (D.le_index_of_le (by norm_num : 30 ≤ 31)) (S.le_of_isDominatedBy ?_)
    rw [S.chart_index]; exact S.isDominatedBy_trans D.top hC
  have h0 : S.𝒜.R (D.j 0) ≤ S.𝒜.R (D.j 30) := S.𝒜.le_R _ _ (D.le_index_of_le (Nat.zero_le _))
  refine ⟨h0, _, comp_inclusion_mem_centredPoints S.𝒜 hle hp, ?_⟩
  ext f; rfl

theorem shiftLetterMap_not_comp_self (b : Bool) {Q : S.𝒜.R (D.j 0) →+* Ω} (hQ : Q ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j 4)) {s : Fin e → Ω}
    (hs : ∀ i, ‖s i‖₊ ≤ D.ρ) : D.m (thetaLetterIndex n nA (!b)) s (D.m (thetaLetterIndex n nA b) s Q) = Q := by
  have hz : ∀ c, ‖(Fin.append s (0 : Fin e → Ω)) c‖₊ ≤ D.ρ := by
    intro c
    induction c using Fin.addCases with
    | left i => simpa using hs i
    | right i => rw [Fin.append_right]; simp
  cases b
  · have := D.ex (Fin.castAdd n (Fin.castAdd n 1)) Q hQ _ hz
    simpa [exactWordsLeft, exactWordsRight, evalWord, exactPairForm, sum_selectionMatrix_mul, Fin.append_left] using this
  · have := D.ex (Fin.castAdd n (Fin.castAdd n 0)) Q hQ _ hz
    simpa [exactWordsLeft, exactWordsRight, evalWord, exactPairForm, sum_selectionMatrix_mul, Fin.append_left] using this

theorem automorphismLetterMap_not_comp_self (b : Bool) (t : Fin n) {Q : S.𝒜.R (D.j 0) →+* Ω} (hQ : Q ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j 4)) :
    D.m (phiLetterIndex n nA (!b) t) (fun _ => 0) (D.m (phiLetterIndex n nA b t) (fun _ => 0) Q) = Q := by
  have hz : ∀ c, ‖(0 : Fin (e + e) → Ω) c‖₊ ≤ D.ρ := fun c => by simp
  cases b
  · have := D.ex (Fin.natAdd (2 + n) t) Q hQ _ hz
    simpa [exactWordsLeft, exactWordsRight, evalWord, Fin.append_right] using this
  · have := D.ex (Fin.castAdd n (Fin.natAdd 2 t)) Q hQ _ hz
    simpa [exactWordsLeft, exactWordsRight, evalWord, Fin.append_left, Fin.append_right] using this

theorem letterMaps_not_comp_self_of_mem_level_two : ∀ Q ∈ D.level 2, ∀ b, (∀ s, (∀ i, ‖s i‖₊ ≤ D.ρ) → D.thetaAction (!b) s (D.thetaAction b s Q) = Q) ∧
    ∀ t, D.familyAction (!b) t (D.familyAction b t Q) = Q := by
  intro Q hQ b
  have hQExt10 : ringHomOfAlgHom D.hasSameElements_base Q ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j (9 + 1)) := hQ
  have hQ4 : ringHomOfAlgHom D.hasSameElements_base Q ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j 4) := D.atlasLevel_subset_of_le (by norm_num) hQExt10
  refine ⟨fun s hs => ?_, fun t => ?_⟩
  · obtain ⟨e1, h1⟩ := D.ringHomOfAlgHom_shiftMap (b := b) (by norm_num) hQExt10 hs
    have h1' : ringHomOfAlgHom D.hasSameElements_base (D.thetaAction b s Q) ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j (8 + 1)) := h1
    obtain ⟨e2, -⟩ := D.ringHomOfAlgHom_shiftMap (b := !b) (by norm_num) h1' hs
    apply ringHomOfAlgHom_injective D.hasSameElements_base
    rw [e2, e1, D.shiftLetterMap_not_comp_self b hQ4 hs]
  · obtain ⟨e1, h1⟩ := D.ringHomOfAlgHom_automorphismMap (b := b) (t := t) (by norm_num) hQExt10
    have h1' : ringHomOfAlgHom D.hasSameElements_base (D.familyAction b t Q) ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j (8 + 1)) := h1
    obtain ⟨e2, -⟩ := D.ringHomOfAlgHom_automorphismMap (b := !b) (t := t) (by norm_num) h1'
    apply ringHomOfAlgHom_injective D.hasSameElements_base
    rw [e2, e1, D.automorphismLetterMap_not_comp_self b t hQ4]

end ChartTower
end Desingularization.LogResolution.PushedBall.ChartPointTower

end LetterIndices

section LetterMapEvaluation

open MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.ChartPointTower
open Desingularization.LogResolution.PushedBall.PointExtension Desingularization.LogResolution.LocalMonomialization

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
  {F : Type u} [NormedField F] [Algebra k F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F]
  {𝒜 : ChartAtlas k K v} {e : ℕ}

noncomputable def evalZero (R : Subring K) : MvPolynomial (Fin e) R →+* R := eval₂Hom (RingHom.id R) 0

theorem comp_evalZero (R : Subring K) (π : R →+* F) : π.comp (evalZero (e := e) R) = Desingularization.HenselianFunctions.evalPoint π 0 := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp [evalZero, Desingularization.HenselianFunctions.evalPoint]
  · intro l; simp [evalZero, Desingularization.HenselianFunctions.evalPoint]

theorem evalZero_mem_valuationLtOneIdeal (R : Subring K) (hR : R ≤ v.integer) : ∀ x ∈ Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R e, evalZero R x ∈ valuationLtOneIdeal v R hR := by
  intro x hx
  have : Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R e ≤ (valuationLtOneIdeal v R hR).comap (evalZero R) := by
    rw [Desingularization.HenselianFunctions.maximalIdealMvPolynomial, Ideal.span_le]
    rintro _ ⟨r, hr, rfl⟩
    show evalZero R (C r) ∈ valuationLtOneIdeal v R hR
    simpa [evalZero, mem_valuationLtOneIdeal_iff] using hr
  exact this hx

theorem isAdmissible_of_mem_points {j : 𝒜.ι} {π : 𝒜.R j →+* F} (hπ : π ∈ 𝒜.centredPoints F j) : Desingularization.HenselianFunctions.IsAdmissible (valuationLtOneIdeal v (𝒜.R j) (𝒜.R_le j)) π :=
  ⟨fun r => (hπ.2.1 r).1, fun r hr => (hπ.2.1 r).2 hr⟩

theorem letterExtension_evalPoint_eq_of_act_eq (hL : HasIsometricGaussPoints k v F) {i j : 𝒜.ι} {ℓ : ParametrizedPointMap k v F e} {ν : 𝒜.R j}
    {T : (MvPolynomial (Fin e) (𝒜.R j) →+* F) → (𝒜.R i →+* F)} (hT : IsLetterExtension 𝒜 ℓ i j ν T)
    (hij : 𝒜.R i ≤ 𝒜.R j) (f : 𝒜.R i)
    (hf : ∀ P s, IsIsometricPoint v P → (∀ l, ‖s l‖ ≤ 1) → ℓ.act P s (f : K) = P f)
    {π : 𝒜.R j →+* F} (hπ : π ∈ 𝒜.centredPoints F j) {s : Fin e → F} (hs : ∀ l, ‖π ν * s l‖ ≤ 1) :
    T (Desingularization.HenselianFunctions.evalPoint π fun l => π ν * s l) f = π (Subring.inclusion hij f) := by
  obtain ⟨⟨τ, hτ1, -, hτ3, -⟩, -, hact⟩ := hT
  obtain ⟨c, hc⟩ := hτ3 f
  have hF₁ : IsPresentedFunctionWithResidue (groundPolynomial 𝒜.gr (𝒜.R j) e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) (fun π' => T π' f) (C c) := hτ1 f (C c) hc.symm
  have hR := IsPresentedFunction.existsUnique_henselSolution_and_approx.2.1 (MvPolynomial (Fin e) (𝒜.R j)) F (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e)
  have hF₂ : IsPresentedFunctionWithResidue (groundPolynomial 𝒜.gr (𝒜.R j) e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) (fun π' => π' (C (Subring.inclusion hij f))) (C (Subring.inclusion hij f)) :=
    hR.1 _
  obtain ⟨⟨P, hP⟩, hL2⟩ := hL
  obtain ⟨s₀, hs₀⟩ := hL2 P hP e
  have hPf : T (Desingularization.HenselianFunctions.evalPoint (restrictPoint P (𝒜.R j)) fun l => P (ν : K) * s₀ l) f = P (f : K) := by
    have := congrArg (fun g : 𝒜.R i →+* F => g f) (hact P s₀ hP hs₀.1)
    rw [this]; exact hf P s₀ hP hs₀.1
  by_cases hν : (ν : K) = 0
  · have hν' : ν = 0 := Subtype.ext hν
    have hπν : π ν = 0 := by rw [hν', map_zero]
    simp only [hπν, zero_mul]
    have hG₁ := isPresentedFunctionWithResidue_comp (evalZero (e := e) (𝒜.R j)) (evalZero_mem_valuationLtOneIdeal (𝒜.R j) (𝒜.R_le j))
      (isGround_groundIn_of_map 𝒜 j _ (by rintro _ ⟨r, hr, rfl⟩; simpa [evalZero] using (show (r : K) ∈ 𝒜.gr from hr))) hF₁
    have hG₂ := IsPresentedFunction.const (F := F) (g := groundIn 𝒜.gr (𝒜.R j)) (I := valuationLtOneIdeal v (𝒜.R j) (𝒜.R_le j)) (Subring.inclusion hij f)
    have key := eq_of_eq_at_restrictPoint 𝒜 j hP hG₁ hG₂ ?_ π (isAdmissible_of_mem_points hπ)
    · simp only [comp_evalZero] at key
      have e0 : (fun _ : Fin e => (0 : F)) = 0 := rfl
      rw [e0]; exact key
    · simp only [comp_evalZero]
      have e0 : (0 : Fin e → F) = fun l => P (ν : K) * s₀ l := by funext l; simp [hν]
      rw [e0, hPf]; rfl
  · have key := eq_of_eq_at_isGaussPoint 𝒜 j ν hν hP hs₀ hF₁ hF₂ ?_ _ (isAdmissible_evalPoint_of_mem_centredPoints 𝒜 hπ _ hs)
    · rw [key]; simp [Desingularization.HenselianFunctions.evalPoint]
    · rw [hPf]; simp [Desingularization.HenselianFunctions.evalPoint, restrictPoint]

end

variable {k Ω : Type u} [Field k] [NormedField Ω] {κg : Subfield Ω} [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → AutomorphismFamily κg K a}
  {nA : ℕ} {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {e : ℕ} {Θ Θi : ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e} {p : ℕ}

theorem norm_apply_eq_of_isIsometricPoint {P : adjoinTuple K a →ₐ[k] Ω} (hP : IsIsometricPoint (adjoinValuation K a) P) (z : adjoinTuple K a) : ‖P z‖ = ‖(z : Ω)‖ := by
  have h := hP z
  have h' : adjoinValuation K a z = ‖(z : Ω)‖₊ := rfl
  rw [h'] at h
  have := congrArg (fun r : ℝ≥0 => (r : ℝ)) h
  simpa using this

theorem exists_isometric_algEquiv_extending (hB : IsLargeHahnField k Ω) (hK : IsSmallFiniteTypeOverGround κg K) {P : adjoinTuple K a →ₐ[k] Ω} (hP : IsIsometricPoint (adjoinValuation K a) P) :
    ∃ j : Ω ≃ₐ[k] Ω, (∀ z, ‖j z‖ = ‖z‖) ∧ ∀ f : adjoinTuple K a, j f = P f :=
  hB.ext (adjoinTuple K a) (hK.2.adjoinTuple a) P (norm_apply_eq_of_isIsometricPoint hP)

theorem familyLetter_act_eq_of_eq_tuple (hB : IsLargeHahnField k Ω) (hK : IsSmallFiniteTypeOverGround κg K) (Lt : ExtendedLetters K a FF ℓA Θ Θi) (b : Bool) (t : Fin n)
    (P : adjoinTuple K a →ₐ[k] Ω) (s : Fin e → Ω) (hP : IsIsometricPoint (adjoinValuation K a) P) (i : Fin N) (f : adjoinTuple K a) (hf : (f : Ω) = a i) :
    (Lt.φ' b t).act P s f = P f := by
  obtain ⟨j, hj, hjP⟩ := exists_isometric_algEquiv_extending hB hK hP
  rw [Lt.hφ b t P s j hj hjP f, ← hjP f, hf]
  congr 1
  cases b
  · simp only [Bool.false_eq_true, if_false]
    rw [AlgEquiv.symm_apply_eq]; exact ((FF t).apply_param_eq i).symm
  · simp only [if_true]; exact (FF t).apply_param_eq i

namespace ChartTower
variable [CompleteSpace Ω] [IsAlgClosed Ω] {S : ProductChartAtlas κg K a} {TH : ShiftLetterData k Ω p K a FF Θ Θi} {Lt : ExtendedLetters K a FF ℓA Θ Θi} (D : ChartTower S TH Lt)

theorem letterMap_apply_tuple_eq (c : Fin (numLetters n nA)) (hc : ∀ P s, IsIsometricPoint (adjoinValuation K a) P → (∀ l, ‖s l‖ ≤ 1) → ∀ i (f : adjoinTuple K a),
      (f : Ω) = a i → (letters Lt c).act P s f = P f)
    {Q : S.𝒜.R (D.j 0) →+* Ω} (hQ : Q ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j 1)) {s : Fin e → Ω} (hs : ∀ i, ‖s i‖₊ ≤ D.ρ)
    (i : Fin N) (f : S.𝒜.R (D.j 0)) (hf : ((f : adjoinTuple K a) : Ω) = a i) : D.m c s Q f = Q f := by
  obtain ⟨h, π, hπ, rfl⟩ := hQ
  obtain ⟨ν, T, hT, hρν, hπν, hm⟩ := D.ind c 0 (by norm_num)
  rw [hm h le_rfl π hπ s hs]
  have := letterExtension_evalPoint_eq_of_act_eq D.hL hT h f (fun P s' hP hs' => hc P s' hP hs' i f hf) hπ (fun l => D.norm_mul_le_one (hπν π hπ) hρν (hs l))
  simp only [RingHom.comp_apply]
  convert this using 2
  exact Subtype.ext rfl

theorem letterMaps_apply_tuple_eq_of_mem_level_one : ∀ Q ∈ D.level 1, ∀ i (f : centerSubalgebraSupAdjoin D.baseChart a), (f : Ω) = a i →
    (∀ b s, (∀ i, ‖s i‖₊ ≤ D.ρ) → D.thetaAction b s Q f = Q f) ∧ (∀ b t, D.familyAction b t Q f = Q f) ∧
    ∀ l' c, ‖c‖₊ ≤ D.ρ → D.extraLetterAction l' c Q f = Q f := by
  intro Q hQ i f hf
  have hQ5 : ringHomOfAlgHom D.hasSameElements_base Q ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j (4 + 1)) := hQ
  have hQ1 : ringHomOfAlgHom D.hasSameElements_base Q ∈ S.𝒜.extendablePoints Ω (D.j 0) (D.j 1) := D.atlasLevel_subset_of_le (by norm_num) hQ5
  have hf' : (((D.hasSameElements_base.ringEquiv.symm f : S.𝒜.R (D.j 0)) : adjoinTuple K a) : Ω) = a i := by simpa using hf
  have key : ∀ Q' : centerSubalgebraSupAdjoin D.baseChart a →ₐ[k] Ω, ∀ c s, (∀ i, ‖s i‖₊ ≤ D.ρ) → ringHomOfAlgHom D.hasSameElements_base Q' = D.m c s (ringHomOfAlgHom D.hasSameElements_base Q) →
      (∀ P s, IsIsometricPoint (adjoinValuation K a) P → (∀ l, ‖s l‖ ≤ 1) → ∀ i (f : adjoinTuple K a), (f : Ω) = a i → (letters Lt c).act P s f = P f) →
      Q' f = Q f := by
    intro Q' c s hs he hc
    have h1 := congrArg (fun g => g (D.hasSameElements_base.ringEquiv.symm f)) he
    simp only [ringHomOfAlgHom_apply, RingEquiv.apply_symm_apply] at h1
    rw [h1, D.letterMap_apply_tuple_eq c hc hQ1 hs i _ hf']
    simp
  refine ⟨fun b s hs => ?_, fun b t => ?_, fun l' c hc => ?_⟩
  · refine key _ (thetaLetterIndex n nA b) s hs (D.ringHomOfAlgHom_shiftMap (by norm_num) hQ5 hs).1 ?_
    intro P s' hP hs' i' f' hf''; rw [letterOfIndex_shiftIndex]; exact (Lt.hΘ b P s' hP hs').2 i' f' hf''
  · refine key _ (phiLetterIndex n nA b t) _ (fun _ => by simp) (D.ringHomOfAlgHom_automorphismMap (by norm_num) hQ5).1 ?_
    intro P s' hP _ i' f' hf''; rw [letterOfIndex_automorphismIndex]; exact familyLetter_act_eq_of_eq_tuple D.hB D.hK Lt b t P s' hP i' f' hf''
  · refine key _ (letterIndex n nA l') _ (fun _ => hc) (D.ringHomOfAlgHom_axisMap (by norm_num) hQ5 hc).1 ?_
    intro P s' hP hs' i' f' hf''; rw [letterOfIndex_axisIndex]; exact (Lt.hA l' P s' hP hs').2 i' f' hf''

end ChartTower
end Desingularization.LogResolution.PushedBall.ChartPointTower

end LetterMapEvaluation

open MvPolynomial IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.ChartPointTower
open Desingularization.LogResolution.PushedBall.PointExtension Desingularization.LogResolution.LocalMonomialization

variable {k Ω : Type u} [Field k] [NormedField Ω] {κg : Subfield Ω} [IsUltrametricDist Ω] [Algebra k Ω]
  {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → AutomorphismFamily κg K a}
  {nA : ℕ} {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {e : ℕ} {Θ Θi : ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e} {p : ℕ}
  [Desingularization.LogResolution.IsPerfectPrimeField k] [CompleteSpace Ω] [IsAlgClosed Ω]

theorem normValuation_algebraMap_eq_one (hB : IsLargeHahnField k Ω) : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1 :=
  hB.normValuation_algebraMap_eq_one

theorem isIsometricPoint_val : IsIsometricPoint (adjoinValuation K a) (adjoinTuple K a).val := fun _ => rfl

namespace ProductChartAtlas
variable (S : ProductChartAtlas κg K a)

def centerRingToAtlasRing {C : ValuationChart (normValuation Ω) K} [Fact (C.IsCenterOfFiniteType κg)] (C' : ValuationChart (normValuation Ω) (adjoinTuple K a)) (hC' : C'.R = centerSubalgebraSupAdjoin C a) : C'.R →+* S.𝒜.R (S.index C) where
  toFun x := ⟨⟨x, mem_adjoinTuple_of_mem_centerSubalgebraAdjoin C x (hC'.le x.2)⟩, ((S.chartRing_index_eq_centerSubalgebraAdjoin C).mem _).2 (hC'.le x.2)⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

end ProductChartAtlas

noncomputable def evalZeroOfLe {L : Type u} [Field L] {R R' : Subring L} (h : R ≤ R') : MvPolynomial (Fin e) R →+* R' :=
  (evalZero R').comp (MvPolynomial.map (Subring.inclusion h))

theorem comp_evalZeroOfLe {L : Type u} [Field L] {R R' : Subring L} (h : R ≤ R') (π : R' →+* Ω) :
    π.comp (evalZeroOfLe (e := e) h) = Desingularization.HenselianFunctions.evalPoint (π.comp (Subring.inclusion h)) 0 := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp [evalZeroOfLe, evalZero, Desingularization.HenselianFunctions.evalPoint]
  · intro l; simp [evalZeroOfLe, evalZero, Desingularization.HenselianFunctions.evalPoint]

theorem evalZeroOfLe_mem_valuationLtOneIdeal {L : Type u} [Field L] {v : Valuation L ℝ≥0} {R R' : Subring L} (h : R ≤ R') (hR' : R' ≤ v.integer) :
    ∀ x ∈ Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R e, evalZeroOfLe h x ∈ valuationLtOneIdeal v R' hR' := by
  intro x hx
  have hle : Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R e ≤ (valuationLtOneIdeal v R' hR').comap (evalZeroOfLe h) := by
    rw [Desingularization.HenselianFunctions.maximalIdealMvPolynomial, Ideal.span_le]
    rintro _ ⟨r, hr, rfl⟩
    show evalZeroOfLe h (C r) ∈ valuationLtOneIdeal v R' hR'
    simpa [evalZeroOfLe, evalZero, mem_valuationLtOneIdeal_iff] using hr
  exact hle hx

theorem letterExtension_evalPoint_zero_eq_of_isCentredPoint (hB : IsLargeHahnField k Ω) (hG : IsGaussTuple (normValuation Ω) K.val a 1) (S : ProductChartAtlas κg K a) (Lt : ExtendedLetters K a FF ℓA Θ Θi)
    {i j : S.𝒜.ι} (b : Bool) (t : Fin n) {ν : S.𝒜.R j}
    {T : (MvPolynomial (Fin e) (S.𝒜.R j) →+* Ω) → (S.𝒜.R i →+* Ω)} (hT : IsLetterExtension S.𝒜 (Lt.φ' b t) i j ν T)
    {C : ValuationChart (normValuation Ω) K} [hCG : Fact (C.IsCenterOfFiniteType κg)] (hle : S.𝒜.R j ≤ S.𝒜.R (S.index C))
    (S' : Subalgebra k Ω) (hCS : centerSubalgebraSupAdjoin C a ≤ S') (hS' : (S' : Set Ω) = localHenselization κg (normValuation Ω) (centerSubalgebraSupAdjoin C a))
    (π : S' →ₐ[k] Ω) (hπ : IsCentredPoint S' C.x π) (f : S.𝒜.R i) (f' : S')
    (hf : (f' : Ω) = (if b then (FF t).g else (FF t).g.symm) ((f : adjoinTuple K a) : Ω)) :
    T (Desingularization.HenselianFunctions.evalPoint ((ringHomOfAlgHom (S.chartRing_index_eq_centerSubalgebraAdjoin C) (π.comp (Subalgebra.inclusion hCS))).comp (Subring.inclusion hle)) 0) f = π f' := by
  have hw := normValuation_algebraMap_eq_one hB
  obtain ⟨C', hC'R, -, hC'G, -⟩ := existsProductChart hw K C N a hG
  replace hC'G := hC'G κg hCG.out
  have hFa : IsFull (normValuation Ω) (adjoinTuple K a) := isFull_adjoinTuple ⟨_, hCG.out.choose_spec.1⟩ S.full hG
  have hC'S : C'.R ≤ S' := hC'R ▸ hCS
  have hS'' : (S' : Set Ω) = localHenselization κg (normValuation Ω) C'.R := by rw [hS', hC'R]
  obtain ⟨-, -, h3⟩ := pointsExtendToHenselization hw κg (adjoinTuple K a) C' hC'G hFa S' hC'S hS''
  obtain ⟨F, z₀, -, hF, hFπ⟩ := h3 f'
  obtain ⟨⟨S₀, hS₀, -, hS₀1, -⟩, -⟩ := chartHenselizationClosed_of_chartIsIntegrallyClosed hw (Desingularization.LogResolution.LocalUniformizationCharts.TrivialOnGroundField.chartIsIntegrallyClosed_of_isTrivialOn hw) κg (adjoinTuple K a) C' hC'G
  set iC := S.index C
  have hRC : S.𝒜.R iC ≤ (adjoinValuation K a).integer := S.𝒜.R_le iC
  obtain ⟨⟨τ, hτ1, -, hτ3, -⟩, -, hact⟩ := hT
  obtain ⟨c, hc⟩ := hτ3 f
  have hF₁ : IsPresentedFunctionWithResidue (groundPolynomial S.𝒜.gr (S.𝒜.R j) e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (adjoinValuation K a) (S.𝒜.R j) e) (fun π' => T π' f) (MvPolynomial.C c) :=
    hτ1 f (MvPolynomial.C c) hc.symm
  have hG₁ := isPresentedFunctionWithResidue_comp (evalZeroOfLe (e := e) hle) (evalZeroOfLe_mem_valuationLtOneIdeal hle hRC)
    (isGround_groundIn_of_map S.𝒜 iC _ (by rintro _ ⟨r, hr, rfl⟩; simpa [evalZeroOfLe, evalZero] using (show (r : adjoinTuple K a) ∈ S.𝒜.gr from hr))) hF₁
  have hψ : ∀ x ∈ Ideal.span {f : C'.R | ‖(f : Ω)‖ < 1}, S.centerRingToAtlasRing C' hC'R x ∈ valuationLtOneIdeal (adjoinValuation K a) (S.𝒜.R iC) hRC := by
    intro x hx
    have hsp : Ideal.span {f : C'.R | ‖(f : Ω)‖ < 1} ≤ (valuationLtOneIdeal (adjoinValuation K a) (S.𝒜.R iC) hRC).comap (S.centerRingToAtlasRing C' hC'R) := by
      rw [Ideal.span_le]
      intro y hy
      show S.centerRingToAtlasRing C' hC'R y ∈ valuationLtOneIdeal (adjoinValuation K a) (S.𝒜.R iC) hRC
      rw [mem_valuationLtOneIdeal_iff]
      change ‖(y : Ω)‖₊ < 1
      exact_mod_cast hy
    exact hsp hx
  have hG₂ := isPresentedFunctionWithResidue_comp (S.centerRingToAtlasRing C' hC'R) hψ (isGround_groundIn_of_map S.𝒜 iC _ fun c hc => (S.gr_iff _).2 hc) hF
  have hval : IsCentredPoint S' ![] S'.val := by
    refine ⟨fun g => ?_, fun i => Fin.elim0 i⟩
    have hg : (g : Ω) ∈ S₀ := by
      change (g : Ω) ∈ (S₀ : Set Ω); rw [hS₀, ← hS'']; exact g.2
    have h1 : ‖(g : Ω)‖₊ ≤ 1 := hS₀1 _ hg
    exact ⟨by exact_mod_cast h1, id⟩
  have key := eq_of_eq_at_restrictPoint S.𝒜 iC (isIsometricPoint_val (K := K) (a := a)) hG₁ hG₂ ?_
    (ringHomOfAlgHom (S.chartRing_index_eq_centerSubalgebraAdjoin C) (π.comp (Subalgebra.inclusion hCS))) ?_
  · simp only [comp_evalZeroOfLe] at key
    rw [key]
    have e1 : (ringHomOfAlgHom (S.chartRing_index_eq_centerSubalgebraAdjoin C) (π.comp (Subalgebra.inclusion hCS))).comp (S.centerRingToAtlasRing C' hC'R) =
        ((π.comp (Subalgebra.inclusion hC'S) : C'.R →ₐ[k] Ω) : C'.R →+* Ω) := by
      ext x; rfl
    rw [e1]
    exact hFπ π ⟨hπ.1, fun i => Fin.elim0 i⟩
  · simp only [comp_evalZeroOfLe]
    have e0 : (0 : Fin e → Ω) = fun l => (adjoinTuple K a).val (ν : adjoinTuple K a) * (0 : Fin e → Ω) l := by
      funext l; simp
    have h1 := congrArg (fun g : S.𝒜.R i →+* Ω => g f) (hact (adjoinTuple K a).val 0 isIsometricPoint_val (fun l => by simp))
    have e2 : (restrictPoint (adjoinTuple K a).val (S.𝒜.R iC)).comp (Subring.inclusion hle) = restrictPoint (adjoinTuple K a).val (S.𝒜.R j) := by
      ext x; rfl
    rw [e2, e0]
    rw [h1]
    have e3 : (restrictPoint (adjoinTuple K a).val (S.𝒜.R iC)).comp (S.centerRingToAtlasRing C' hC'R) =
        ((S'.val.comp (Subalgebra.inclusion hC'S) : C'.R →ₐ[k] Ω) : C'.R →+* Ω) := by
      ext x; rfl
    rw [e3, hFπ S'.val hval]
    change ((Lt.φ' b t).act (adjoinTuple K a).val 0) f = (f' : Ω)
    rw [Lt.hφ b t (adjoinTuple K a).val 0 AlgEquiv.refl (fun _ => rfl) (fun _ => rfl) f, hf]
    rfl
  · refine isAdmissible_of_mem_points ((S.mem_points_iff_isPoint_of_range_eq iC (S.chartRing_index_eq_centerSubalgebraAdjoin C) C.x (S.mem_coordSet_index_iff C) _).2 ⟨fun g => hπ.1 _, fun l g hg => hπ.2 l _ hg⟩)

end Desingularization.LogResolution.PushedBall.ChartPointTower
