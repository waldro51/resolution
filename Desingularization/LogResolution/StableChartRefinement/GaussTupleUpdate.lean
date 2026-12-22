module

public import Desingularization.LogResolution.StableChartRefinement.LetterWords
public import Desingularization.LogResolution.HahnFieldEmbeddings.ExtendAlongGauss
public import Desingularization.LogResolution.HahnFieldEmbeddings.GaussTupleCriteria
public import Desingularization.HenselianFunctions.MonicPowersQuotientFree
public import Desingularization.LogResolution.StableChartRefinement.AppendExponents
public import Desingularization.LogResolution.StableChartRefinement.GaussTupleSubtuple

@[expose] public section

section DegreeBoundedPolynomials

section IsometricExtensionOfAdjoinTuple

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.ChartPointTower.IsometricLetterExtension
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation Desingularization.LogResolution.AdditiveWords.GaussExtension Desingularization.LogResolution.AdditiveWords.GaussTupleAppend

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω}

theorem isIsometricPoint_of_norm_apply_eq {L : IntermediateField k Ω} {P : L →ₐ[k] Ω} (h : ∀ x, ‖P x‖ = ‖(x : Ω)‖) :
    IsIsometricPoint (Desingularization.restrict (normValuation Ω) L) P := fun x => by
  change ‖P x‖₊ = ‖(x : Ω)‖₊
  exact NNReal.eq (by simpa using h x)

theorem preservesValuation_of_norm_apply_eq {L : IntermediateField k Ω} {P : L →ₐ[k] Ω} (h : ∀ x, ‖P x‖ = ‖(x : Ω)‖) :
    PreservesValuation (normValuation Ω) P := fun x => by
  change ‖P x‖₊ = ‖(x : Ω)‖₊
  exact NNReal.eq (by simpa using h x)

theorem adjoinTuple_algHom_ext {P Q : adjoinTuple K a →ₐ[k] Ω} (hK : ∀ f : K, P (baseInclusion K a f) = Q (baseInclusion K a f))
    (ha : ∀ i, P ⟨a i, mem_adjoinTuple K a i⟩ = Q ⟨a i, mem_adjoinTuple K a i⟩) : P = Q :=
  algHom_ext_of_eq_on_tuple (le_sup_left : K ≤ adjoinTuple K a) (mem_adjoinTuple K a) le_rfl hK ha

theorem val_comp_baseInclusion : (adjoinTuple K a).val.comp (baseInclusion K a) = K.val := by
  ext x; rfl

theorem norm_apply_eq_of_close_on_base (hG : IsGaussTuple (normValuation Ω) K.val a 1) {P Q : adjoinTuple K a →ₐ[k] Ω} (hP : ∀ x, ‖P x‖ = ‖(x : Ω)‖)
    (hK : ∀ f : K, f ≠ 0 → ‖Q (baseInclusion K a f) - P (baseInclusion K a f)‖ < ‖P (baseInclusion K a f)‖)
    (ha : ∀ i, Q ⟨a i, mem_adjoinTuple K a i⟩ = P ⟨a i, mem_adjoinTuple K a i⟩) : ∀ x, ‖Q x‖ = ‖(x : Ω)‖ := by
  have hsg : Desingularization.AbsorbingWords.SameGraded (P.comp (baseInclusion K a)) (Q.comp (baseInclusion K a)) := fun f hf => hK f hf
  have hGP := isGaussTuple_comp_of_isometry (le_sup_left : K ≤ adjoinTuple K a) (mem_adjoinTuple K a) hG P hP
  have hGQ := isGaussTuple_of_sameGraded hsg hGP
  have hφ : ∀ x : K, ‖(Q.comp (baseInclusion K a)) x‖ = ‖(x : Ω)‖ := fun x => by
    rw [hsg.norm_eq x]; exact hP _
  obtain ⟨ψ, h1, h2, h3⟩ := exists_isometric_extension_of_isGaussTuple (le_sup_left : K ≤ adjoinTuple K a) (mem_adjoinTuple K a) le_rfl
    (fun _ => by simp) hG hφ hGQ
  have e : ψ = Q := adjoinTuple_algHom_ext (fun f => h1 f) (fun i => by rw [h2, ha])
  rw [← e]; exact h3

theorem exists_isometric_algEquiv_extending (hB : IsLargeHahnField k Ω) (hK : IsSmallFiniteTypeOverGround κg K) {P : adjoinTuple K a →ₐ[k] Ω}
    (hP : ∀ x, ‖P x‖ = ‖(x : Ω)‖) : ∃ j : Ω ≃ₐ[k] Ω, (∀ z, ‖j z‖ = ‖z‖) ∧ ∀ f : adjoinTuple K a, j f = P f :=
  hB.ext (adjoinTuple K a) (isSmall_adjoinTuple K a hK) P hP

end Desingularization.LogResolution.PushedBall.ChartPointTower.IsometricLetterExtension

end IsometricExtensionOfAdjoinTuple

section IsometricLetterActions

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.ChartPointTower.IsometricLetterExtension
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation Desingularization.LogResolution.AdditiveWords.GaussExtension Desingularization.LogResolution.AdditiveWords.GaussTupleAppend

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → AutomorphismFamily κg K a}
  {nA : ℕ} {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {e : ℕ} {Θ Θi : ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e}
  {p : ℕ}

def IsIsometric (P : adjoinTuple K a →ₐ[k] Ω) : Prop := ∀ x, ‖P x‖ = ‖(x : Ω)‖

theorem isIsometric_val : IsIsometric ((adjoinTuple K a).val) := fun _ => rfl

theorem IsIsometric.norm_comp_baseInclusion_apply {P : adjoinTuple K a →ₐ[k] Ω} (hP : IsIsometric P) : ∀ x : K, ‖(P.comp (baseInclusion K a)) x‖ = ‖(x : Ω)‖ :=
  fun x => hP _

theorem IsIsometric.preservesValuation_comp_baseInclusion {P : adjoinTuple K a →ₐ[k] Ω} (hP : IsIsometric P) : PreservesValuation (normValuation Ω) (P.comp (baseInclusion K a)) :=
  preservesValuation_of_norm_apply_eq hP.norm_comp_baseInclusion_apply

section
variable (Lt : ExtendedLetters K a FF ℓA Θ Θi)

theorem thetaLetter_act_baseInclusion (b : Bool) {P : adjoinTuple K a →ₐ[k] Ω} (hP : IsIsometric P) {s : Fin e → Ω} (hs : ∀ i, ‖s i‖ ≤ 1) (f : K) :
    (Lt.Θ' b).act P s (baseInclusion K a f) = (if b then Θ else Θi).act (P.comp (baseInclusion K a)) s f :=
  (Lt.hΘ b P s (isIsometricPoint_of_norm_apply_eq hP) hs).1 f

theorem thetaLetter_act_tuple (b : Bool) {P : adjoinTuple K a →ₐ[k] Ω} (hP : IsIsometric P) {s : Fin e → Ω} (hs : ∀ i, ‖s i‖ ≤ 1) (i : Fin N) :
    (Lt.Θ' b).act P s ⟨a i, mem_adjoinTuple K a i⟩ = P ⟨a i, mem_adjoinTuple K a i⟩ :=
  (Lt.hΘ b P s (isIsometricPoint_of_norm_apply_eq hP) hs).2 i _ rfl

theorem isIsometric_thetaLetter_act (hG : IsGaussTuple (normValuation Ω) K.val a 1) (TH : ShiftLetterData k Ω p K a FF Θ Θi) (b : Bool)
    {P : adjoinTuple K a →ₐ[k] Ω} (hP : IsIsometric P) {s : Fin e → Ω} (hs : ∀ i, ‖s i‖ ≤ 1) : IsIsometric ((Lt.Θ' b).act P s) := by
  refine norm_apply_eq_of_close_on_base hG hP (fun f hf => ?_) (thetaLetter_act_tuple Lt b hP hs)
  rw [thetaLetter_act_baseInclusion Lt b hP hs]
  have hPK : IsIsometricPoint (Desingularization.restrict (normValuation Ω) K) (P.comp (baseInclusion K a)) := isIsometricPoint_of_norm_apply_eq hP.norm_comp_baseInclusion_apply
  cases b
  · exact TH.gr.2 _ s hPK hs f hf
  · exact TH.gr.1 _ s hPK hs f hf

theorem extraLetter_act_baseInclusion (l : Fin nA) {P : adjoinTuple K a →ₐ[k] Ω} (hP : IsIsometric P) {s : Fin e → Ω} (hs : ∀ i, ‖s i‖ ≤ 1) (f : K) :
    (Lt.A' l).act P s (baseInclusion K a f) = (ℓA l).act (P.comp (baseInclusion K a)) ![s ⟨0, Lt.he⟩] f :=
  (Lt.hA l P s (isIsometricPoint_of_norm_apply_eq hP) hs).1 f

theorem extraLetter_act_tuple (l : Fin nA) {P : adjoinTuple K a →ₐ[k] Ω} (hP : IsIsometric P) {s : Fin e → Ω} (hs : ∀ i, ‖s i‖ ≤ 1) (i : Fin N) :
    (Lt.A' l).act P s ⟨a i, mem_adjoinTuple K a i⟩ = P ⟨a i, mem_adjoinTuple K a i⟩ :=
  (Lt.hA l P s (isIsometricPoint_of_norm_apply_eq hP) hs).2 i _ rfl

theorem isIsometric_extraLetter_act (hG : IsGaussTuple (normValuation Ω) K.val a 1) (hℓ : ∀ l, ∃ t j, IsLetterOfFamily (FF t) j (ℓA l)) (l : Fin nA)
    {P : adjoinTuple K a →ₐ[k] Ω} (hP : IsIsometric P) {s : Fin e → Ω} (hs : ∀ i, ‖s i‖ ≤ 1) : IsIsometric ((Lt.A' l).act P s) := by
  refine norm_apply_eq_of_close_on_base hG hP (fun f hf => ?_) (extraLetter_act_tuple Lt l hP hs)
  rw [extraLetter_act_baseInclusion Lt l hP hs]
  obtain ⟨t, j, h⟩ := hℓ l
  exact h.2.1 _ _ hP.preservesValuation_comp_baseInclusion (fun i => by fin_cases i; simpa using hs _) f hf

theorem norm_toAlgEquiv_ite_symm_apply (Φ : AutomorphismFamily κg K a) (b : Bool) (z : Ω) : ‖(if b then Φ.g else Φ.g.symm) z‖ = ‖z‖ := by
  cases b
  · simp only [Bool.false_eq_true, if_false]
    have := Φ.iso (Φ.g.symm z)
    rw [AlgEquiv.apply_symm_apply] at this
    exact this.symm
  · simpa using Φ.iso z

theorem toAlgEquiv_ite_symm_apply_tuple (Φ : AutomorphismFamily κg K a) (b : Bool) (i : Fin N) : (if b then Φ.g else Φ.g.symm) (a i) = a i := by
  cases b
  · simp only [Bool.false_eq_true, if_false]
    rw [AlgEquiv.symm_apply_eq]; exact (Φ.apply_param_eq i).symm
  · simpa using Φ.apply_param_eq i

theorem familyLetter_act_apply (b : Bool) (t : Fin n) {P : adjoinTuple K a →ₐ[k] Ω} (s : Fin e → Ω) (j : Ω ≃ₐ[k] Ω)
    (hj : ∀ z, ‖j z‖ = ‖z‖) (hjP : ∀ f : adjoinTuple K a, j f = P f) (f : adjoinTuple K a) :
    (Lt.φ' b t).act P s f = j ((if b then (FF t).g else (FF t).g.symm) f) :=
  Lt.hφ b t P s j hj hjP f

theorem familyLetter_act_tuple (b : Bool) (t : Fin n) {P : adjoinTuple K a →ₐ[k] Ω} (s : Fin e → Ω) (j : Ω ≃ₐ[k] Ω)
    (hj : ∀ z, ‖j z‖ = ‖z‖) (hjP : ∀ f : adjoinTuple K a, j f = P f) (i : Fin N) :
    (Lt.φ' b t).act P s ⟨a i, mem_adjoinTuple K a i⟩ = P ⟨a i, mem_adjoinTuple K a i⟩ := by
  rw [familyLetter_act_apply Lt b t s j hj hjP]
  change j ((if b then (FF t).g else (FF t).g.symm) (a i)) = _
  rw [toAlgEquiv_ite_symm_apply_tuple, ← hjP]

theorem isIsometric_familyLetter_act (b : Bool) (t : Fin n) {P : adjoinTuple K a →ₐ[k] Ω} (s : Fin e → Ω) (j : Ω ≃ₐ[k] Ω)
    (hj : ∀ z, ‖j z‖ = ‖z‖) (hjP : ∀ f : adjoinTuple K a, j f = P f) : IsIsometric ((Lt.φ' b t).act P s) := fun f => by
  rw [familyLetter_act_apply Lt b t s j hj hjP, hj, norm_toAlgEquiv_ite_symm_apply]

end

end Desingularization.LogResolution.PushedBall.ChartPointTower.IsometricLetterExtension

end IsometricLetterActions

section WordEvaluation

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.ChartPointTower.IsometricLetterExtension
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation Desingularization.LogResolution.AdditiveWords.GaussExtension Desingularization.LogResolution.AdditiveWords.GaussTupleAppend

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → AutomorphismFamily κg K a}
  {nA : ℕ} {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {e : ℕ} {Θ Θi : ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e}
  {p : ℕ}

theorem sum_coeff_mul_eq_comp {M : ℕ} (f : Fin e → Fin M) (z : Fin M → Ω) :
    (fun i => ∑ m, ((paramForm e M f i m : ℤ) : Ω) * z m) = fun i => z (f i) := by
  funext i
  simp [paramForm]

theorem sum_coeff_add_mul_eq_add {M : ℕ} (f g : Fin e → Fin M) (z : Fin M → Ω) :
    (fun i => ∑ m, (((paramForm e M f + paramForm e M g) i m : ℤ) : Ω) * z m) = fun i => z (f i) + z (g i) := by
  funext i
  simp [paramForm, add_mul, Finset.sum_add_distrib]

section
variable (Lt : ExtendedLetters K a FF ℓA Θ Θi)

theorem letters_thetaIndex (b : Bool) : letters Lt (thetaLetterIndex n nA b) = Lt.Θ' b := by
  cases b <;> simp [letters, thetaLetterIndex]

theorem letters_familyIndex (b : Bool) (t : Fin n) : letters Lt (phiLetterIndex n nA b t) = Lt.φ' b t := by
  cases b
  · simp only [letters, phiLetterIndex, Bool.false_eq_true, if_false]
    rw [Fin.append_left, Fin.append_right]
  · simp only [letters, phiLetterIndex, if_true]
    rw [Fin.append_left, Fin.append_left, Fin.append_right]

theorem letters_letterIndex (l : Fin nA) : letters Lt (letterIndex n nA l) = Lt.A' l := by
  simp [letters, letterIndex]

theorem thetaLetter_act_not_act (hG : IsGaussTuple (normValuation Ω) K.val a 1) (TH : ShiftLetterData k Ω p K a FF Θ Θi) (b : Bool)
    {P : adjoinTuple K a →ₐ[k] Ω} (hP : IsIsometric P) {s : Fin e → Ω} (hs : ∀ i, ‖s i‖ ≤ 1) :
    (Lt.Θ' (!b)).act ((Lt.Θ' b).act P s) s = P := by
  have h1 := isIsometric_thetaLetter_act Lt hG TH b hP hs
  refine adjoinTuple_algHom_ext (fun f => ?_) (fun i => by rw [thetaLetter_act_tuple Lt _ h1 hs, thetaLetter_act_tuple Lt _ hP hs])
  rw [thetaLetter_act_baseInclusion Lt _ h1 hs]
  have e1 : ((Lt.Θ' b).act P s).comp (baseInclusion K a) = (if b then Θ else Θi).act (P.comp (baseInclusion K a)) s :=
    AlgHom.ext fun f => thetaLetter_act_baseInclusion Lt b hP hs f
  rw [e1]
  cases b
  · simp only [Bool.not_false, if_true, Bool.false_eq_true, if_false]
    rw [(TH.inv _ s hP.preservesValuation_comp_baseInclusion hs).2]; rfl
  · simp only [Bool.not_true, if_true, Bool.false_eq_true, if_false]
    rw [(TH.inv _ s hP.preservesValuation_comp_baseInclusion hs).1]; rfl

theorem familyLetter_act_not_act (hB : IsLargeHahnField k Ω) (hK : IsSmallFiniteTypeOverGround κg K) (b : Bool) (t : Fin n)
    {P : adjoinTuple K a →ₐ[k] Ω} (hP : IsIsometric P) (s s' : Fin e → Ω) :
    (Lt.φ' (!b) t).act ((Lt.φ' b t).act P s) s' = P := by
  obtain ⟨j, hj, hjP⟩ := exists_isometric_algEquiv_extending hB hK hP
  set gb : Ω ≃ₐ[k] Ω := if b then (FF t).g else (FF t).g.symm with hgb
  have hgn : ∀ z, ‖gb z‖ = ‖z‖ := norm_toAlgEquiv_ite_symm_apply (FF t) b
  have hj' : ∀ f : adjoinTuple K a, (gb.trans j) f = (Lt.φ' b t).act P s f := fun f => by
    rw [familyLetter_act_apply Lt b t s j hj hjP]; rfl
  ext f
  rw [familyLetter_act_apply Lt (!b) t s' (gb.trans j) (fun z => by simp [hj, hgn]) hj']
  rw [AlgEquiv.trans_apply, ← hjP]
  congr 1
  cases b
  · simp [hgb]
  · simp [hgb]

end

theorem evalWord_nil {X F : Type _} [Field F] {n e M : ℕ} (act : Fin n → (Fin e → F) → X → X) (z : Fin M → F) (Q : X) :
    evalWord act [] z Q = Q := rfl

theorem evalWord_cons {X F : Type _} [Field F] {n e M : ℕ} (act : Fin n → (Fin e → F) → X → X)
    (l : Fin n × (Fin e → Fin M → ℤ)) (w : LetterWord n e M) (z : Fin M → F) (Q : X) :
    evalWord act (l :: w) z Q = evalWord act w z (act l.1 (fun i => ∑ m, (l.2 i m : F) * z m) Q) := rfl

end Desingularization.LogResolution.PushedBall.ChartPointTower.IsometricLetterExtension

end WordEvaluation

section ExactWordIdentity

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.ChartPointTower.IsometricLetterExtension
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation Desingularization.LogResolution.AdditiveWords.GaussExtension Desingularization.LogResolution.AdditiveWords.GaussTupleAppend

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → AutomorphismFamily κg K a}
  {nA : ℕ} {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {e : ℕ} {Θ Θi : ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e}
  {p : ℕ}

theorem evalWord_exactWordsLeft_eq_exactWordsRight (hB : IsLargeHahnField k Ω) (hK : IsSmallFiniteTypeOverGround κg K) (hG : IsGaussTuple (normValuation Ω) K.val a 1)
    (TH : ShiftLetterData k Ω p K a FF Θ Θi) (Lt : ExtendedLetters K a FF ℓA Θ Θi) :
    ∀ r (P : adjoinTuple K a →ₐ[k] Ω) z, IsIsometricPoint (adjoinValuation K a) P → (∀ m, ‖z m‖ ≤ 1) →
    evalWord (fun i s Q => (letters Lt i).act Q s) (exactWordsLeft n nA e r) z P =
      evalWord (fun i s Q => (letters Lt i).act Q s) (exactWordsRight n nA e r) z P := by
  intro r P z hP hz
  have hPi : IsIsometric P := fun x => norm_apply_of_isIsometricPoint hP x
  have hs : ∀ i : Fin e, ‖z (Fin.castAdd e i)‖ ≤ 1 := fun i => hz _
  show _ = P
  refine Fin.addCases (fun r' => ?_) (fun t => ?_) r
  · refine Fin.addCases (fun r'' => ?_) (fun t => ?_) r'
    · fin_cases r''
      · simp only [exactWordsLeft, Fin.append_left, exactPairForm]
        change (letters Lt (thetaLetterIndex n nA false)).act ((letters Lt (thetaLetterIndex n nA true)).act P
          (fun i => ∑ m, ((paramForm e (e+e) (Fin.castAdd e) i m : ℤ) : Ω) * z m))
          (fun i => ∑ m, ((paramForm e (e+e) (Fin.castAdd e) i m : ℤ) : Ω) * z m) = P
        rw [letters_thetaIndex, letters_thetaIndex, sum_coeff_mul_eq_comp]
        exact thetaLetter_act_not_act Lt hG TH true hPi hs
      · simp only [exactWordsLeft, Fin.append_left, exactPairForm]
        change (letters Lt (thetaLetterIndex n nA true)).act ((letters Lt (thetaLetterIndex n nA false)).act P
          (fun i => ∑ m, ((paramForm e (e+e) (Fin.castAdd e) i m : ℤ) : Ω) * z m))
          (fun i => ∑ m, ((paramForm e (e+e) (Fin.castAdd e) i m : ℤ) : Ω) * z m) = P
        rw [letters_thetaIndex, letters_thetaIndex, sum_coeff_mul_eq_comp]
        exact thetaLetter_act_not_act Lt hG TH false hPi hs
    · simp only [exactWordsLeft, Fin.append_left, Fin.append_right, evalWord_cons, evalWord_nil, letters_familyIndex]
      simpa using familyLetter_act_not_act Lt hB hK true t hPi _ _
  · simp only [exactWordsLeft, Fin.append_right, evalWord_cons, evalWord_nil, letters_familyIndex]
    simpa using familyLetter_act_not_act Lt hB hK false t hPi _ _

end Desingularization.LogResolution.PushedBall.ChartPointTower.IsometricLetterExtension

end ExactWordIdentity

section DegreeBoundedPolynomials

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.ChartPointTower.IsometricLetterExtension
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions

section
variable {R : Type*} [CommRing R] {e M : ℕ}

def IsDegreeBounded (q : ℕ) (P : MvPolynomial (Fin e) (MvPolynomial (Fin M) R)) : Prop :=
  ∀ d ∈ P.support, d.degree < q ∧ (P.coeff d).totalDegree + d.degree ≤ q

theorem good_zero (q : ℕ) : IsDegreeBounded q (0 : MvPolynomial (Fin e) (MvPolynomial (Fin M) R)) := by
  intro d hd
  simp at hd

theorem good_add {q : ℕ} {P Q : MvPolynomial (Fin e) (MvPolynomial (Fin M) R)} (h1 : IsDegreeBounded q P) (h2 : IsDegreeBounded q Q) :
    IsDegreeBounded q (P + Q) := by
  intro d hd
  have hd' := MvPolynomial.support_add hd
  have hdeg : d.degree < q := by
    rcases Finset.mem_union.1 hd' with h | h
    · exact (h1 d h).1
    · exact (h2 d h).1
  have b1 : (P.coeff d).totalDegree + d.degree ≤ q := by
    by_cases h : d ∈ P.support
    · exact (h1 d h).2
    · rw [MvPolynomial.notMem_support_iff.1 h, totalDegree_zero]
      omega
  have b2 : (Q.coeff d).totalDegree + d.degree ≤ q := by
    by_cases h : d ∈ Q.support
    · exact (h2 d h).2
    · rw [MvPolynomial.notMem_support_iff.1 h, totalDegree_zero]
      omega
  refine ⟨hdeg, ?_⟩
  rw [MvPolynomial.coeff_add]
  have := totalDegree_add (P.coeff d) (Q.coeff d)
  have : max (P.coeff d).totalDegree (Q.coeff d).totalDegree + d.degree ≤ q := by
    rcases le_total (P.coeff d).totalDegree (Q.coeff d).totalDegree with h | h
    · rw [max_eq_right h]
      exact b2
    · rw [max_eq_left h]
      exact b1
  omega

theorem good_sum {ι : Type*} {q : ℕ} (s : Finset ι) (f : ι → MvPolynomial (Fin e) (MvPolynomial (Fin M) R))
    (h : ∀ i ∈ s, IsDegreeBounded q (f i)) : IsDegreeBounded q (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using good_zero q
  | insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact good_add (h x (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem good_C {q : ℕ} (hq : 0 < q) (c : MvPolynomial (Fin M) R) (hc : c.totalDegree ≤ q) :
    IsDegreeBounded q (C c : MvPolynomial (Fin e) (MvPolynomial (Fin M) R)) := by
  intro d hd
  rw [mem_support_iff, coeff_C] at hd
  split_ifs at hd with h
  · subst h
    simp [hq, hc]
  · exact absurd rfl hd

theorem good_C_mul_X_pow {q : ℕ} (c : MvPolynomial (Fin M) R) (j : Fin e) (m : ℕ) (hm : m < q)
    (hc : c.totalDegree + m ≤ q) : IsDegreeBounded q (C c * X j ^ m : MvPolynomial (Fin e) (MvPolynomial (Fin M) R)) := by
  intro d hd
  rw [C_mul_X_pow_eq_monomial, mem_support_iff, coeff_monomial] at hd
  split_ifs at hd with h
  · subst h
    rw [C_mul_X_pow_eq_monomial, coeff_monomial, if_pos rfl, Finsupp.degree_single]
    exact ⟨hm, hc⟩
  · exact absurd rfl hd

end

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω} {n : ℕ} {FF : Fin n → AutomorphismFamily κg K a}
  {nA : ℕ} {e : ℕ} {Θ Θi : ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω e} {p : ℕ}

theorem good_lowerTerms (hp : 2 ≤ p) (TH : ShiftLetterData k Ω p K a FF Θ Θi) (t : Fin n) (l : Fin e) :
    IsDegreeBounded (p ^ TH.D) (familyLowerTerms TH t l) := by
  have hq : 0 < p ^ TH.D := pos_of_ne_zero (pow_ne_zero _ (by omega))
  refine good_sum _ _ fun j _ => good_sum _ _ fun i hi => good_add ?_ ?_
  · refine good_C hq _ ?_
    have hi' : i ≤ TH.D := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_pow _ _).trans ?_
    rw [totalDegree_X, mul_one]
    exact Nat.pow_le_pow_right (by omega) hi'
  · have hi' : i ≤ TH.D := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    split_ifs with h
    · exact good_zero _
    · rcases lt_or_eq_of_le hi' with hlt | heq
      · refine good_C_mul_X_pow _ _ _ (Nat.pow_lt_pow_right (by omega) hlt) ?_
        rw [totalDegree_C, zero_add]
        exact (Nat.pow_lt_pow_right (by omega) hlt).le
      · subst heq
        have hjl : j ≠ l := fun hj => h ⟨hj, rfl⟩
        have h0 : coeffInteger TH t l (Sum.inr j) TH.D = 0 := by
          apply Subtype.ext
          apply Subtype.ext
          change (TH.ψ t l (Sum.inr j)).coeff TH.D = 0
          rw [(TH.ψ_lead t).1 l j, if_neg (Ne.symm hjl)]
        rw [h0, map_zero, map_zero, zero_mul]
        exact good_zero _

theorem nearLowerTerms_degree_lt_and_totalDegree_le (hp : 2 ≤ p) (TH : ShiftLetterData k Ω p K a FF Θ Θi) :
    ∀ r l, ∀ d ∈ (nearLowerTerms (nA := nA) TH r l).support, d.degree < p ^ TH.D ∧
      ((nearLowerTerms (nA := nA) TH r l).coeff d).totalDegree + d.degree ≤ p ^ TH.D := by
  intro r l
  refine Fin.addCases (fun r' => ?_) (fun t => ?_) r
  · refine Fin.addCases (fun r'' => ?_) (fun t => ?_) r'
    · refine Fin.addCases (fun r₃ => ?_) (fun t => ?_) r''
      · simp only [nearLowerTerms, Fin.append_left]
        exact good_zero _
      · simp only [nearLowerTerms, Fin.append_left, Fin.append_right]
        exact good_lowerTerms hp TH t l
    · simp only [nearLowerTerms, Fin.append_left, Fin.append_right]
      exact good_lowerTerms hp TH t l
  · simp only [nearLowerTerms, Fin.append_right]
    exact good_zero _

end Desingularization.LogResolution.PushedBall.ChartPointTower.IsometricLetterExtension

end DegreeBoundedPolynomials

end DegreeBoundedPolynomials

section FiniteRootsOfPowAdd

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.ChartPointTower.IsometricLetterExtension
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions

section
variable {R : Type*} [CommRing R] {F : Type u} [Field F] {e M : ℕ}

theorem totalDegree_map_lt {q : ℕ} (hq : 0 < q) {P : MvPolynomial (Fin e) (MvPolynomial (Fin M) R)} (h : IsDegreeBounded q P)
    (π : MvPolynomial (Fin M) R →+* F) : (MvPolynomial.map π P).totalDegree < q := by
  rw [totalDegree, Finset.sup_lt_iff (by simpa using hq)]
  intro d hd
  have hd' := (h d (support_map_subset _ _ hd)).1
  rw [Finsupp.degree_apply] at hd'
  exact hd'

theorem finite_setOf_pow_add_eval₂_eq_zero {q : ℕ} (hq : 0 < q) (Lo : Fin e → MvPolynomial (Fin e) (MvPolynomial (Fin M) R))
    (hLo : ∀ l, IsDegreeBounded q (Lo l)) (π : MvPolynomial (Fin M) R →+* F) :
    {z' : Fin e → F | ∀ l, z' l ^ q + eval₂ π z' (Lo l) = 0}.Finite := by
  classical
  set P : Fin e → MvPolynomial (Fin e) F := fun l => MvPolynomial.map π (Lo l) with hPdef
  set I : Ideal (MvPolynomial (Fin e) F) := Ideal.span (Set.range fun i => X i ^ q + P i) with hI
  obtain ⟨h1, h2⟩ := Desingularization.HenselianFunctions.quotientByMonicPowersFreeFinite F e q P hq (fun i => Or.inr (totalDegree_map_lt hq (hLo i) π))
  haveI := h1
  haveI := h2
  set S := {z' : Fin e → F | ∀ l, z' l ^ q + eval₂ π z' (Lo l) = 0}
  have hker : ∀ z' ∈ S, ∀ x ∈ I, (aeval z' : MvPolynomial (Fin e) F →ₐ[F] F) x = 0 := by
    intro z' hz x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨i, rfl⟩
      simp only [map_add, map_pow, aeval_X, P]
      rw [MvPolynomial.aeval_def, eval₂_map]
      simpa using hz i
    · simp
    · intro x y _ _ hx hy
      rw [map_add, hx, hy, add_zero]
    · intro c x _ hx
      rw [smul_eq_mul, map_mul, hx, mul_zero]
  let f : S → (MvPolynomial (Fin e) F ⧸ I →ₐ[F] F) := fun z =>
    Ideal.Quotient.liftₐ I (aeval z.1) (hker z.1 z.2)
  have hf : Function.Injective f := by
    intro z₁ z₂ h
    apply Subtype.ext
    funext i
    have hh := congrArg (fun g => g (Ideal.Quotient.mk I (X i))) h
    simpa [f, Ideal.Quotient.liftₐ_apply] using hh
  haveI : Finite S := Finite.of_injective f hf
  exact Set.toFinite S

end

theorem exists_common_lt_one {X : Type*} (s : Set X) (hs : s.Finite) (Pr : X → ℝ → Prop)
    (hmono : ∀ x θ θ', θ ≤ θ' → Pr x θ → Pr x θ') (h : ∀ x ∈ s, ∃ θ, θ < 1 ∧ Pr x θ) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧ ∀ x ∈ s, Pr x θ := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨0, le_rfl, zero_lt_one, fun x hx => absurd hx (Set.notMem_empty x)⟩
  | @insert x s hx hsf ih =>
    obtain ⟨θ₁, h01, h11, h21⟩ := ih fun y hy => h y (Set.mem_insert_of_mem _ hy)
    obtain ⟨θ₂, h12, h22⟩ := h x (Set.mem_insert _ _)
    refine ⟨max θ₁ θ₂, le_max_of_le_left h01, max_lt h11 h12, fun y hy => ?_⟩
    rcases hy with rfl | hy
    · exact hmono _ _ _ (le_max_right _ _) h22
    · exact hmono _ _ _ (le_max_left _ _) (h21 y hy)

end Desingularization.LogResolution.PushedBall.ChartPointTower.IsometricLetterExtension

end FiniteRootsOfPowAdd

open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.ChartPointTower.IsometricLetterExtension
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation Desingularization.LogResolution.AdditiveWords.GaussExtension Desingularization.LogResolution.AdditiveWords.GaussTupleAppend

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω}

theorem isGaussTuple_fieldRange_val {L : IntermediateField k Ω} {φ : L →ₐ[k] Ω} {M : ℕ} {b : Fin M → Ω} {ρ : Fin M → ℝ≥0}
    (hG : IsGaussTuple (normValuation Ω) φ b ρ) : IsGaussTuple (normValuation Ω) φ.fieldRange.val b ρ := by
  set ψ : L ≃ₐ[k] φ.fieldRange := AlgEquiv.ofInjectiveField φ
  have hψ : ∀ x : φ.fieldRange, φ (ψ.symm x) = (x : Ω) := fun x => by
    have := congrArg Subtype.val (ψ.apply_symm_apply x)
    exact this
  have e : ((φ : L →+* Ω).comp ((ψ.symm : φ.fieldRange →ₐ[k] L) : φ.fieldRange →+* L)) =
      (φ.fieldRange.val : φ.fieldRange →+* Ω) := by
    ext x; exact hψ x
  refine ⟨hG.1, fun p d => ?_⟩
  have h := hG.2 (MvPolynomial.map ((ψ.symm : φ.fieldRange →ₐ[k] L) : φ.fieldRange →+* L) p) d
  rw [coeff_map, eval₂_map, e] at h
  convert h using 3
  exact (hψ _).symm

def moveToLast (j : Fin N) : Fin N → Fin (N + 1) := fun i => if i = j then Fin.natAdd N 0 else Fin.castAdd 1 i

theorem emb_injective (j : Fin N) : Function.Injective (moveToLast j) := by
  intro x y h
  unfold moveToLast at h
  by_cases hx : x = j <;> by_cases hy : y = j
  · rw [hx, hy]
  · rw [if_pos hx, if_neg hy] at h
    have := congrArg Fin.val h; simp at this; omega
  · rw [if_neg hx, if_pos hy] at h
    have := congrArg Fin.val h; simp at this; omega
  · rw [if_neg hx, if_neg hy] at h
    exact Fin.castAdd_injective _ _ h

theorem append_singleton_comp_emb_eq_update (j : Fin N) (c₀ : Ω) : Fin.append a ![c₀] ∘ moveToLast j = Function.update a j c₀ := by
  funext i
  simp only [Function.comp_apply, moveToLast, Function.update]
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg h, dif_neg h, Fin.append_left]

theorem append_one_comp_emb (j : Fin N) : Fin.append (1 : Fin N → ℝ≥0) (1 : Fin 1 → ℝ≥0) ∘ moveToLast j = 1 := by
  funext i
  simp only [Function.comp_apply, moveToLast]
  split_ifs <;> simp

theorem isGaussTuple_update (hG : IsGaussTuple (normValuation Ω) K.val a 1) (χ : adjoinTuple K a →ₐ[k] Ω) (hχ : ∀ x, ‖χ x‖ = ‖(x : Ω)‖)
    (hχa : ∀ i, χ ⟨a i, mem_adjoinTuple K a i⟩ = a i) {L₂ : IntermediateField k Ω} (hL : χ.fieldRange ≤ L₂) {c₀ : Ω}
    (hc : IsGaussTuple (normValuation Ω) L₂.val ![c₀] 1) (j : Fin N) :
    IsGaussTuple (normValuation Ω) (χ.comp (baseInclusion K a)) (Function.update a j c₀) 1 := by
  have h1 := isGaussTuple_comp_of_isometry (le_sup_left : K ≤ adjoinTuple K a) (mem_adjoinTuple K a) hG χ hχ
  simp only [hχa] at h1
  set E := (χ.comp (baseInclusion K a)).fieldRange
  have h2 : IsGaussTuple (normValuation Ω) E.val a 1 := isGaussTuple_fieldRange_val h1
  have hE : E ⊔ adjoin k (Set.range a) ≤ L₂ := by
    refine sup_le ?_ ?_
    · intro y hy
      obtain ⟨x, rfl⟩ := AlgHom.mem_fieldRange.1 hy
      exact hL (AlgHom.mem_fieldRange.2 ⟨baseInclusion K a x, rfl⟩)
    · rw [adjoin_le_iff]; rintro _ ⟨i, rfl⟩; exact hL (AlgHom.mem_fieldRange.2 ⟨⟨a i, mem_adjoinTuple K a i⟩, hχa i⟩)
  have h3 : IsGaussTuple (normValuation Ω) (E ⊔ adjoin k (Set.range a)).val ![c₀] 1 := isGaussTuple_mono hE hc
  have h4 := PushedFamilies.isGaussTuple_append h2 h3
  have h5 : IsGaussTuple (normValuation Ω) (χ.comp (baseInclusion K a)) (Fin.append a ![c₀]) (Fin.append 1 1) :=
    isGaussTuple_of_forall_mem (fun x => AlgHom.mem_fieldRange.2 ⟨x, rfl⟩) h4
  have h6 := isGaussTuple_comp_of_injective h5 (emb_injective j)
  rwa [append_singleton_comp_emb_eq_update, append_one_comp_emb] at h6

theorem gaussAt_of_isGaussTuple (L : IntermediateField k Ω) {M : ℕ} {z : Fin M → Ω} (hG : IsGaussTuple (normValuation Ω) L.val z 1) :
    Desingularization.HenselianFunctions.IsGaussPoint (restrictPoint L.val (Desingularization.restrict (normValuation Ω) L).integer) z := by
  have hn := (norm_eq_and_le_of_isGaussTuple hG)
  refine ⟨fun i => (hn.1 i).le.trans (by simp), fun q d => ?_⟩
  have h := hn.2 (MvPolynomial.map (Desingularization.restrict (normValuation Ω) L).integer.subtype q) d
  rw [coeff_map, eval₂_map] at h
  have e1 : ‖∏ i, z i ^ d i‖ = 1 := by simp [norm_prod, norm_pow, hn.1]
  rw [e1, mul_one] at h
  exact h

theorem isSmall_adjoin_sup_fieldRange (hK : IsSmallFiniteTypeOverGround κg K) {M : ℕ} (s : Fin M → Ω) (χ : adjoinTuple K a →ₐ[k] Ω) :
    IsSmall ((adjoinTuple K a ⊔ adjoin k (Set.range s)) ⊔ χ.fieldRange) :=
  ((hK.2.adjoinTuple a).adjoinTuple s).sup ((hK.2.adjoinTuple a).fieldRange χ)

end Desingularization.LogResolution.PushedBall.ChartPointTower.IsometricLetterExtension
