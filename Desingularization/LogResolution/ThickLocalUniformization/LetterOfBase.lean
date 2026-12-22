module

public import Desingularization.LogResolution.HahnFieldEmbeddings.HenselSolutions
public import Desingularization.LogResolution.StableChartRefinement.ChartAtlasPoints
public import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HahnFieldEmbeddings.ClosedSubringPBasis
public import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HahnFieldEmbeddings.ExtensionWithPointLetters

@[expose] public section

section ChartParamPullback

section TaylorMapPoints

open MvPolynomial
open scoped NNReal

namespace Desingularization.LogResolution.ThickLocalUniformization.TaylorPullback
universe u
open Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords Desingularization.LogResolution.AdditiveWords.LetterSetup Desingularization.AbsorbingWords.ContinuousExtensionToClosure

theorem isFFiniteField_of_taylorDatum {g : Type u} [Field g] {p e : ℕ} [Fact p.Prime] [CharP g p] (t : Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.TaylorDatum g p e) :
    Desingularization.LogResolution.PushedBall.IsFFiniteField g := by
  classical
  have hc : ringChar g = p := ringChar.eq g p
  let mono : (Fin e → Fin p) → g := fun I => ∏ b, t.s b ^ (I b : ℕ)
  refine ⟨Field.toIsField g, hc ▸ (Fact.out : p.Prime), Finset.univ.image mono, fun c => ?_⟩
  obtain ⟨a, ha⟩ := t.pb c
  refine ⟨fun i => ∑ I ∈ Finset.univ.filter (fun I => mono I = i), a I, ?_⟩
  rw [hc]
  have e1 : ∀ i, (∑ I ∈ Finset.univ.filter (fun I => mono I = i), a I) ^ p * i =
      ∑ I ∈ Finset.univ.filter (fun I => mono I = i), mono I * a I ^ p := fun i => by
    rw [sum_pow_char, Finset.sum_mul]
    refine Finset.sum_congr rfl fun I hI => ?_
    rw [(Finset.mem_filter.1 hI).2, mul_comm]
  simp_rw [e1]
  rw [Finset.sum_fiberwise_of_maps_to (fun I _ => Finset.mem_image_of_mem mono (Finset.mem_univ I))]
  exact ha

theorem isFFiniteSubfield_fieldRange {g K : Type u} [Field g] [Field K] [Algebra g K] {p e : ℕ} [Fact p.Prime] [CharP g p]
    (t : Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.TaylorDatum g p e) : Desingularization.LogResolution.PushedBall.IsFFiniteSubfield (algebraMap g K).fieldRange :=
  Desingularization.LogResolution.PushedBall.IsPresentedFunction.RingEquivTransfer.of_ringEquiv
    (RingEquiv.ofBijective (algebraMap g K).rangeRestrictField
      ⟨(algebraMap g K).rangeRestrictField.injective, fun ⟨_, y, hy⟩ => ⟨y, Subtype.ext hy⟩⟩)
    (isFFiniteField_of_taylorDatum t)

section
variable {k g K κ : Type u} [Field k] [Field g] [Field K] [Field κ] [Algebra k g] [Algebra g K] [Algebra k K]
  [Algebra k κ] {v : AbsoluteValue K ℝ} {N : ℕ} {U : MvPolynomial (Fin N) K}

theorem norm_pointOf_sub_le_of_endPoint_mem (B : GaussBase k κ v U) {x : K} (hx : B.W₀ x ∈ B.closureSubring) {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} {c : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ}
    (h : LetterSetup.IsAdmissible v U Q c) : ‖B.pointOf h x - Q x‖ ≤ ‖B.W₀ x - B.P₀ x‖ := by
  rw [B.pointOf_eq_closureEval_of_mem h x hx, ← closureEval_algHom_apply B.adm B.gauss h x, ← map_sub]
  exact norm_closureEval_le B.adm B.gauss h _

theorem pointOf_algebraMap_eq_tsum_taylorMap (B : GaussBase k κ v U) {p e : ℕ} [Fact p.Prime] [CharP g p] (t : Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.TaylorDatum g p e)
    (hT : ∀ c : g, B.W₀ (algebraMap g K c) ∈ B.closureSubring) {θ : ℝ} (hθ : θ < 1)
    (hl : ∀ c : g, ‖B.W₀ (algebraMap g K c) - B.P₀ (algebraMap g K c)‖ ≤ θ)
    {Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hQ : ∀ c : g, ‖Q (algebraMap g K c)‖ ≤ 1) {c' : Fin N → Desingularization.AbsorbingWords.RealHahnSeries κ} (h : LetterSetup.IsAdmissible v U Q c') (c : g) :
    B.pointOf h (algebraMap g K c) = ∑' d : Fin e →₀ ℕ, Q (algebraMap g K (t.T c d)) *
      ∏ i, (B.pointOf h (algebraMap g K (t.s i)) - Q (algebraMap g K (t.s i))) ^ d i :=
  Desingularization.LogResolution.ThickLocalUniformization.GaussBounds.eq_tsum_taylorMap_of_norm_sub_le t ((Q : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ).comp (algebraMap g K)) ((B.pointOf h : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ).comp (algebraMap g K))
    hQ θ hθ (fun c => (norm_pointOf_sub_le_of_endPoint_mem B (hT c) h).trans (hl c)) c

end

section
variable {K F g : Type u} [Field K] [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F]
  [Field g] [Algebra g K]

open Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.IsPresentedFunction in
theorem isPresentedFunctionWithResidue_tsum_taylorMap {p e : ℕ} [Fact p.Prime] [CharP g p] (t : Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.TaylorDatum g p e) (v' : Valuation K ℝ≥0)
    (hVg : ∀ c : g, v' (algebraMap g K c) ≤ 1)
    (σ : Fin e → (MvPolynomial (Fin 1) v'.integer →+* F) → F) (a : Fin e → MvPolynomial (Fin 1) v'.integer)
    (ha : ∀ b, a b ∈ Desingularization.HenselianFunctions.maximalIdealMvPolynomial v' v'.integer 1)
    (hσ : ∀ b, IsPresentedFunctionWithResidue (groundPolynomial (algebraMap g K).fieldRange v'.integer 1) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v' v'.integer 1) (σ b) (a b))
    (c : g) :
    IsPresentedFunctionWithResidue (groundPolynomial (algebraMap g K).fieldRange v'.integer 1) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v' v'.integer 1)
      (fun π => ∑' d : Fin e →₀ ℕ, π (C ⟨algebraMap g K (t.T c d), hVg _⟩) * ∏ b, σ b π ^ d b)
      (C ⟨algebraMap g K c, hVg c⟩) := by
  let ι : g →+* v'.integer := (algebraMap g K).codRestrict v'.integer fun x => hVg x
  letI : Algebra g (MvPolynomial (Fin 1) v'.integer) := (C.comp ι).toAlgebra
  have hal : ∀ x : g, algebraMap g (MvPolynomial (Fin 1) v'.integer) x = C ⟨algebraMap g K x, hVg x⟩ :=
    fun _ => rfl
  have hle : (algebraMap g K).fieldRange.toSubring ≤ v'.integer := by
    rintro _ ⟨x, rfl⟩; exact hVg x
  have hOK : IsGround (groundPolynomial (algebraMap g K).fieldRange v'.integer 1) := (isGround_groundPolynomial_iff hle 1).2 (isFFiniteSubfield_fieldRange t)
  have hto : ∀ x ∈ groundPolynomial (algebraMap g K).fieldRange v'.integer 1, ∃ y : g, algebraMap g _ y = x := by
    rintro _ ⟨r, ⟨y, hy⟩, rfl⟩
    exact ⟨y, by rw [hal]; congr 1; exact Subtype.ext hy⟩
  have hH := Desingularization.LogResolution.ThickLocalUniformization.henselValues.isPresentedFunctionWithResidue_tsum (κ := g) t σ a ha (fun b => overField_of_ground_le_range g hto (hσ b)) (t.T c)
  rw [Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.TaylorDatum.const] at hH
  simp only [hal] at hH
  exact of_overField_of_range_le_ground (κ := g) hOK (fun y => ⟨⟨algebraMap g K y, hVg y⟩, ⟨y, rfl⟩, (hal y).symm⟩) hH

end

section
variable {K F : Type u} [Field K] [NormedField F] [IsUltrametricDist F] [CompleteSpace F] {v' : Valuation K ℝ≥0}
  {e : ℕ}

open Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions in
theorem mem_maximalIdealMvPolynomial_of_coeff_lt_one {a : MvPolynomial (Fin e) v'.integer} (h : ∀ d, v' ((a.coeff d : v'.integer) : K) < 1) :
    a ∈ Desingularization.HenselianFunctions.maximalIdealMvPolynomial v' v'.integer e := by
  rw [a.as_sum]
  refine Ideal.sum_mem _ fun d _ => ?_
  have : monomial d (a.coeff d) = C (a.coeff d) * monomial d 1 := by rw [C_mul_monomial, mul_one]
  rw [this]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨_, h d, rfl⟩)

open Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions in
theorem mem_maximalIdealMvPolynomial_of_isGaussPoint {gr : Subring (MvPolynomial (Fin e) v'.integer)} (Q : v'.integer →+* F)
    (hQ : ∀ r : v'.integer, ‖Q r‖₊ = v' r) (s : Fin e → F) (hG : Desingularization.HenselianFunctions.IsGaussPoint Q s)
    {f : (MvPolynomial (Fin e) v'.integer →+* F) → F} {a : MvPolynomial (Fin e) v'.integer}
    (hf : IsPresentedFunctionWithResidue gr (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v' v'.integer e) f a) (hs : ‖f (Desingularization.HenselianFunctions.evalPoint Q s)‖ < 1) : a ∈ Desingularization.HenselianFunctions.maximalIdealMvPolynomial v' v'.integer e := by
  have hQr : ∀ r : v'.integer, ‖Q r‖ = v' r := fun r => by rw [← coe_nnnorm, hQ r]
  have hadm : Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v' v'.integer e) (Desingularization.HenselianFunctions.evalPoint Q s) :=
    PointExtension.isAdmissible_evalPoint_of_norm_le_one (v := v') v'.integer Q (fun r => ⟨by rw [hQr]; exact_mod_cast r.2,
      fun h => by rw [hQr]; exact_mod_cast h⟩) s hG.1
  have h1 := (IsPresentedFunction.norm_sub_lt_one_and_norm_le_one hf _ hadm).1
  have h2 : ‖Desingularization.HenselianFunctions.evalPoint Q s a‖ < 1 := by
    have e1 : Desingularization.HenselianFunctions.evalPoint Q s a = f (Desingularization.HenselianFunctions.evalPoint Q s) - (f (Desingularization.HenselianFunctions.evalPoint Q s) - Desingularization.HenselianFunctions.evalPoint Q s a) := by ring
    rw [e1]
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (by rw [norm_neg]; exact max_lt hs h1)
  refine mem_maximalIdealMvPolynomial_of_coeff_lt_one fun d => ?_
  have := (hG.2 a d).trans_lt h2
  rw [hQr] at this
  exact_mod_cast this

end

end Desingularization.LogResolution.ThickLocalUniformization.TaylorPullback

end TaylorMapPoints

section ChartParamPullback

open MvPolynomial
open scoped NNReal

namespace Desingularization.LogResolution.ThickLocalUniformization.TaylorPullback
universe u
open Desingularization.LogResolution Desingularization Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords Desingularization.LogResolution.AdditiveWords.LetterSetup Desingularization.AbsorbingWords.ContinuousExtensionToClosure Desingularization.LogResolution.AdditiveWords.ClosureEvaluation

section
variable {k K κ : Type u} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k κ]
  {v' : Valuation K ℝ≥0} {n : ℕ}

noncomputable def pullbackVars (α : Fin n → v'.integer) (ui : v'.integer) :
    Option (Fin (n + 1)) → MvPolynomial (Fin 1) v'.integer := fun o =>
  Option.elim o (C ui) (Fin.snoc (α := fun _ => MvPolynomial (Fin 1) v'.integer)
    (fun j => C (α j)) (X 0))

noncomputable def pullbackHom (α : Fin n → v'.integer) (ui : v'.integer) :
    MvPolynomial (Option (Fin (n + 1))) v'.integer →+* MvPolynomial (Fin 1) v'.integer :=
  eval₂Hom C (pullbackVars α ui)

noncomputable def chartParams (P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (α : Fin n → v'.integer) (t : Desingularization.AbsorbingWords.RealHahnSeries κ) : Fin (n + 1) → Desingularization.AbsorbingWords.RealHahnSeries κ :=
  Fin.snoc (α := fun _ => Desingularization.AbsorbingWords.RealHahnSeries κ) (fun i => P ((α i : v'.integer) : K)) t

theorem restrictPoint_eval (P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (g : Fin n → v'.integer) (p : MvPolynomial (Fin n) v'.integer) :
    PushedBall.restrictPoint P v'.integer (eval g p) = eval₂ (PushedBall.restrictPoint P v'.integer) (fun i => PushedBall.restrictPoint P v'.integer (g i)) p := by
  change (PushedBall.restrictPoint P v'.integer) (eval₂ (RingHom.id _) g p) = _
  rw [eval₂_comp_left]; rfl

theorem evalPoint_comp_pullbackHom (α : Fin n → v'.integer) (ui : v'.integer)
    (U₀ : MvPolynomial (Fin n) v'.integer) (hui : ui * eval α U₀ = 1)
    (P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (s : Fin 1 → Desingularization.AbsorbingWords.RealHahnSeries κ) :
    (Desingularization.HenselianFunctions.evalPoint (PushedBall.restrictPoint P v'.integer) s).comp (pullbackHom α ui) =
      pointAway v' (rename Fin.castSucc U₀) P (chartParams P α (s 0)) := by
  have hev : eval₂ (PushedBall.restrictPoint P v'.integer) (chartParams P α (s 0)) (rename Fin.castSucc U₀) =
      PushedBall.restrictPoint P v'.integer (eval α U₀) := by
    rw [eval₂_rename, restrictPoint_eval]
    congr 1
    funext j
    simp [chartParams, PushedBall.restrictPoint]
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun o => ?_)
  · simp [pullbackHom, Desingularization.HenselianFunctions.evalPoint, pointAway_C, PushedBall.restrictPoint]
  · cases o with
    | none =>
      rw [pointAway_X_none, hev]
      have e := congrArg (PushedBall.restrictPoint P v'.integer) hui
      rw [map_mul, map_one] at e
      rw [← eq_inv_of_mul_eq_one_left e]
      simp [pullbackHom, pullbackVars, Desingularization.HenselianFunctions.evalPoint]
    | some i =>
      rw [pointAway_X_some]
      induction i using Fin.lastCases with
      | last => simp [pullbackHom, pullbackVars, Desingularization.HenselianFunctions.evalPoint, chartParams]
      | cast j => simp [pullbackHom, pullbackVars, Desingularization.HenselianFunctions.evalPoint, chartParams, PushedBall.restrictPoint]

theorem coe_eval_eq_eval_map (U₀ : MvPolynomial (Fin n) v'.integer) (α : Fin n → v'.integer) :
    ((eval α U₀ : v'.integer) : K) = eval (fun i => ((α i : v'.integer) : K)) (map v'.integer.subtype U₀) := by
  change v'.integer.subtype (eval₂ (RingHom.id _) _ U₀) = _
  rw [eval₂_comp_left, eval_map, RingHom.comp_id]
  rfl

end

section
variable {k K κ : Type u} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k κ]
  {v : AbsoluteValue K ℝ} {v' : Valuation K ℝ≥0} {n : ℕ}

theorem isAdmissible_chartParams (hv : ∀ f, v f = v' f) (U₀ : MvPolynomial (Fin n) v'.integer)
    (α : Fin n → v'.integer) (hα : v' ((eval α U₀ : v'.integer) : K) = 1)
    {P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hP : ∀ f, ‖P f‖ = v f) {t : Desingularization.AbsorbingWords.RealHahnSeries κ} (ht : ‖t‖ ≤ 1) :
    IsAdmissible v (rename Fin.castSucc (map v'.integer.subtype U₀)) P (chartParams P α t) := by
  refine ⟨hP, fun i => ?_, ?_⟩
  · induction i using Fin.lastCases with
    | last => simpa [chartParams] using ht
    | cast j =>
      simp only [chartParams, Fin.snoc_castSucc]
      rw [hP, hv]
      exact_mod_cast (α j).2
  · rw [evalAt_eq_eval₂, eval₂_rename]
    have : eval₂ (P : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ) (chartParams P α t ∘ Fin.castSucc) (map v'.integer.subtype U₀) =
        P ((eval α U₀ : v'.integer) : K) := by
      rw [coe_eval_eq_eval_map]
      change _ = (P : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ) (eval₂ (RingHom.id _) _ _)
      rw [eval₂_comp_left, RingHom.comp_id]
      congr 1
      funext i
      simp [chartParams]
    rw [this, hP, hv, hα]; simp

theorem pullbackHom_rename (α : Fin n → v'.integer) (ui : v'.integer)
    (U₀ : MvPolynomial (Fin n) v'.integer) :
    pullbackHom α ui (rename some (rename Fin.castSucc U₀)) = C (eval α U₀) := by
  rw [pullbackHom, coe_eval₂Hom, rename_rename, eval₂_rename]
  change _ = C (eval₂ (RingHom.id _) _ U₀)
  rw [eval₂_comp_left, RingHom.comp_id]
  congr 1
  funext j
  simp [pullbackVars]

variable {U₀ : MvPolynomial (Fin n) v'.integer}

theorem rename_castSucc_map_subtype (U₀ : MvPolynomial (Fin n) v'.integer) :
    rename Fin.castSucc (map v'.integer.subtype U₀) = map v'.integer.subtype (rename Fin.castSucc U₀) :=
  (map_rename _ _ _).symm

theorem isGaussPoint_restrictPoint_baseParams_last (B : LetterSetup.GaussBase k κ v (rename Fin.castSucc (map v'.integer.subtype U₀))) :
    Desingularization.HenselianFunctions.IsGaussPoint (PushedBall.restrictPoint B.P₀ v'.integer) (fun _ : Fin 1 => B.c₀ (Fin.last n)) := by
  refine ⟨fun _ => B.adm.norm_c _, fun p d => ?_⟩
  have := B.gauss.2 (rename (fun _ : Fin 1 => Fin.last n) (map v'.integer.subtype p))
    (d.mapDomain (fun _ : Fin 1 => Fin.last n))
  rw [coeff_rename_mapDomain _ (fun a b _ => Subsingleton.elim a b), coeff_map, eval₂_rename,
    eval₂_map] at this
  exact this

end

end Desingularization.LogResolution.ThickLocalUniformization.TaylorPullback

end ChartParamPullback

end ChartParamPullback

section ParametrizedPointMap

section HenselRepresentation

open MvPolynomial
open scoped NNReal

namespace Desingularization.LogResolution.ThickLocalUniformization.TaylorPullback
universe u
open Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords Desingularization.LogResolution.AdditiveWords.LetterSetup Desingularization.AbsorbingWords.ContinuousExtensionToClosure Desingularization.LogResolution.AdditiveWords.ClosureEvaluation Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses

section
variable {k g K κ : Type u} [Field k] [Field g] [Field K] [Field κ] [Algebra k g] [Algebra g K] [Algebra k K]
  [Algebra k κ] {v : AbsoluteValue K ℝ} {v' : Valuation K ℝ≥0} {n : ℕ} {U₀ : MvPolynomial (Fin n) v'.integer}

def HasHenselRepresentation (B : LetterSetup.GaussBase k κ v (rename Fin.castSucc (map v'.integer.subtype U₀))) (α : Fin n → v'.integer)
    (x : K) : Prop :=
  ∃ G : (MvPolynomial (Fin 1) v'.integer →+* Desingularization.AbsorbingWords.RealHahnSeries κ) → Desingularization.AbsorbingWords.RealHahnSeries κ,
    IsPresentedFunction (groundPolynomial (algebraMap g K).fieldRange v'.integer 1) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v' v'.integer 1) G ∧
    ∀ (P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (s : Fin 1 → Desingularization.AbsorbingWords.RealHahnSeries κ)
      (h : LetterSetup.IsAdmissible v (rename Fin.castSucc (map v'.integer.subtype U₀)) P (chartParams P α (s 0))),
      B.pointOf h x = G (Desingularization.HenselianFunctions.evalPoint (restrictPoint P v'.integer) s)

theorem evalPoint_C (P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (s : Fin 1 → Desingularization.AbsorbingWords.RealHahnSeries κ) (r : v'.integer) :
    Desingularization.HenselianFunctions.evalPoint (restrictPoint P v'.integer) s (C r) = P r := by simp [Desingularization.HenselianFunctions.evalPoint, restrictPoint]

theorem valuation_le_one_and_mem_preimageClosure_of_mem_adjoin [IsAlgClosed κ] (hv : ∀ f, v f = v' f)
    (B : LetterSetup.GaussBase k κ v (rename Fin.castSucc (map v'.integer.subtype U₀))) {A : Finset K}
    {p e : ℕ} [Fact p.Prime] [CharP g p] (t : Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.TaylorDatum g p e) (hsA : ∀ b, algebraMap g K (t.s b) ∈ A)
    (gP : ∀ c : g, ‖B.P₀ (algebraMap g K c)‖ ≤ 1) {θ : ℝ} (hθ : θ < 1)
    (hl : ∀ c : g, ‖B.W₀ (algebraMap g K c) - B.P₀ (algebraMap g K c)‖ ≤ θ) (α : Fin n → v'.integer)
    (hα : v' ((eval α U₀ : v'.integer) : K) = 1)
    (hAG : ∀ a ∈ A, v' a ≤ 1 ∧ B.W₀ a ∈ B.closureSubring ∧ HasHenselRepresentation (g := g) B α a) (x : K)
    (hx : x ∈ Algebra.adjoin g (A : Set K)) : v' x ≤ 1 ∧ x ∈ B.preimageClosure ∧ HasHenselRepresentation (g := g) B α x := by
  classical
  haveI : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
  have hVg : ∀ c : g, v' (algebraMap g K c) ≤ 1 := fun c => by
    have := gP c; rw [B.adm.norm_Q, hv] at this; exact_mod_cast this
  have hPr : ∀ {P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ}, (∀ f, ‖P f‖ = v f) → ∀ c : g, ‖P (algebraMap g K c)‖ ≤ 1 := fun hP c => by
    rw [hP, ← B.adm.norm_Q]; exact gP c
  haveI : CharP (Desingularization.AbsorbingWords.RealHahnSeries κ) p := charP_of_injective_ringHom
    (f := (B.P₀ : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ).comp (algebraMap g K)) ((B.P₀ : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ).comp (algebraMap g K)).injective p
  have hT : ∀ c : g, B.W₀ (algebraMap g K c) ∈ B.closureSubring :=
    apply_mem_closedSubring_of_pBasis_mem t (Desingularization.AbsorbingWords.ContinuousExtensionToClosure.isClosed_rangeClosure _) (π := (B.P₀ : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ).comp (algebraMap g K))
      (χ := (B.W₀ : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ).comp (algebraMap g K)) (fun c => apply_mem_rangeClosure B.adm _)
      (fun c => by
        show ‖B.W₀ (algebraMap g K c)‖ ≤ 1
        rw [B.sg.norm_eq]; exact gP c) hθ hl (fun b => (hAG _ (hsA b)).2.1)
  choose G hG hGv using fun b => (hAG _ (hsA b)).2.2
  choose a ha using hG
  let σ : Fin e → (MvPolynomial (Fin 1) v'.integer →+* Desingularization.AbsorbingWords.RealHahnSeries κ) → Desingularization.AbsorbingWords.RealHahnSeries κ := fun b π =>
    G b π - π (C ⟨algebraMap g K (t.s b), hVg _⟩)
  have hσ : ∀ b, IsPresentedFunctionWithResidue (groundPolynomial (algebraMap g K).fieldRange v'.integer 1) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v' v'.integer 1) (σ b)
      (a b + -C ⟨algebraMap g K (t.s b), hVg _⟩) := fun b =>
    IsPresentedFunction.congr (IsPresentedFunction.add (ha b) (IsPresentedFunction.neg (IsPresentedFunction.const _))) (fun π _ => sub_eq_add_neg _ _)
  have h₁ := isAdmissible_chartParams hv U₀ α hα B.adm.norm_Q (B.adm.norm_c (Fin.last n))
  have hσm : ∀ b, a b + -C ⟨algebraMap g K (t.s b), hVg _⟩ ∈ Desingularization.HenselianFunctions.maximalIdealMvPolynomial v' v'.integer 1 := fun b => by
    have hP₀ : ∀ r : v'.integer, ‖restrictPoint B.P₀ v'.integer r‖₊ = v' r := fun r =>
      NNReal.eq (by rw [coe_nnnorm]; exact (B.adm.norm_Q r).trans (hv r))
    refine mem_maximalIdealMvPolynomial_of_isGaussPoint _ hP₀ _ (isGaussPoint_restrictPoint_baseParams_last B) (hσ b) ?_
    have e1 : σ b (Desingularization.HenselianFunctions.evalPoint (restrictPoint B.P₀ v'.integer) fun _ => B.c₀ (Fin.last n)) =
        B.pointOf h₁ (algebraMap g K (t.s b)) - B.P₀ (algebraMap g K (t.s b)) := by
      simp only [σ]; rw [evalPoint_C, ← hGv b B.P₀ _ h₁]
    rw [e1]
    exact (norm_pointOf_sub_le_of_endPoint_mem B (hT _) h₁).trans_lt ((hl _).trans_lt hθ)
  induction hx using Algebra.adjoin_induction with
  | mem a' ha' =>
    obtain ⟨h1, h2, h3⟩ := hAG a' ha'
    exact ⟨h1, h2, h3⟩
  | algebraMap c =>
    refine ⟨hVg c, hT c, _, ⟨_, isPresentedFunctionWithResidue_tsum_taylorMap t v' hVg σ _ hσm hσ c⟩, fun P s h => ?_⟩
    have hP : ∀ f, ‖P f‖ = v f := h.norm_Q
    rw [pointOf_algebraMap_eq_tsum_taylorMap B t hT hθ hl (hPr hP) h c]
    refine tsum_congr fun d => ?_
    rw [evalPoint_C]
    congr 1
    refine Finset.prod_congr rfl fun b _ => ?_
    simp only [σ]
    rw [evalPoint_C, ← hGv b P s h]
  | add x y _ _ hx hy =>
    obtain ⟨hx1, hxK, Gx, ⟨ax, hGx⟩, hxG⟩ := hx
    obtain ⟨hy1, hyK, Gy, ⟨ay, hGy⟩, hyG⟩ := hy
    refine ⟨(v'.integer.add_mem hx1 hy1 :), add_mem hxK hyK, _,
      ⟨_, IsPresentedFunction.add hGx hGy⟩, fun P s h => ?_⟩
    rw [map_add, hxG P s h, hyG P s h]
  | mul x y _ _ hx hy =>
    obtain ⟨hx1, hxK, Gx, ⟨ax, hGx⟩, hxG⟩ := hx
    obtain ⟨hy1, hyK, Gy, ⟨ay, hGy⟩, hyG⟩ := hy
    refine ⟨(v'.integer.mul_mem hx1 hy1 :), mul_mem hxK hyK, _,
      ⟨_, IsPresentedFunction.mul hGx hGy⟩, fun P s h => ?_⟩
    rw [map_mul, hxG P s h, hyG P s h]

theorem exists_pointOf_eq_mul_one_add_of_mem_adjoin [IsAlgClosed κ] (hv : ∀ f, v f = v' f) (hr : ∃ r : K, r ≠ 0 ∧ v' r < 1)
    (B : LetterSetup.GaussBase k κ v (rename Fin.castSucc (map v'.integer.subtype U₀))) {A : Finset K}
    {p e : ℕ} [Fact p.Prime] [CharP g p] (t : Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.TaylorDatum g p e) (hsA : ∀ b, algebraMap g K (t.s b) ∈ A)
    (gP : ∀ c : g, ‖B.P₀ (algebraMap g K c)‖ ≤ 1) {θ : ℝ} (hθ : θ < 1)
    (hl : ∀ c : g, ‖B.W₀ (algebraMap g K c) - B.P₀ (algebraMap g K c)‖ ≤ θ) (α : Fin n → v'.integer)
    (hα : v' ((eval α U₀ : v'.integer) : K) = 1)
    (hAG : ∀ a ∈ A, v' a ≤ 1 ∧ B.W₀ a ∈ B.closureSubring ∧ HasHenselRepresentation (g := g) B α a) (x : K)
    (hx : x ∈ Algebra.adjoin g (A : Set K)) (hx0 : x ≠ 0) :
    ∃ f' : (MvPolynomial (Fin 1) v'.integer →+* Desingularization.AbsorbingWords.RealHahnSeries κ) → Desingularization.AbsorbingWords.RealHahnSeries κ,
      IsPresentedFunctionWithResidue (groundPolynomial (algebraMap g K).fieldRange v'.integer 1) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v' v'.integer 1) f' 0 ∧
      ∀ (P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (s : Fin 1 → Desingularization.AbsorbingWords.RealHahnSeries κ) (hP : ∀ f, ‖P f‖ = v f) (hs : ‖s 0‖ ≤ 1),
        B.pointOf (isAdmissible_chartParams hv U₀ α hα hP hs) x = P x * (1 + f' (Desingularization.HenselianFunctions.evalPoint (restrictPoint P v'.integer) s)) := by
  obtain ⟨hxV, hMemPreimageClosure, G, ⟨a, hG⟩, hGv⟩ := valuation_le_one_and_mem_preimageClosure_of_mem_adjoin hv B t hsA gP hθ hl α hα hAG x hx
  let ϖ : v'.integer := ⟨x, hxV⟩
  let f : (MvPolynomial (Fin 1) v'.integer →+* Desingularization.AbsorbingWords.RealHahnSeries κ) → Desingularization.AbsorbingWords.RealHahnSeries κ := fun π => G π - π (C ϖ)
  have hf : IsPresentedFunction (groundPolynomial (algebraMap g K).fieldRange v'.integer 1) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v' v'.integer 1) f :=
    ⟨_, IsPresentedFunction.congr (IsPresentedFunction.add hG (IsPresentedFunction.neg (IsPresentedFunction.const (C ϖ)))) (fun π _ => sub_eq_add_neg _ _)⟩
  haveI : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
  have hO : PresentedFunctionOverconvergence.{u} := presentedFunctionOverconvergence_of_descendsToCharts fun K _ v γ hγ _ F _ _ _ _ e f hf =>
    Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions.Overconvergence.hasOverconvergenceRescaling K v γ hγ F e f hf
  have hVg : ∀ c : g, v' (algebraMap g K c) ≤ 1 := fun c => by
    have := gP c; rw [B.adm.norm_Q, hv] at this; exact_mod_cast this
  have hγ : ∀ c ∈ (algebraMap g K).fieldRange, c ≠ 0 → v' c = 1 := by
    rintro _ ⟨c, rfl⟩ hc
    have hc' : c ≠ 0 := fun h => hc (by rw [h, map_zero])
    refine le_antisymm (hVg c) ?_
    have h2 := hVg c⁻¹
    rw [map_inv₀, map_inv₀] at h2
    have hpos : 0 < v' (algebraMap g K c) := v'.pos_iff.2 hc
    exact (inv_le_one₀ hpos).1 h2
  have hγV : (algebraMap g K).fieldRange.toSubring ≤ v'.integer := by
    rintro _ ⟨c, rfl⟩; exact hVg c
  have hP₀ : ∀ r : v'.integer, ‖restrictPoint B.P₀ v'.integer r‖₊ = v' r := fun r =>
    NNReal.eq (by rw [coe_nnnorm]; exact (B.adm.norm_Q r).trans (hv r))
  have h₁ := isAdmissible_chartParams hv U₀ α hα B.adm.norm_Q (B.adm.norm_c (Fin.last n))
  have hθ' : ‖f (Desingularization.HenselianFunctions.evalPoint (restrictPoint B.P₀ v'.integer) fun _ => B.c₀ (Fin.last n))‖₊ ≤ ‖B.W₀ x - B.P₀ x‖₊ := by
    rw [← NNReal.coe_le_coe, coe_nnnorm, coe_nnnorm]
    have e : f (Desingularization.HenselianFunctions.evalPoint (restrictPoint B.P₀ v'.integer) fun _ => B.c₀ (Fin.last n)) = B.pointOf h₁ x - B.P₀ x := by
      simp only [f]
      rw [← hGv B.P₀ _ h₁]
      simp [Desingularization.HenselianFunctions.evalPoint, restrictPoint, ϖ]
    rw [e]
    exact norm_pointOf_sub_le_of_endPoint_mem (k := k) B hMemPreimageClosure h₁
  have hθϖ : ‖B.W₀ x - B.P₀ x‖₊ < v' (ϖ : K) := by
    rw [← NNReal.coe_lt_coe, coe_nnnorm]
    have := B.sg x hx0
    rwa [B.adm.norm_Q, hv] at this
  obtain ⟨ρ, hρ, hν⟩ := hO K v' (algebraMap g K).fieldRange hγ (Desingularization.AbsorbingWords.RealHahnSeries κ) 1 f hf _ _ _ ϖ hP₀ (isGaussPoint_restrictPoint_baseParams_last B) hθ'
    hθϖ hr
  obtain ⟨S, hS, hR⟩ := hν 1 (by simpa using hρ)
  obtain ⟨f', hf'0, hf'⟩ := hR v'.integer le_rfl hγV (fun r hr => hS r hr)
  refine ⟨f', hf'0, fun P s hP hs => ?_⟩
  have hiso : ∀ r : v'.integer, ‖restrictPoint P v'.integer r‖₊ = v' r := fun r =>
    NNReal.eq (by rw [coe_nnnorm]; exact (hP r).trans (hv r))
  have hs' : ∀ i, ‖s i‖ ≤ 1 := fun i => by
    have : i = 0 := Subsingleton.elim _ _
    subst this; exact hs
  have e := hf' (restrictPoint P v'.integer) s hiso hs'
  have e1 : (restrictPoint P v'.integer).comp (Subring.inclusion (le_refl v'.integer)) = restrictPoint P v'.integer :=
    RingHom.ext fun _ => rfl
  have e2 : (fun i => restrictPoint P v'.integer (1 : v'.integer) * s i) = s :=
    funext fun i => by rw [map_one, one_mul]
  rw [e1, e2] at e
  have e3 : f (Desingularization.HenselianFunctions.evalPoint (restrictPoint P v'.integer) s) = B.pointOf (isAdmissible_chartParams hv U₀ α hα hP hs) x - P x := by
    simp only [f]
    rw [← hGv P s (isAdmissible_chartParams hv U₀ α hα hP hs)]
    simp [Desingularization.HenselianFunctions.evalPoint, restrictPoint, ϖ]
  have e4 : restrictPoint P v'.integer ϖ = P x := rfl
  rw [e3, e4] at e
  linear_combination e

end

section
variable {K κ : Type u} [Field K] [Field κ] {v' : Valuation K ℝ≥0} {n : ℕ}

theorem isPresentedFunction_comp_pullbackHom (γ : Subfield K) (α : Fin n → v'.integer) (ui : v'.integer)
    (U₀ : MvPolynomial (Fin n) v'.integer) (hui : ui * eval α U₀ = 1)
    {G : (MvPolynomial (Option (Fin (n + 1))) v'.integer →+* Desingularization.AbsorbingWords.RealHahnSeries κ) → Desingularization.AbsorbingWords.RealHahnSeries κ}
    (hg : IsPresentedFunction ((groundIn γ v'.integer).map MvPolynomial.C) (residueIdealAway v' (rename Fin.castSucc U₀)) G) :
    IsPresentedFunction (groundPolynomial γ v'.integer 1) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v' v'.integer 1) (fun π => G (π.comp (TaylorPullback.pullbackHom α ui))) := by
  obtain ⟨b, hb⟩ := hg
  have hJ : ∀ b ∈ residueIdealAway v' (rename Fin.castSucc U₀),
      ((Ideal.Quotient.mk (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v' v'.integer 1)).comp (TaylorPullback.pullbackHom α ui)) b = 0 := by
    intro b hb
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
    revert b
    change residueIdealAway v' (rename Fin.castSucc U₀) ≤ (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v' v'.integer 1).comap (TaylorPullback.pullbackHom α ui)
    refine Ideal.span_le.2 ?_
    rintro x (⟨r, hr, rfl⟩ | rfl)
    · show TaylorPullback.pullbackHom α ui (C r) ∈ Desingularization.HenselianFunctions.maximalIdealMvPolynomial v' v'.integer 1
      rw [TaylorPullback.pullbackHom, coe_eval₂Hom, eval₂_C]
      exact Ideal.subset_span ⟨r, hr, rfl⟩
    · show TaylorPullback.pullbackHom α ui (X none * rename some (rename Fin.castSucc U₀) - 1) ∈ Desingularization.HenselianFunctions.maximalIdealMvPolynomial v' v'.integer 1
      rw [map_sub, map_mul, TaylorPullback.pullbackHom_rename, map_one]
      have : TaylorPullback.pullbackHom α ui (X none) = C ui := by simp [TaylorPullback.pullbackHom, TaylorPullback.pullbackVars]
      rw [this, ← map_mul, hui, map_one, sub_self]
      exact Ideal.zero_mem _
  have hT : ∀ (b : MvPolynomial (Option (Fin (n + 1))) v'.integer) (a : MvPolynomial (Fin 1) v'.integer),
      Ideal.Quotient.mk (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v' v'.integer 1) a =
        ((Ideal.Quotient.mk (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v' v'.integer 1)).comp (TaylorPullback.pullbackHom α ui)) b →
      IsPresentedFunctionWithResidue (groundPolynomial γ v'.integer 1) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v' v'.integer 1)
        (fun π : MvPolynomial (Fin 1) v'.integer →+* Desingularization.AbsorbingWords.RealHahnSeries κ => (π.comp (TaylorPullback.pullbackHom α ui)) b) a :=
    fun b a ha => IsPresentedFunction.of_sub_mem (IsPresentedFunction.const (TaylorPullback.pullbackHom α ui b)) (Ideal.Quotient.eq.1 ha.symm)
  have hpbC : ∀ r : v'.integer, TaylorPullback.pullbackHom α ui (C r) = C r := fun r => by rw [TaylorPullback.pullbackHom, coe_eval₂Hom, eval₂_C]
  have hmap : ∀ x ∈ (groundIn γ v'.integer).map (MvPolynomial.C : v'.integer →+* MvPolynomial (Option (Fin (n + 1))) v'.integer),
      TaylorPullback.pullbackHom α ui x ∈ groundPolynomial γ v'.integer 1 := by
    rintro _ ⟨r, hr, rfl⟩
    exact ⟨r, hr, (hpbC r).symm⟩
  let ι := (TaylorPullback.pullbackHom α ui).restrict _ (groundPolynomial γ v'.integer 1) hmap
  have hL : IsGroundLinked (MvPolynomial (Fin 1) v'.integer) (Desingularization.AbsorbingWords.RealHahnSeries κ) (groundPolynomial γ v'.integer 1) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v' v'.integer 1)
      ((groundIn γ v'.integer).map MvPolynomial.C) (fun π => π.comp (TaylorPullback.pullbackHom α ui))
      ((Ideal.Quotient.mk (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v' v'.integer 1)).comp (TaylorPullback.pullbackHom α ui)) := fun hOK => by
    refine ⟨?_, ι, ?_, fun c => rfl, fun π _ => ⟨0, zero_lt_one, fun c => ?_⟩⟩
    · have h1 := (IsPresentedFunction.isGround_map_iff (g := groundIn γ v'.integer) (MvPolynomial.C : v'.integer →+* MvPolynomial (Option (Fin (n + 1))) v'.integer)
        (C_injective _ _)).1 hOK
      exact (IsPresentedFunction.isGround_map_iff (g := groundIn γ v'.integer) (MvPolynomial.C : v'.integer →+* MvPolynomial (Fin 1) v'.integer)
        (C_injective _ _)).2 h1
    · rintro ⟨_, r, hr, rfl⟩
      exact ⟨⟨C r, r, hr, rfl⟩, Subtype.ext (hpbC r)⟩
    · show ‖π (TaylorPullback.pullbackHom α ui c) - π (TaylorPullback.pullbackHom α ui c)‖ ≤ 0
      rw [sub_self, norm_zero]
  exact ⟨_, (IsPresentedFunction.presentedFunctionComp (A := MvPolynomial (Fin 1) v'.integer) (F := Desingularization.AbsorbingWords.RealHahnSeries κ) (g := groundPolynomial γ v'.integer 1)
    (I := Desingularization.HenselianFunctions.maximalIdealMvPolynomial v' v'.integer 1) _ _ (residueIdealAway v' (rename Fin.castSucc U₀)) (fun π => π.comp (TaylorPullback.pullbackHom α ui)) _ hL hT hJ).2
      G b (TaylorPullback.pullbackHom α ui b) hb rfl⟩

end

end Desingularization.LogResolution.ThickLocalUniformization.TaylorPullback

end HenselRepresentation

section ParametrizedPointMap

open MvPolynomial
open scoped NNReal

namespace Desingularization.LogResolution.ThickLocalUniformization.TaylorPullback
universe u
open Desingularization.LogResolution Desingularization Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords Desingularization.LogResolution.AdditiveWords.LetterSetup Desingularization.AbsorbingWords.ContinuousExtensionToClosure Desingularization.LogResolution.AdditiveWords.ClosureEvaluation Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions

theorem exists_parametrizedPointMap_of_gaussBase {k g K κ : Type u} [Field k] [Field g] [Field K] [Field κ] [Algebra k g] [Algebra g K] [Algebra k K]
    [Algebra k κ] [IsAlgClosed κ] {p : ℕ} [Fact p.Prime] [CharP g p] {e : ℕ} (tay : Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.TaylorDatum g p e)
    {v : AbsoluteValue K ℝ} {v' : Valuation K ℝ≥0} (hv : ∀ f, v f = v' f) (hr : ∃ r : K, r ≠ 0 ∧ v' r < 1)
    {n : ℕ} {U₀ : MvPolynomial (Fin n) v'.integer}
    (B : LetterSetup.GaussBase k κ v (rename Fin.castSucc (map v'.integer.subtype U₀))) {A : Finset K}
    (hG : (∀ a ∈ A, v' a ≤ 1) ∧ ∀ z : K, ∃ a ∈ Algebra.adjoin g (A : Set K), ∃ b ∈ Algebra.adjoin g (A : Set K),
      b ≠ 0 ∧ z = a / b)
    (hA : ∀ f ∈ A, IsHenselianValueAt v' (algebraMap g K).fieldRange (rename Fin.castSucc U₀) B.P₀ B.c₀ (B.W₀ f))
    (hsA : ∀ b, algebraMap g K (tay.s b) ∈ A) (gP : ∀ c : g, ‖B.P₀ (algebraMap g K c)‖ ≤ 1)
    (hl : ∃ θ : ℝ, θ < 1 ∧ ∀ c : g, ‖B.W₀ (algebraMap g K c) - B.P₀ (algebraMap g K c)‖ ≤ θ)
    (α : Fin n → v'.integer) (hα : v' ((eval α U₀ : v'.integer) : K) = 1) :
    ∃ ℓ : ParametrizedPointMap k v' (Desingularization.AbsorbingWords.RealHahnSeries κ) 1, ℓ.gr = (algebraMap g K).fieldRange ∧ ∀ (P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (s : Fin 1 → Desingularization.AbsorbingWords.RealHahnSeries κ)
      (h : LetterSetup.IsAdmissible v (rename Fin.castSucc (map v'.integer.subtype U₀)) P
        (Fin.snoc (α := fun _ => Desingularization.AbsorbingWords.RealHahnSeries κ) (fun i => P ((α i : v'.integer) : K)) (s 0))),
      ℓ.act P s = B.pointOf h := by
  classical
  obtain ⟨θ, hθ, hl⟩ := hl
  haveI : IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ) := Desingularization.AbsorbingWords.hahnSeriesIsAlgClosed κ
  have hu0 : ((eval α U₀ : v'.integer) : K) ≠ 0 := fun h => by
    rw [h, map_zero] at hα; exact zero_ne_one hα
  let ui : v'.integer := ⟨((eval α U₀ : v'.integer) : K)⁻¹, by
    show v' _ ≤ 1; rw [map_inv₀, hα, inv_one]⟩
  have hui : ui * eval α U₀ = 1 := Subtype.ext (inv_mul_cancel₀ hu0)
  have hU := rename_castSucc_map_subtype U₀
  have hAG : ∀ a ∈ A, v' a ≤ 1 ∧ B.W₀ a ∈ B.closureSubring ∧ HasHenselRepresentation (g := g) B α a := fun a ha => by
    obtain ⟨G, hg, hW⟩ := hA a ha
    have hT := apply_pointAway_mem_rangeClosure hv hU B.adm B.gauss hg
    have hMemPreimageClosure : a ∈ B.preimageClosure := by
      change B.W₀ a ∈ B.closureSubring; rw [hW]; exact hT
    refine ⟨hG.1 a ha, hMemPreimageClosure, _, isPresentedFunction_comp_pullbackHom _ α ui U₀ hui hg, fun P s h => ?_⟩
    rw [B.pointOf_eq_closureEval_of_mem h a hMemPreimageClosure]
    have e1 : (⟨B.W₀ a, hMemPreimageClosure⟩ : B.closureSubring) = ⟨_, hT⟩ := Subtype.ext hW
    rw [e1, closureEval_apply_eq_of_isPresentedFunction hv hU B.adm B.gauss hg hT h, evalPoint_comp_pullbackHom α ui U₀ hui P s]
  have hel := fun c : g => valuation_le_one_and_mem_preimageClosure_of_mem_adjoin hv B tay hsA gP hθ hl α hα hAG _ ((Algebra.adjoin g (A : Set K)).algebraMap_mem c)
  have hiso : ∀ {P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ}, IsIsometricPoint v' P → ∀ f, ‖P f‖ = v f := fun hP f => by rw [hv, ← hP f, coe_nnnorm]
  refine ⟨⟨fun P s => if h : LetterSetup.IsAdmissible v (rename Fin.castSucc (map v'.integer.subtype U₀)) P
      (chartParams P α (s 0)) then B.pointOf h else P, (algebraMap g K).fieldRange, ⟨isFFiniteSubfield_fieldRange tay, ?_⟩, fun P s hP hs => ?_,
      fun f hf0 => ?_⟩, rfl, fun P s h => dif_pos h⟩
  · rintro _ ⟨c, rfl⟩; exact (hel c).1
  · have hadm := isAdmissible_chartParams hv U₀ α hα (hiso hP) (hs 0)
    refine ⟨θ, hθ, ?_⟩
    rintro _ ⟨c, rfl⟩
    rw [dif_pos hadm]
    exact (norm_pointOf_sub_le_of_endPoint_mem B (hel c).2.1 hadm).trans (hl c)
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hG.2 f
  have ha0 : a ≠ 0 := by rintro rfl; exact hf0 (zero_div b)
  obtain ⟨fa, hfa0, hfa⟩ := exists_pointOf_eq_mul_one_add_of_mem_adjoin hv hr B tay hsA gP hθ hl α hα hAG a ha ha0
  obtain ⟨fb, hfb0, hfb⟩ := exists_pointOf_eq_mul_one_add_of_mem_adjoin hv hr B tay hsA gP hθ hl α hα hAG b hb hb0
  have h1 : IsPresentedFunctionWithResidue (groundPolynomial (algebraMap g K).fieldRange v'.integer 1) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v' v'.integer 1)
      (fun _ : MvPolynomial (Fin 1) v'.integer →+* Desingularization.AbsorbingWords.RealHahnSeries κ => (1 : Desingularization.AbsorbingWords.RealHahnSeries κ)) 1 :=
    IsPresentedFunction.congr (IsPresentedFunction.const 1) (fun π _ => (map_one π).symm)
  refine ⟨1, by simp, fun π => (1 + fa π) * (1 + fb π)⁻¹, ?_, fun P s hP hs => ?_⟩
  · have := IsPresentedFunction.mul (IsPresentedFunction.add h1 hfa0) (IsPresentedFunction.inv (IsPresentedFunction.add h1 hfb0) (u := 1) (by simp))
    exact IsPresentedFunction.of_sub_mem this (by simp)
  · have hP' := hiso hP
    have hs0 : ‖s 0‖ ≤ 1 := hs 0
    have hadm := isAdmissible_chartParams hv U₀ α hα hP' hs0
    change (if h : LetterSetup.IsAdmissible v (rename Fin.castSucc (map v'.integer.subtype U₀)) P (chartParams P α (s 0))
      then B.pointOf h else P) (a / b) = _
    rw [dif_pos hadm, map_div₀, hfa P s hP' hs0, hfb P s hP' hs0, map_div₀, mul_div_mul_comm,
      div_eq_mul_inv (1 + _)]

end Desingularization.LogResolution.ThickLocalUniformization.TaylorPullback

end ParametrizedPointMap

end ParametrizedPointMap

namespace Desingularization.LogResolution.ThickLocalUniformization.TaylorPullback
universe u

theorem existsLetterOfBase : Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ExistsLetterOfBase.{u} := by
  intro k g K κ _ _ _ _ _ _ _ _ _ _ _ p _ _ e tay ι₀ _ v v' hv hr n U₀ B A hG hA hs hP hl α hα
  haveI : CharP g p := charP_of_injective_algebraMap (algebraMap k g).injective p
  exact exists_parametrizedPointMap_of_gaussBase tay hv hr B hG hA hs (fun c => (hP c).1) hl α hα

end Desingularization.LogResolution.ThickLocalUniformization.TaylorPullback
