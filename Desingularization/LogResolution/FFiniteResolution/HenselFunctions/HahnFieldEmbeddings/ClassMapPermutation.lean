module

public import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HahnFieldEmbeddings.ClassMap
public import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.HahnFieldEmbeddings.NiceBasePointsOfFiniteFibers

@[expose] public section

section NiceBasePointsSpecialization

open Set MvPolynomial

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses
open Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords Desingularization.LogResolution.AdditiveWords.LetterSetup Desingularization.AbsorbingWords.ContinuousExtensionToClosure Desingularization.LogResolution.AdditiveWords.ResidueClassMoves Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.AlgebraicClosureMatroid Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ResidueIntermediateField
  Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ShapeEvaluation

theorem niceBasePoints {k g K κ : Type*} [Field k] [Field g] [Field K] [Field κ] [Algebra k g] [Algebra g K]
    [Algebra k K] [IsScalarTower k g K] [Algebra k κ] [IsAlgClosed κ] [Algebra.EssFiniteType g K]
    (ι₀ : g →ₐ[k] κ) (v : AbsoluteValue K ℝ) : NiceBasePoints ι₀ v := fun Q _ hg => by
  obtain ⟨ρ₁, h1, hc⟩ := GradedTrivialAutomorphisms.exists_grTrivialAut_map_eq_C Q hg
  obtain ⟨ρ₂, h2, D, hD, h⟩ := GradedTrivialAutomorphisms.exists_grTrivialAut_coeff_mem_closure_of_map_eq_C ((ρ₁ : Desingularization.AbsorbingWords.RealHahnSeries κ →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ).comp Q) hc
  exact ⟨ρ₂ * ρ₁, mul_mem h2 h1, D, hD, fun f γ => h f γ⟩

section
variable {k g K κ I : Type*} [Field k] [Field g] [Field K] [Field κ] [Algebra k g] [Algebra g K]
  [Algebra k K] [IsScalarTower k g K] [Algebra k κ] {ι₀ : g →ₐ[k] κ} {v : AbsoluteValue K ℝ}
  {N nS : ℕ} {E : I → Type*} [∀ i, NormedField (E i)] [∀ i, Algebra k (E i)] {T : ∀ i, Desingularization.AbsorbingWords.GaussFamily k (E i) v N}
  {S : Desingularization.AbsorbingWords.MoveSystem ι₀.fieldRange κ (isometriesFixingResidue k κ ι₀.fieldRange) (PointClassOver K v ι₀) (GradedClassOver K v ι₀) I N nS} {i₀ : I} {j₀ : Fin N}
  {R : S.AdditiveFamily i₀ j₀} {M : ℕ} {sh : List (((I × Bool) × Fin M) ⊕ Bool)}
  (hc : IsAttachedSystem T S) (St : ClassMapData S R sh) {ι : Type}

namespace ClassMapData

variable (Rs : Subring κ) (φ : Rs →+* κ)
  (hφk : ∀ a : k, ∃ hm : algebraMap k κ a ∈ Rs, φ ⟨_, hm⟩ = algebraMap k κ a)

include hc in
theorem exists_mapCoeffsComp_wordPointMap_eq {y : PointClassOver K v ι₀} {P : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ} (hP : P ∈ Desingularization.AbsorbingWords.pointsOver k κ v) (gP : HasResidueMap ι₀ P)
    (hy : pointClass v P hP gP = y)
    (hPR : ∀ f γ, (P f).coeff γ ∈ Rs)
    (hPφ : ∀ f γ (h : (P f).coeff γ ∈ Rs), φ ⟨_, h⟩ = (P f).coeff γ)
    (hPlc : ∀ f : K, f ≠ 0 → ∃ d ∈ Rs, d * (P f).coeff (P f).order = 1)
    (x x' : ι → κ) (hxR : ∀ i, x i ∈ Rs) (hxφ : ∀ i, φ ⟨x i, hxR i⟩ = x' i) :
    ∀ (Λ : List (LetterSetup.Letter ι (M * N))),
    (∀ l ∈ Λ, ∃ e ∈ Rs, e * aeval (x ∘ l.1) (St.reducedDenominator hc y) = 1) →
    (∀ l ∈ Λ, aeval (x' ∘ l.1) (St.reducedDenominator hc y) ≠ 0) →
    ∃ hm : ∀ f, St.wordPointMap Λ x P f ∈ coeffSubring Rs,
      (∀ f : K, f ≠ 0 → ∃ d ∈ Rs, d * (St.wordPointMap Λ x P f).coeff (St.wordPointMap Λ x P f).order = 1) ∧
      mapCoeffsComp Rs φ hφk (St.wordPointMap Λ x P) hm = St.wordPointMap Λ x' P := by
  have hRaeval : ∀ q : MvPolynomial ι ℤ, aeval x q ∈ Rs ∧
      ∀ h : aeval x q ∈ Rs, φ ⟨_, h⟩ = aeval x' q := fun q => by
    let xs : ι → Rs := fun i => ⟨x i, hxR i⟩
    have e1 : (Rs.subtype) (aeval xs q) = aeval x q :=
      (MvPolynomial.comp_aeval_apply (f := xs) (Rs.subtype.toIntAlgHom) q).trans (by rfl)
    have e2 : φ (aeval xs q) = aeval x' q := by
      have := MvPolynomial.comp_aeval_apply (f := xs) (φ.toIntAlgHom) q
      refine this.trans ?_
      have e3 : (fun i => φ.toIntAlgHom (xs i)) = x' := funext fun i => hxφ i
      rw [e3]
    refine ⟨e1 ▸ (aeval xs q).2, fun h => ?_⟩
    rw [← e2]; congr 1; exact Subtype.ext e1.symm
  intro Λ
  induction Λ with
  | nil =>
    intro _ _
    have hm : ∀ f, St.wordPointMap [] x P f ∈ coeffSubring Rs := fun f => mem_coeffSubring.2 (hPR f)
    refine ⟨hm, hPlc, AlgHom.ext fun f => ?_⟩
    rw [mapCoeffsComp_apply]
    exact mapCoeffs_eq_self Rs φ _ fun γ => hPφ f γ _
  | cons l Λ ih =>
    intro hu hu'
    obtain ⟨hm, hlc, hφQ⟩ := ih (fun l' hl' => hu l' (List.mem_cons_of_mem _ hl'))
      (fun l' hl' => hu' l' (List.mem_cons_of_mem _ hl'))
    set Q := St.wordPointMap Λ x P
    set c := constParams (x ∘ l.1) (aeval x l.2)
    have hQ := St.wordPointMap_mem_pointsOver Λ x hP
    have gQ := St.hasResidueMap_wordPointMap Λ x gP
    have hxi : S.xi (pointClass v Q hQ gQ) = S.xi y := by rw [St.index_pointClass_wordPointMap hc Λ x hP gP, hy]
    obtain ⟨e, he, he1⟩ := hu l List.mem_cons_self
    have hu0 : aeval (x ∘ l.1) (St.reducedDenominator hc y) ≠ 0 := fun h0 => by
      rw [h0, mul_zero] at he1; exact zero_ne_one he1
    have ha : LetterSetup.IsAdmissible v St.denominator Q c := St.isAdmissible_constParams hc hQ gQ hxi _ hu0
    have hcR : ∀ i, c i ∈ coeffSubring Rs := fun i => by
      induction i using Fin.lastCases with
      | last =>
        show constParams (x ∘ l.1) (aeval x l.2) (Fin.last _) ∈ coeffSubring Rs
        rw [constParams_last]; exact C_mem_coeffSubring (hRaeval l.2).1
      | cast i =>
        show constParams (x ∘ l.1) (aeval x l.2) (Fin.castSucc i) ∈ coeffSubring Rs
        rw [constParams_castSucc]; exact C_mem_coeffSubring (hxR _)
    have hUR : (evalAt Q c St.denominator)⁻¹ ∈ coeffSubring Rs := by
      refine inv_mem_coeffSubring (evalAt_mem_coeffSubring Rs hm hcR _) ha.evalAt_ne_zero he ?_
      rw [order_eq_zero_of_norm_eq_one ha.norm_U, ← St.aeval_reducedDenominator_eq_coeff_evalAt hc y hQ gQ hxi _ _]
      exact he1
    have hW := St.pointMove_eq_pointOf ha
    have hmem : ∀ f, St.wordPointMap (l :: Λ) x P f ∈ coeffSubring Rs := fun f => by
      rw [wordPointMap_cons, hW]; exact St.B.pointOf_mem_coeffSubring Rs ha hm hcR hUR hlc f
    refine ⟨hmem, fun f hf => ?_, ?_⟩
    · rw [wordPointMap_cons, hW]; exact St.B.exists_mul_leadingCoeff_pointOf_eq_one Rs ha hlc f hf
    · have hQ' := St.wordPointMap_mem_pointsOver Λ x' hP
      have gQ' := St.hasResidueMap_wordPointMap Λ x' gP
      have hxi' : S.xi (pointClass v _ hQ' gQ') = S.xi y := by rw [St.index_pointClass_wordPointMap hc Λ x' hP gP, hy]
      have ha' : LetterSetup.IsAdmissible v St.denominator (St.wordPointMap Λ x' P) (constParams (x' ∘ l.1) (aeval x' l.2)) :=
        St.isAdmissible_constParams hc hQ' gQ' hxi' _ (hu' l List.mem_cons_self)
      have e1 := St.B.mapCoeffsComp_pointOf Rs φ hφk ha hm hcR hUR hlc
      have e2 : mapCoeffsComp Rs φ hφk (St.wordPointMap (l :: Λ) x P) hmem = mapCoeffsComp Rs φ hφk (St.B.pointOf ha)
          (St.B.pointOf_mem_coeffSubring Rs ha hm hcR hUR hlc) := by
        congr 1
      rw [e2, e1, wordPointMap_cons, St.pointMove_eq_pointOf ha']
      refine St.B.pointOf_congr hφQ ?_ _ _
      funext i
      induction i using Fin.lastCases with
      | last =>
        simp only [c, constParams_last]
        rw [mapCoeffs_C Rs φ (hRaeval l.2).1, (hRaeval l.2).2]
      | cast i =>
        simp only [c, constParams_castSucc]
        exact (mapCoeffs_C Rs φ (hxR (l.1 i))).trans (congrArg Desingularization.AbsorbingWords.RealHahnSeries.C (hxφ _))

omit Rs φ hφk

theorem wordClassMap_smul_of_toAut_eq_one (Λ : List (LetterSetup.Letter ι (M * N))) (x : ι → κ) (y : PointClassOver K v ι₀)
    (hu : ∀ l ∈ Λ, aeval (x ∘ l.1) (St.reducedDenominator hc y) ≠ 0) (ρ : isometriesFixingResidue k κ ι₀.fieldRange) (hρ : S.res ρ = 1) :
    St.wordClassMap hc Λ x (ρ • y) = ρ • St.wordClassMap hc Λ x y := by
  have := St.wordClassMap_smul hc Λ x y hu ρ
  rw [hρ] at this
  exact this

theorem wordClassMap_eq_of_specialization [IsAlgClosed κ] (hinf : ¬ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid ι₀.fieldRange κ).IsRkFinite univ) (hN : NiceBasePoints ι₀ v)
    [Finite ι] (y : PointClassOver K v ι₀) (Λ₁ Λ₂ : List (LetterSetup.Letter ι (M * N)))
    (x x' : ι → κ) (hsp : ∀ f : MvPolynomial ι (S.L (S.xi y)), aeval x f = 0 → aeval x' f = 0)
    (hu : ∀ l ∈ Λ₁ ++ Λ₂, aeval (x ∘ l.1) (St.reducedDenominator hc y) ≠ 0)
    (hu' : ∀ l ∈ Λ₁ ++ Λ₂, aeval (x' ∘ l.1) (St.reducedDenominator hc y) ≠ 0)
    (heq : St.wordClassMap hc Λ₁ x y = St.wordClassMap hc Λ₂ x y) :
    St.wordClassMap hc Λ₁ x' y = St.wordClassMap hc Λ₂ x' y := by
  classical
  set L := S.L (S.xi y)
  obtain ⟨ρ, P, hP, gP, D, hρ, hD, hρy, hcoef⟩ := exists_conj_pointClass_coeff_mem_closureField hN y L
  have hρS : ρ ∈ S.Gp := (hc.2.2.1 ρ).2 hρ
  have hres1 : S.res ρ = 1 := S.Gp_res ρ hρS
  have hxi1 : S.xi (pointClass v P hP gP) = S.xi y := by
    rw [← hρy, S.xi_smul, S.Gp_xi ρ hρS]
  have hu1 : ∀ l ∈ Λ₁ ++ Λ₂, aeval (x ∘ l.1) (St.reducedDenominator hc (pointClass v P hP gP)) ≠ 0 := fun l hl => by
    rw [St.aeval_reducedDenominator_eq_of_index_eq hc hxi1]; exact hu l hl
  have hu1' : ∀ l ∈ Λ₁ ++ Λ₂, aeval (x' ∘ l.1) (St.reducedDenominator hc (pointClass v P hP gP)) ≠ 0 := fun l hl => by
    rw [St.aeval_reducedDenominator_eq_of_index_eq hc hxi1]; exact hu' l hl
  have sub₁ : ∀ l ∈ Λ₁, l ∈ Λ₁ ++ Λ₂ := fun l hl => List.mem_append_left _ hl
  have sub₂ : ∀ l ∈ Λ₂, l ∈ Λ₁ ++ Λ₂ := fun l hl => List.mem_append_right _ hl
  suffices H1 : St.wordClassMap hc Λ₁ x' (pointClass v P hP gP) = St.wordClassMap hc Λ₂ x' (pointClass v P hP gP) by
    rw [← hρy, St.wordClassMap_smul_of_toAut_eq_one hc Λ₁ x' y (fun l hl => hu' l (sub₁ l hl)) ρ hres1,
      St.wordClassMap_smul_of_toAut_eq_one hc Λ₂ x' y (fun l hl => hu' l (sub₂ l hl)) ρ hres1] at H1
    exact smul_left_cancel ρ H1
  have heq1 : St.wordClassMap hc Λ₁ x (pointClass v P hP gP) = St.wordClassMap hc Λ₂ x (pointClass v P hP gP) := by
    rw [← hρy, St.wordClassMap_smul_of_toAut_eq_one hc Λ₁ x y (fun l hl => hu l (sub₁ l hl)) ρ hres1,
      St.wordClassMap_smul_of_toAut_eq_one hc Λ₂ x y (fun l hl => hu l (sub₂ l hl)) ρ hres1, heq]
  set κ₀ := Desingularization.AbsorbingWords.AlgebraicClosureMatroid.closureField L D
  have hinf₀ : ¬ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid κ₀ κ).IsRkFinite univ := not_isRkFinite_closureField (S.L_fin _) hinf hD
  obtain ⟨τ, hτ⟩ := Desingularization.AbsorbingWords.ContinuousExtensionToClosure.exists_algEquiv_specializes_over_intermediateField κ₀ hinf₀ x x' hsp
  let τk : κ ≃ₐ[ι₀.fieldRange] κ := τ.restrictScalars ι₀.fieldRange
  have hfix : ∀ c ∈ S.L (S.xi (pointClass v P hP gP)), τk c = c := fun c hc' => by
    rw [hxi1] at hc'
    exact τ.commutes ⟨c, hc'⟩
  obtain ⟨σ, hgy, hgres⟩ := S.lift (pointClass v P hP gP) τk hfix
  have hτx : ∀ Λ : List (LetterSetup.Letter ι (M * N)), (∀ l ∈ Λ, l ∈ Λ₁ ++ Λ₂) →
      St.wordClassMap hc Λ (fun i => τ (x i)) (pointClass v P hP gP) = σ • St.wordClassMap hc Λ x (pointClass v P hP gP) :=
    fun Λ hΛ => by
    have := St.wordClassMap_smul hc Λ x (pointClass v P hP gP) (fun l hl => hu1 l (hΛ l hl)) σ
    rw [hgy, hgres] at this
    exact this
  have heqτ : St.wordClassMap hc Λ₁ (fun i => τ (x i)) (pointClass v P hP gP) =
      St.wordClassMap hc Λ₂ (fun i => τ (x i)) (pointClass v P hP gP) := by
    rw [hτx Λ₁ sub₁, hτx Λ₂ sub₂, heq1]
  let Gl : LetterSetup.Letter ι (M * N) → MvPolynomial ι κ₀ := fun l =>
    rename l.1 (MvPolynomial.map (algebraMap L κ₀) (St.reducedDenominator hc y))
  have hGl : ∀ (z : ι → κ) (l : LetterSetup.Letter ι (M * N)),
      aeval z (Gl l) = aeval (z ∘ l.1) (St.reducedDenominator hc y) := fun z l => by
    letI : IsScalarTower L κ₀ κ := IsScalarTower.of_algebraMap_eq fun _ => rfl
    simp only [Gl, aeval_rename, aeval_map_algebraMap]
  have hτa : ∀ l : LetterSetup.Letter ι (M * N),
      aeval ((fun i => τ (x i)) ∘ l.1) (St.reducedDenominator hc y) = τ (aeval (x ∘ l.1) (St.reducedDenominator hc y)) :=
    fun l => (MvPolynomial.comp_aeval_apply (f := x ∘ l.1) τ.toAlgHom (St.reducedDenominator hc y)).symm
  let G : Set (MvPolynomial ι κ₀) := {q | ∃ l ∈ Λ₁ ++ Λ₂, q = Gl l}
  have hG : ∀ q ∈ G, aeval (fun i => τ (x i)) q ≠ 0 ∧ aeval x' q ≠ 0 := by
    rintro _ ⟨l, hl, rfl⟩
    rw [hGl, hGl, hτa]
    exact ⟨(map_ne_zero _).2 (hu l hl), hu' l hl⟩
  obtain ⟨Rs, φ, hφc, hφz, hφG⟩ := exists_subring_ringHom_of_specialization (fun i => τ (x i)) x' hτ G hG
  have hφk : ∀ a : k, ∃ hm : algebraMap k κ a ∈ Rs, φ ⟨_, hm⟩ = algebraMap k κ a := fun a => by
    obtain ⟨h1, h2⟩ := hφc (algebraMap L κ₀ (algebraMap ι₀.fieldRange L (algebraMap k ι₀.fieldRange a)))
    have e : algebraMap κ₀ κ (algebraMap L κ₀ (algebraMap ι₀.fieldRange L (algebraMap k ι₀.fieldRange a))) =
        algebraMap k κ a := rfl
    refine ⟨e ▸ h1, ?_⟩
    have : (⟨algebraMap k κ a, e ▸ h1⟩ : Rs) = ⟨_, h1⟩ := Subtype.ext e.symm
    rw [this, h2, e]
  have hPR : ∀ f γ, (P f).coeff γ ∈ Rs := fun f γ => by
    obtain ⟨c, hc'⟩ := hcoef f γ
    rw [← hc']; exact (hφc c).1
  have hPφ : ∀ f γ (h : (P f).coeff γ ∈ Rs), φ ⟨_, h⟩ = (P f).coeff γ := fun f γ h => by
    obtain ⟨c, hc'⟩ := hcoef f γ
    obtain ⟨h', e⟩ := hφc c
    have : (⟨(P f).coeff γ, h⟩ : Rs) = ⟨algebraMap κ₀ κ c, h'⟩ := Subtype.ext hc'.symm
    rw [this, e, hc']
  have hPlc : ∀ f : K, f ≠ 0 → ∃ d ∈ Rs, d * (P f).coeff (P f).order = 1 := fun f hf => by
    obtain ⟨c, hc'⟩ := hcoef f (P f).order
    have hP0 : P f ≠ 0 := by rw [← norm_ne_zero_iff, hP f]; simpa using hf
    have hc0 : c ≠ 0 := by
      rintro rfl; rw [map_zero] at hc'; exact Desingularization.AbsorbingWords.RealHahnSeries.coeff_order_ne_zero hP0 hc'.symm
    refine ⟨algebraMap κ₀ κ c⁻¹, (hφc c⁻¹).1, ?_⟩
    rw [← hc', ← map_mul, inv_mul_cancel₀ hc0, map_one]
  have hxR : ∀ i, τ (x i) ∈ Rs := fun i => (hφz i).1
  have hxφ : ∀ i, φ ⟨τ (x i), hxR i⟩ = x' i := fun i => (hφz i).2
  have hue : ∀ Λ : List (LetterSetup.Letter ι (M * N)), (∀ l ∈ Λ, l ∈ Λ₁ ++ Λ₂) →
      ∀ l ∈ Λ, ∃ e ∈ Rs, e * aeval ((fun i => τ (x i)) ∘ l.1) (St.reducedDenominator hc (pointClass v P hP gP)) = 1 :=
    fun Λ hΛ l hl => by
      obtain ⟨e, he, he1⟩ := hφG (Gl l) ⟨l, hΛ l hl, rfl⟩
      refine ⟨e, he, ?_⟩
      rw [St.aeval_reducedDenominator_eq_of_index_eq hc hxi1, ← hGl]; exact he1
  obtain ⟨hm₁, -, hφ₁⟩ := St.exists_mapCoeffsComp_wordPointMap_eq hc Rs φ hφk hP gP rfl hPR hPφ hPlc _ x' hxR hxφ Λ₁
    (hue Λ₁ sub₁) (fun l hl => hu1' l (sub₁ l hl))
  obtain ⟨hm₂, -, hφ₂⟩ := St.exists_mapCoeffsComp_wordPointMap_eq hc Rs φ hφk hP gP rfl hPR hPφ hPlc _ x' hxR hxφ Λ₂
    (hue Λ₂ sub₂) (fun l hl => hu1' l (sub₂ l hl))
  have huτ : ∀ l ∈ Λ₁ ++ Λ₂, aeval ((fun i => τ (x i)) ∘ l.1) (St.reducedDenominator hc (pointClass v P hP gP)) ≠ 0 :=
    fun l hl => by
      rw [St.aeval_reducedDenominator_eq_of_index_eq hc hxi1, hτa]; exact (map_ne_zero _).2 (hu l hl)
  rw [St.wordClassMap_eq_pointClass_wordPointMap hc Λ₁ _ (fun l hl => huτ l (sub₁ l hl)) hP gP rfl,
    St.wordClassMap_eq_pointClass_wordPointMap hc Λ₂ _ (fun l hl => huτ l (sub₂ l hl)) hP gP rfl] at heqτ
  rw [St.wordClassMap_eq_pointClass_wordPointMap hc Λ₁ _ (fun l hl => hu1' l (sub₁ l hl)) hP gP rfl,
    St.wordClassMap_eq_pointClass_wordPointMap hc Λ₂ _ (fun l hl => hu1' l (sub₂ l hl)) hP gP rfl]
  have hnear : Desingularization.AbsorbingWords.IsNear (St.wordPointMap Λ₁ (fun i => τ (x i)) P) (St.wordPointMap Λ₂ (fun i => τ (x i)) P) :=
    Desingularization.AbsorbingWords.embeddingClass_eq_iff.1 (congrArg (fun z : PointClassOver K v ι₀ => z.1.1) heqτ)
  have hn' := LetterSetup.WordSetup.isNear_mapCoeffsComp Rs φ hφk (St.wordPointMap_mem_pointsOver Λ₁ _ hP) (St.wordPointMap_mem_pointsOver Λ₂ _ hP) hm₁ hm₂ hnear
    (by rw [hφ₁]; exact St.wordPointMap_mem_pointsOver Λ₁ x' hP)
  rw [hφ₁, hφ₂] at hn'
  exact Subtype.ext (Subtype.ext (Desingularization.AbsorbingWords.embeddingClass_eq_iff.2 hn'))

end ClassMapData

end

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses

end NiceBasePointsSpecialization

section ClassMapGeneric

open Set MvPolynomial

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses
open Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords Desingularization.LogResolution.AdditiveWords.LetterSetup Desingularization.AbsorbingWords.ContinuousExtensionToClosure Desingularization.LogResolution.AdditiveWords.ResidueClassMoves Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.AlgebraicClosureMatroid Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ResidueIntermediateField
  Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ShapeEvaluation

section
variable {k g K κ I : Type*} [Field k] [Field g] [Field K] [Field κ] [Algebra k g] [Algebra g K]
  [Algebra k K] [IsScalarTower k g K] [Algebra k κ] {ι₀ : g →ₐ[k] κ} {v : AbsoluteValue K ℝ}
  {N nS : ℕ} {E : I → Type*} [∀ i, NormedField (E i)] [∀ i, Algebra k (E i)] {T : ∀ i, Desingularization.AbsorbingWords.GaussFamily k (E i) v N}
  {S : Desingularization.AbsorbingWords.MoveSystem ι₀.fieldRange κ (isometriesFixingResidue k κ ι₀.fieldRange) (PointClassOver K v ι₀) (GradedClassOver K v ι₀) I N nS} {i₀ : I} {j₀ : Fin N}
  {R : S.AdditiveFamily i₀ j₀} {M : ℕ} {sh : List (((I × Bool) × Fin M) ⊕ Bool)}
  (hc : IsAttachedSystem T S) (St : ClassMapData S R sh)
  (hsh : ∀ y α, Desingularization.AbsorbingWords.IsGenericFamilyOver ι₀.fieldRange (S.L (S.xi y)) α →
    (∀ s, S.IsLegalShape R sh α s y ∧ S.xi (S.evalShape R sh α s y) = S.xi y) ∧
    ∀ s t, S.evalShape R sh α (s + t) y = S.evalShape R sh α s (S.evalShape R sh α t y))

namespace ClassMapData

theorem aeval_initialParams_reducedDenominator_ne_zero : aeval St.α₀ (St.reducedDenominator hc (pointClass v St.B.P₀ St.hP₀ St.gP₀)) ≠ 0 := by
  rw [St.aeval_reducedDenominator_eq_coeff_evalAt hc _ St.hP₀ St.gP₀ rfl St.α₀ St.t₀, ← St.hc₀]
  intro h
  have := (Desingularization.AbsorbingWords.GaussPointIsometries.coeff_zero_eq_zero_iff_norm_lt_one (le_of_eq St.B.adm.norm_U)).1 h
  rw [St.B.adm.norm_U] at this
  exact lt_irrefl _ this

theorem classMap_initialParams_eq_evalShape : St.classMap hc St.α₀ St.t₀ (pointClass v St.B.P₀ St.hP₀ St.gP₀) =
    S.evalShape R sh (fun i j => St.α₀ (finProdFinEquiv (i, j))) St.t₀ (pointClass v St.B.P₀ St.hP₀ St.gP₀) := by
  have ha : LetterSetup.IsAdmissible v St.denominator St.B.P₀ (constParams St.α₀ St.t₀) := St.hc₀ ▸ St.B.adm
  rw [St.classMap_eq_pointClass_of_isAdmissible hc (St.aeval_initialParams_reducedDenominator_ne_zero hc) St.hP₀ St.gP₀ rfl ha le_rfl zero_lt_one (fun i => by simp), ← St.hev]
  refine Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ShapeEvaluation.pointClass_congr ?_ _ _ _ _
  rw [St.B.pointOf_congr rfl St.hc₀.symm ha St.B.adm, St.B.pointOf_isAdmissible_eq_endPoint]

include hsh in
theorem classMap_eq_evalShape_of_isGenericOver [IsAlgClosed κ] (z : PointClassOver K v ι₀) (α : Fin (M * N) → κ) (s : κ)
    (hg : Desingularization.AbsorbingWords.IsGenericOver ι₀.fieldRange (S.L (S.xi z)) (Fin.snoc (α := fun _ => κ) α s)) :
    St.classMap hc α s z = S.evalShape R sh (fun i j => α (finProdFinEquiv (i, j))) s z := by
  set y₀ := pointClass v St.B.P₀ St.hP₀ St.gP₀
  have hL₀ : (S.L (S.xi y₀) : Set κ) = Desingularization.AbsorbingWords.residueFieldImage St.B.P₀ := hc.2.1 _ _ _
  have hB₀ : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid ι₀.fieldRange κ).IsRkFinite (S.L (S.xi y₀)) := S.L_fin _
  have hBz : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid ι₀.fieldRange κ).IsRkFinite (S.L (S.xi z)) := S.L_fin _
  obtain ⟨g₁, hg₁⟩ := S.trans y₀ z
  have h1 : Desingularization.AbsorbingWords.IsGenericOver ι₀.fieldRange (S.L (S.xi z))
      fun j => S.res g₁ (Fin.snoc (α := fun _ => κ) St.α₀ St.t₀ j) := by
    have := (hL₀ ▸ St.gen).image hB₀ (S.res g₁)
    rwa [← S.defField_index_smul, hg₁] at this
  obtain ⟨τ, hτfix, hτ⟩ := Desingularization.AbsorbingWords.IsGenericOver.exists_algEquiv_eq_on_closure_apply_eq hBz h1 hg
  obtain ⟨g₂, hg₂z, hg₂⟩ := S.lift z τ fun c hc' => hτfix c
    (Matroid.subset_closure (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid ι₀.fieldRange κ) _ (by rw [Desingularization.AbsorbingWords.algebraicMatroid_ground_eq_univ]; exact subset_univ _) hc')
  set σ := g₂ * g₁
  have hgz : σ • y₀ = z := by rw [mul_smul, hg₁, hg₂z]
  have hgx : ∀ j, S.res σ (Fin.snoc (α := fun _ => κ) St.α₀ St.t₀ j) =
      Fin.snoc (α := fun _ => κ) α s j := fun j => by
    rw [map_mul, AlgEquiv.mul_apply, hg₂, hτ j]
  have hα : (fun i => S.res σ (St.α₀ i)) = α := funext fun i => by
    have := hgx (Fin.castSucc i); simpa using this
  have hs : S.res σ St.t₀ = s := by
    have := hgx (Fin.last _); simpa using this
  have hgen0 : Desingularization.AbsorbingWords.IsGenericFamilyOver ι₀.fieldRange (S.L (S.xi y₀)) fun i j => St.α₀ (finProdFinEquiv (i, j)) := by
    have := (hL₀ ▸ St.gen).comp (fun x : Fin M × Fin N => Fin.castSucc (finProdFinEquiv (x.1, x.2)))
      (fun a b e => by simpa using e)
    have e : (Fin.snoc (α := fun _ => κ) St.α₀ St.t₀ ∘ fun x : Fin M × Fin N =>
        Fin.castSucc (finProdFinEquiv (x.1, x.2))) = fun x => St.α₀ (finProdFinEquiv (x.1, x.2)) := by
      funext x; simp
    rw [e] at this
    exact this
  obtain ⟨hall, -⟩ := hsh y₀ _ hgen0
  rw [← hgz, ← hα, ← hs, St.classMap_smul hc σ y₀ St.α₀ St.t₀ (St.aeval_initialParams_reducedDenominator_ne_zero hc), St.classMap_initialParams_eq_evalShape hc,
    ShapeEvaluation.smul_evalShape R σ sh _ _ _ (hall St.t₀).1]

theorem reducedDenominator_ne_zero (z : PointClassOver K v ι₀) : St.reducedDenominator hc z ≠ 0 := by
  obtain ⟨σ, hσ⟩ := S.trans (pointClass v St.B.P₀ St.hP₀ St.gP₀) z
  intro h0
  have := St.aeval_reducedDenominator_smul hc σ (pointClass v St.B.P₀ St.hP₀ St.gP₀) St.α₀
  rw [hσ, h0, map_zero] at this
  exact St.aeval_initialParams_reducedDenominator_ne_zero hc ((map_eq_zero_iff _ (S.res σ).injective).1 this.symm)

include hsh in
theorem evalShape_zero {z : PointClassOver K v ι₀} {α : Fin M → Fin N → κ} (hα : Desingularization.AbsorbingWords.IsGenericFamilyOver ι₀.fieldRange (S.L (S.xi z)) α) :
    S.evalShape R sh α 0 z = z := by
  obtain ⟨hall, hadd⟩ := hsh z α hα
  have hα' : Desingularization.AbsorbingWords.IsGenericFamilyOver ι₀.fieldRange (S.L (S.xi (S.evalShape R sh α 0 z))) α := by rw [(hall 0).2]; exact hα
  refine ShapeEvaluation.evalShape_inj R sh α 0 _ _ ((hsh _ α hα').1 0).1 (hall 0).1 ?_
  rw [← hadd, add_zero]

theorem isGenericFamilyOver_of_isGenericOver (z : PointClassOver K v ι₀) {α : Fin (M * N) → κ} (h : Desingularization.AbsorbingWords.IsGenericOver ι₀.fieldRange (S.L (S.xi z)) α) :
    Desingularization.AbsorbingWords.IsGenericFamilyOver ι₀.fieldRange (S.L (S.xi z)) fun i j => α (finProdFinEquiv (i, j)) :=
  h.comp (fun x : Fin M × Fin N => finProdFinEquiv (x.1, x.2)) (fun a b e => by simpa using e)

theorem isGenericOver_snoc_aeval {z : PointClassOver K v ι₀} {ι : Type} {x : ι → κ} (hx : Desingularization.AbsorbingWords.IsGenericOver ι₀.fieldRange (S.L (S.xi z)) x)
    (e : Fin (M * N) → ι)
    (q : MvPolynomial ι (IntermediateField.adjoin ι₀.fieldRange (S.L (S.xi z) : Set κ)))
    (r : ι → MvPolynomial (Fin (M * N + 1)) (IntermediateField.adjoin ι₀.fieldRange (S.L (S.xi z) : Set κ)))
    (hr1 : ∀ i, r (e i) = X (Fin.castSucc i)) (hr2 : bind₁ r q = X (Fin.last _)) :
    Desingularization.AbsorbingWords.IsGenericOver ι₀.fieldRange (S.L (S.xi z)) (Fin.snoc (α := fun _ => κ) (x ∘ e) (aeval x q)) := by
  have := isGenericOver_aeval_subst hx (fun j => Fin.lastCases q (fun i => X (e i)) j) r (fun j => by
    induction j using Fin.lastCases with
    | last => simpa using hr2
    | cast i => simp [MvPolynomial.bind₁_X_right, hr1])
  convert this using 1
  funext j
  induction j using Fin.lastCases with
  | last => simp
  | cast i => simp

variable [IsAlgClosed κ] (hinf : ¬ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid ι₀.fieldRange κ).IsRkFinite univ) (hN : NiceBasePoints ι₀ v)

include hsh hinf hN in
theorem classMap_add (z : PointClassOver K v ι₀) (α : Fin (M * N) → κ) (hα : aeval α (St.reducedDenominator hc z) ≠ 0) (s t : κ) :
    St.classMap hc α (s + t) z = St.classMap hc α s (St.classMap hc α t z) := by
  classical
  let ι := Fin (M * N) ⊕ Fin 2
  obtain ⟨x, hx⟩ := Desingularization.AbsorbingWords.exists_isGenericOver_of_not_isRkFinite hinf (S.L_fin (S.xi z)) ι
  let F := IntermediateField.adjoin ι₀.fieldRange (S.L (S.xi z) : Set κ)
  let l₁ : LetterSetup.Letter ι (M * N) := (Sum.inl, X (Sum.inr 0) + X (Sum.inr 1))
  let l₂ : LetterSetup.Letter ι (M * N) := (Sum.inl, X (Sum.inr 0))
  let l₃ : LetterSetup.Letter ι (M * N) := (Sum.inl, X (Sum.inr 1))
  let x' : ι → κ := Sum.elim α ![s, t]
  have hgα : Desingularization.AbsorbingWords.IsGenericOver ι₀.fieldRange (S.L (S.xi z)) (x ∘ Sum.inl) := hx.comp Sum.inl Sum.inl_injective
  have hux : aeval (x ∘ Sum.inl) (St.reducedDenominator hc z) ≠ 0 := aeval_ne_zero_of_isGenericOver hgα (St.reducedDenominator_ne_zero hc z)
  let rr : ι → MvPolynomial (Fin (M * N + 1)) F :=
    Sum.elim (fun i => X (Fin.castSucc i)) ![X (Fin.last _), 0]
  let rr' : ι → MvPolynomial (Fin (M * N + 1)) F :=
    Sum.elim (fun i => X (Fin.castSucc i)) ![0, X (Fin.last _)]
  have g1 := ClassMapData.isGenericOver_snoc_aeval (M := M) hx Sum.inl (X (Sum.inr 0) + X (Sum.inr 1)) rr
    (fun i => rfl) (by simp [MvPolynomial.bind₁_X_right, rr])
  have g3 := ClassMapData.isGenericOver_snoc_aeval (M := M) hx Sum.inl (X (Sum.inr 1)) rr' (fun i => rfl) (by simp [MvPolynomial.bind₁_X_right, rr'])
  have g2 := ClassMapData.isGenericOver_snoc_aeval (M := M) hx Sum.inl (X (Sum.inr 0)) rr (fun i => rfl) (by simp [MvPolynomial.bind₁_X_right, rr])
  simp only [map_add, aeval_X] at g1 g2 g3
  have hxi3 : S.xi (S.evalShape R sh (fun i j => (x ∘ Sum.inl) (finProdFinEquiv (i, j))) (x (Sum.inr 1)) z) =
      S.xi z := ((hsh z _ (ClassMapData.isGenericFamilyOver_of_isGenericOver (M := M) z hgα)).1 _).2
  have heq : St.wordClassMap hc [l₁] x z = St.wordClassMap hc [l₂, l₃] x z := by
    simp only [wordClassMap_cons, wordClassMap_nil, l₁, l₂, l₃, map_add, aeval_X]
    rw [St.classMap_eq_evalShape_of_isGenericOver hc hsh z _ _ g1, St.classMap_eq_evalShape_of_isGenericOver hc hsh z _ _ g3,
      St.classMap_eq_evalShape_of_isGenericOver hc hsh _ _ _ (by rw [hxi3]; exact g2), (hsh z _ (ClassMapData.isGenericFamilyOver_of_isGenericOver (M := M) z hgα)).2]
  have hsp : ∀ f : MvPolynomial ι (S.L (S.xi z)), aeval x f = 0 → aeval x' f = 0 := fun f hf => by
    rw [algebraicIndependent_iff.1 ((Desingularization.AbsorbingWords.isGenericOver_intermediateField_iff_algebraicIndependent _).1 hx) f hf, map_zero]
  have hu : ∀ l ∈ [l₁] ++ [l₂, l₃], aeval (x ∘ l.1) (St.reducedDenominator hc z) ≠ 0 := by
    intro l hl; simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil] at hl
    rcases hl with rfl | rfl | rfl | h <;> first | exact hux | exact absurd h id
  have hu' : ∀ l ∈ [l₁] ++ [l₂, l₃], aeval (x' ∘ l.1) (St.reducedDenominator hc z) ≠ 0 := by
    intro l hl; simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil] at hl
    rcases hl with rfl | rfl | rfl | h <;> first | exact hα | exact absurd h id
  have := St.wordClassMap_eq_of_specialization hc hinf hN z [l₁] [l₂, l₃] x x' hsp hu hu' heq
  simp only [wordClassMap_cons, wordClassMap_nil, l₁, l₂, l₃, map_add, aeval_X, x', Sum.elim_inr] at this
  exact this

include hsh hinf hN in
theorem classMap_zero (z : PointClassOver K v ι₀) (α : Fin (M * N) → κ) (hα : aeval α (St.reducedDenominator hc z) ≠ 0) :
    St.classMap hc α 0 z = z := by
  classical
  let ι := Fin (M * N) ⊕ Fin 1
  obtain ⟨x, hx⟩ := Desingularization.AbsorbingWords.exists_isGenericOver_of_not_isRkFinite hinf (S.L_fin (S.xi z)) ι
  let F := IntermediateField.adjoin ι₀.fieldRange (S.L (S.xi z) : Set κ)
  have hgα : Desingularization.AbsorbingWords.IsGenericOver ι₀.fieldRange (S.L (S.xi z)) (x ∘ Sum.inl) := hx.comp Sum.inl Sum.inl_injective
  have hux : aeval (x ∘ Sum.inl) (St.reducedDenominator hc z) ≠ 0 := aeval_ne_zero_of_isGenericOver hgα (St.reducedDenominator_ne_zero hc z)
  let rp : ι → MvPolynomial (Fin (M * N + 1)) F :=
    Sum.elim (fun i => X (Fin.castSucc i)) ![X (Fin.last _)]
  let rm : ι → MvPolynomial (Fin (M * N + 1)) F :=
    Sum.elim (fun i => X (Fin.castSucc i)) ![-X (Fin.last _)]
  have gp := ClassMapData.isGenericOver_snoc_aeval (M := M) hx Sum.inl (X (Sum.inr 0)) rp (fun i => rfl) (by simp [MvPolynomial.bind₁_X_right, rp])
  have gm := ClassMapData.isGenericOver_snoc_aeval (M := M) hx Sum.inl (-X (Sum.inr 0)) rm (fun i => rfl) (by simp [MvPolynomial.bind₁_X_right, rm])
  simp only [map_neg, aeval_X] at gp gm
  have hxi : S.xi (S.evalShape R sh (fun i j => (x ∘ Sum.inl) (finProdFinEquiv (i, j))) (-x (Sum.inr 0)) z) =
      S.xi z := ((hsh z _ (ClassMapData.isGenericFamilyOver_of_isGenericOver (M := M) z hgα)).1 _).2
  have hgen : St.classMap hc (x ∘ Sum.inl) 0 z = z := by
    rw [← add_neg_cancel (x (Sum.inr 0)), St.classMap_add hc hsh hinf hN z _ hux, St.classMap_eq_evalShape_of_isGenericOver hc hsh z _ _ gm,
      St.classMap_eq_evalShape_of_isGenericOver hc hsh _ _ _ (by rw [hxi]; exact gp), ← (hsh z _ (ClassMapData.isGenericFamilyOver_of_isGenericOver (M := M) z hgα)).2,
      add_neg_cancel, ClassMapData.evalShape_zero hsh (ClassMapData.isGenericFamilyOver_of_isGenericOver (M := M) z hgα)]
  let l₀ : LetterSetup.Letter ι (M * N) := (Sum.inl, 0)
  let x' : ι → κ := Sum.elim α fun _ => 0
  have hsp : ∀ f : MvPolynomial ι (S.L (S.xi z)), aeval x f = 0 → aeval x' f = 0 := fun f hf => by
    rw [algebraicIndependent_iff.1 ((Desingularization.AbsorbingWords.isGenericOver_intermediateField_iff_algebraicIndependent _).1 hx) f hf, map_zero]
  have := St.wordClassMap_eq_of_specialization hc hinf hN z [l₀] [] x x' hsp
    (by intro l hl; simp only [List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hl; subst hl; exact hux)
    (by intro l hl; simp only [List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at hl; subst hl; exact hα)
    (by simp only [wordClassMap_cons, wordClassMap_nil, l₀, map_zero]; exact hgen)
  simp only [wordClassMap_cons, wordClassMap_nil, l₀, map_zero] at this
  exact this

include hsh hinf hN in
theorem classMap_eq_evalShape_of_algebraicIndependent (z : PointClassOver K v ι₀) (α : Fin (M * N) → κ)
    (hα : AlgebraicIndependent (S.L (S.xi z)) α) (s : κ) :
    St.classMap hc α s z = S.evalShape R sh (fun i j => α (finProdFinEquiv (i, j))) s z := by
  classical
  have hgα : Desingularization.AbsorbingWords.IsGenericOver ι₀.fieldRange (S.L (S.xi z)) α := (Desingularization.AbsorbingWords.isGenericOver_intermediateField_iff_algebraicIndependent _).2 hα
  have hL := S.L_fin (S.xi z)
  have hB : (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid ι₀.fieldRange κ).IsRkFinite ((S.L (S.xi z) : Set κ) ∪ range α ∪ {s}) :=
    (hL.union (Desingularization.AbsorbingWords.isRkFinite_range _ α)).union (Matroid.isRkFinite_of_finite _ (finite_singleton s))
  obtain ⟨w, hw⟩ := Desingularization.AbsorbingWords.exists_isGenericOver_of_not_isRkFinite hinf hB Unit
  set s₁ := w ()
  have hsm : s ∈ IntermediateField.adjoin ι₀.fieldRange ((S.L (S.xi z) : Set κ) ∪ range α ∪ {s}) :=
    IntermediateField.subset_adjoin ι₀.fieldRange _ (Or.inr rfl)
  have hw2 := isGenericOver_aeval_subst hw (fun _ : Unit => C ⟨s, hsm⟩ - X ()) (fun _ : Unit => C ⟨s, hsm⟩ - X ())
    (fun _ => by simp [MvPolynomial.bind₁_X_right])
  simp only [map_sub, aeval_C, aeval_X] at hw2
  have hsub : (S.L (S.xi z) : Set κ) ∪ range α ⊆ (S.L (S.xi z) : Set κ) ∪ range α ∪ {s} :=
    subset_union_left
  have hg1 : Desingularization.AbsorbingWords.IsGenericOver ι₀.fieldRange (S.L (S.xi z) ∪ range α) fun _ : Unit => s₁ :=
    (show Desingularization.AbsorbingWords.IsGenericOver ι₀.fieldRange _ w from hw).mono hB hsub
  have hg2 : Desingularization.AbsorbingWords.IsGenericOver ι₀.fieldRange (S.L (S.xi z) ∪ range α) fun _ : Unit => s - s₁ := hw2.mono hB hsub
  have snoc_of : ∀ c : κ, Desingularization.AbsorbingWords.IsGenericOver ι₀.fieldRange (S.L (S.xi z) ∪ range α) (fun _ : Unit => c) →
      Desingularization.AbsorbingWords.IsGenericOver ι₀.fieldRange (S.L (S.xi z)) (Fin.snoc (α := fun _ => κ) α c) := fun c hc' => by
    have h1 := (Desingularization.AbsorbingWords.isGenericOver_sumElim_iff hL (a := α) (b := fun _ : Unit => c)).2 ⟨hgα, hc'⟩
    have h2 := h1.comp (fun j : Fin (M * N + 1) => Fin.lastCases (Sum.inr ()) Sum.inl j) (by
      intro a b e
      induction a using Fin.lastCases <;> induction b using Fin.lastCases <;> simp_all)
    convert h2 using 1
    funext j
    induction j using Fin.lastCases with
    | last => simp
    | cast i => simp
  have hu : aeval α (St.reducedDenominator hc z) ≠ 0 := aeval_ne_zero_of_isGenericOver hgα (St.reducedDenominator_ne_zero hc z)
  have hxi : S.xi (S.evalShape R sh (fun i j => α (finProdFinEquiv (i, j))) (s - s₁) z) = S.xi z :=
    ((hsh z _ (ClassMapData.isGenericFamilyOver_of_isGenericOver (M := M) z hgα)).1 _).2
  have e : s = s₁ + (s - s₁) := by ring
  rw [e, St.classMap_add hc hsh hinf hN z α hu, St.classMap_eq_evalShape_of_isGenericOver hc hsh z α _ (snoc_of _ hg2),
    St.classMap_eq_evalShape_of_isGenericOver hc hsh _ α _ (by rw [hxi]; exact snoc_of _ hg1),
    ← (hsh z _ (ClassMapData.isGenericFamilyOver_of_isGenericOver (M := M) z hgα)).2]

end ClassMapData

end

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses

end ClassMapGeneric

section ClassMapPermutation

open Set MvPolynomial

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses
open Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords Desingularization.LogResolution.AdditiveWords.LetterSetup Desingularization.AbsorbingWords.ContinuousExtensionToClosure Desingularization.LogResolution.AdditiveWords.ResidueClassMoves Desingularization.AbsorbingWords.GaussPointIsometries Desingularization.AbsorbingWords.AlgebraicClosureMatroid Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ResidueIntermediateField
  Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.ShapeEvaluation

section
variable {k g K κ I : Type*} [Field k] [Field g] [Field K] [Field κ] [Algebra k g] [Algebra g K]
  [Algebra k K] [IsScalarTower k g K] [Algebra k κ] {ι₀ : g →ₐ[k] κ} {v : AbsoluteValue K ℝ}
  {N nS : ℕ} {E : I → Type*} [∀ i, NormedField (E i)] [∀ i, Algebra k (E i)] {T : ∀ i, Desingularization.AbsorbingWords.GaussFamily k (E i) v N}
  {S : Desingularization.AbsorbingWords.MoveSystem ι₀.fieldRange κ (isometriesFixingResidue k κ ι₀.fieldRange) (PointClassOver K v ι₀) (GradedClassOver K v ι₀) I N nS} {i₀ : I} {j₀ : Fin N}
  {R : S.AdditiveFamily i₀ j₀} {M : ℕ} {sh : List (((I × Bool) × Fin M) ⊕ Bool)}
  (hc : IsAttachedSystem T S) (St : ClassMapData S R sh)
  (hsh : ∀ y α, Desingularization.AbsorbingWords.IsGenericFamilyOver ι₀.fieldRange (S.L (S.xi y)) α →
    (∀ s, S.IsLegalShape R sh α s y ∧ S.xi (S.evalShape R sh α s y) = S.xi y) ∧
    ∀ s t, S.evalShape R sh α (s + t) y = S.evalShape R sh α s (S.evalShape R sh α t y))
  [IsAlgClosed κ] (hinf : ¬ (Desingularization.AbsorbingWords.AlgebraicClosureMatroid.algebraicMatroid ι₀.fieldRange κ).IsRkFinite univ) (hN : NiceBasePoints ι₀ v)

namespace ClassMapData

include hsh hinf hN in
theorem classMap_neg_classMap {y₀ : PointClassOver K v ι₀} {α : Fin (M * N) → κ} (hα : aeval α (St.reducedDenominator hc y₀) ≠ 0) (s : κ)
    (z : PointClassOver K v ι₀) (hz : S.xi z = S.xi y₀) : St.classMap hc α (-s) (St.classMap hc α s z) = z := by
  have hα' : aeval α (St.reducedDenominator hc z) ≠ 0 := by rw [St.aeval_reducedDenominator_eq_of_index_eq hc hz]; exact hα
  rw [← St.classMap_add hc hsh hinf hN z α hα', neg_add_cancel, St.classMap_zero hc hsh hinf hN z α hα']

noncomputable def classMapPerm {y₀ : PointClassOver K v ι₀} {α : Fin (M * N) → κ} (hα : aeval α (St.reducedDenominator hc y₀) ≠ 0)
    (s : κ) : Equiv.Perm (S.Fiber y₀) where
  toFun y := ⟨St.classMap hc α s y.1, (St.index_classMap hc α s y.1).trans y.2⟩
  invFun y := ⟨St.classMap hc α (-s) y.1, (St.index_classMap hc α (-s) y.1).trans y.2⟩
  left_inv y := Subtype.ext (St.classMap_neg_classMap hc hsh hinf hN hα s y.1 y.2)
  right_inv y := Subtype.ext (by
    have := St.classMap_neg_classMap hc hsh hinf hN hα (-s) y.1 y.2
    rwa [neg_neg] at this)

theorem classMapPerm_apply {y₀ : PointClassOver K v ι₀} {α : Fin (M * N) → κ} (hα : aeval α (St.reducedDenominator hc y₀) ≠ 0)
    (s : κ) (y : S.Fiber y₀) : (St.classMapPerm hc hsh hinf hN hα s y).1 = St.classMap hc α s y.1 := rfl

theorem classMapPerm_mem_finiteRankSupportSubgroup {y₀ : PointClassOver K v ι₀} {α : Fin (M * N) → κ} (hα : aeval α (St.reducedDenominator hc y₀) ≠ 0)
    (s : κ) : St.classMapPerm hc hsh hinf hN hα s ∈ S.finiteRankSupportSubgroup y₀ := by
  refine ⟨fun σ hσ y y' e => ?_, range α ∪ {s}, ?_, fun σ hσ y => ?_⟩
  · have hu : aeval α (St.reducedDenominator hc y.1) ≠ 0 := by rw [St.aeval_reducedDenominator_eq_of_index_eq hc y.2]; exact hα
    have := St.classMap_smul hc σ y.1 α s hu
    rw [S.Gp_res σ hσ] at this
    rw [classMapPerm_apply, classMapPerm_apply, e]
    exact this
  · exact (Desingularization.AbsorbingWords.isRkFinite_range _ α).union (Matroid.isRkFinite_of_finite _ (finite_singleton s))
  · apply Subtype.ext
    have hu : aeval α (St.reducedDenominator hc y.1) ≠ 0 := by rw [St.aeval_reducedDenominator_eq_of_index_eq hc y.2]; exact hα
    have h1 : (fun i => S.res σ.val (α i)) = α := funext fun i => hσ _ (Or.inl ⟨i, rfl⟩)
    have h2 : S.res σ.val s = s := hσ _ (Or.inr rfl)
    have := St.classMap_smul hc σ.val y.1 α s hu
    rw [h1, h2] at this
    rw [classMapPerm_apply, Desingularization.AbsorbingWords.MoveSystem.Stabilizer.coe_smul, this, Desingularization.AbsorbingWords.MoveSystem.Stabilizer.coe_smul, classMapPerm_apply]

open Classical in
noncomputable def classMapElement (y₀ : PointClassOver K v ι₀) (α : Fin (M * N) → κ) (s : κ) : S.finiteRankSupportSubgroup y₀ :=
  if hα : aeval α (St.reducedDenominator hc y₀) ≠ 0 then ⟨_, St.classMapPerm_mem_finiteRankSupportSubgroup hc hsh hinf hN hα s⟩ else 1

theorem classMapElement_apply {y₀ : PointClassOver K v ι₀} {α : Fin (M * N) → κ} (hα : aeval α (St.reducedDenominator hc y₀) ≠ 0) (s : κ)
    (y : S.Fiber y₀) : ((St.classMapElement hc hsh hinf hN y₀ α s).1 y).1 = St.classMap hc α s y.1 := by
  rw [classMapElement, dif_pos hα]; rfl

theorem classMapElement_inv_apply {y₀ : PointClassOver K v ι₀} {α : Fin (M * N) → κ} (hα : aeval α (St.reducedDenominator hc y₀) ≠ 0)
    (s : κ) (y : S.Fiber y₀) : (((St.classMapElement hc hsh hinf hN y₀ α s)⁻¹).1 y).1 = St.classMap hc α (-s) y.1 := by
  rw [classMapElement, dif_pos hα]; rfl

theorem wordClassMap_append {ι : Type} (A B : List (LetterSetup.Letter ι (M * N))) (x : ι → κ) (y : PointClassOver K v ι₀) :
    St.wordClassMap hc (A ++ B) x y = St.wordClassMap hc A x (St.wordClassMap hc B x y) := List.foldr_append ..

theorem wordClassMap_replicate {ι : Type} (k' : ℕ) (l : LetterSetup.Letter ι (M * N)) (x : ι → κ) (y : PointClassOver K v ι₀) :
    St.wordClassMap hc (List.replicate k' l) x y = (St.classMap hc (x ∘ l.1) (aeval x l.2))^[k'] y := by
  induction k' with
  | zero => rfl
  | succ k' ih => rw [List.replicate_succ, wordClassMap_cons, ih, Function.iterate_succ_apply']

theorem classMapElement_pow_apply {y₀ : PointClassOver K v ι₀} {α : Fin (M * N) → κ} (hα : aeval α (St.reducedDenominator hc y₀) ≠ 0)
    (s : κ) (k' : ℕ) (y : S.Fiber y₀) :
    (((St.classMapElement hc hsh hinf hN y₀ α s) ^ k').1 y).1 = (St.classMap hc α s)^[k'] y.1 := by
  induction k' generalizing y with
  | zero => rfl
  | succ k' ih =>
    rw [pow_succ, Subgroup.coe_mul, Equiv.Perm.mul_apply, ih, St.classMapElement_apply hc hsh hinf hN hα,
      Function.iterate_succ_apply]

theorem classMapElement_inv_pow_apply {y₀ : PointClassOver K v ι₀} {α : Fin (M * N) → κ} (hα : aeval α (St.reducedDenominator hc y₀) ≠ 0)
    (s : κ) (k' : ℕ) (y : S.Fiber y₀) :
    ((((St.classMapElement hc hsh hinf hN y₀ α s)⁻¹) ^ k').1 y).1 = (St.classMap hc α (-s))^[k'] y.1 := by
  induction k' generalizing y with
  | zero => rfl
  | succ k' ih =>
    rw [pow_succ, Subgroup.coe_mul, Equiv.Perm.mul_apply, ih, St.classMapElement_inv_apply hc hsh hinf hN hα,
      Function.iterate_succ_apply]

theorem classMapElement_zpow_apply {y₀ : PointClassOver K v ι₀} {α : Fin (M * N) → κ} (hα : aeval α (St.reducedDenominator hc y₀) ≠ 0)
    (s : κ) (n : ℤ) (y : S.Fiber y₀) :
    (((St.classMapElement hc hsh hinf hN y₀ α s) ^ n).1 y).1 =
      (St.classMap hc α (if n < 0 then -s else s))^[n.natAbs] y.1 := by
  rcases n with k' | k'
  · rw [Int.ofNat_eq_natCast, zpow_natCast, St.classMapElement_pow_apply hc hsh hinf hN hα, if_neg (by omega)]
    rfl
  · rw [zpow_negSucc, ← inv_pow, St.classMapElement_inv_pow_apply hc hsh hinf hN hα, if_pos (Int.negSucc_lt_zero k')]
    rfl

theorem list_prod_classMapElement_apply {m : ℕ} (ε : Fin m → ℤ) {y₀ : PointClassOver K v ι₀} (α : Fin m → Fin (M * N) → κ) (s : Fin m → κ)
    (hu : ∀ j, aeval (α j) (St.reducedDenominator hc y₀) ≠ 0) (js : List (Fin m)) (y : S.Fiber y₀) :
    (((js.map fun j => St.classMapElement hc hsh hinf hN y₀ (α j) (s j) ^ ε j).prod).1 y).1 =
      St.wordClassMap hc (WordSetup.wordLetters ε js) (Desingularization.AbsorbingWords.affinePoint α s) y.1 := by
  induction js generalizing y with
  | nil => rfl
  | cons j js ih =>
    have e : WordSetup.wordLetters (M := M) (N := N) ε (j :: js) =
        List.replicate (ε j).natAbs (WordSetup.factorLetter ε j) ++ WordSetup.wordLetters ε js := List.flatMap_cons ..
    rw [List.map_cons, List.prod_cons, Subgroup.coe_mul, Equiv.Perm.mul_apply,
      St.classMapElement_zpow_apply hc hsh hinf hN (hu j), ih, e, wordClassMap_append, wordClassMap_replicate]
    congr 2
    simp only [WordSetup.factorLetter]
    split_ifs <;> simp [Desingularization.AbsorbingWords.affinePoint]

end ClassMapData

include hsh hinf hN in
theorem ClassMapData.exists_extendsToOpenParameters_classMap :
    ∃ h, ExtendsToOpenParameters S R sh (St.reducedDenominator hc) h ∧ ∀ y α s, aeval α (St.reducedDenominator hc y) ≠ 0 →
      ((h y α s).1 ⟨y, rfl⟩).1 = St.classMap hc α s y := by
  refine ⟨St.classMapElement hc hsh hinf hN, ⟨St.reducedDenominator_ne_zero hc, fun σ y₀ α hα => ?_, fun y₀ y₁ α hxi hα => ?_,
    fun y₀ α s y hα => ?_, fun σ y₀ α s y y' hα hy' => ?_,
    fun y₀ m ε α α' s s' hu hu' hsp hw => ?_⟩, fun y α s hα => St.classMapElement_apply hc hsh hinf hN hα s _⟩
  · rw [St.aeval_reducedDenominator_smul hc]; exact (map_ne_zero _).2 hα
  · rw [St.aeval_reducedDenominator_eq_of_index_eq hc hxi.symm]; exact hα
  · have hu : aeval α (St.reducedDenominator hc y₀) ≠ 0 :=
      aeval_ne_zero_of_isGenericOver ((Desingularization.AbsorbingWords.isGenericOver_intermediateField_iff_algebraicIndependent _).2 hα) (St.reducedDenominator_ne_zero hc y₀)
    rw [St.classMapElement_apply hc hsh hinf hN hu]
    exact St.classMap_eq_evalShape_of_algebraicIndependent hc hsh hinf hN y.1 α (by rw [y.2]; exact hα) s
  · have hu' : aeval (fun i => S.res σ (α i)) (St.reducedDenominator hc (σ • y₀)) ≠ 0 := by
      rw [St.aeval_reducedDenominator_smul hc]; exact (map_ne_zero _).2 hα
    have hu : aeval α (St.reducedDenominator hc y.1) ≠ 0 := by rw [St.aeval_reducedDenominator_eq_of_index_eq hc y.2]; exact hα
    rw [St.classMapElement_apply hc hsh hinf hN hu', hy', St.classMapElement_apply hc hsh hinf hN hα]
    exact St.classMap_smul hc σ y.1 α s hu
  · have key : ∀ (α : Fin m → Fin (M * N) → κ) (s : Fin m → κ),
        (∀ j, aeval (α j) (St.reducedDenominator hc y₀) ≠ 0) → ∀ y : S.Fiber y₀,
        (((Desingularization.AbsorbingWords.valueWord (St.classMapElement hc hsh hinf hN y₀) ε α s).1 y).1 =
          St.wordClassMap hc (WordSetup.wordLetters ε (List.finRange m)) (Desingularization.AbsorbingWords.affinePoint α s) y.1) := fun α s hu y => by
      rw [Desingularization.AbsorbingWords.valueWord, List.ofFn_eq_map]
      exact St.list_prod_classMapElement_apply hc hsh hinf hN ε α s hu _ y
    refine Subtype.ext (Equiv.ext fun y => Subtype.ext ?_)
    rw [key α' s' hu' y]
    have h1 : St.wordClassMap hc (WordSetup.wordLetters ε (List.finRange m)) (Desingularization.AbsorbingWords.affinePoint α s) y.1 = St.wordClassMap hc [] (Desingularization.AbsorbingWords.affinePoint α s) y.1 := by
      rw [← key α s hu y, hw]; rfl
    have hsp' : ∀ f : MvPolynomial ((Fin m × Fin (M * N)) ⊕ Fin m) (S.L (S.xi y.1)),
        aeval (Desingularization.AbsorbingWords.affinePoint α s) f = 0 → aeval (Desingularization.AbsorbingWords.affinePoint α' s') f = 0 := by
      rw [y.2]; exact hsp
    have hul : ∀ (α : Fin m → Fin (M * N) → κ) (s : Fin m → κ), (∀ j, aeval (α j) (St.reducedDenominator hc y₀) ≠ 0) →
        ∀ l ∈ WordSetup.wordLetters ε (List.finRange m) ++ [], aeval (Desingularization.AbsorbingWords.affinePoint α s ∘ l.1) (St.reducedDenominator hc y.1) ≠ 0 :=
      fun α s hu l hl => by
        rw [List.append_nil] at hl
        obtain ⟨j, rfl⟩ := WordSetup.exists_eq_factorLetter_of_mem_wordLetters ε hl
        rw [St.aeval_reducedDenominator_eq_of_index_eq hc y.2]
        exact hu j
    exact St.wordClassMap_eq_of_specialization hc hinf hN y.1 _ [] (Desingularization.AbsorbingWords.affinePoint α s) (Desingularization.AbsorbingWords.affinePoint α' s') hsp' (hul α s hu) (hul α' s' hu') h1

end

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses

end ClassMapPermutation
