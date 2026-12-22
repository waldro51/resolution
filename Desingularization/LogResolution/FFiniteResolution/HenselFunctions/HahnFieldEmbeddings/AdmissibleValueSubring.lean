module

public import Desingularization.LogResolution.ThickLocalUniformization.HenselValuesBasic
public import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionIdentityPrinciple
public import Desingularization.LogResolution.HahnFieldEmbeddings.AdmissibleValueSubringInverse

@[expose] public section

section PresentedFunctionComap

open MvPolynomial

universe u

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.PresentedFunctionMembership
open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions

section
variable {κ A : Type u} [Field κ] [CommRing A] [Algebra κ A] {I : Ideal A} {F : Type u} [NormedField F]
  [IsUltrametricDist F] [CompleteSpace F]

theorem exists_finite_isPresentedFunctionWithResidue_comap {f : (A →+* F) → F} {a : A} (hf : IsPresentedFunctionWithResidue κ I f a) :
    ∃ S : Set A, S.Finite ∧ ∀ (B : Type u) [CommRing B] [Algebra κ B] (ev : B →+* A),
      (∀ c, ev (algebraMap κ B c) = algebraMap κ A c) → (S ⊆ Set.range ev) →
      ∃ (f' : (B →+* F) → F) (b : B), IsPresentedFunctionWithResidue κ (I.comap ev) f' b ∧ ev b = a ∧
        ∀ π, IsAdmissible I π → f' (π.comp ev) = f π := by
  classical
  obtain ⟨P, z, hz, hfz⟩ := hf
  obtain ⟨u, hu⟩ := P.hJ
  refine ⟨{a, u} ∪ Set.range P.y₀ ∪ (⋃ j, ((P.G j).coeffs : Set A)) ∪ (z.coeffs : Set A), ?_, ?_⟩
  · refine ((((Set.toFinite _).union (Set.finite_range _)).union ?_).union (Finset.finite_toSet _))
    exact Set.finite_iUnion fun j => Finset.finite_toSet _
  intro B _ _ ev hc hS
  have hlift : ∀ x ∈ ({a, u} ∪ Set.range P.y₀ ∪ (⋃ j, ((P.G j).coeffs : Set A)) ∪ (z.coeffs : Set A)),
      ∃ b, ev b = x := fun x hx => hS hx
  obtain ⟨b₀, hb₀⟩ := hlift a (by simp)
  obtain ⟨u', hu'⟩ := hlift u (by simp)
  choose y' hy' using fun j => hlift (P.y₀ j) (by simp)
  have hGl : ∀ j, P.G j ∈ Set.range (map ev : MvPolynomial (Fin P.m ⊕ Fin P.r) B → _) := fun j =>
    MvPolynomial.mem_range_map_iff_coeffs_subset.2 fun x hx => hS (by
      refine Or.inl (Or.inr ?_)
      exact Set.mem_iUnion.2 ⟨j, hx⟩)
  choose G' hG' using hGl
  obtain ⟨z', hz'⟩ : z ∈ Set.range (map ev : MvPolynomial (Fin P.m ⊕ Fin P.r) B → _) :=
    MvPolynomial.mem_range_map_iff_coeffs_subset.2 fun x hx => hS (Or.inr hx)
  have hv : (fun i => ev (Sum.elim y' (fun l => algebraMap κ B (P.φ l 0)) i)) =
      Sum.elim P.y₀ fun l => algebraMap κ A (P.φ l 0) := by
    funext i; rcases i with i | l <;> simp [hc, hy']
  have ha : ∀ G : MvPolynomial (Fin P.m ⊕ Fin P.r) B, ev (aeval (Sum.elim y' fun l => algebraMap κ B (P.φ l 0)) G) =
      aeval (Sum.elim P.y₀ fun l => algebraMap κ A (P.φ l 0)) (map ev G) := fun G => by
    rw [← Desingularization.LogResolution.ThickLocalUniformization.henselValues.aeval_map_apply_eq, hv]
  let P' : ImplicitPresentation κ (I.comap ev) :=
    { m := P.m, r := P.r, n := P.n, arg := P.arg, φ := P.φ, G := G', y₀ := y'
      harg := fun l i => by rw [Ideal.mem_comap, hy']; exact P.harg l i
      hG := fun j => by rw [Ideal.mem_comap, ha, hG']; exact P.hG j
      hJ := by
        refine ⟨u', ?_⟩
        rw [Ideal.mem_comap, map_sub, map_mul, map_one, RingHom.map_det, hu']
        convert hu using 4
        ext j c
        simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_add, map_sum, map_mul, ha,
          ← pderiv_map, hG', apply_ite ev, map_zero, hc] }
  let f' : (B →+* F) → F := fun ρ => if h : IsAdmissible (I.comap ev) ρ then
    eval₂ ρ (Sum.elim (UniqueSolutionOnBall.existsUnique_isSolutionAt_of_isAdmissible P' ρ h).exists.choose (P'.seriesValue ρ (UniqueSolutionOnBall.existsUnique_isSolutionAt_of_isAdmissible P' ρ h).exists.choose)) z'
    else 0
  have key : ∀ ρ, IsAdmissible (I.comap ev) ρ → ∀ y, P'.IsSolutionAt ρ y → f' ρ = eval₂ ρ (Sum.elim y (P'.seriesValue ρ y)) z' := by
    intro ρ h y hy
    simp only [f', dif_pos h]
    rw [(UniqueSolutionOnBall.existsUnique_isSolutionAt_of_isAdmissible P' ρ h).unique (UniqueSolutionOnBall.existsUnique_isSolutionAt_of_isAdmissible P' ρ h).exists.choose_spec hy]
  refine ⟨f', b₀, ⟨P', z', ?_, key⟩, hb₀, fun π hπ => ?_⟩
  · show aeval (Sum.elim y' fun l => algebraMap κ B (P.φ l 0)) z' - b₀ ∈ I.comap ev
    rw [Ideal.mem_comap, map_sub, ha, hz', hb₀]; exact hz
  · obtain ⟨y, hy, -⟩ := UniqueSolutionOnBall.existsUnique_isSolutionAt_of_isAdmissible P π hπ
    have hφ : P'.seriesValue (π.comp ev) y = P.seriesValue π y := by
      funext l; simp only [ImplicitPresentation.seriesValue, RingHom.comp_apply, hc]; rfl
    have hy2 : P'.IsSolutionAt (π.comp ev) y := ⟨fun j => by
      rw [hφ, ← eval₂_map]; show eval₂ π _ (map ev (G' j)) = 0; rw [hG']; exact hy.1 j,
      fun c => by show ‖y c - π (ev (y' c))‖ < 1; rw [hy']; exact hy.2 c⟩
    rw [key _ ⟨fun c => hπ.1 _, fun c hc' => hπ.2 _ hc'⟩ y hy2, hφ, ← eval₂_map, hz', hfz π hπ y hy]

end

section
open Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.IsPresentedFunction
variable {K : Type u} [Field K] {F : Type u} [NormedField F]

theorem isPresentedFunctionWithResidue_mvPolynomial_iff {γ : Subfield K} {R : Subring K} (hγ : IsFFiniteSubfield γ) (h : γ.toSubring ≤ R) {σ : Type}
    [Algebra γ (MvPolynomial σ R)] (ha : ∀ c : γ, algebraMap γ (MvPolynomial σ R) c = C ⟨c, h c.2⟩)
    {I : Ideal (MvPolynomial σ R)} {f : (MvPolynomial σ R →+* F) → F} {a} :
    Desingularization.LogResolution.PushedBall.IsPresentedFunctionWithResidue ((groundIn γ R).map C) I f a ↔ HenselianFunctions.IsPresentedFunctionWithResidue γ I f a :=
  ⟨overField_of_ground_le_range γ (by rintro _ ⟨r, hr, rfl⟩; exact ⟨⟨r, hr⟩, ha _⟩),
    of_overField_of_range_le_ground (κ := γ) ((isGround_map_iff _ (C_injective _ _)).2 ((isGround_groundIn_iff h).2 hγ)) fun c => ⟨⟨c, h c.2⟩, c.2, (ha c).symm⟩⟩

end

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.PresentedFunctionMembership

end PresentedFunctionComap

open MvPolynomial
open scoped NNReal

universe u

namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.PresentedFunctionMembership
open Desingularization.LogResolution.AdditiveWords Desingularization.AbsorbingWords Desingularization.LogResolution.AdditiveWords.HenselianValues Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.FFiniteRings.SharpClosureProperties

variable {k K κ : Type u} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k κ]
  {v' : Valuation K ℝ≥0} {n : ℕ} {v : AbsoluteValue K ℝ}

theorem mem_range_aeval_sumElim_C_X {σ : Type} {γ : Subfield K} (W : Set v'.integer)
    [Algebra γ (MvPolynomial σ v'.integer)]
    (x : MvPolynomial σ v'.integer) (hx : ∀ d, x.coeff d ∈ W) :
    x ∈ Set.range (aeval (R := γ) (Sum.elim (fun w : W => (C w.1 : MvPolynomial σ v'.integer)) X)) := by
  classical
  refine ⟨∑ d ∈ x.support, X (Sum.inl ⟨x.coeff d, hx d⟩) * d.prod fun i e => X (Sum.inr i) ^ e, ?_⟩
  rw [map_sum]
  conv_rhs => rw [x.as_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [map_mul, aeval_X, map_finsuppProd, monomial_eq]
  simp only [map_pow, aeval_X, Sum.elim_inl, Sum.elim_inr]

section
variable [IsAlgClosed (Desingularization.AbsorbingWords.RealHahnSeries κ)]

theorem apply_mem_admissibleValueSubring (G : GaussPointContext k κ v v' n) (hγ : IsFFiniteSubfield G.γg) (hle : G.γg.toSubring ≤ v'.integer)
    {σ : Type} [Fintype σ] {J : Ideal (MvPolynomial σ v'.integer)}
    {f : (MvPolynomial σ v'.integer →+* Desingularization.AbsorbingWords.RealHahnSeries κ) → Desingularization.AbsorbingWords.RealHahnSeries κ} {b : MvPolynomial σ v'.integer}
    (hf : IsPresentedFunctionWithResidue ((groundIn G.γg v'.integer).map C) J f b) (Q : K →ₐ[k] Desingularization.AbsorbingWords.RealHahnSeries κ) (hQMemAdmissible : ∀ r : v'.integer, Q r ∈ G.admissibleValueSubring)
    (hlink : ∃ θ : ℝ, θ < 1 ∧ ∀ c ∈ G.γg, ‖Q c - G.P₀ c‖ ≤ θ) (s : σ → Desingularization.AbsorbingWords.RealHahnSeries κ) (hs : ∀ i, s i ∈ G.admissibleValueSubring)
    (hπ : Desingularization.HenselianFunctions.IsAdmissible J (eval₂Hom (PushedBall.restrictPoint Q v'.integer) s)) :
    f (eval₂Hom (PushedBall.restrictPoint Q v'.integer) s) ∈ G.admissibleValueSubring := by
  classical
  set γ := G.γg with hγdef
  set πR : MvPolynomial σ v'.integer →+* Desingularization.AbsorbingWords.RealHahnSeries κ := eval₂Hom (PushedBall.restrictPoint Q v'.integer) s with hπR
  have : Fact (ringChar γ).Prime := ⟨hγ.2.1⟩
  have := ringChar.charP γ
  obtain ⟨D, ⟨t⟩⟩ := IsPresentedFunction.exists_taylorDatum_of_isFFiniteField (R := γ) hγ
  let ιR : γ →+* MvPolynomial σ v'.integer := C.comp (Subring.inclusion hle)
  letI : Algebra γ (MvPolynomial σ v'.integer) := ιR.toAlgebra
  have haR : ∀ c : γ, algebraMap γ (MvPolynomial σ v'.integer) c = C ⟨c, hle c.2⟩ := fun _ => rfl
  let ιA : γ →+* MvPolynomial (Option (Fin (n + 1))) v'.integer := C.comp (Subring.inclusion hle)
  letI : Algebra γ (MvPolynomial (Option (Fin (n + 1))) v'.integer) := ιA.toAlgebra
  have haA : ∀ c : γ, algebraMap γ (MvPolynomial (Option (Fin (n + 1))) v'.integer) c = C ⟨c, hle c.2⟩ :=
    fun _ => rfl
  have hfH : HenselianFunctions.IsPresentedFunctionWithResidue γ J f b := (isPresentedFunctionWithResidue_mvPolynomial_iff hγ hle haR).1 hf
  obtain ⟨S, hSfin, hpull⟩ := exists_finite_isPresentedFunctionWithResidue_comap (F := Desingularization.AbsorbingWords.RealHahnSeries κ) hfH
  let W : Set v'.integer := insert 0 (⋃ x ∈ hSfin.toFinset, (x.coeffs : Set v'.integer))
  have hWfin : W.Finite :=
    (Set.Finite.biUnion hSfin.toFinset.finite_toSet fun x _ => Finset.finite_toSet _).insert 0
  haveI : Fintype W := hWfin.fintype
  let ev : MvPolynomial (W ⊕ σ) γ →ₐ[γ] MvPolynomial σ v'.integer :=
    aeval (Sum.elim (fun w : W => (C w.1 : MvPolynomial σ v'.integer)) X)
  have hSr : S ⊆ Set.range ev.toRingHom := fun x hx => by
    have := mem_range_aeval_sumElim_C_X (γ := γ) W x fun d => by
      by_cases hd : x.coeff d = 0
      · rw [hd]; exact Set.mem_insert _ _
      · exact Set.mem_insert_of_mem _
          (Set.mem_biUnion (hSfin.mem_toFinset.2 hx) (MvPolynomial.coeff_mem_coeffs d hd))
    exact this
  obtain ⟨f', b', hf'H, -, hf'eq⟩ := hpull _ ev.toRingHom (fun c => ev.commutes c) hSr
  let Xs : Finset (Desingularization.AbsorbingWords.RealHahnSeries κ) := (Finset.univ.image fun w : W => Q ((w.1 : v'.integer) : K)) ∪
    (Finset.univ.image s) ∪ (Finset.univ.image fun b' => Q ((t.s b' : γ) : K))
  obtain ⟨U₁, hU₁, hall⟩ := G.exists_common_isAdmissibleDenominator Xs (fun x hx => by
    simp only [Xs, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hx
    rcases hx with (⟨w, rfl⟩ | ⟨i, rfl⟩) | ⟨b', rfl⟩
    · exact hQMemAdmissible _
    · exact hs i
    · exact hQMemAdmissible ⟨_, hle (t.s b').2⟩)
  set IA := residueIdealAway v' (rename Fin.castSucc U₁) with hIA
  set pt := G.gaussPoint U₁ with hpt
  have hadm : Desingularization.HenselianFunctions.IsAdmissible IA pt := G.isAdmissible_gaussPoint hU₁
  have hrep : ∀ x ∈ Xs, ∃ (g : (MvPolynomial (Option (Fin (n + 1))) v'.integer →+* Desingularization.AbsorbingWords.RealHahnSeries κ) → Desingularization.AbsorbingWords.RealHahnSeries κ)
      (a : MvPolynomial (Option (Fin (n + 1))) v'.integer),
      IsPresentedFunctionWithResidue ((groundIn γ v'.integer).map C) IA g a ∧ g pt = x := fun x hx => by
    obtain ⟨g, ⟨a, hg⟩, e⟩ := hall x hx
    exact ⟨g, a, hg, e.symm⟩
  choose! gs as hgs using hrep
  have hXw : ∀ w : W, Q ((w.1 : v'.integer) : K) ∈ Xs := fun w => by
    simp only [Xs, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inl (Or.inl ⟨w, rfl⟩)
  have hXs : ∀ i, s i ∈ Xs := fun i => by
    simp only [Xs, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inl (Or.inr ⟨i, rfl⟩)
  have hXb : ∀ b', Q ((t.s b' : γ) : K) ∈ Xs := fun b' => by
    simp only [Xs, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inr ⟨b', rfl⟩
  have hptC : ∀ r : v'.integer, pt (C r) = G.P₀ r := fun r => by
    simp only [hpt, GaussPointContext.gaussPoint]; rw [pointAway_C]
  obtain ⟨θ, hθ1, hθc⟩ := hlink
  let σt : Fin D → (MvPolynomial (Option (Fin (n + 1))) v'.integer →+* Desingularization.AbsorbingWords.RealHahnSeries κ) → Desingularization.AbsorbingWords.RealHahnSeries κ :=
    fun b' π => gs (Q ((t.s b' : γ) : K)) π - π (algebraMap γ _ (t.s b'))
  have hσt : ∀ b', IsPresentedFunctionWithResidue ((groundIn γ v'.integer).map C) IA (σt b') 0 := fun b' => by
    have h0 := IsPresentedFunction.add (hgs _ (hXb b')).1
      (IsPresentedFunction.neg (g := (groundIn γ v'.integer).map C) (I := IA) (IsPresentedFunction.const (F := Desingularization.AbsorbingWords.RealHahnSeries κ)
        (algebraMap γ (MvPolynomial (Option (Fin (n + 1))) v'.integer) (t.s b'))))
    have hsm0 : ‖(fun π => gs (Q ((t.s b' : γ) : K)) π + -π (algebraMap γ _ (t.s b'))) pt‖ < 1 := by
      show ‖gs (Q ((t.s b' : γ) : K)) pt + -pt (algebraMap γ _ (t.s b'))‖ < 1
      rw [(hgs _ (hXb b')).2, haA, hptC, ← sub_eq_add_neg]
      exact (hθc _ (t.s b').2).trans_lt hθ1
    have hres := G.residue_mem_residueIdealAway_of_norm_lt_one hU₁ h0 hsm0
    exact IsPresentedFunction.congr (IsPresentedFunction.of_sub_mem h0 (by simpa using hres)) fun π _ => sub_eq_add_neg _ _
  have hsm : ∀ π, Desingularization.HenselianFunctions.IsAdmissible IA π → ∀ b', ‖σt b' π‖ < 1 := fun π hπ' b' => by
    have := (IsPresentedFunction.norm_sub_lt_one_and_norm_le_one (hσt b') π hπ').1
    rwa [map_zero, sub_zero] at this
  have hexu : ∀ π, Desingularization.HenselianFunctions.IsAdmissible IA π →
      ∃! χ : γ →+* Desingularization.AbsorbingWords.RealHahnSeries κ, IsTwist t (π.comp (algebraMap γ _)) (fun b' => σt b' π) χ := fun π hπ' =>
    twistExistsUnique t (Desingularization.AbsorbingWords.RealHahnSeries κ) _ _ (fun c => hπ'.1 _) (hsm π hπ')
  let χ : (MvPolynomial (Option (Fin (n + 1))) v'.integer →+* Desingularization.AbsorbingWords.RealHahnSeries κ) → (γ →+* Desingularization.AbsorbingWords.RealHahnSeries κ) := fun π =>
    if hπ' : Desingularization.HenselianFunctions.IsAdmissible IA π then (hexu π hπ').exists.choose else π.comp (algebraMap γ _)
  have hχ : ∀ π (hπ' : Desingularization.HenselianFunctions.IsAdmissible IA π), IsTwist t (π.comp (algebraMap γ _)) (fun b' => σt b' π) (χ π) :=
    fun π hπ' => by simp only [χ, dif_pos hπ']; exact (hexu π hπ').exists.choose_spec
  have hσH : ∀ b', HenselianFunctions.IsPresentedFunctionWithResidue γ IA (σt b') 0 := fun b' => (isPresentedFunctionWithResidue_mvPolynomial_iff hγ hle haA).1 (hσt b')
  have hχc : ∀ c : γ, HenselianFunctions.IsPresentedFunctionWithResidue γ IA (fun π => χ π c) (algebraMap γ (MvPolynomial (Option (Fin (n + 1))) v'.integer) c) := by
    intro c
    have h1 := Desingularization.LogResolution.ThickLocalUniformization.henselValues.isPresentedFunctionWithResidue_tsum (κ := γ) (I := IA) (F := Desingularization.AbsorbingWords.RealHahnSeries κ) t (fun b' => σt b')
      (fun _ => 0) (fun _ => Ideal.zero_mem _) hσH (t.T c)
    rw [t.const] at h1
    refine (isPresentedFunctionWithResidue_mvPolynomial_iff hγ hle haA).1 (IsPresentedFunction.congr ((isPresentedFunctionWithResidue_mvPolynomial_iff hγ hle haA).2 h1) fun π hπ' => ?_)
    exact Desingularization.LogResolution.ThickLocalUniformization.henselValues.apply_eq_tsum_taylorMap_of_isTwist t (π.comp (algebraMap γ _)) (fun c => hπ'.1 _) _ (hsm π hπ') _ (hχ π hπ') c
  have hσe : ∀ π (hπ' : Desingularization.HenselianFunctions.IsAdmissible IA π),
      (fun b' => χ π (t.s b') - π (algebraMap γ (MvPolynomial (Option (Fin (n + 1))) v'.integer) (t.s b'))) =
        fun b' => σt b' π := fun π hπ' => funext fun b' => by
    rw [(hχ π hπ').1 b']
    show π (algebraMap γ _ (t.s b')) + σt b' π - π (algebraMap γ _ (t.s b')) = σt b' π
    ring
  have h3 : ∀ b', HenselianFunctions.IsPresentedFunctionWithResidue γ IA
      (fun π => χ π (t.s b') - π (algebraMap γ (MvPolynomial (Option (Fin (n + 1))) v'.integer) (t.s b'))) 0 :=
    fun b' => (isPresentedFunctionWithResidue_mvPolynomial_iff hγ hle haA).1 (IsPresentedFunction.congr (hσt b') fun π hπ' => congrFun (hσe π hπ') b')
  have h4 : ∀ π, Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.IsAdmissible IA π → IsTwist t (π.comp (algebraMap γ _))
      (fun b' => χ π (t.s b') - π (algebraMap γ (MvPolynomial (Option (Fin (n + 1))) v'.integer) (t.s b')))
      (χ π) := fun π hπ' => by rw [hσe π hπ']; exact hχ π hπ'
  let fi : W ⊕ σ → (MvPolynomial (Option (Fin (n + 1))) v'.integer →+* Desingularization.AbsorbingWords.RealHahnSeries κ) → Desingularization.AbsorbingWords.RealHahnSeries κ :=
    Sum.elim (fun w => gs (Q ((w.1 : v'.integer) : K))) (fun i => gs (s i))
  let ai : W ⊕ σ → MvPolynomial (Option (Fin (n + 1))) v'.integer :=
    Sum.elim (fun w => as (Q ((w.1 : v'.integer) : K))) (fun i => as (s i))
  have hfi : ∀ i, HenselianFunctions.IsPresentedFunctionWithResidue γ IA (fi i) (ai i) := by
    rintro (w | i)
    · exact (isPresentedFunctionWithResidue_mvPolynomial_iff hγ hle haA).1 (hgs _ (hXw w)).1
    · exact (isPresentedFunctionWithResidue_mvPolynomial_iff hγ hle haA).1 (hgs _ (hXs i)).1
  have hχQ : χ pt = (Q : K →+* Desingularization.AbsorbingWords.RealHahnSeries κ).comp γ.subtype := by
    refine (hexu _ hadm).unique (hχ _ hadm) ⟨fun b' => ?_, θ, hθ1, fun c => ?_⟩
    · show Q ((t.s b' : γ) : K) = pt (algebraMap γ _ (t.s b')) + (gs (Q ((t.s b' : γ) : K)) pt -
        pt (algebraMap γ _ (t.s b')))
      rw [(hgs _ (hXb b')).2]; ring
    · show ‖Q (c : K) - pt (algebraMap γ _ c)‖ ≤ θ
      rw [haA, hptC]; exact hθc _ c.2
  have hT : (eval₂Hom (χ pt) fun i => fi i pt) = πR.comp ev.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      rw [coe_eval₂Hom, eval₂_C, hχQ]
      show Q (c : K) = πR (ev (algebraMap γ _ c))
      rw [ev.commutes, haR]
      simp [hπR, PushedBall.restrictPoint]
    · rintro (w | i)
      · rw [coe_eval₂Hom, eval₂_X]
        show gs _ pt = πR (ev (X (Sum.inl w)))
        rw [(hgs _ (hXw w)).2]
        simp [ev, hπR, PushedBall.restrictPoint]
      · rw [coe_eval₂Hom, eval₂_X]
        show gs _ pt = πR (ev (X (Sum.inr i)))
        rw [(hgs _ (hXs i)).2]
        simp [ev, hπR]
  have hJ : ∀ c ∈ J.comap ev.toRingHom, aeval ai c ∈ IA := by
    intro c hc
    have hp := Desingularization.LogResolution.ThickLocalUniformization.henselValues.isPresentedFunctionWithResidue_eval₂Hom (κ := γ) (I := IA) (F := Desingularization.AbsorbingWords.RealHahnSeries κ) χ hχc fi ai hfi c
    have hv : ‖(fun π => eval₂Hom (χ π) (fun i => fi i π) c) pt‖ < 1 := by
      show ‖(eval₂Hom (χ pt) fun i => fi i pt) c‖ < 1
      rw [hT]; exact hπ.2 _ hc
    exact G.residue_mem_residueIdealAway_of_norm_lt_one hU₁ ((isPresentedFunctionWithResidue_mvPolynomial_iff hγ hle haA).2 hp) hv
  have hcomp := Desingularization.LogResolution.ThickLocalUniformization.henselValues.isPresentedFunctionWithResidue_comp_eval₂Hom (κ := γ) (I := IA) (F := Desingularization.AbsorbingWords.RealHahnSeries κ) t χ hχc h3 h4 fi ai hfi _ hJ f' b' hf'H
  refine (G.mem_admissibleValueSubring_iff).2 ⟨U₁, hU₁, fun π => f' (eval₂Hom (χ π) fun i => fi i π),
    ⟨aeval ai b', (isPresentedFunctionWithResidue_mvPolynomial_iff hγ hle haA).2 hcomp⟩, ?_⟩
  show f πR = f' (eval₂Hom (χ pt) fun i => fi i pt)
  rw [hT, hf'eq πR ⟨hπ.1, hπ.2⟩]

end

end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.PointClasses.PresentedFunctionMembership
