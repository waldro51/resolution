module

public import Desingularization.LogResolution.OrthonormalFrames.AlgebraicAdjoinIndependence
public import Desingularization.LogResolution.IsometricExtensions.RestrictedSeriesTranslation

@[expose] public section

section LiftToUnitBall

open scoped NNReal
open MvPowerSeries Set

universe u
namespace Desingularization.LogResolution.DeckTransformations.BallResidues
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

variable {P : Type u} [NormedField P] [IsUltrametricDist P] {m : ℕ}

noncomputable def liftToUnitBall (f : MvPowerSeries (Fin m) P) : MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) :=
  fun I => if h : ‖coeff I f‖ ≤ 1 then ⟨coeff I f, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 h⟩ else 0

lemma coeff_liftToUnitBall (f : MvPowerSeries (Fin m) P) (I : Fin m →₀ ℕ) :
    coeff I (liftToUnitBall f) = if h : ‖coeff I f‖ ≤ 1 then ⟨coeff I f, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 h⟩ else 0 := rfl

lemma map_liftToUnitBall {f : MvPowerSeries (Fin m) P} (hf : CoeffNormLeOne f) : map unitBallInclusion (liftToUnitBall f) = f := by
  ext I
  rw [coeff_map, coeff_liftToUnitBall, dif_pos (hf I)]; rfl

lemma map_unitBallInclusion_injective :
    Function.Injective (map (unitBallInclusion (P := P)) : MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) → MvPowerSeries (Fin m) P) := by
  intro a b h
  ext I
  have hc := congrArg (coeff I) h
  rw [coeff_map, coeff_map] at hc
  exact hc

lemma map_unitBallInclusion_eval₂_liftToUnitBall {n : Type} (V : n → MvPowerSeries (Fin m) P) (hV : ∀ i, CoeffNormLeOne (V i))
    (F : MvPolynomial n (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)) :
    map unitBallInclusion (MvPolynomial.eval₂ C (fun i => liftToUnitBall (V i)) F) = MvPolynomial.eval₂ C V (F.map unitBallInclusion) := by
  rw [show map unitBallInclusion (MvPolynomial.eval₂ C (fun i => liftToUnitBall (V i)) F) =
    (map (σ := Fin m) (unitBallInclusion (P := P))) (MvPolynomial.eval₂ C (fun i => liftToUnitBall (V i)) F) from rfl,
    MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_map]
  congr 1
  · ext a : 1; simp [map_C]
  · funext i; exact map_liftToUnitBall (hV i)

lemma map_residue_eval₂ {n : Type} (W : n → MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)) (F : MvPolynomial n (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)) :
    map (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)) (MvPolynomial.eval₂ C W F) =
      MvPolynomial.eval₂ C (fun i => map (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)) (W i))
        (F.map (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P))) := by
  rw [show map (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)) (MvPolynomial.eval₂ C W F) =
    (map (σ := Fin m) (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P))) (MvPolynomial.eval₂ C W F) from rfl,
    MvPolynomial.eval₂_comp_left, MvPolynomial.eval₂_map]
  congr 1
  ext a : 1; simp [map_C]

lemma map_residue_liftToUnitBall_eq_C {f : MvPowerSeries (Fin m) P} (x : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) (h0 : constantCoeff f = x)
    (hI : ∀ I, I ≠ 0 → ‖coeff I f‖ < 1) :
    map (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)) (liftToUnitBall f) = C (ballResidue x) := by
  ext I
  rw [coeff_map, coeff_C, coeff_liftToUnitBall]
  by_cases h : I = 0
  · subst h
    rw [if_pos rfl]
    have e : coeff 0 f = x := by rw [coeff_zero_eq_constantCoeff_apply, h0]
    rw [dif_pos (by rw [e]; exact norm_coe_le_one x)]
    congr 1; exact Subtype.ext e
  · rw [if_neg h, dif_pos (hI I h).le]
    exact (ballResidue_eq_zero_iff _).2 (hI I h)

lemma supNorm_lt_one {f : MvPowerSeries (Fin m) P} (hR : Desingularization.NonarchimedeanAnalysis.IsRestricted f) (h : ∀ I, ‖coeff I f‖ < 1) :
    Desingularization.NonarchimedeanAnalysis.supNorm f < 1 := by
  classical
  have hfin := hR (1 / 2) (by norm_num)
  by_cases hne : hfin.toFinset.Nonempty
  · obtain ⟨I₀, -, hI₀⟩ := hfin.toFinset.exists_max_image (fun I => ‖coeff I f‖) hne
    refine lt_of_le_of_lt (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (C := max (1 / 2) ‖coeff I₀ f‖) (le_max_of_le_left (by norm_num))
      fun I => ?_) (max_lt (by norm_num) (h I₀))
    by_cases hI : I ∈ hfin.toFinset
    · exact le_max_of_le_right (hI₀ I hI)
    · simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_le] at hI
      exact le_max_of_le_left hI.le
  · refine lt_of_le_of_lt (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (C := 1 / 2) (by norm_num) fun I => ?_) (by norm_num)
    by_contra hI
    exact hne ⟨I, by simpa using (not_le.1 hI).le⟩

end Desingularization.LogResolution.DeckTransformations.BallResidues

end LiftToUnitBall

section TranscendentalEvaluation

open scoped NNReal
open MvPowerSeries Set

universe u
namespace Desingularization.LogResolution.DeckTransformations.BallResidues
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

lemma injective_eval₂Hom_option_of_transcendental {κ : Type u} [Field κ] {m : ℕ} (K₀ : Subfield κ) {t : κ}
    (htr : Transcendental K₀ t) :
    Function.Injective (MvPolynomial.eval₂Hom ((MvPolynomial.C).comp (algebraMap K₀ κ))
      (fun o : Option (Fin m) => Option.elim o (MvPolynomial.C t) MvPolynomial.X)) := by
  have heq : MvPolynomial.eval₂Hom ((MvPolynomial.C).comp (algebraMap K₀ κ))
      (fun o : Option (Fin m) => Option.elim o (MvPolynomial.C t) MvPolynomial.X) =
      (MvPolynomial.map (Polynomial.aeval t).toRingHom).comp
        (MvPolynomial.optionEquivRight K₀ (Fin m)).toRingEquiv.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp
    · intro o
      cases o <;> simp
  rw [heq]
  exact (MvPolynomial.map_injective _ (transcendental_iff_injective.1 htr)).comp
    (AlgEquiv.injective _)

variable {P : Type u} [NormedField P] [IsUltrametricDist P] {m : ℕ}

theorem eval₂_ne_zero_of_transcendental (K' : Subfield P) (y : Fin m → MvPowerSeries (Fin m) P)
    (hyR : ∀ l, Desingularization.NonarchimedeanAnalysis.IsRestricted (y l)) (hyI : ∀ l, CoeffNormLeOne (y l))
    (hG : ∀ (G : MvPolynomial (Fin m) P) I, ‖G.coeff I‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (MvPolynomial.aeval y G))
    (ρx : MvPowerSeries (Fin m) P) (x : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) (h0 : constantCoeff ρx = x)
    (hI : ∀ I, I ≠ 0 → ‖coeff I ρx‖ < 1) (htr : Transcendental (residueSubfield K') (ballResidue x))
    (F : MvPolynomial (Option (Fin m)) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)) (hFK : ∀ J, ((F.coeff J : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) : P) ∈ K')
    (J₁ : Option (Fin m) →₀ ℕ) (hF1 : ‖((F.coeff J₁ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) : P)‖ = 1) :
    MvPolynomial.eval₂ C (fun o => Option.elim o ρx y) (F.map unitBallInclusion) ≠ 0 := by
  classical
  intro hzero
  set r := IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) with hr
  set V : Option (Fin m) → MvPowerSeries (Fin m) P := fun o => Option.elim o ρx y with hVdef
  have hρI : CoeffNormLeOne ρx := by
    intro I
    by_cases h : I = 0
    · subst h; rw [coeff_zero_eq_constantCoeff_apply, h0]; exact norm_coe_le_one x
    · exact (hI I h).le
  have hVI : ∀ o, CoeffNormLeOne (V o) := by
    intro o; cases o
    · exact hρI
    · exact hyI _
  have hE0 : MvPolynomial.eval₂ C (fun o => liftToUnitBall (V o)) F = 0 := by
    apply map_unitBallInclusion_injective; rw [map_unitBallInclusion_eval₂_liftToUnitBall V hVI, map_zero]; exact hzero
  have hred := congrArg (map (σ := Fin m) r) hE0
  rw [map_residue_eval₂, map_zero] at hred
  set yb : Fin m → MvPowerSeries (Fin m) (IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)) :=
    fun l => map r (liftToUnitBall (y l)) with hyb
  have hVb : (fun o => map r (liftToUnitBall (V o))) = fun o => Option.elim o (C (ballResidue x)) yb := by
    funext o; cases o
    · exact map_residue_liftToUnitBall_eq_C x h0 hI
    · rfl
  rw [hVb] at hred
  obtain ⟨Gb, hGbdef⟩ : ∃ Gb : MvPolynomial (Fin m) (IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)),
      Gb = MvPolynomial.eval₂ MvPolynomial.C
        (fun o => Option.elim o (MvPolynomial.C (ballResidue x)) MvPolynomial.X) (F.map r) := ⟨_, rfl⟩
  have hGb : MvPolynomial.eval₂Hom C yb Gb = 0 := by
    have e := MvPolynomial.eval₂_comp_left (MvPolynomial.eval₂Hom C yb) MvPolynomial.C
      (fun o => Option.elim o (MvPolynomial.C (ballResidue x)) MvPolynomial.X) (F.map r)
    have hc : (MvPolynomial.eval₂Hom C yb).comp MvPolynomial.C = C := by
      ext a : 1; simp
    have hg : (MvPolynomial.eval₂Hom C yb) ∘
        (fun o => Option.elim o (MvPolynomial.C (ballResidue x)) MvPolynomial.X) =
        fun o => Option.elim o (C (ballResidue x)) yb := by
      funext o; cases o <;> simp
    rw [hGbdef, e, hc, hg]; exact hred
  have hmem : ∀ J, r (F.coeff J) ∈ residueSubfield K' := fun J => ballResidue_mem_residueSubfield _ (hFK J)
  let Ft : MvPolynomial (Option (Fin m)) (residueSubfield K') :=
    ∑ J ∈ F.support, MvPolynomial.monomial J ⟨r (F.coeff J), hmem J⟩
  have hFt : ∀ J, ((Ft.coeff J : residueSubfield K') : IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)) = r (F.coeff J) := by
    intro J
    simp only [Ft, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [MvPolynomial.notMem_support_iff.1 h, map_zero]; rfl
  have hmapFt : Ft.map (algebraMap (residueSubfield K') _) = F.map r := by
    ext J; rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map]; exact hFt J
  have hGbFt : Gb = MvPolynomial.eval₂Hom ((MvPolynomial.C).comp (algebraMap (residueSubfield K') _))
      (fun o : Option (Fin m) => Option.elim o (MvPolynomial.C (ballResidue x)) MvPolynomial.X) Ft := by
    rw [hGbdef, ← hmapFt, MvPolynomial.eval₂_map]; rfl
  have hFt0 : Ft ≠ 0 := by
    intro h
    have := hFt J₁
    rw [h, MvPolynomial.coeff_zero, Finsupp.zero_apply, ZeroMemClass.coe_zero] at this
    exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.residue_ne_zero_iff_norm_eq_one _).2 hF1 this.symm
  have hGb0 : Gb ≠ 0 := by
    rw [hGbFt]
    exact fun h => hFt0 (injective_eval₂Hom_option_of_transcendental _ htr (h.trans (map_zero _).symm))
  obtain ⟨J₂, hJ₂⟩ := MvPolynomial.ne_zero_iff.1 hGb0
  let sec := Function.surjInv (IsLocalRing.residue_surjective (R := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P))
  let G0 : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) :=
    ∑ J ∈ Gb.support, MvPolynomial.monomial J (sec (Gb.coeff J))
  have hG0 : G0.map r = Gb := by
    ext J
    rw [MvPolynomial.coeff_map]
    simp only [G0, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · exact Function.surjInv_eq _ _
    · rw [map_zero, MvPolynomial.notMem_support_iff.1 h]
  set G := G0.map unitBallInclusion with hGdef
  have hGJ : ‖G.coeff J₂‖ = 1 := by
    rw [hGdef, MvPolynomial.coeff_map]
    apply (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.residue_ne_zero_iff_norm_eq_one _).1
    rw [← MvPolynomial.coeff_map, hG0]; exact hJ₂
  have halgP : algebraMap P (MvPowerSeries (Fin m) P) = C := RingHom.ext (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C _ _)
  have hyG : MvPolynomial.aeval y G = map unitBallInclusion (MvPolynomial.eval₂ C (fun l => liftToUnitBall (y l)) G0) := by
    rw [map_unitBallInclusion_eval₂_liftToUnitBall y hyI, MvPolynomial.aeval_def, halgP]
  have hred2 : map r (MvPolynomial.eval₂ C (fun l => liftToUnitBall (y l)) G0) = 0 := by
    rw [map_residue_eval₂, hG0]; exact hGb
  have hlt : ∀ I, ‖coeff I (MvPolynomial.aeval y G)‖ < 1 := by
    intro I
    rw [hyG, coeff_map]
    apply (ballResidue_eq_zero_iff _).1
    have := congrArg (coeff I) hred2
    rw [coeff_map, map_zero] at this
    exact this
  have hR : Desingularization.NonarchimedeanAnalysis.IsRestricted (MvPolynomial.aeval y G) := Desingularization.LogResolution.FiberSystems.TranslationComposition.isRestricted_aeval hyR G
  have := hG G J₂
  rw [hGJ] at this
  exact absurd (supNorm_lt_one hR hlt) (not_lt.2 this)

end Desingularization.LogResolution.DeckTransformations.BallResidues

end TranscendentalEvaluation

section BallResidueEvaluation

open scoped NNReal
open MvPowerSeries Set

universe u
namespace Desingularization.LogResolution.DeckTransformations.BallResidues
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma norm_finsuppProd_pow_le_one {M : ℕ} {x : Fin M → P} (hx : ∀ a, ‖x a‖ ≤ 1) (I : Fin M →₀ ℕ) :
    ‖I.prod fun a e => x a ^ e‖ ≤ 1 := by
  rw [Finsupp.prod, norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun a _ => ?_
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (hx a)

lemma ballResidue_evalTsum_mem_adjoin (K' : Subfield P) {M : ℕ} (x : Fin M → P) (hx : ∀ a, ‖x a‖ ≤ 1) (y : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)
    (c : MvPowerSeries (Fin M) P) (hcR : Desingularization.NonarchimedeanAnalysis.IsRestricted c) (hcK : ∀ I, coeff I c ∈ K' ∧ ‖coeff I c‖ ≤ 1)
    (hev : Desingularization.NonarchimedeanAnalysis.evalTsum x c = y) :
    ballResidue y ∈ IntermediateField.adjoin (residueSubfield K') (range fun a => ballResidue (⟨x a, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 (hx a)⟩ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)) := by
  classical
  set A := IntermediateField.adjoin (residueSubfield K') (range fun a => ballResidue (⟨x a, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 (hx a)⟩ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P))
  set t : (Fin M →₀ ℕ) → P := fun I => coeff I c * I.prod fun a e => x a ^ e with ht
  have hS := hcR (1 / 2) (by norm_num)
  set S := hS.toFinset
  let xo : Fin M → Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P := fun a => ⟨x a, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 (hx a)⟩
  let co : (Fin M →₀ ℕ) → Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P := fun I => ⟨coeff I c, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 (hcK I).2⟩
  let fin : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P := ∑ I ∈ S, co I * ∏ a ∈ I.support, xo a ^ I a
  have hfin : (fin : P) = ∑ I ∈ S, t I := by
    simp only [fin, ht, Finsupp.prod]
    rw [← unitBallInclusion_apply, map_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [map_mul, map_prod]
    simp only [map_pow]; rfl
  have hmemfin : ballResidue fin ∈ A := by
    simp only [fin, map_sum, map_mul, map_prod, map_pow]
    refine sum_mem fun I _ => mul_mem ?_ (prod_mem fun a _ => pow_mem ?_ _)
    · exact IntermediateField.algebraMap_mem A ⟨ballResidue (co I), ballResidue_mem_residueSubfield _ (hcK I).1⟩
    · exact IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩
  by_cases hsum : Summable t
  · have hsplit := hsum.sum_add_tsum_compl (s := S)
    have htail : ‖∑' I : ↑((S : Set (Fin M →₀ ℕ))ᶜ), t I‖ ≤ 1 / 2 := by
      refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (by norm_num) fun I => ?_
      have hI : ‖coeff (I : Fin M →₀ ℕ) c‖ < 1 / 2 := by
        have := I.2
        simp only [Set.mem_compl_iff, Finset.mem_coe, S, Set.Finite.mem_toFinset,
          Set.mem_ofPred_eq, not_le] at this
        exact this
      simp only [ht, norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (norm_finsuppProd_pow_le_one hx _)).trans hI.le
    have hy : (y : P) = (fin : P) + ∑' I : ↑((S : Set (Fin M →₀ ℕ))ᶜ), t I := by
      rw [hfin, hsplit, ← hev]; rfl
    have hrs : ballResidue y = ballResidue fin := by
      rw [ballResidue_eq_iff, hy, add_sub_cancel_left]
      exact htail.trans_lt (by norm_num)
    rw [hrs]
    exact hmemfin
  · have hy : (y : P) = 0 := by
      rw [← hev]
      exact tsum_eq_zero_of_not_summable hsum
    have hy0 : y = 0 := Subtype.ext hy
    have h0 : ballResidue (0 : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) = 0 := map_zero (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P))
    rw [hy0, h0]
    exact zero_mem _

end Desingularization.LogResolution.DeckTransformations.BallResidues

end BallResidueEvaluation

section FrameResidues

open scoped NNReal
open MvPowerSeries Set

universe u
namespace Desingularization.LogResolution.DeckTransformations.BallResidues
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p n n' j : ℕ} {η : K →ₐ[k] P}

noncomputable def frameResidues {T : UltrametricSetting p η n n' j} (F : OrthonormalFlagFrame T) : Fin F.M → IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) :=
  fun a => ballResidue (⟨F.x a, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 (F.x_le a)⟩ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)

lemma ballResidue_coeff_mul_mem_adjoin (T : UltrametricSetting p η n n' j) (F : OrthonormalFlagFrame T) (a : K) (e : P) (he : e ∈ T.K')
    (h1 : ‖e * η a‖ ≤ 1) :
    ballResidue (⟨e * η a, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 h1⟩ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) ∈ IntermediateField.adjoin (residueSubfield T.K') (range (frameResidues F)) := by
  have hR : e * η a ∈ Subring.closure ((T.K' : Set P) ∪ Set.range η) :=
    Subring.mul_mem _ (Subring.subset_closure (Or.inl he))
      (Subring.subset_closure (Or.inr ⟨a, rfl⟩))
  have hAA : e * η a ∈ T.adjoinRangeClosure := subset_closure hR
  obtain ⟨c, hcR, hcK, hev⟩ := F.aff _ hAA
  exact ballResidue_evalTsum_mem_adjoin T.K' F.x F.x_le ⟨e * η a, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 h1⟩ c hcR
    (fun I => ⟨(hcK I).1, (hcK I).2.trans h1⟩) hev

end Desingularization.LogResolution.DeckTransformations.BallResidues

end FrameResidues

section BallResidueExpansion

open scoped NNReal
open MvPowerSeries Set

universe u
namespace Desingularization.LogResolution.DeckTransformations.BallResidues
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p n n' j : ℕ} {η : K →ₐ[k] P}

lemma exists_ballResidue_eq_sum_mul_pow [Fact p.Prime] (T : UltrametricSetting p η n n' j) (F : OrthonormalFlagFrame T) (g : K) (hg0 : g ≠ 0) (c0 : P)
    (hc0K : c0 ∈ T.K') (hx1 : ‖c0 * η g‖ ≤ 1) (hc0 : ‖c0‖ * ‖η g‖ = 1) (N : ℕ) :
    ∃ (r : ℕ) (β α : Fin r → IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)), (∀ s, β s ∈ residueSubfield T.K') ∧
      (∀ s, α s ∈ IntermediateField.adjoin (residueSubfield T.K') (range (frameResidues F))) ∧
      ballResidue (⟨c0 * η g, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 hx1⟩ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) = ∑ s, β s * α s ^ p ^ N := by
  obtain ⟨r, b, a, hbB, hle, hlt⟩ := T.grB g N hg0
  have he : ∀ s, ∃ e ∈ T.P₀, ‖e‖ = ‖η (a s)‖⁻¹ :=
    fun s => T.P₀_onto _ (inv_nonneg.2 (norm_nonneg _))
  choose e heP he using he
  set q := p ^ N with hq
  have hq0 : q ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hα1 : ∀ s, ‖e s * η (a s)‖ ≤ 1 := by
    intro s
    rw [norm_mul, he s]
    by_cases h : ‖η (a s)‖ = 0
    · rw [h]; simp
    · rw [inv_mul_cancel₀ h]
  have hprod : ∀ s, c0 * η (b s) * (e s ^ q)⁻¹ * (e s * η (a s)) ^ q
      = c0 * η (b s * a s ^ q) := by
    intro s
    rw [map_mul, map_pow]
    by_cases h : e s = 0
    · have ha : η (a s) = 0 := by
        have := he s; rw [h, norm_zero] at this
        exact norm_eq_zero.1 (inv_eq_zero.1 this.symm)
      rw [h, ha, zero_pow hq0]; simp
    · rw [mul_pow]; field_simp
  have hβ1 : ∀ s, ‖c0 * η (b s) * (e s ^ q)⁻¹‖ ≤ 1 := by
    intro s
    by_cases h : e s = 0
    · rw [h, zero_pow hq0, inv_zero, mul_zero, norm_zero]; exact zero_le_one
    · have hna : ‖η (a s)‖ ≠ 0 := fun h0 => h (norm_eq_zero.1 (by rw [he s, h0, inv_zero]))
      have h2 : ‖c0 * η (b s) * (e s ^ q)⁻¹‖ = ‖c0 * η (b s * a s ^ q)‖ := by
        rw [← hprod s, norm_mul _ ((e s * η (a s)) ^ q), norm_pow, norm_mul (e s), he s,
          inv_mul_cancel₀ hna, one_pow, mul_one]
      rw [h2, norm_mul]
      calc ‖c0‖ * ‖η (b s * a s ^ q)‖ ≤ ‖c0‖ * ‖η g‖ :=
            mul_le_mul_of_nonneg_left (hle s) (norm_nonneg _)
        _ = 1 := hc0
  let βo : Fin r → Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P := fun s => ⟨c0 * η (b s) * (e s ^ q)⁻¹, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 (hβ1 s)⟩
  let αo : Fin r → Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P := fun s => ⟨e s * η (a s), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 (hα1 s)⟩
  refine ⟨r, fun s => ballResidue (βo s), fun s => ballResidue (αo s), fun s => ballResidue_mem_residueSubfield _ ?_,
    fun s => ballResidue_coeff_mul_mem_adjoin T F (a s) (e s) (T.le₁ (heP s)) (hα1 s), ?_⟩
  · exact T.K'.mul_mem (T.K'.mul_mem hc0K (T.B₀_le _ (hbB s)))
      (T.K'.inv_mem (T.K'.pow_mem (T.le₁ (heP s)) _))
  · have hsum : ballResidue (⟨c0 * η g, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 hx1⟩ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) = ballResidue (∑ s, βo s * αo s ^ q) := by
      rw [ballResidue_eq_iff]
      have : ((∑ s, βo s * αo s ^ q : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) : P) = c0 * η (∑ s, b s * a s ^ q) := by
        rw [← unitBallInclusion_apply, map_sum, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [map_mul, map_pow, unitBallInclusion_apply, unitBallInclusion_apply]
        exact hprod s
      rw [this, ← mul_sub, ← map_sub, norm_mul]
      calc ‖c0‖ * ‖η (g - ∑ s, b s * a s ^ q)‖ < ‖c0‖ * ‖η g‖ := by
            have hc0pos : 0 < ‖c0‖ := by
              rcases (norm_nonneg c0).lt_or_eq with h | h
              · exact h
              · rw [← h, zero_mul] at hc0; exact absurd hc0 zero_ne_one
            exact mul_lt_mul_of_pos_left hlt hc0pos
        _ = 1 := hc0
    rw [hsum]
    change IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_mul, map_pow]

end Desingularization.LogResolution.DeckTransformations.BallResidues

end BallResidueExpansion
