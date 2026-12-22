module

public import Desingularization.LogResolution.OrthonormalFrames.CoeffNormSupNormBound
public import Desingularization.LogResolution.OrthonormalFrames.TateFiniteness
public import Desingularization.CompleteValuedFields.SupNormEvalTsum
public import Desingularization.LogResolution.PurelyInseparableApproximation.TaylorPointsDetermined
public import Desingularization.LogResolution.IsometricExtensions.UniqueTaylorMap

@[expose] public section

section MappedBasisRepresentation

section RestrictedTaylorHom

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.FiberSystems.TranslationComposition

universe u
namespace Desingularization.LogResolution.DeckTransformations.ApproxRepresentation

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ}

abbrev HasRestrictTaylorProperties (T : SettingWithHull p η n n' j m) : Prop :=
  (∀ x y, T.restrictTaylor (x + y) = T.restrictTaylor x + T.restrictTaylor y ∧ T.restrictTaylor (x * y) = T.restrictTaylor x * T.restrictTaylor y) ∧
  (∀ x, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (T.restrictTaylor x) ∧ constantCoeff (T.restrictTaylor x) = x ∧ Desingularization.NonarchimedeanAnalysis.supNorm (T.restrictTaylor x) = ‖x‖) ∧
  (∀ x : T.KK, x.1 ∈ T.K' → T.restrictTaylor x = C x.1) ∧ (∀ x ∈ T.toUltrametricSetting.adjoinRangeClosure, x ∈ T.KK) ∧
  ∀ x : T.KK, x.1 ∈ T.toUltrametricSetting.adjoinRangeClosure → Desingularization.NonarchimedeanAnalysis.IsRestricted (T.restrictTaylor x)

variable {T : SettingWithHull p η n n' j m} (hR : HasRestrictTaylorProperties T)
include hR

noncomputable def restrictTaylorHom : T.KK →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P where
  toFun := T.restrictTaylor
  map_one' := by rw [hR.2.2.1 1 T.K'.one_mem]; rfl
  map_mul' x y := (hR.1 x y).2
  map_zero' := by
    have := (hR.1 0 0).1; simp only [add_zero] at this
    exact (add_eq_left.1 this.symm)
  map_add' x y := (hR.1 x y).1

lemma restrictTaylorHom_apply (x : T.KK) : restrictTaylorHom hR x = T.restrictTaylor x := rfl

lemma restrictTaylor_of_mem_coeffField {x : T.KK} (hx : x.1 ∈ T.K') : T.restrictTaylor x = C x.1 := hR.2.2.1 x hx

lemma supNorm_restrictTaylor (x : T.KK) : Desingularization.NonarchimedeanAnalysis.supNorm (T.restrictTaylor x) = ‖x‖ := (hR.2.1 x).2.2

lemma hasBoundedCoeffs_restrictTaylor (x : T.KK) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (T.restrictTaylor x) := (hR.2.1 x).1

lemma coeffNormLeOne_restrictTaylor {x : T.KK} (hx : ‖(x : P)‖ ≤ 1) : CoeffNormLeOne (T.restrictTaylor x) := fun I =>
  (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hasBoundedCoeffs_restrictTaylor hR x) I).trans ((supNorm_restrictTaylor hR x).trans_le hx)

omit hR in
lemma restrictTaylor_map_eq_expansion (h : K) : T.restrictTaylor ⟨η h, T.L_le h⟩ = T.H.ex ⟨h, trivial⟩ := T.lift_L h

lemma restrictTaylor_eval₂Hom (w : Fin m → T.KK) (q : MvPolynomial (Fin m) T.K') :
    T.restrictTaylor (MvPolynomial.eval₂Hom ((Subring.inclusion (show T.K'.toSubring ≤ T.KK.toSubring from T.le₂))) w q) =
      MvPolynomial.eval₂Hom (C.comp T.K'.subtype) (fun l => T.restrictTaylor (w l)) q := by
  rw [← restrictTaylorHom_apply hR]
  show ((restrictTaylorHom hR).comp (MvPolynomial.eval₂Hom _ w)) q = _
  congr 1
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
  · simp only [RingHom.comp_apply, MvPolynomial.eval₂Hom_C]
    rw [restrictTaylorHom_apply, restrictTaylor_of_mem_coeffField hR r.2]; rfl
  · simp [restrictTaylorHom_apply]

lemma coe_eval₂Hom_inclusion (w : Fin m → T.KK) (q : MvPolynomial (Fin m) T.K') :
    ((MvPolynomial.eval₂Hom ((Subring.inclusion (show T.K'.toSubring ≤ T.KK.toSubring from T.le₂))) w q :
      T.KK) : P) = MvPolynomial.eval (fun l => (w l : P)) (MvPolynomial.map T.K'.subtype q) := by
  show (T.KK.subtype.comp (MvPolynomial.eval₂Hom _ w)) q =
    ((MvPolynomial.eval (fun l => (w l : P))).comp (MvPolynomial.map T.K'.subtype)) q
  congr 1
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_) <;> simp; rfl

omit hR in
lemma aeval_map_subtype (τ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) (q : MvPolynomial (Fin m) T.K') :
    MvPolynomial.aeval τ (MvPolynomial.map T.K'.subtype q) =
      MvPolynomial.eval₂Hom (C.comp T.K'.subtype) τ q := by
  show ((MvPolynomial.aeval τ).toRingHom.comp (MvPolynomial.map T.K'.subtype)) q = _
  congr 1
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_) <;> simp; rfl

lemma restrictTaylor_evalTsum [CompleteSpace P] (w : Fin m → T.KK) (hw : ∀ l, ‖(w l : P)‖ ≤ 1) {D : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P}
    (hD : Desingularization.NonarchimedeanAnalysis.IsRestricted D) (hDK : ∀ I, coeff I D ∈ T.K') (hy : Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => (w l : P)) D ∈ T.KK) :
    T.restrictTaylor ⟨_, hy⟩ = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun l => T.restrictTaylor (w l)) D := by
  classical
  set τP : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P := fun l => T.restrictTaylor (w l)
  have hτ : ∀ l, CoeffNormLeOne (τP l) := fun l => coeffNormLeOne_restrictTaylor hR (hw l)
  have hw' : ∀ l, ‖(fun l => (w l : P)) l‖ ≤ 1 := hw
  rw [← sub_eq_zero]; ext I; rw [map_zero]
  refine eq_zero_of_forall_norm_le_mul (B := 1) fun ε hε => ?_
  set S := (hD ε hε).toFinset
  set qK : MvPolynomial (Fin m) T.K' := ∑ J ∈ S, MvPolynomial.monomial J ⟨coeff J D, hDK J⟩
  set q : MvPolynomial (Fin m) P := MvPolynomial.map T.K'.subtype qK
  have hqc : ∀ J, coeff J (q : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) = if J ∈ S then coeff J D else 0 := by
    intro J
    rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_map, MvPolynomial.coeff_sum]
    simp only [MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs <;> rfl
  have hsm : ∀ J, ‖coeff J (D - (q : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P))‖ ≤ ε := by
    intro J
    rw [map_sub, hqc]
    split_ifs with h
    · simp [hε.le]
    · rw [sub_zero]
      by_contra h'; push Not at h'
      exact h (by simp [S, h'.le])
  have hRq : Desingularization.NonarchimedeanAnalysis.IsRestricted (D - (q : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P)) := isRestricted_sub hD (isRestricted_coe q)
  have hs : Desingularization.NonarchimedeanAnalysis.supNorm (D - (q : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P)) ≤ ε := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le hε.le hsm
  set z : T.KK := MvPolynomial.eval₂Hom ((Subring.inclusion (show T.K'.toSubring ≤ T.KK.toSubring from T.le₂))) w qK
  have hz : (z : P) = MvPolynomial.eval (fun l => (w l : P)) q := coe_eval₂Hom_inclusion hR w qK
  set y : T.KK := ⟨_, hy⟩
  have hsplit : (y : P) = z + Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => (w l : P)) (D - q) := by
    rw [hz, ← Desingularization.LogResolution.FiberSystems.TranslationComposition.evalTsum_coe, ← Desingularization.LogResolution.FiberSystems.TranslationComposition.evalTsum_add hw' (isRestricted_coe q) hRq]; simp [y]
  set r : T.KK := y - z
  have hr : (r : P) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => (w l : P)) (D - q) := by
    simp only [r, Subfield.coe_sub, hsplit]; ring
  have hrn : ‖(r : P)‖ ≤ ε := by rw [hr]; exact (norm_evalTsum_le hw' (hasBoundedCoeffs_of_isRestricted hRq)).trans hs
  have hyz : y = z + r := by simp [r]
  have h1 : T.restrictTaylor y = MvPolynomial.aeval τP q + T.restrictTaylor r := by
    rw [hyz, (hR.1 z r).1, aeval_map_subtype]; congr 1; exact restrictTaylor_eval₂Hom hR w qK
  have h2 : Desingularization.NonarchimedeanAnalysis.Polydisc.comp τP D = MvPolynomial.aeval τP q + Desingularization.NonarchimedeanAnalysis.Polydisc.comp τP (D - q) := by
    rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_coe, ← Desingularization.LogResolution.FiberSystems.TranslationComposition.comp_add hτ (isRestricted_coe q) hRq]; congr 1; abel
  have hxy : T.restrictTaylor y - Desingularization.NonarchimedeanAnalysis.Polydisc.comp τP D = T.restrictTaylor r - Desingularization.NonarchimedeanAnalysis.Polydisc.comp τP (D - q) := by rw [h1, h2]; abel
  show ‖coeff I (T.restrictTaylor y - Desingularization.NonarchimedeanAnalysis.Polydisc.comp τP D)‖ ≤ ε * 1
  rw [hxy, mul_one, map_sub, sub_eq_add_neg]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hasBoundedCoeffs_restrictTaylor hR r) I).trans ((supNorm_restrictTaylor hR r).trans_le hrn)
  · rw [norm_neg]; exact (norm_coeff_comp_le hτ (hasBoundedCoeffs_of_isRestricted hRq) I).trans hs

end
end Desingularization.LogResolution.DeckTransformations.ApproxRepresentation

end RestrictedTaylorHom

section OrthonormalFlagBasisExpansion

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.FiberSystems.TranslationComposition

universe u
namespace Desingularization.LogResolution.DeckTransformations.ApproxRepresentation

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ}
variable {T : SettingWithHull p η n n' j m} (hR : HasRestrictTaylorProperties T)
include hR

lemma expansion_eq_sum_smul_of_eq_sum {M : ℕ} (h : Fin M → K) (g : K) (c : Fin M → P) (hc : ∀ a, c a ∈ T.K')
    (he : η g = ∑ a, c a * η (h a)) :
    T.H.ex ⟨g, trivial⟩ = ∑ a, c a • T.H.ex ⟨h a, trivial⟩ := by
  have hKK : (⟨η g, T.L_le g⟩ : T.KK) =
      ∑ a, (⟨c a, T.le₂ (hc a)⟩ : T.KK) * ⟨η (h a), T.L_le (h a)⟩ := by
    apply Subtype.ext
    simp [he]
  rw [← restrictTaylor_map_eq_expansion, hKK, ← restrictTaylorHom_apply hR, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul, restrictTaylorHom_apply, restrictTaylorHom_apply, restrictTaylor_of_mem_coeffField hR (hc a), restrictTaylor_map_eq_expansion, smul_eq_C_mul]

lemma expansion_mem_span_of_mem_span {M : ℕ} (h : Fin M → K) (g : K)
    (hg : η g ∈ Submodule.span T.K' (Set.range fun a => η (h a))) :
    T.H.ex ⟨g, trivial⟩ ∈ Submodule.span T.K' (Set.range fun a => T.H.ex ⟨h a, trivial⟩) ∧
    T.H.ex ⟨g, trivial⟩ ∈ Submodule.span P (Set.range fun a => T.H.ex ⟨h a, trivial⟩) := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun T.K').1 hg
  have he := expansion_eq_sum_smul_of_eq_sum hR h g (fun a => (c a : P)) (fun a => (c a).2) (by rw [← hc]; rfl)
  rw [he]
  exact ⟨Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ (c a) (Submodule.subset_span ⟨a, rfl⟩),
    Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)⟩

theorem exists_isOrthonormalFlagBasis_isLarge (hExistsOrthonormalFlagBasis : ExistsOrthonormalFlagBasis k p) : ∃ (M : ℕ) (h : Fin M → K) (A : Matrix (Fin M) (Fin M) P),
    IsOrthonormalFlagBasis T.toUltrametricSetting h A ∧ T.IsLarge h := by
  classical
  choose c1 hc1 using fun l => (Finsupp.mem_span_range_iff_exists_finsupp).1 (T.H.coord l)
  obtain ⟨y, hy, hyG⟩ := T.indep
  choose c2 hc2 using fun l => (Finsupp.mem_span_range_iff_exists_finsupp).1 (hy l).1
  set S : Finset K := Finset.univ.biUnion (fun l => (c1 l).support.image Subtype.val) ∪
    Finset.univ.biUnion (fun l => (c2 l).support.image Subtype.val)
  obtain ⟨M, hr, h, A, hOrthonormalFlagBasis, -, hspan⟩ := hExistsOrthonormalFlagBasis K P η n n' j T.toUltrametricSetting T.big 0 Fin.elim0 S
    (linearIndependent_empty_type)
  refine ⟨M, h, A, hOrthonormalFlagBasis, fun l => ?_, y, fun l => ⟨?_, (hy l).2⟩, hyG⟩
  · rw [← hc1 l]
    refine Submodule.sum_mem _ fun g hg => Submodule.smul_mem _ _ ?_
    exact (expansion_mem_span_of_mem_span hR h g (hspan g (Finset.mem_union_left _ (Finset.mem_biUnion.2
      ⟨l, Finset.mem_univ _, Finset.mem_image_of_mem _ hg⟩)))).2
  · rw [← hc2 l]
    refine Submodule.sum_mem _ fun g hg => Submodule.smul_mem _ _ ?_
    exact (expansion_mem_span_of_mem_span hR h g (hspan g (Finset.mem_union_right _ (Finset.mem_biUnion.2
      ⟨l, Finset.mem_univ _, Finset.mem_image_of_mem _ hg⟩)))).1

end
end Desingularization.LogResolution.DeckTransformations.ApproxRepresentation

end OrthonormalFlagBasisExpansion

section RestrictedSeriesMap

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.FiberSystems.TranslationComposition

universe u
namespace Desingularization.LogResolution.DeckTransformations.ApproxRepresentation

section
variable {k P Q : Type u} [Field k] [NormedField P] [IsUltrametricDist P] [NormedField Q]
  [IsUltrametricDist Q] {m : ℕ} (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖)
include hi

lemma supNorm_map (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) : Desingularization.NonarchimedeanAnalysis.supNorm (map i f) = Desingularization.NonarchimedeanAnalysis.supNorm f := by
  unfold Desingularization.NonarchimedeanAnalysis.supNorm
  congr 1
  ext I
  rw [coeff_map, hi]

lemma hasBoundedCoeffs_map {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map i f) := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨C, fun I => ?_⟩
  rw [coeff_map, hi]
  exact hC I

lemma isRestricted_map {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) : Desingularization.NonarchimedeanAnalysis.IsRestricted (map i f) := fun ε hε =>
  (hf ε hε).subset fun I hI => by simpa [coeff_map, hi] using hI

lemma coeffNormLeOne_map {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (hf : CoeffNormLeOne f) : CoeffNormLeOne (map i f) := fun I => by
  rw [coeff_map, hi]
  exact hf I

lemma map_comp [CompleteSpace P] {σ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (hσ : ∀ l, CoeffNormLeOne (σ l)) {D : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P}
    (hD : Desingularization.NonarchimedeanAnalysis.IsRestricted D) : map i (Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ D) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun l => map i (σ l)) (map i D) := by
  ext J
  rw [coeff_map, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp]
  have hc : Continuous i := (AddMonoidHomClass.isometry_of_norm i hi).continuous
  rw [(Desingularization.LogResolution.FiberSystems.TranslationComposition.summable_coeff_mul_coeff_monomialSubst hσ hD J).map_tsum i hc]
  congr 1
  ext I
  rw [map_mul, coeff_map]
  congr 1
  rw [← coeff_map]
  congr 1
  simp only [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst, Finsupp.prod, map_prod, map_pow]

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ} {T : SettingWithHull p η n n' j m}

lemma monomialEval_mem_ambientField (w : Fin m → T.KK) (I : Fin m →₀ ℕ) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (fun l => (w l : P)) I ∈ T.KK := by
  unfold Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval Finsupp.prod
  exact T.KK.prod_mem fun l _ => T.KK.pow_mem (w l).2 _

lemma evalTsum_mem_ambientField [CompleteSpace P] (w : Fin m → T.KK) (hw : ∀ l, ‖(w l : P)‖ ≤ 1)
    {D : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (hD : Desingularization.NonarchimedeanAnalysis.IsRestricted D) (hDK : ∀ I, coeff I D ∈ T.K') :
    Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => (w l : P)) D ∈ T.KK := by
  have hs := Desingularization.LogResolution.FiberSystems.TranslationComposition.summable_coeff_mul_monomialEval (b := fun l => (w l : P)) hw hD
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]
  refine T.closed.mem_of_tendsto hs.hasSum (Filter.Eventually.of_forall fun S => ?_)
  exact T.KK.sum_mem fun I _ => T.KK.mul_mem (T.le₂ (hDK I)) (monomialEval_mem_ambientField w I)

end
end Desingularization.LogResolution.DeckTransformations.ApproxRepresentation

end RestrictedSeriesMap

section CoordinateMonomials

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.FiberSystems.TranslationComposition

universe u
namespace Desingularization.LogResolution.DeckTransformations.ApproxRepresentation

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ} {T : SettingWithHull p η n n' j m}

def subringClosureCoeffRange (T : SettingWithHull p η n n' j m) : Subring P := Subring.closure ((T.K' : Set P) ∪ Set.range η)

lemma mem_adjoinRangeClosure_of_mem_subringClosureCoeffRange {y : P} (hy : y ∈ subringClosureCoeffRange T) : y ∈ T.toUltrametricSetting.adjoinRangeClosure := subset_closure hy

lemma mem_subringClosureCoeffRange_of_mem_coeffField {y : P} (hy : y ∈ T.K') : y ∈ subringClosureCoeffRange T := Subring.subset_closure (Or.inl hy)

lemma map_mem_subringClosureCoeffRange (g : K) : η g ∈ subringClosureCoeffRange T := Subring.subset_closure (Or.inr ⟨g, rfl⟩)

variable {M : ℕ} (h : Fin M → K) (A : Matrix (Fin M) (Fin M) P)

lemma sum_mul_map_mem_subringClosureCoeffRange (hA : ∀ a l, A a l ∈ T.K') (a : Fin M) : ∑ l, A a l * η (h l) ∈ subringClosureCoeffRange T :=
  Subring.sum_mem _ fun l _ => Subring.mul_mem _ (mem_subringClosureCoeffRange_of_mem_coeffField (hA a l)) (map_mem_subringClosureCoeffRange (h l))

def coordElem (hA : ∀ a l, A a l ∈ T.K') (a : Fin M) : T.KK :=
  ⟨∑ l, A a l * η (h l), T.KK.sum_mem fun l _ => T.KK.mul_mem (T.le₂ (hA a l)) (T.L_le (h l))⟩

variable (hR : HasRestrictTaylorProperties T)
include hR

lemma hullRestriction_eq_restrictTaylor_coordElem (hA : ∀ a l, A a l ∈ T.K') (a : Fin M) : T.hullRestriction h A a = T.restrictTaylor (coordElem h A hA a) := by
  have : coordElem h A hA a = ∑ l, (⟨A a l, T.le₂ (hA a l)⟩ : T.KK) * ⟨η (h l), T.L_le (h l)⟩ := by
    apply Subtype.ext; simp [coordElem]
  rw [this, ← restrictTaylorHom_apply hR, map_sum]
  unfold SettingWithHull.hullRestriction
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul, restrictTaylorHom_apply, restrictTaylorHom_apply, restrictTaylor_of_mem_coeffField hR (hA a l), restrictTaylor_map_eq_expansion, smul_eq_C_mul]

def coordMonomial (hA : ∀ a l, A a l ∈ T.K') (α : Fin M →₀ ℕ) : T.KK := ∏ a, coordElem h A hA a ^ α a

omit hR in
lemma coordMonomial_mem_subringClosureCoeffRange (hA : ∀ a l, A a l ∈ T.K') (α : Fin M →₀ ℕ) : ((coordMonomial h A hA α : T.KK) : P) ∈ subringClosureCoeffRange T := by
  unfold coordMonomial
  rw [show ((∏ a, coordElem h A hA a ^ α a : T.KK) : P) = ∏ a, ((coordElem h A hA a : T.KK) : P) ^ α a by
    push_cast; rfl]
  exact Subring.prod_mem _ fun a _ => Subring.pow_mem _ (sum_mul_map_mem_subringClosureCoeffRange h A hA a) _

omit hR in
lemma norm_coordMonomial_le_one (hA : ∀ a l, A a l ∈ T.K') (hx : ∀ a, ‖∑ l, A a l * η (h l)‖ ≤ 1) (α : Fin M →₀ ℕ) :
    ‖((coordMonomial h A hA α : T.KK) : P)‖ ≤ 1 := by
  unfold coordMonomial
  rw [show ((∏ a, coordElem h A hA a ^ α a : T.KK) : P) = ∏ a, ((coordElem h A hA a : T.KK) : P) ^ α a by
    push_cast; rfl, norm_prod]
  exact Finset.prod_le_one₀ (fun a _ => norm_nonneg _) fun a _ => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hx a)

lemma prod_hullRestriction_pow (hA : ∀ a l, A a l ∈ T.K') (α : Fin M →₀ ℕ) :
    ∏ a, T.hullRestriction h A a ^ α a = T.restrictTaylor (coordMonomial h A hA α) := by
  simp only [hullRestriction_eq_restrictTaylor_coordElem h A hR hA, coordMonomial, ← restrictTaylorHom_apply hR, map_prod, map_pow]

end
end Desingularization.LogResolution.DeckTransformations.ApproxRepresentation

end CoordinateMonomials

section MappedBasisRepresentation

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.FiberSystems.TranslationComposition

universe u
namespace Desingularization.LogResolution.DeckTransformations.ApproxRepresentation

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  [IsUltrametricDist P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ} {T : SettingWithHull p η n n' j m}
  (hR : HasRestrictTaylorProperties T) (E : BigIsometricExtension k P) [CompleteSpace P] [CompleteSpace E.Q]
  (w : Fin m → T.KK) (hw : ∀ l, ‖(w l : P)‖ ≤ 1) {s : ℕ} (b : Fin s → P)
  (hb : ∀ i, b i ∈ T.toUltrametricSetting.adjoinRangeClosure ∧ ‖b i‖ ≤ 1)
  (hspan : ∀ y ∈ T.toUltrametricSetting.adjoinRangeClosure, ∃ c : Fin s → P,
    (∀ i, MemTateAlgebra T.K' (fun l => (w l : P)) ‖y‖ (c i)) ∧ y = ∑ i, c i * b i)

noncomputable def mappedCoords : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m E.Q := fun l => map (E.i : P →+* E.Q) (T.restrictTaylor (w l))

noncomputable def mappedBasis : Fin s → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m E.Q := fun i =>
  map (E.i : P →+* E.Q) (T.restrictTaylor ⟨b i, hR.2.2.2.1 _ (hb i).1⟩)

include hR hw in
lemma coeffNormLeOne_mappedCoords (l : Fin m) : CoeffNormLeOne (mappedCoords E w l) :=
  coeffNormLeOne_map _ E.iso (coeffNormLeOne_restrictTaylor hR (hw l))

include hR hw hspan in
lemma exists_map_restrictTaylor_eq_sum_comp_mappedBasis (y : T.KK) (hy : (y : P) ∈ T.toUltrametricSetting.adjoinRangeClosure) (hy1 : ‖(y : P)‖ ≤ 1) :
    ∃ D : Fin s → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P, (∀ j, Desingularization.NonarchimedeanAnalysis.IsRestricted (D j) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (D j) ≤ 1) ∧
      map (E.i : P →+* E.Q) (T.restrictTaylor y) = ∑ j, Desingularization.NonarchimedeanAnalysis.Polydisc.comp (mappedCoords E w) (map (E.i : P →+* E.Q) (D j)) * mappedBasis hR E b hb j := by
  obtain ⟨c, hc, hsum⟩ := hspan y hy
  choose D hDr hDc hDe using hc
  have hcK : ∀ j, c j ∈ T.KK := fun j => hDe j ▸ evalTsum_mem_ambientField w hw (hDr j) (fun I => (hDc j I).1)
  have hyK : y = ∑ j, (⟨c j, hcK j⟩ : T.KK) * ⟨b j, hR.2.2.2.1 _ (hb j).1⟩ := by
    apply Subtype.ext; simp [hsum]
  have hres : ∀ j, T.restrictTaylor ⟨c j, hcK j⟩ = Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun l => T.restrictTaylor (w l)) (D j) := fun j => by
    have : (⟨c j, hcK j⟩ : T.KK) = ⟨_, evalTsum_mem_ambientField w hw (hDr j) (fun I => (hDc j I).1)⟩ :=
      Subtype.ext (hDe j).symm
    rw [this, restrictTaylor_evalTsum hR w hw (hDr j) (fun I => (hDc j I).1)]
  refine ⟨D, fun j => ⟨hDr j, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one fun I => (hDc j I).2.trans hy1⟩, ?_⟩
  rw [hyK, ← restrictTaylorHom_apply hR, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, restrictTaylorHom_apply, restrictTaylorHom_apply, hres j, map_mul (map (E.i : P →+* E.Q)),
    map_comp (E.i : P →+* E.Q) (fun x => E.iso x) (fun l => coeffNormLeOne_restrictTaylor hR (hw l)) (hDr j)]
  rfl

include hR hw hspan in
lemma exists_map_aeval_eq_sum_comp_mappedBasis {M : ℕ} (h : Fin M → K) (A : Matrix (Fin M) (Fin M) P) (hA : ∀ a l, A a l ∈ T.K')
    (hx : ∀ a, ‖∑ l, A a l * η (h l)‖ ≤ 1) (c : MvPolynomial (Fin M) P) (hc : ∀ α, ‖c.coeff α‖ ≤ 1) :
    ∃ Ec : Fin s → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m E.Q, (∀ j, Desingularization.NonarchimedeanAnalysis.IsRestricted (Ec j) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (Ec j) ≤ 1) ∧
      map (E.i : P →+* E.Q) (MvPolynomial.aeval (T.hullRestriction h A) c) =
        ∑ j, Desingularization.NonarchimedeanAnalysis.Polydisc.comp (mappedCoords E w) (Ec j) * mappedBasis hR E b hb j := by
  classical
  choose D hD hDeq using fun α => exists_map_restrictTaylor_eq_sum_comp_mappedBasis hR E w hw b hb hspan (coordMonomial h A hA α)
    (mem_adjoinRangeClosure_of_mem_subringClosureCoeffRange (coordMonomial_mem_subringClosureCoeffRange h A hA α)) (norm_coordMonomial_le_one h A hA hx α)
  have hτ := coeffNormLeOne_mappedCoords hR E w hw
  have hiso : ∀ x, ‖(E.i : P →+* E.Q) x‖ = ‖x‖ := fun x => E.iso x
  have hDr : ∀ α j, Desingularization.NonarchimedeanAnalysis.IsRestricted (map (E.i : P →+* E.Q) (D α j)) := fun α j => isRestricted_map _ hiso (hD α j).1
  have hae : MvPolynomial.aeval (T.hullRestriction h A) c =
      ∑ α ∈ c.support, C (c.coeff α) * T.restrictTaylor (coordMonomial h A hA α) := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [prod_hullRestriction_pow h A hR hA α]; rfl
  refine ⟨fun j => ∑ α ∈ c.support, E.i (c.coeff α) • map (E.i : P →+* E.Q) (D α j), fun j =>
    ⟨isRestricted_sum _ _ fun α _ => isRestricted_smul _ (hDr α j),
     supNorm_sum_le _ _ zero_le_one (fun α _ => hasBoundedCoeffs_of_isRestricted (isRestricted_smul _ (hDr α j))) fun α _ => ?_⟩, ?_⟩
  · rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_smul _ (hasBoundedCoeffs_of_isRestricted (hDr α j)), supNorm_map _ hiso, E.iso]
    nlinarith [hc α, (hD α j).2, norm_nonneg (c.coeff α), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg (D α j)]
  · rw [hae, map_sum]
    have h1 : ∀ α, map (E.i : P →+* E.Q) (C (c.coeff α) * T.restrictTaylor (coordMonomial h A hA α)) =
        E.i (c.coeff α) • ∑ j, Desingularization.NonarchimedeanAnalysis.Polydisc.comp (mappedCoords E w) (map (E.i : P →+* E.Q) (D α j)) * mappedBasis hR E b hb j := by
      intro α; rw [map_mul, map_C, hDeq α, smul_eq_C_mul]; rfl
    have h2 : ∀ j, Desingularization.NonarchimedeanAnalysis.Polydisc.comp (mappedCoords E w) (∑ α ∈ c.support, E.i (c.coeff α) • map (E.i : P →+* E.Q) (D α j)) =
        ∑ α ∈ c.support, E.i (c.coeff α) • Desingularization.NonarchimedeanAnalysis.Polydisc.comp (mappedCoords E w) (map (E.i : P →+* E.Q) (D α j)) := by
      intro j
      rw [comp_sum hτ _ _ fun α _ => isRestricted_smul _ (hDr α j)]
      exact Finset.sum_congr rfl fun α _ => comp_smul _ _ _
    rw [Finset.sum_congr rfl fun α _ => h1 α]
    simp_rw [h2, Finset.sum_mul, smul_mul_assoc, Finset.smul_sum]
    rw [Finset.sum_comm]

omit [CompleteSpace P] [CompleteSpace E.Q] in
lemma isRestricted_aeval {M : ℕ} {σ : Fin M → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (hσ : ∀ a, Desingularization.NonarchimedeanAnalysis.IsRestricted (σ a))
    (c : MvPolynomial (Fin M) P) : Desingularization.NonarchimedeanAnalysis.IsRestricted (MvPolynomial.aeval σ c) := by
  induction c using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.aeval_C]; exact (tateAlgebra (Fin m) P).algebraMap_mem a
  | add f g hf hg => rw [map_add]; exact isRestricted_add hf hg
  | mul_X f a hf => rw [map_mul, MvPolynomial.aeval_X]; exact isRestricted_mul hf (hσ a)

noncomputable def basisProducts {s₄ : ℕ} (β : Fin s₄ → MvPolynomial (Fin m) P) : Fin s₄ × Fin s → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m E.Q :=
  fun u => mappedBasis hR E b hb u.2 * map (E.i : P →+* E.Q) (β u.1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P)

include hR hw hspan in
lemma exists_isApproxRepresented_map {M : ℕ} (h : Fin M → K) (A : Matrix (Fin M) (Fin M) P) (hA : ∀ a l, A a l ∈ T.K')
    (hx : ∀ a, ‖∑ l, A a l * η (h l)‖ ≤ 1) {s₄ : ℕ} (β : Fin s₄ → MvPolynomial (Fin m) P)
    (hIntegralPolyApprox : ∀ G : MvPolynomial (Fin m) P, (∀ I, ‖G.coeff I‖ ≤ 1) →
      ∃ c : Fin s₄ → MvPolynomial (Fin M) P, (∀ i I, ‖(c i).coeff I‖ ≤ 1) ∧
        Desingularization.NonarchimedeanAnalysis.supNorm ((G : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) - ∑ i, MvPolynomial.aeval (T.hullRestriction h A) (c i) * (β i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P)) < 1)
    {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (hg : Desingularization.NonarchimedeanAnalysis.IsRestricted g) (hg1 : Desingularization.NonarchimedeanAnalysis.supNorm g ≤ 1) :
    ∃ θ, θ < 1 ∧ IsApproxRepresented (mappedCoords E w) (basisProducts hR E b hb β) θ (map (E.i : P →+* E.Q) g) := by
  classical
  have hiso : ∀ x, ‖(E.i : P →+* E.Q) x‖ = ‖x‖ := fun x => E.iso x
  obtain ⟨pp, hp1, hp2⟩ := exists_mvPolynomial_norm_coeff_sub_lt hg (by norm_num : (0 : ℝ) < 1 / 2)
  have hppc : ∀ I, ‖pp.coeff I‖ ≤ 1 := fun I => by
    have := hp2 I; rw [MvPolynomial.coeff_coe] at this
    exact this.trans ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hasBoundedCoeffs_of_isRestricted hg) I).trans hg1)
  obtain ⟨c, hc, herr⟩ := hIntegralPolyApprox pp hppc
  choose Ec hEc hEceq using fun k => exists_map_aeval_eq_sum_comp_mappedBasis hR E w hw b hb hspan h A hA hx (c k) (hc k)
  set errF := (pp : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) - ∑ i, MvPolynomial.aeval (T.hullRestriction h A) (c i) * (β i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P)
  have hxrR : ∀ a, Desingularization.NonarchimedeanAnalysis.IsRestricted (T.hullRestriction h A a) := fun a =>
    isRestricted_sum _ _ fun l _ => isRestricted_smul _ (T.H.restr _)
  have herrR : Desingularization.NonarchimedeanAnalysis.IsRestricted errF := isRestricted_sub (isRestricted_coe pp) (isRestricted_sum _ _ fun i _ =>
    isRestricted_mul (isRestricted_aeval hxrR _) (isRestricted_coe _))
  refine ⟨max (1 / 2) (Desingularization.NonarchimedeanAnalysis.supNorm errF), max_lt (by norm_num) herr, fun u => Ec u.1 u.2,
    fun u => hEc u.1 u.2, ?_⟩
  have key : map (E.i : P →+* E.Q) g - ∑ u, Desingularization.NonarchimedeanAnalysis.Polydisc.comp (mappedCoords E w) (Ec u.1 u.2) * basisProducts hR E b hb β u =
      map (E.i : P →+* E.Q) (g - (pp : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P)) + map (E.i : P →+* E.Q) errF := by
    have hs : ∑ u, Desingularization.NonarchimedeanAnalysis.Polydisc.comp (mappedCoords E w) (Ec u.1 u.2) * basisProducts hR E b hb β u =
        map (E.i : P →+* E.Q) (∑ i, MvPolynomial.aeval (T.hullRestriction h A) (c i) * (β i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P)) := by
      rw [Fintype.sum_prod_type, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, hEceq k, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [basisProducts]; ring
    rw [hs]; simp only [errF, map_sub]; ring
  rw [key]
  refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_add_le (hasBoundedCoeffs_map _ hiso (hasBoundedCoeffs_of_isRestricted (isRestricted_sub hg (isRestricted_coe pp))))
    (hasBoundedCoeffs_map _ hiso (hasBoundedCoeffs_of_isRestricted herrR))).trans (max_le_max ?_ ?_)
  · rw [supNorm_map _ hiso]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (by norm_num) fun I => (hp1 I).le
  · rw [supNorm_map _ hiso]

end
end Desingularization.LogResolution.DeckTransformations.ApproxRepresentation

end MappedBasisRepresentation

end MappedBasisRepresentation

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.FiberSystems.TranslationComposition Desingularization.LogResolution.DeckTransformations.ApproxRepresentation

universe u
namespace Desingularization.LogResolution.DeckTransformations

theorem hasTateFiniteness_of_orthonormalFlagBasis {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hExistsOrthonormalFlag : ExistsOrthonormalFlagBasis k p) (hOr : ForallOrthonormal k p) (hReductionFiniteOfLarge : FiniteOverHullOfLarge k p) (hAff : TateSpanOfFlagBasis k p) :
    HasTateFiniteness k p := by
  have hRes : RestrictionIsometricRingHom k p := restrictionIsometricRingHom_of_existsUniqueTaylorMap FiberSystems.existsUniqueTaylorMap
  intro K P _ _ _ _ _ η n n' j m T E
  classical
  have hR : HasRestrictTaylorProperties T := hRes K P η n n' j m T
  have : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete T.big.sph
  have : CompleteSpace E.Q := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete E.big.sph
  have hiso : ∀ x, ‖(E.i : P →+* E.Q) x‖ = ‖x‖ := fun x => E.iso x
  obtain ⟨M, h, A, hWFA, hL⟩ := exists_isOrthonormalFlagBasis_isLarge hR hExistsOrthonormalFlag
  have hReductionFinite : T.ReductionFinite h A := hReductionFiniteOfLarge K P η n n' j m T (hOr K P η n n' j m T) M h A hWFA hL
  obtain ⟨W, s, b, hW, hgauss, hb, hspan⟩ := hAff K P η n n' j m T M h A hWFA hReductionFinite
  obtain ⟨s₄, β, hβ, hF4'⟩ := hReductionFinite
  have hSAKK : ∀ y ∈ subringClosureCoeffRange T, y ∈ T.KK := fun y hy =>
    (Subring.closure_le (t := T.KK.toSubring)).2 (Set.union_subset (fun z hz => T.le₂ hz)
      (by rintro _ ⟨g, rfl⟩; exact T.L_le g)) hy
  have hwSA : ∀ l, MvPolynomial.eval (fun a => ∑ l, A a l * η (h l)) (W l) ∈ subringClosureCoeffRange T := fun l => by
    rw [MvPolynomial.eval_eq]
    exact Subring.sum_mem _ fun d _ => Subring.mul_mem _ (mem_subringClosureCoeffRange_of_mem_coeffField (hW l d).1)
      (Subring.prod_mem _ fun a _ => Subring.pow_mem _ (sum_mul_map_mem_subringClosureCoeffRange h A hWFA.mem a) _)
  let w : Fin m → T.KK := fun l => ⟨_, hSAKK _ (hwSA l)⟩
  have hw : ∀ l, ‖(w l : P)‖ ≤ 1 := hgauss.1
  have hτ : ∀ l, CoeffNormLeOne (mappedCoords E w l) := coeffNormLeOne_mappedCoords hR E w hw
  have hτR : ∀ l, Desingularization.NonarchimedeanAnalysis.IsRestricted (mappedCoords E w l) := fun l =>
    isRestricted_map _ hiso (hR.2.2.2.2 (w l) (mem_adjoinRangeClosure_of_mem_subringClosureCoeffRange (hwSA l)))
  have hbK : ∀ i, b i ∈ T.KK := fun i => hR.2.2.2.1 _ (hb i).1
  have hβs : ∀ k, Desingularization.NonarchimedeanAnalysis.supNorm (β k : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) ≤ 1 := fun k =>
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one fun I => by rw [MvPolynomial.coeff_coe]; exact hβ k I
  set bb := basisProducts hR E b hb β
  have hbbR : ∀ u, Desingularization.NonarchimedeanAnalysis.IsRestricted (bb u) := fun u =>
    isRestricted_mul (isRestricted_map _ hiso (hR.2.2.2.2 ⟨b u.2, hbK u.2⟩ (hb u.2).1))
      (isRestricted_map _ hiso (isRestricted_coe _))
  have hbb1 : ∀ u, Desingularization.NonarchimedeanAnalysis.supNorm (bb u) ≤ 1 := fun u => by
    refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_mul_le (hasBoundedCoeffs_map _ hiso (hasBoundedCoeffs_restrictTaylor hR _)) (hasBoundedCoeffs_map _ hiso (hasBoundedCoeffs_of_isRestricted (isRestricted_coe _)))).trans ?_
    rw [supNorm_map _ hiso, supNorm_map _ hiso, supNorm_restrictTaylor hR]
    have h1 : ‖(⟨b u.2, hbK u.2⟩ : T.KK)‖ ≤ 1 := (hb u.2).2
    nlinarith [hβs u.1, norm_nonneg (⟨b u.2, hbK u.2⟩ : T.KK),
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg (β u.1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P)]
  have happ := fun {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (hg : Desingularization.NonarchimedeanAnalysis.IsRestricted g) (hg1 : Desingularization.NonarchimedeanAnalysis.supNorm g ≤ 1) =>
    exists_isApproxRepresented_map hR E w hw b hb hspan h A hWFA.mem hWFA.le β hF4' hg hg1
  obtain ⟨θ₀, hθ₀, h1⟩ := happ Desingularization.LogResolution.FiberSystems.TranslationComposition.isRestricted_one (le_of_eq Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_one)
  have hstep0 : ∀ (q : Fin m × (Fin s₄ × Fin s)), ∃ θ, θ < 1 ∧ IsApproxRepresented (mappedCoords E w) bb θ (X q.1 * bb q.2) := by
    intro q
    have hgR : Desingularization.NonarchimedeanAnalysis.IsRestricted (X q.1 * (T.restrictTaylor ⟨b q.2.2, hbK q.2.2⟩ * (β q.2.1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P))) :=
      isRestricted_mul (isRestricted_X _) (isRestricted_mul (hR.2.2.2.2 _ (hb q.2.2).1) (isRestricted_coe _))
    have hg1 : Desingularization.NonarchimedeanAnalysis.supNorm (X q.1 * (T.restrictTaylor ⟨b q.2.2, hbK q.2.2⟩ * (β q.2.1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P))) ≤ 1 := by
      refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_mul_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (hasBoundedCoeffs_restrictTaylor hR _) (hasBoundedCoeffs_of_isRestricted (isRestricted_coe _)))).trans ?_
      rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_X, one_mul]
      refine (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_mul_le (hasBoundedCoeffs_restrictTaylor hR _) (hasBoundedCoeffs_of_isRestricted (isRestricted_coe _))).trans ?_
      rw [supNorm_restrictTaylor hR]
      have h1 : ‖(⟨b q.2.2, hbK q.2.2⟩ : T.KK)‖ ≤ 1 := (hb q.2.2).2
      nlinarith [hβs q.2.1, norm_nonneg (⟨b q.2.2, hbK q.2.2⟩ : T.KK),
        Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg (β q.2.1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P)]
    obtain ⟨θ, hθ, hr⟩ := happ hgR hg1
    refine ⟨θ, hθ, ?_⟩
    have : map (E.i : P →+* E.Q) (X q.1 * (T.restrictTaylor ⟨b q.2.2, hbK q.2.2⟩ * (β q.2.1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P))) =
        X q.1 * bb q.2 := by
      rw [map_mul, map_mul, map_X]; rfl
    rwa [this] at hr
  choose θs hθs hrs using hstep0
  set θ := (Finset.univ : Finset (Fin m × (Fin s₄ × Fin s))).fold max (max (1 / 2) θ₀) θs
  have hθ1 : θ < 1 := (Finset.fold_max_lt _).2 ⟨max_lt (by norm_num) hθ₀, fun q _ => hθs q⟩
  have hθ0 : (0 : ℝ) < θ := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2)
    ((Finset.le_fold_max _).2 (Or.inl (le_max_left _ _)))
  have hmon : ∀ {θ' θ'' : ℝ} {g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m E.Q}, IsApproxRepresented (mappedCoords E w) bb θ' g → θ' ≤ θ'' →
      IsApproxRepresented (mappedCoords E w) bb θ'' g := fun ⟨c, hc, he⟩ hle => ⟨c, hc, he.trans hle⟩
  have h1' : IsApproxRepresented (mappedCoords E w) bb θ 1 := by
    refine hmon ?_ ((Finset.le_fold_max _).2 (Or.inl (le_max_right _ _)))
    simpa using h1
  have hstep : ∀ l u, IsApproxRepresented (mappedCoords E w) bb θ (X l * bb u) := fun l u =>
    hmon (hrs (l, u)) ((Finset.le_fold_max _).2 (Or.inr ⟨(l, u), Finset.mem_univ _, le_rfl⟩))
  have hmono := isApproxRepresented_monomial hτ hτR hbbR hθ0.le hstep h1'
  let e : Fin (s₄ * s) ≃ Fin s₄ × Fin s := finProdFinEquiv.symm
  exact ⟨{
    w := w
    w_mem := fun l => mem_adjoinRangeClosure_of_mem_subringClosureCoeffRange (hwSA l)
    gauss := hgauss
    s := s
    b := b
    b_mem := hb
    span := hspan
    gaussE := norm_coeff_le_supNorm_aeval hτ hτR hbbR hbb1 hθ1 hmono
    s' := s₄ * s
    b' := fun i => bb (e i)
    b'_mem := fun i => ⟨hbbR (e i), hbb1 (e i)⟩
    spanE := fun f hf => by
      obtain ⟨c, hc, hfeq⟩ := exists_eq_sum_comp_mul hτ hτR hbbR hbb1 hθ0 hθ1 hmono hf
      refine ⟨fun i => c (e i), fun i => hc (e i), ?_⟩
      rw [hfeq]
      exact (Equiv.sum_comp e (fun u => Desingularization.NonarchimedeanAnalysis.Polydisc.comp (mappedCoords E w) (c u) * bb u)).symm }⟩

end Desingularization.LogResolution.DeckTransformations
