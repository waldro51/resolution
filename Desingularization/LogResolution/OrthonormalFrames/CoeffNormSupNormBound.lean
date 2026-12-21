module

public import Desingularization.LogResolution.OrthonormalFrames.ExactRepresentation
public import Desingularization.CompleteValuedFields.IntegralSeries

@[expose] public section

section RestrictedSeriesReduction

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.FiberSystems.TranslationComposition

universe u
namespace Desingularization.LogResolution.DeckTransformations.ApproxRepresentation

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F] {m : ℕ}

abbrev ResidueField (F : Type u) [NormedField F] [IsUltrametricDist F] := IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F)
noncomputable abbrev residueHom (F : Type u) [NormedField F] [IsUltrametricDist F] : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F →+* ResidueField F :=
  IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F)

noncomputable def liftCoeffs (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F) : MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F) := fun I =>
  if h : ‖coeff I f‖ ≤ 1 then ⟨coeff I f, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 h⟩ else 0

noncomputable abbrev mapSubtypeHom (F : Type u) [NormedField F] [IsUltrametricDist F] (m : ℕ) :
    MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F) →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F := map (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F).subtype

lemma coeff_liftCoeffs (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F) (I) (h : ‖coeff I f‖ ≤ 1) : ((coeff I (liftCoeffs f) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F) : F) = coeff I f := by
  show ((liftCoeffs f I : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F) : F) = _
  simp [liftCoeffs, h]

lemma mapSubtypeHom_liftCoeffs {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F} (hf : CoeffNormLeOne f) : mapSubtypeHom F m (liftCoeffs f) = f := by
  ext I
  rw [coeff_map]
  exact coeff_liftCoeffs f I (hf I)

lemma liftCoeffs_mapSubtypeHom (g : MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F)) : liftCoeffs (mapSubtypeHom F m g) = g := by
  ext I
  rw [coeff_liftCoeffs _ _ (by rw [coeff_map]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.1 (coeff I g).2), coeff_map]
  rfl

lemma coeffNormLeOne_mapSubtypeHom (g : MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F)) : CoeffNormLeOne (mapSubtypeHom F m g) := fun I => by
  rw [coeff_map]
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.1 (coeff I g).2

lemma mapSubtypeHom_injective : Function.Injective (mapSubtypeHom F m) := fun a b h => by
  rw [← liftCoeffs_mapSubtypeHom a, ← liftCoeffs_mapSubtypeHom b, h]

lemma liftCoeffs_add {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F} (hf : CoeffNormLeOne f) (hg : CoeffNormLeOne g) : liftCoeffs (f + g) = liftCoeffs f + liftCoeffs g :=
  mapSubtypeHom_injective (by rw [map_add, mapSubtypeHom_liftCoeffs hf, mapSubtypeHom_liftCoeffs hg, mapSubtypeHom_liftCoeffs (fun I => by
    rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf I) (hg I)))])

lemma liftCoeffs_mul {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F} (hf : CoeffNormLeOne f) (hg : CoeffNormLeOne g) : liftCoeffs (f * g) = liftCoeffs f * liftCoeffs g :=
  mapSubtypeHom_injective (by rw [map_mul, mapSubtypeHom_liftCoeffs hf, mapSubtypeHom_liftCoeffs hg, mapSubtypeHom_liftCoeffs (coeffNormLeOne_mul hf hg)])

noncomputable def reduction (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F) : MvPowerSeries (Fin m) (ResidueField F) := map (residueHom F) (liftCoeffs f)

lemma reduction_add {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F} (hf : CoeffNormLeOne f) (hg : CoeffNormLeOne g) : reduction (f + g) = reduction f + reduction g := by
  rw [reduction, liftCoeffs_add hf hg, map_add]
  rfl

lemma reduction_mul {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F} (hf : CoeffNormLeOne f) (hg : CoeffNormLeOne g) : reduction (f * g) = reduction f * reduction g := by
  rw [reduction, liftCoeffs_mul hf hg, map_mul]
  rfl

lemma coeffNormLeOne_add {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F} (hf : CoeffNormLeOne f) (hg : CoeffNormLeOne g) : CoeffNormLeOne (f + g) := fun I => by
  rw [map_add]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf I) (hg I))

lemma coeffNormLeOne_sum {ι : Type*} (s : Finset ι) (f : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F) (h : ∀ i ∈ s, CoeffNormLeOne (f i)) :
    CoeffNormLeOne (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro I; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact coeffNormLeOne_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma reduction_sum {ι : Type*} (s : Finset ι) (f : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F) (h : ∀ i ∈ s, CoeffNormLeOne (f i)) :
    reduction (∑ i ∈ s, f i) = ∑ i ∈ s, reduction (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have := liftCoeffs_mapSubtypeHom (F := F) (m := m) 0
    rw [map_zero] at this
    simp [reduction, this]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      reduction_add (h a (Finset.mem_insert_self a s))
        (coeffNormLeOne_sum s f fun i hi => h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

lemma coeff_reduction (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F) (I) : coeff I (reduction f) = residueHom F (coeff I (liftCoeffs f)) := by
  rw [reduction, coeff_map]

lemma reduction_eq_zero {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F} (h : ∀ I, ‖coeff I f‖ < 1) : reduction f = 0 := by
  ext I
  rw [coeff_reduction, map_zero]
  by_contra hne
  have := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.residue_ne_zero_iff_norm_eq_one _).1 hne
  rw [coeff_liftCoeffs f I (h I).le] at this
  exact absurd this (h I).ne

lemma norm_coeff_eq_one_of_reduction_ne {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F} (hf : CoeffNormLeOne f) {I} (h : coeff I (reduction f) ≠ 0) :
    ‖coeff I f‖ = 1 := by
  rw [coeff_reduction] at h
  have := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.residue_ne_zero_iff_norm_eq_one _).1 h
  rwa [coeff_liftCoeffs f I (hf I)] at this

lemma reduction_monomial (J : Fin m →₀ ℕ) :
    reduction (monomial J (1 : F) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F) = monomial J (1 : ResidueField F) := by
  classical
  ext I
  rw [coeff_reduction, coeff_monomial]
  have hI : ‖coeff I (monomial J (1 : F) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F)‖ ≤ 1 := by
    rw [coeff_monomial]; split_ifs <;> simp
  have : coeff I (liftCoeffs (monomial J (1 : F) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F)) = if I = J then 1 else 0 := by
    apply Subtype.ext; rw [coeff_liftCoeffs _ _ hI, coeff_monomial]; split_ifs <;> rfl
  rw [this]; split_ifs <;> simp

lemma exists_polynomial_eq_reduction_of_isRestricted {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) :
    ∃ q : MvPolynomial (Fin m) (ResidueField F), (q : MvPowerSeries (Fin m) (ResidueField F)) = reduction f := by
  classical
  set S := (hf 1 one_pos).toFinset
  refine ⟨∑ I ∈ S, MvPolynomial.monomial I (coeff I (reduction f)), ?_⟩
  ext J
  rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · symm
    have hJ : ‖coeff J f‖ < 1 := by
      by_contra h'
      push Not at h'
      exact h (by simp [S, h'])
    rw [coeff_reduction]
    by_contra hne
    have := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.residue_ne_zero_iff_norm_eq_one _).1 hne
    rw [coeff_liftCoeffs f J hJ.le] at this
    exact absurd this hJ.ne

end
end Desingularization.LogResolution.DeckTransformations.ApproxRepresentation

end RestrictedSeriesReduction

section EvaluationOfLifts

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.FiberSystems.TranslationComposition

universe u
namespace Desingularization.LogResolution.DeckTransformations.ApproxRepresentation

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F] {m : ℕ}

lemma exists_map_subtype_eq_of_norm_coeff_le_one {p : MvPolynomial (Fin m) F} (hp : ∀ I, ‖p.coeff I‖ ≤ 1) :
    ∃ pO : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F), MvPolynomial.map (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F).subtype pO = p := by
  classical
  refine ⟨∑ I ∈ p.support, MvPolynomial.monomial I ⟨p.coeff I, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 (hp I)⟩, ?_⟩
  rw [map_sum]
  simp only [MvPolynomial.map_monomial]
  conv_rhs => rw [p.as_sum]
  rfl

noncomputable def evalLiftsHom (τ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F) :
    MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F) →+* MvPowerSeries (Fin m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F) :=
  MvPolynomial.eval₂Hom C (fun l => liftCoeffs (τ l))

lemma mapSubtypeHom_evalLiftsHom {τ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F} (hτ : ∀ l, CoeffNormLeOne (τ l)) (pO : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F)) :
    mapSubtypeHom F m (evalLiftsHom τ pO) = MvPolynomial.aeval τ (MvPolynomial.map (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F).subtype pO) := by
  show ((mapSubtypeHom F m).comp (evalLiftsHom τ)) pO =
    ((MvPolynomial.aeval τ).toRingHom.comp (MvPolynomial.map (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F).subtype)) pO
  congr 1
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
  · simp [evalLiftsHom, map_C]; rfl
  · simp [evalLiftsHom, mapSubtypeHom_liftCoeffs (hτ i)]

lemma map_residueHom_evalLiftsHom {τ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F} {w : Fin m → MvPolynomial (Fin m) (ResidueField F)}
    (hw : ∀ l, (w l : MvPowerSeries (Fin m) (ResidueField F)) = reduction (τ l)) (pO : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F)) :
    map (residueHom F) (evalLiftsHom τ pO) = (MvPolynomial.aeval w (MvPolynomial.map (residueHom F) pO) : MvPowerSeries (Fin m) (ResidueField F)) := by
  show ((map (residueHom F)).comp (evalLiftsHom τ)) pO = (MvPolynomial.coeToMvPowerSeries.ringHom.comp
    ((MvPolynomial.aeval w).toRingHom.comp (MvPolynomial.map (residueHom F)))) pO
  congr 1
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
  · simp [evalLiftsHom, map_C, MvPolynomial.coeToMvPowerSeries.ringHom_apply]
  · simp [evalLiftsHom, MvPolynomial.coeToMvPowerSeries.ringHom_apply, hw i, reduction]

lemma reduction_aeval {τ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F} (hτ : ∀ l, CoeffNormLeOne (τ l)) {w : Fin m → MvPolynomial (Fin m) (ResidueField F)}
    (hw : ∀ l, (w l : MvPowerSeries (Fin m) (ResidueField F)) = reduction (τ l)) {p : MvPolynomial (Fin m) F}
    (pO : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F)) (hpO : MvPolynomial.map (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F).subtype pO = p) :
    reduction (MvPolynomial.aeval τ p) =
      (MvPolynomial.aeval w (MvPolynomial.map (residueHom F) pO) : MvPowerSeries (Fin m) (ResidueField F)) := by
  rw [← hpO, ← mapSubtypeHom_evalLiftsHom hτ, reduction, liftCoeffs_mapSubtypeHom, map_residueHom_evalLiftsHom hw]

lemma coeffNormLeOne_aeval {τ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F} (hτ : ∀ l, CoeffNormLeOne (τ l)) {p : MvPolynomial (Fin m) F}
    (hp : ∀ I, ‖p.coeff I‖ ≤ 1) : CoeffNormLeOne (MvPolynomial.aeval τ p) := by
  obtain ⟨pO, hpO⟩ := exists_map_subtype_eq_of_norm_coeff_le_one hp
  rw [← hpO, ← mapSubtypeHom_evalLiftsHom hτ]
  exact coeffNormLeOne_mapSubtypeHom _

end
end Desingularization.LogResolution.DeckTransformations.ApproxRepresentation

end EvaluationOfLifts

section CoeffNormSupNormBound

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.FiberSystems.TranslationComposition

universe u
namespace Desingularization.LogResolution.DeckTransformations.ApproxRepresentation

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] {m : ℕ}
  {ι : Type} [Fintype ι]

theorem norm_coeff_le_supNorm_aeval {τ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F} (hτ : ∀ l, CoeffNormLeOne (τ l)) (hτR : ∀ l, Desingularization.NonarchimedeanAnalysis.IsRestricted (τ l))
    {b : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F} (hb : ∀ u, Desingularization.NonarchimedeanAnalysis.IsRestricted (b u)) (hb1 : ∀ u, Desingularization.NonarchimedeanAnalysis.supNorm (b u) ≤ 1) {θ : ℝ} (hθ1 : θ < 1)
    (hmono : ∀ J, IsApproxRepresented τ b θ (monomial J (1 : F))) :
    ∀ (G : MvPolynomial (Fin m) F) I, ‖G.coeff I‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (MvPolynomial.aeval τ G) := by
  classical
  choose w hw using fun l => exists_polynomial_eq_reduction_of_isRestricted (hτR l)
  choose g hg using fun u => exists_polynomial_eq_reduction_of_isRestricted (hb u)
  have hbI : ∀ u, CoeffNormLeOne (b u) := fun u I => (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hasBoundedCoeffs_of_isRestricted (hb u)) I).trans (hb1 u)
  set A := Algebra.adjoin (ResidueField F) (Set.range w) with hAdef
  have hA : ∀ D : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F, Desingularization.NonarchimedeanAnalysis.IsRestricted D → Desingularization.NonarchimedeanAnalysis.supNorm D ≤ 1 → ∃ q ∈ A,
      (q : MvPowerSeries (Fin m) (ResidueField F)) = reduction (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ D) := by
    intro D hD hD1
    obtain ⟨p, hp1, hp2⟩ := exists_mvPolynomial_norm_coeff_sub_lt hD (by norm_num : (0 : ℝ) < 1 / 2)
    have hpI : ∀ I, ‖p.coeff I‖ ≤ 1 := fun I => by
      have := hp2 I; rw [MvPolynomial.coeff_coe] at this
      exact this.trans ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hasBoundedCoeffs_of_isRestricted hD) I).trans hD1)
    obtain ⟨pO, hpO⟩ := exists_map_subtype_eq_of_norm_coeff_le_one hpI
    refine ⟨MvPolynomial.aeval w (MvPolynomial.map (residueHom F) pO), ?_, ?_⟩
    · rw [hAdef, Algebra.adjoin_range_eq_range_aeval]; exact ⟨_, rfl⟩
    · have hR : Desingularization.NonarchimedeanAnalysis.IsRestricted (D - (p : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F)) := isRestricted_sub hD (isRestricted_coe p)
      have hsplit : Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ D = MvPolynomial.aeval τ p + Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (D - p) := by
        rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_coe, ← Desingularization.LogResolution.FiberSystems.TranslationComposition.comp_add hτ (isRestricted_coe p) hR]; congr 1; abel
      have hs : Desingularization.NonarchimedeanAnalysis.supNorm (D - (p : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F)) ≤ 1 / 2 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (by norm_num) fun I => (hp1 I).le
      have hsm : ∀ J, ‖coeff J (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (D - p))‖ < 1 := fun J =>
        ((norm_coeff_comp_le hτ (hasBoundedCoeffs_of_isRestricted hR) J).trans hs).trans_lt (by norm_num)
      rw [hsplit, reduction_add (coeffNormLeOne_aeval hτ hpI) (fun J => (hsm J).le), reduction_eq_zero hsm, add_zero,
        reduction_aeval hτ hw pO hpO]
  have hmon : ∀ J, (MvPolynomial.monomial J (1 : ResidueField F)) ∈ Submodule.span A (Set.range g) := by
    intro J
    obtain ⟨D, hD, he⟩ := hmono J
    choose q hqA hq using fun u => hA (D u) (hD u).1 (hD u).2
    have hcI : ∀ u, CoeffNormLeOne (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (D u)) := fun u I =>
      (norm_coeff_comp_le hτ (hasBoundedCoeffs_of_isRestricted (hD u).1) I).trans (hD u).2
    set e := (monomial J (1 : F) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F) - ∑ u, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (D u) * b u with he_def
    have heR : Desingularization.NonarchimedeanAnalysis.IsRestricted e := isRestricted_sub (isRestricted_monomial J 1) (isRestricted_sum_comp_mul hτ hτR hb _ fun u => (hD u).1)
    have hel : ∀ I, ‖coeff I e‖ < 1 := fun I => ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hasBoundedCoeffs_of_isRestricted heR) I).trans he).trans_lt hθ1
    have hsI : CoeffNormLeOne (∑ u, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (D u) * b u) :=
      coeffNormLeOne_sum _ _ fun u _ => coeffNormLeOne_mul (hcI u) (hbI u)
    have hsplit : (monomial J (1 : F) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F) = ∑ u, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (D u) * b u + e := by
      rw [he_def]; abel
    have hred : reduction (monomial J (1 : F) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m F) = ∑ u, reduction (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (D u)) * reduction (b u) := by
      rw [hsplit, reduction_add hsI (fun I => (hel I).le), reduction_eq_zero hel, add_zero,
        reduction_sum _ _ fun u _ => coeffNormLeOne_mul (hcI u) (hbI u)]
      exact Finset.sum_congr rfl fun u _ => reduction_mul (hcI u) (hbI u)
    have hpoly : MvPolynomial.monomial J (1 : ResidueField F) = ∑ u, q u * g u := by
      apply MvPolynomial.coe_injective
      rw [MvPolynomial.coe_monomial, ← reduction_monomial, hred,
        ← MvPolynomial.coeToMvPowerSeries.ringHom_apply, map_sum]
      exact Finset.sum_congr rfl fun u _ => by
        rw [map_mul, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
          MvPolynomial.coeToMvPowerSeries.ringHom_apply, hq u, hg u]
    rw [hpoly]
    refine Submodule.sum_mem _ fun u _ => ?_
    have : q u * g u = (⟨q u, hqA u⟩ : A) • g u := rfl
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, rfl⟩)
  have htop : Submodule.span A (Set.range g) = ⊤ := by
    refine eq_top_iff.2 fun P _ => ?_
    rw [P.as_sum]
    refine Submodule.sum_mem _ fun I _ => ?_
    have : MvPolynomial.monomial I (P.coeff I) =
        (⟨algebraMap (ResidueField F) _ (P.coeff I), A.algebraMap_mem _⟩ : A) • MvPolynomial.monomial I (1 : ResidueField F) := by
      show _ = algebraMap (ResidueField F) _ (P.coeff I) * MvPolynomial.monomial I (1 : ResidueField F)
      rw [MvPolynomial.algebraMap_eq, MvPolynomial.C_mul_monomial, mul_one]
    rw [this]
    exact Submodule.smul_mem _ _ (hmon I)
  have : Module.Finite A (MvPolynomial (Fin m) (ResidueField F)) :=
    ⟨⟨Finset.univ.image g, by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; exact htop⟩⟩
  have : Algebra.IsIntegral A (MvPolynomial (Fin m) (ResidueField F)) := Algebra.IsIntegral.of_finite A _
  have : Algebra.IsAlgebraic A (MvPolynomial (Fin m) (ResidueField F)) := Algebra.IsIntegral.isAlgebraic
  have : FaithfulSMul (ResidueField F) (MvPolynomial (Fin m) (ResidueField F)) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (MvPolynomial.C_injective _ _)
  have hB := Algebra.IsAlgebraic.isTranscendenceBasis_of_lift_le_trdeg_of_finite (ResidueField F) w (by simp)
  have hind : AlgebraicIndependent (ResidueField F) w := hB.1
  intro G I
  by_cases hG : G = 0
  · subst hG; simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg]
  obtain ⟨I0, hI0, hmax⟩ := G.support.exists_max_image (fun I => ‖G.coeff I‖)
    (Finset.nonempty_iff_ne_empty.2 (by simpa using hG))
  set a := G.coeff I0
  have ha : a ≠ 0 := MvPolynomial.mem_support_iff.1 hI0
  have hle : ∀ I, ‖G.coeff I‖ ≤ ‖a‖ := fun I => by
    by_cases hI : I ∈ G.support
    · exact hmax I hI
    · rw [MvPolynomial.notMem_support_iff.1 hI, norm_zero]; exact norm_nonneg _
  set G' := a⁻¹ • G with hG'
  have hG'c : ∀ I, ‖G'.coeff I‖ ≤ 1 := by
    intro I
    rw [hG', MvPolynomial.coeff_smul, smul_eq_mul, norm_mul, norm_inv,
      inv_mul_le_iff₀ (norm_pos_iff.2 ha), mul_one]
    exact hle I
  obtain ⟨GO, hGO⟩ := exists_map_subtype_eq_of_norm_coeff_le_one hG'c
  have hGO1 : GO.coeff I0 = 1 := by
    apply Subtype.ext
    have := congrArg (MvPolynomial.coeff I0) hGO
    rw [MvPolynomial.coeff_map] at this
    change ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F).subtype (GO.coeff I0)) = _
    rw [this, hG', MvPolynomial.coeff_smul, smul_eq_mul, inv_mul_cancel₀ ha]; rfl
  have hGne : MvPolynomial.map (residueHom F) GO ≠ 0 := by
    intro h0
    have := congrArg (MvPolynomial.coeff I0) h0
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero, hGO1, map_one] at this
    exact one_ne_zero this
  have hne : reduction (MvPolynomial.aeval τ G') ≠ 0 := by
    rw [reduction_aeval hτ hw GO hGO]
    intro h
    rw [MvPolynomial.coe_eq_zero_iff] at h
    exact hGne (hind (h.trans (map_zero _).symm))
  obtain ⟨J, hJ⟩ : ∃ J, coeff J (reduction (MvPolynomial.aeval τ G')) ≠ 0 := by
    by_contra hc; push Not at hc; exact hne (MvPowerSeries.ext hc)
  have h1 : 1 ≤ Desingularization.NonarchimedeanAnalysis.supNorm (MvPolynomial.aeval τ G') :=
    (norm_coeff_eq_one_of_reduction_ne (coeffNormLeOne_aeval hτ hG'c) hJ).symm.le.trans
      (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hasBoundedCoeffs_of_isRestricted (isRestricted_aeval hτR _)) J)
  have hsm : MvPolynomial.aeval τ G' = a⁻¹ • MvPolynomial.aeval τ G := map_smul _ _ _
  rw [hsm, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_smul _ (hasBoundedCoeffs_of_isRestricted (isRestricted_aeval hτR G)), norm_inv] at h1
  have := mul_le_mul_of_nonneg_left h1 (norm_nonneg a)
  rw [mul_one, ← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.2 ha), one_mul] at this
  exact (hle I).trans this

end
end Desingularization.LogResolution.DeckTransformations.ApproxRepresentation

end CoeffNormSupNormBound
