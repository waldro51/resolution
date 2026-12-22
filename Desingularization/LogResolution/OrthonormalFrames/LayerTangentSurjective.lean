module

public import Desingularization.LogResolution.OrthonormalFrames.SeriesRename
public import Desingularization.LogResolution.PurelyInseparableApproximation.TaylorHulls

@[expose] public section

section RadicialSubstitutionEval

open scoped NNReal
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.DeckTransformations.ArtinSchreierCoordinates

universe u
namespace Desingularization.LogResolution.DeckTransformations.RenameVariables

lemma hasIntegralCoeffs_X {n : ℕ} {E : Type u} [NormedField E] (l : Fin n) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (X l : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n E) := by
  intro I; rw [coeff_X]; split_ifs <;> simp

lemma hasIntegralCoeffs_map {n : ℕ} {E F : Type u} [NormedField E] [NormedField F] (φ : E →+* F)
    (hφ : ∀ x, ‖x‖ ≤ 1 → ‖φ x‖ ≤ 1) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n E} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (map φ f) := by
  intro I; rw [coeff_map]; exact hφ _ (hf I)

lemma eq_of_pow_char_pow_eq {F : Type u} [Field F] (p e : ℕ) [Fact p.Prime] [CharP F p] {x y : F}
    (h : x ^ p ^ e = y ^ p ^ e) : x = y := by
  have h0 : (x - y) ^ p ^ e = 0 := by rw [sub_pow_char_pow, h, sub_self]
  exact sub_eq_zero.1 (pow_eq_zero_iff (pow_ne_zero e (Fact.out : p.Prime).ne_zero) |>.1 h0)

theorem exists_evalTsum_map_eq_of_isRadicialSubst {k : Type u} [Field k] {p : ℕ} [hp : Fact p.Prime] {n : ℕ} {E F : Type u} [NormedField E]
    [IsUltrametricDist E] [Algebra k E] [CharP E p] [NormedField F] [IsUltrametricDist F] [Algebra k F]
    [CharP F p] (hE : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k E) (hF : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k F) (ι : E →+* F) (hι : ∀ x, ‖ι x‖ = ‖x‖) {c' : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n E}
    (hR : ArtinSchreierFlows.IsRadicialSubst p c') {b : Fin n → F} (hb : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b) :
    ∃ a : Fin n → F, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a ∧ ∀ l, Desingularization.NonarchimedeanAnalysis.evalTsum a (map ι (c' l)) = b l := by
  have : CompleteSpace E := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hE.sph
  have : CompleteSpace F := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hF.sph
  have : IsAlgClosed F := hF.ac
  obtain ⟨hcw, ⟨e, he⟩, -⟩ := hR
  have hcI : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (c' m) ∧ constantCoeff (c' m) = 0 := fun m => ⟨fun I => (hcw.1 m).1 I, (hcw.1 m).2⟩
  set q := p ^ e with hq
  have hq0 : q ≠ 0 := pow_ne_zero e hp.out.ne_zero
  choose g hgI hgeq using fun l : Fin n => he (X l) (hasIntegralCoeffs_X l)
  have h00 : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (0 : Fin n → E) := fun m => by simp
  have hG : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (g m) ∧ constantCoeff (g m) = 0 := by
    intro m
    refine ⟨hgI m, ?_⟩
    have h1 := congrArg (Desingularization.NonarchimedeanAnalysis.evalTsum (0 : Fin n → E)) (hgeq m)
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_pow h00 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X, evalTsum_subst hcI h00 (hgI m).hasBoundedCoeffs] at h1
    have h2 : (fun m' => Desingularization.NonarchimedeanAnalysis.evalTsum (0 : Fin n → E) (c' m')) = 0 := funext fun m' => by
      rw [evalTsum_zero, (hcI m').2]; rfl
    rw [h2, evalTsum_zero] at h1
    rw [← h1]; simp [hq0]
  have hfrE : ∀ x : E, ‖x‖ ≤ 1 → ‖iterateFrobenius E p e x‖ ≤ 1 := fun x hx => by
    rw [iterateFrobenius_def, norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx
  have hMI : ∀ l, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (map (iterateFrobenius E p e) (c' l)) := fun l => hasIntegralCoeffs_map _ hfrE (hcI l).1
  have hgA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 g := fun m => ⟨(hG m).1, by rw [(hG m).2, norm_zero]⟩
  have hcA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 c' := fun m => ⟨(hcI m).1, by rw [(hcI m).2, norm_zero]⟩
  have hsb : ∀ {h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n E}, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs h → Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst g h) := fun hh => by
    rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst (fun m => (hG m).2)]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hgA le_rfl zero_le_one hh
  have hsc : ∀ {h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n E}, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs h → Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst c' h) := fun hh => by
    rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst (fun m => (hcI m).2)]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hcA le_rfl zero_le_one hh
  have hid : ∀ l, subst g (map (iterateFrobenius E p e) (c' l)) = X l ^ q := by
    intro l
    set T := subst g (map (iterateFrobenius E p e) (c' l)) - X l ^ q
    have hTb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs T := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hsb (hMI l).hasBoundedCoeffs) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X l) q)
    have hz : subst c' T = 0 := by
      refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_forall_evalTsum_eq_zero_of_isLargeValuedField hE (hsc hTb) (fun x hx => ?_)
      have hy := inOpenUnitPolydisc_evalTsum_subst hcI hx
      rw [evalTsum_subst hcI hx hTb, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hy (hsb (hMI l).hasBoundedCoeffs) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X l) q),
        evalTsum_subst hG hy (hMI l).hasBoundedCoeffs, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_pow hy (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X l), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]
      have hgx : (fun m => Desingularization.NonarchimedeanAnalysis.evalTsum (fun m' => Desingularization.NonarchimedeanAnalysis.evalTsum x (c' m')) (g m)) = fun m => x m ^ q := by
        funext m
        rw [← evalTsum_subst hcI hx (hgI m).hasBoundedCoeffs, ← hgeq m, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_pow hx (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]
      rw [hgx, evalTsum_map_iterateFrobenius p e hx (hcI l).1.hasBoundedCoeffs, sub_self]
    rw [← sub_eq_zero]
    ext I
    obtain ⟨I', hI'⟩ := hcw.2 T hTb I
    rw [hz, map_zero, norm_zero] at hI'
    rw [map_zero]; exact norm_le_zero_iff.1 hI'
  have hιle : ∀ x : E, ‖x‖ ≤ 1 → ‖ι x‖ ≤ 1 := fun x hx => by rw [hι]; exact hx
  have hIntegralNoConstCoeff : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (map ι (g m)) ∧ constantCoeff (map ι (g m)) = 0 := fun m =>
    ⟨hasIntegralCoeffs_map ι hιle (hG m).1, by rw [← coeff_zero_eq_constantCoeff_apply, coeff_map,
      coeff_zero_eq_constantCoeff_apply, (hG m).2, map_zero]⟩
  have hidF : ∀ l, subst (fun m => map ι (g m)) (map (iterateFrobenius F p e) (map ι (c' l))) =
      (X l : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n F) ^ q := by
    intro l
    have h1 := congrArg (map ι) (hid l)
    rw [map_subst (hasSubst_of_constantCoeff_zero fun m => (hG m).2), map_pow, map_X] at h1
    have e2 : map ι (map (iterateFrobenius E p e) (c' l)) = map (iterateFrobenius F p e) (map ι (c' l)) := by
      ext I; simp [coeff_map, iterateFrobenius_def]
    rw [e2] at h1
    exact h1
  set y : Fin n → F := fun m => Desingularization.NonarchimedeanAnalysis.evalTsum b (map ι (g m))
  have hy : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y := inOpenUnitPolydisc_evalTsum_subst hIntegralNoConstCoeff hb
  have hroot : ∀ m, ∃ r : F, r ^ q = y m := fun m => IsAlgClosed.exists_pow_nat_eq (y m) (Nat.pos_of_ne_zero hq0)
  choose a ha using hroot
  have haD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a := by
    intro m
    have h1 : ‖a m‖ ^ q < 1 := by rw [← norm_pow, ha m]; exact hy m
    by_contra h2
    push Not at h2
    exact absurd h1 (not_lt.2 (one_le_pow₀ h2))
  refine ⟨a, haD, fun l => ?_⟩
  have hcF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map ι (c' l)) := (hasIntegralCoeffs_map ι hιle (hcI l).1).hasBoundedCoeffs
  apply eq_of_pow_char_pow_eq p e
  rw [← evalTsum_map_iterateFrobenius p e haD hcF]
  have hay : (fun m => a m ^ p ^ e) = y := funext ha
  rw [hay]
  have hBoundedCoeffs : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map (iterateFrobenius F p e) (map ι (c' l))) := by
    have hfrF : ∀ x : F, ‖x‖ ≤ 1 → ‖iterateFrobenius F p e x‖ ≤ 1 := fun x hx => by
      rw [iterateFrobenius_def, norm_pow]; exact pow_le_one₀ (norm_nonneg _) hx
    exact (hasIntegralCoeffs_map _ hfrF (hasIntegralCoeffs_map ι hιle (hcI l).1)).hasBoundedCoeffs
  rw [← evalTsum_subst hIntegralNoConstCoeff hb hBoundedCoeffs, hidF l, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_pow hb (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X l), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]

end Desingularization.LogResolution.DeckTransformations.RenameVariables

end RadicialSubstitutionEval

open scoped NNReal
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.DeckTransformations.ArtinSchreierCoordinates Desingularization.LogResolution.DeckTransformations.RenameVariables

universe u
namespace Desingularization.LogResolution.DeckTransformations

lemma RenameVariables.baseToAll_eq_rename {n j : ℕ} {P : Type u} [NormedField P] (hj : j ≤ n) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    baseToAll hj f = rename (Fin.castLE hj) f := rfl

lemma RenameVariables.hasIntegralCoeffs_map_of_isometry {n : ℕ} {E F : Type u} [NormedField E] [NormedField F] (φ : E →+* F)
    (hφ : ∀ x, ‖φ x‖ = ‖x‖) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n E} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f ∧ constantCoeff f = 0) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (map φ f) ∧ constantCoeff (map φ f) = 0 :=
  ⟨hasIntegralCoeffs_map φ (fun x hx => by rw [hφ]; exact hx) hf.1, by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hf.2, map_zero]⟩

lemma RenameVariables.hasBoundedCoeffs_map_of_isometry {σ : Type} {E F : Type u} [NormedField E] [NormedField F] (φ : E →+* F)
    (hφ : ∀ x, ‖φ x‖ = ‖x‖) {f : MvPowerSeries σ E} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map φ f) := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨C, fun I => by rw [coeff_map, hφ]; exact hC I⟩

theorem everyLayerTangentSurjective_of_towerProperties {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [hp : Fact p.Prime] [CharP k p]
    (hTL : FiberSystems.TowerProperties.{u} p) : EveryLayerTangentSurjective k p := by
  intro K P _ _ _ _ _ v G ι n t s e' j hj S κ w β _ _ _ _ _ _ _ hSt E L Y
  obtain ⟨r, hr⟩ := hSt.tow
  have hYw := Y.tow r hr
  have : CharP E.Q p := charP_of_injective_algebraMap (algebraMap k E.Q).injective p
  have : CompleteSpace E.Q := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete E.big.sph
  have hM : FiberSystems.IsMaximalValuedField E.Q := ⟨E.big.ac, E.big.sph, E.big.onto⟩
  have hL := hTL j E.Q hM r Y.w hYw
  have hwI : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (Y.w m) ∧ constantCoeff (Y.w m) = 0 := hL.1.1
  obtain ⟨c', hR, hc⟩ := Y.c_rad
  have hcI : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (c' m) ∧ constantCoeff (c' m) = 0 :=
    fun m => ⟨fun I => (hR.1.1 m).1 I, (hR.1.1 m).2⟩
  have hsc' : HasSubst c' := hasSubst_of_constantCoeff_zero fun m => (hcI m).2
  have hsU := hasSubst_X_comp (P := E.Q) (Fin.castLE hj)
  have hsL := hasSubst_X_comp (P := E.Q) (σ := Fin n) (τ := Fin n ⊕ Fin 0) Sum.inl
  have hsw : HasSubst Y.w := hasSubst_of_constantCoeff_zero fun m => (hwI m).2
  have hst : ∀ i, Y.st' i = Desingularization.LogResolution.DeckTransformations.RenameVariables.rename Sum.inl (subst c' (baseToAll hj (Y.w i))) := by
    intro i
    rw [Y.w_eq i]
    unfold Desingularization.LogResolution.DeckTransformations.RenameVariables.rename
    rw [subst_comp_subst_apply hsc' hsL]
    congr 1; funext m; rw [hc m]
  have hcA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst 0 c' := fun m => ⟨(hcI m).1, by rw [(hcI m).2, norm_zero]⟩
  refine ⟨fun g hg => ?_, fun E' z hz => ?_⟩
  · have e1 : subst Y.st' g = Desingularization.LogResolution.DeckTransformations.RenameVariables.rename Sum.inl (subst c' (baseToAll hj (subst Y.w g))) := by
      have hA : HasSubst (fun i => baseToAll hj (Y.w i)) := hasSubst_of_constantCoeff_zero fun i =>
        constantCoeff_subst_eq_zero hsU (fun s => constantCoeff_X _) (hwI i).2
      have hB : HasSubst (fun i => subst c' (baseToAll hj (Y.w i))) := hasSubst_of_constantCoeff_zero fun i =>
        constantCoeff_subst_eq_zero hsc' (fun m => (hcI m).2)
          (constantCoeff_subst_eq_zero hsU (fun s => constantCoeff_X _) (hwI i).2)
      have s1 : baseToAll hj (subst Y.w g) = subst (fun i => baseToAll hj (Y.w i)) g :=
        subst_comp_subst_apply hsw hsU g
      have s2 : subst c' (subst (fun i => baseToAll hj (Y.w i)) g) =
          subst (fun i => subst c' (baseToAll hj (Y.w i))) g :=
        subst_comp_subst_apply hA hsc' g
      have s3 : Desingularization.LogResolution.DeckTransformations.RenameVariables.rename Sum.inl (subst (fun i => subst c' (baseToAll hj (Y.w i))) g) =
          subst (fun i => Desingularization.LogResolution.DeckTransformations.RenameVariables.rename (τ := Fin n ⊕ Fin 0) Sum.inl (subst c' (baseToAll hj (Y.w i)))) g :=
        subst_comp_subst_apply hB hsL g
      rw [funext hst, s1, s2, s3]
    obtain ⟨hgb, hgs⟩ := hL.2.1 g hg
    have hub := AnalyticFrames.PointwiseOrthonormalFrame.hasBoundedCoeffs_baseToAll hj hgb
    have hcb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst c' (baseToAll hj (subst Y.w g))) := by
      rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst (fun m => (hcI m).2)]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hcA le_rfl zero_le_one hub
    have hcs : Desingularization.NonarchimedeanAnalysis.supNorm (subst c' (baseToAll hj (subst Y.w g))) = Desingularization.NonarchimedeanAnalysis.supNorm (baseToAll hj (subst Y.w g)) := by
      apply le_antisymm
      · rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst (fun m => (hcI m).2)]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_comp_le hcA le_rfl zero_le_one hub
      · refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) fun I => ?_
        obtain ⟨I', hI'⟩ := hR.1.2 _ hub I
        exact hI'.trans (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hcb I')
    rw [e1, supNorm_rename Sum.inl_injective hcb, hcs, AnalyticFrames.PointwiseOrthonormalFrame.supNorm_baseToAll hj hgb, hgs]
  · have : CharP E'.Q p := charP_of_injective_algebraMap (algebraMap k E'.Q).injective p
    have : CompleteSpace E'.Q := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete E'.big.sph
    set ι' : E.Q →+* E'.Q := (E'.i : E.Q →+* E'.Q)
    have hι' : ∀ x, ‖ι' x‖ = ‖x‖ := E'.iso
    have hc := (hL.2.2.2 E'.Q ι' hι').2.2 E'.big.ac z hz
    have hne : {a | InOpenUnitPolydisc a ∧ ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (map ι' (Y.w m)) = z m}.Nonempty := by
      rw [← Set.encard_ne_zero, hc]
      exact_mod_cast pow_ne_zero r hp.out.ne_zero
    obtain ⟨b, hb, hbz⟩ := hne
    set b' : Fin n → E'.Q := fun m => if h : (m : ℕ) < j then b ⟨m, h⟩ else 0
    have hb' : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b' := by
      intro m; simp only [b']; split_ifs
      · exact hb _
      · simp
    have hbb : (fun m : Fin j => b' (Fin.castLE hj m)) = b := by
      funext m; simp [b', m.2]
    obtain ⟨a0, ha0, ha0e⟩ := exists_evalTsum_map_eq_of_isRadicialSubst E.big E'.big ι' hι' hR hb'
    refine ⟨Sum.elim a0 (fun x => x.elim0), ?_, fun i => ?_⟩
    · rintro (m | x)
      · exact ha0 m
      · exact x.elim0
    have hcF : ∀ l, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (map ι' (c' l)) ∧ constantCoeff (map ι' (c' l)) = 0 := fun l =>
      hasIntegralCoeffs_map_of_isometry ι' hι' (hcI l)
    have hwb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map ι' (baseToAll hj (Y.w i))) :=
      hasBoundedCoeffs_map_of_isometry ι' hι' (AnalyticFrames.PointwiseOrthonormalFrame.hasBoundedCoeffs_baseToAll hj (hwI i).1.hasBoundedCoeffs)
    rw [hst i, map_rename, evalTsum_rename Sum.inl_injective]
    simp only [Sum.elim_inl]
    rw [map_subst hsc', evalTsum_subst hcF ha0 hwb, funext ha0e, baseToAll_eq_rename, map_rename,
      evalTsum_rename (Fin.castLE_injective hj), hbb, hbz]

end Desingularization.LogResolution.DeckTransformations
