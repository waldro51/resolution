import Desingularization.LogResolution.IsometricExtensions.OpenPolydiscFiber

section OpenPolydiscFiberCount

open scoped NNReal
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.ArtinSchreierMapFiber

variable {j : ℕ} {E : Type u} [NormedField E] [IsUltrametricDist E] [CompleteSpace E]

theorem exists_lt_one_norm_le_of_isArtinSchreierTower {p : ℕ} (hp : 2 ≤ p) {r : ℕ} {W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E} (h : IsArtinSchreierTower p r W) :
    ∀ c : ℝ, 0 ≤ c → c < 1 → ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ (H : Type u) [NormedField H] [IsUltrametricDist H] [CompleteSpace H] (ι : E →+* H),
        IsIsometric ι → ∀ e : Fin j → H, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc e → (∀ m, ‖evalMapped ι W e m‖ ≤ c) → ∀ m, ‖e m‖ ≤ ρ := by
  induction h with
  | base v hv =>
    intro c hc0 hc1
    obtain ⟨v', hv'A, h1, _⟩ := exists_inverse_of_isAutFixingOrigin hv
    refine ⟨c, hc0, hc1, fun H _ _ _ ι hι e he hz m => ?_⟩
    rw [← evalMapped_evalMapped_of_subst_eq_X hι (isIntegralNoConstant_of_isAutFixingOrigin hv) hv'A h1 he]
    exact norm_evalTsum_le (isIntegralNoConstant_map ι hι hv'A) hc0 hc1.le hz m
  | step r w a π v hw _ hπ1 hv ih =>
    intro c hc0 hc1
    have hc₁0 : 0 ≤ max c (max ‖π‖ (c ^ ((p : ℝ)⁻¹))) := le_max_of_le_left hc0
    have hc₁1 : max c (max ‖π‖ (c ^ ((p : ℝ)⁻¹))) < 1 := max_lt hc1 (max_norm_rpow_inv_lt_one hp hπ1 hc0 hc1)
    obtain ⟨ρ, hρ0, hρ1, hρ⟩ := ih _ hc₁0 hc₁1
    refine ⟨ρ, hρ0, hρ1, fun H _ _ _ ι hι e he hz => hρ H ι hι e he fun m => ?_⟩
    obtain ⟨v', hv'A, h1, _⟩ := exists_inverse_of_isAutFixingOrigin hv
    have hwA := isIntegralNoConstant_of_isArtinSchreierTower (by omega : 1 ≤ p) hw
    have hy : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (evalMapped ι w e) := inOpenUnitPolydisc_evalMapped hι hwA he
    have hπ' : ‖ι π‖ < 1 := by rw [hι]; exact hπ1
    have ht : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (artinSchreierMap p a (ι π) (evalMapped ι w e)) := inOpenUnitPolydisc_artinSchreierMap hp hπ' hy
    have hzt := evalMapped_subst_artinSchreierSubst_subst hι (p := p) (by omega) hwA a hπ1.le (isIntegralNoConstant_of_isAutFixingOrigin hv) he
    have htb : ∀ m, ‖artinSchreierMap p a (ι π) (evalMapped ι w e) m‖ ≤ c := by
      intro m
      rw [← evalMapped_evalMapped_of_subst_eq_X hι (isIntegralNoConstant_of_isAutFixingOrigin hv) hv'A h1 ht]
      exact norm_evalTsum_le (isIntegralNoConstant_map ι hι hv'A) hc0 hc1.le (fun m => by rw [← hzt]; exact hz m) m
    rcases eq_or_ne m a with rfl | hm
    · have h2 := htb m
      simp only [artinSchreierMap] at h2
      have h3 := norm_le_max_of_norm_pow_sub_mul_le hp hc0 h2
      rw [hι] at h3
      exact h3.trans (le_max_right _ _)
    · have h2 := htb m
      simp only [artinSchreierMap, if_neg hm] at h2
      exact h2.trans (le_max_left _ _)

theorem exists_pos_le_norm_sub_of_isArtinSchreierTower {p : ℕ} [Fact p.Prime] {r : ℕ} {W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E} (h : IsArtinSchreierTower p r W) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ (H : Type u) [NormedField H] [IsUltrametricDist H] [CompleteSpace H]
      [CharP H p] (ι : E →+* H), IsIsometric ι → ∀ e e' : Fin j → H, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc e → Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc e' →
        evalMapped ι W e = evalMapped ι W e' → e ≠ e' → s₀ ≤ ‖e - e'‖ := by
  have hp := (Fact.out : p.Prime).two_le
  induction h with
  | base v hv =>
    obtain ⟨v', hv'A, h1, _⟩ := exists_inverse_of_isAutFixingOrigin hv
    exact ⟨1, one_pos, fun H _ _ _ _ ι hι e e' he he' hee hne =>
      absurd (eq_of_evalMapped_eq hι (isIntegralNoConstant_of_isAutFixingOrigin hv) hv'A h1 he he' hee) hne⟩
  | step r w a π v hw hπ0 hπ1 hv ih =>
    obtain ⟨s₀, hs₀, ih⟩ := ih
    refine ⟨min s₀ ‖π‖, lt_min hs₀ (norm_pos_iff.2 hπ0),
      fun H _ _ _ _ ι hι e e' he he' hee hne => ?_⟩
    obtain ⟨v', hv'A, h1, _⟩ := exists_inverse_of_isAutFixingOrigin hv
    have hwA := isIntegralNoConstant_of_isArtinSchreierTower (by omega : 1 ≤ p) hw
    have hπ' : ‖ι π‖ < 1 := by rw [hι]; exact hπ1
    rw [evalMapped_subst_artinSchreierSubst_subst hι (p := p) (by omega) hwA a hπ1.le (isIntegralNoConstant_of_isAutFixingOrigin hv) he,
      evalMapped_subst_artinSchreierSubst_subst hι (p := p) (by omega) hwA a hπ1.le (isIntegralNoConstant_of_isAutFixingOrigin hv) he'] at hee
    have htt := eq_of_evalMapped_eq hι (isIntegralNoConstant_of_isAutFixingOrigin hv) hv'A h1 (inOpenUnitPolydisc_artinSchreierMap hp hπ' (inOpenUnitPolydisc_evalMapped hι hwA he))
      (inOpenUnitPolydisc_artinSchreierMap hp hπ' (inOpenUnitPolydisc_evalMapped hι hwA he')) hee
    by_cases hyy : evalMapped ι w e = evalMapped ι w e'
    · exact (min_le_left _ _).trans (ih H ι hι e e' he he' hyy hne)
    · have hya : evalMapped ι w e a ≠ evalMapped ι w e' a := by
        intro hya; apply hyy; funext m
        rcases eq_or_ne m a with rfl | hm
        · exact hya
        · have := congrFun htt m
          simpa only [artinSchreierMap, if_neg hm] using this
      have heqa := congrFun htt a
      simp only [artinSchreierMap] at heqa
      have h1 := norm_sub_eq_of_pow_sub_mul_eq heqa hya
      rw [hι] at h1
      have h2 : ‖evalMapped ι w e a - evalMapped ι w e' a‖ ≤ ‖e - e'‖ :=
        norm_evalTsum_sub_evalTsum_le (hasIntegralCoeffs_map ι hι (hwA a).1) he he' (norm_nonneg _)
          (fun m => by simpa using norm_le_pi_norm (e - e') m)
      rw [h1] at h2
      exact (min_le_right _ _).trans h2

section
variable {H : Type u} [NormedField H] [IsUltrametricDist H] [CompleteSpace H] {ι : E →+* H}

lemma fiberInOpenPolydisc_subset_singleton (hι : IsIsometric ι) {v v' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E} (hv : IsIntegralNoConstant v) (hv' : IsIntegralNoConstant v')
    (h1 : ∀ m, subst v (v' m) = X m) (z : Fin j → H) : fiberInOpenPolydisc ι v z ⊆ {evalMapped ι v' z} := by
  rintro e ⟨he, hz⟩
  rw [Set.mem_singleton_iff, ← hz, evalMapped_evalMapped_of_subst_eq_X hι hv hv' h1 he]

lemma fiberInOpenPolydisc_eq_singleton_of_inverse (hι : IsIsometric ι) {v v' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E} (hv : IsIntegralNoConstant v) (hv' : IsIntegralNoConstant v')
    (h1 : ∀ m, subst v (v' m) = X m) (h2 : ∀ m, subst v' (v m) = X m) {z : Fin j → H}
    (hz : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z) : fiberInOpenPolydisc ι v z = {evalMapped ι v' z} := by
  refine (fiberInOpenPolydisc_subset_singleton hι hv hv' h1 z).antisymm ?_
  rintro e rfl
  exact ⟨inOpenUnitPolydisc_evalMapped hι hv' hz, evalMapped_evalMapped_of_subst_eq_X hι hv' hv h2 hz⟩

theorem encard_fiberInOpenPolydisc_le_of_isArtinSchreierTower {p : ℕ} (hp : 2 ≤ p) (hι : IsIsometric ι) {r : ℕ} {W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E}
    (h : IsArtinSchreierTower p r W) : ∀ z : Fin j → H, (fiberInOpenPolydisc ι W z).encard ≤ (p ^ r : ℕ) := by
  induction h with
  | base v hv =>
    intro z
    obtain ⟨v', hv'A, h1, _⟩ := exists_inverse_of_isAutFixingOrigin hv
    calc (fiberInOpenPolydisc ι v z).encard ≤ ({evalMapped ι v' z} : Set (Fin j → H)).encard :=
          Set.encard_le_encard (fiberInOpenPolydisc_subset_singleton hι (isIntegralNoConstant_of_isAutFixingOrigin hv) hv'A h1 z)
      _ = (p ^ 0 : ℕ) := by simp
  | step r w a π v hw _ hπ1 hv ih =>
    intro z
    obtain ⟨v', hv'A, h1, _⟩ := exists_inverse_of_isAutFixingOrigin hv
    have hwA := isIntegralNoConstant_of_isArtinSchreierTower (by omega : 1 ≤ p) hw
    have hπ' : ‖ι π‖ < 1 := by rw [hι]; exact hπ1
    have hT : {y : Fin j → H | InOpenUnitPolydisc y ∧ evalMapped ι v (artinSchreierMap p a (ι π) y) = z}.encard ≤ ((1 * p : ℕ) : ℕ∞) := by
      refine encard_le_mul (artinSchreierMap p a (ι π)) (T := fiberInOpenPolydisc ι v z)
        (fun y hy => ⟨inOpenUnitPolydisc_artinSchreierMap hp hπ' hy.1, hy.2⟩) ?_ ?_
      · exact (Set.encard_le_encard (fiberInOpenPolydisc_subset_singleton hι (isIntegralNoConstant_of_isAutFixingOrigin hv) hv'A h1 z)).trans (by simp)
      · intro t _
        refine le_trans (Set.encard_le_encard ?_) (encard_artinSchreierMap_fiber_le hp a (ι π) t)
        intro y hy; exact ⟨hy.1.1, hy.2⟩
    calc (fiberInOpenPolydisc ι _ z).encard ≤ ((1 * p : ℕ) : ℕ∞) * ((p ^ r : ℕ) : ℕ∞) := by
          refine encard_le_mul (evalMapped ι w) (T := {y | InOpenUnitPolydisc y ∧ evalMapped ι v (artinSchreierMap p a (ι π) y) = z}) ?_ hT ?_
          · intro e he
            refine ⟨inOpenUnitPolydisc_evalMapped hι hwA he.1, ?_⟩
            rw [← evalMapped_subst_artinSchreierSubst_subst hι (p := p) (by omega) hwA a hπ1.le (isIntegralNoConstant_of_isAutFixingOrigin hv) he.1]; exact he.2
          · intro y _
            refine le_trans (Set.encard_le_encard ?_) (ih y)
            intro e he; exact ⟨he.1.1, he.2⟩
      _ = ((p ^ (r + 1) : ℕ) : ℕ∞) := by push_cast; ring

theorem encard_fiberInOpenPolydisc_eq_of_isArtinSchreierTower {p : ℕ} [Fact p.Prime] [CharP H p] [IsAlgClosed H] (hι : IsIsometric ι) {r : ℕ}
    {W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E} (h : IsArtinSchreierTower p r W) :
    ∀ z : Fin j → H, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z → (fiberInOpenPolydisc ι W z).encard = (p ^ r : ℕ) := by
  have hp := (Fact.out : p.Prime).two_le
  induction h with
  | base v hv =>
    intro z hz
    obtain ⟨v', hv'A, h1, h2⟩ := exists_inverse_of_isAutFixingOrigin hv
    rw [fiberInOpenPolydisc_eq_singleton_of_inverse hι (isIntegralNoConstant_of_isAutFixingOrigin hv) hv'A h1 h2 hz]; simp
  | step r w a π v hw hπ0 hπ1 hv ih =>
    intro z hz
    obtain ⟨v', hv'A, h1, h2⟩ := exists_inverse_of_isAutFixingOrigin hv
    have hwA := isIntegralNoConstant_of_isArtinSchreierTower (by omega : 1 ≤ p) hw
    have hπ' : ‖ι π‖ < 1 := by rw [hι]; exact hπ1
    have hπ0' : ι π ≠ 0 := by rw [← norm_ne_zero_iff, hι]; exact norm_ne_zero_iff.2 hπ0
    have hT : {y : Fin j → H | InOpenUnitPolydisc y ∧ evalMapped ι v (artinSchreierMap p a (ι π) y) = z}.encard = ((1 * p : ℕ) : ℕ∞) := by
      refine encard_eq_mul (artinSchreierMap p a (ι π)) (T := fiberInOpenPolydisc ι v z)
        (fun y hy => ⟨inOpenUnitPolydisc_artinSchreierMap hp hπ' hy.1, hy.2⟩) ?_ ?_
      · rw [fiberInOpenPolydisc_eq_singleton_of_inverse hι (isIntegralNoConstant_of_isAutFixingOrigin hv) hv'A h1 h2 hz]; simp
      · intro t ht
        have : {y ∈ {y : Fin j → H | InOpenUnitPolydisc y ∧ evalMapped ι v (artinSchreierMap p a (ι π) y) = z} | artinSchreierMap p a (ι π) y = t} =
            {y | InOpenUnitPolydisc y ∧ artinSchreierMap p a (ι π) y = t} := by
          ext y
          constructor
          · rintro ⟨⟨hy, _⟩, hyt⟩; exact ⟨hy, hyt⟩
          · rintro ⟨hy, hyt⟩; exact ⟨⟨hy, by rw [hyt]; exact ht.2⟩, hyt⟩
        rw [this, encard_artinSchreierMap_fiber_eq a hπ0' hπ' ht.1]
    calc (fiberInOpenPolydisc ι _ z).encard = ((1 * p : ℕ) : ℕ∞) * ((p ^ r : ℕ) : ℕ∞) := by
          refine encard_eq_mul (evalMapped ι w) (T := {y | InOpenUnitPolydisc y ∧ evalMapped ι v (artinSchreierMap p a (ι π) y) = z}) ?_ hT ?_
          · intro e he
            refine ⟨inOpenUnitPolydisc_evalMapped hι hwA he.1, ?_⟩
            rw [← evalMapped_subst_artinSchreierSubst_subst hι (p := p) (by omega) hwA a hπ1.le (isIntegralNoConstant_of_isAutFixingOrigin hv) he.1]; exact he.2
          · intro y hy
            have : {e ∈ fiberInOpenPolydisc ι (fun m => subst w (subst (artinSchreierSubst p a π) (v m))) z | evalMapped ι w e = y} =
                fiberInOpenPolydisc ι w y := by
              ext e
              constructor
              · rintro ⟨⟨he, _⟩, hey⟩; exact ⟨he, hey⟩
              · rintro ⟨he, hey⟩
                refine ⟨⟨he, ?_⟩, hey⟩
                rw [evalMapped_subst_artinSchreierSubst_subst hι (p := p) (by omega) hwA a hπ1.le (isIntegralNoConstant_of_isAutFixingOrigin hv) he, hey]; exact hy.2
            rw [this, ih y hy.1]
      _ = ((p ^ (r + 1) : ℕ) : ℕ∞) := by push_cast; ring

end
end Desingularization.LogResolution.FiberSystems.ArtinSchreierMapFiber

end OpenPolydiscFiberCount

section SubstitutionInjective

open scoped NNReal
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.ArtinSchreierMapFiber

variable {j : ℕ}

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E]

lemma subst_injective_of_leftInverse {W G : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E} (hW : HasSubst W) (hG : HasSubst G)
    (h : ∀ m, subst G (W m) = X m) : Function.Injective (subst (R := E) W : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E) := by
  intro f g hfg
  have := congrArg (subst G) hfg
  rwa [subst_comp_subst_apply hW hG, subst_comp_subst_apply hW hG,
    show (fun m => subst G (W m)) = (X : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E) from funext h, subst_self] at this

lemma exists_leftInverse_artinSchreierSubst {p : ℕ} (hp : 2 ≤ p) (a : Fin j) {π : E} (hπ : π ≠ 0) (hπ1 : ‖π‖ ≤ 1) :
    ∃ G : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E, (∀ m, constantCoeff (G m) = 0) ∧ ∀ m, subst G (artinSchreierSubst p a π m) = X m := by
  classical
  set d : Fin j → E := fun m => if m = a then -(π ^ (p - 1)) else 1 with hd
  have hd0 : ∀ m, d m ≠ 0 := by
    intro m; simp only [hd]; split_ifs
    · exact neg_ne_zero.2 (pow_ne_zero _ hπ)
    · exact one_ne_zero
  have hE1 : ∀ m l, coeff (Finsupp.single l 1) (artinSchreierSubst p a π m) = Matrix.diagonal d m l := by
    intro m l
    rw [Matrix.diagonal_apply]
    rcases eq_or_ne m a with rfl | hm
    · rw [artinSchreierSubst_apply_self, map_sub, coeff_X_pow, coeff_C_mul, coeff_X]
      have h1 : (Finsupp.single l 1 = Finsupp.single m p) = False := by
        rw [eq_iff_iff, iff_false, Finsupp.single_eq_single_iff]; omega
      by_cases hl : m = l
      · subst hl; simp [hd, h1]
      · simp [hd, h1, hl, Ne.symm hl, Finsupp.single_left_inj]
    · rw [artinSchreierSubst_apply_of_ne p π hm, coeff_X]
      by_cases hl : m = l
      · subst hl; simp [hd, hm]
      · simp [hl, Ne.symm hl, Finsupp.single_left_inj]
  have hAB : Matrix.diagonal d * Matrix.diagonal d⁻¹ = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext m; rw [Pi.inv_apply, mul_inv_cancel₀ (hd0 m)]
  obtain ⟨G, hG0, -, hG⟩ := Desingularization.NonarchimedeanAnalysis.LinearPartSeminorm.exists_subst_inverse_of_mul_eq_one (artinSchreierSubst p a π) (Matrix.diagonal d)
    (Matrix.diagonal d⁻¹) (fun m => (isIntegralNoConstant_artinSchreierSubst (by omega) a hπ1 m).2) hE1 hAB
  exact ⟨G, hG0, hG⟩

variable [CompleteSpace E]

theorem subst_injective_of_isArtinSchreierTower {p : ℕ} (hp : 2 ≤ p) {r : ℕ} {W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E} (h : IsArtinSchreierTower p r W) :
    Function.Injective (subst (R := E) W : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E) := by
  induction h with
  | base v hv =>
    obtain ⟨v', hv'A, _, h2⟩ := exists_inverse_of_isAutFixingOrigin hv
    exact subst_injective_of_leftInverse (isIntegralNoConstant_of_isAutFixingOrigin hv).hasSubst hv'A.hasSubst h2
  | step r w a π v hw hπ0 hπ1 hv ih =>
    obtain ⟨v', hv'A, _, h2⟩ := exists_inverse_of_isAutFixingOrigin hv
    obtain ⟨G, hG0, hG⟩ := exists_leftInverse_artinSchreierSubst hp a hπ0 hπ1.le
    have hwA := isIntegralNoConstant_of_isArtinSchreierTower (by omega : 1 ≤ p) hw
    have hAS := isIntegralNoConstant_artinSchreierSubst (by omega : 1 ≤ p) a hπ1.le
    have e : (subst (R := E) (fun m => subst w (subst (artinSchreierSubst p a π) (v m))) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E) =
        subst (R := E) w ∘ subst (R := E) (artinSchreierSubst p a π) ∘ subst (R := E) v := by
      funext f
      simp only [Function.comp]
      rw [subst_comp_subst_apply (isIntegralNoConstant_of_isAutFixingOrigin hv).hasSubst hAS.hasSubst,
        subst_comp_subst_apply (isIntegralNoConstant_subst hAS (isIntegralNoConstant_of_isAutFixingOrigin hv)).hasSubst hwA.hasSubst]
    rw [e]
    exact ih.comp ((subst_injective_of_leftInverse hAS.hasSubst (hasSubst_of_constantCoeff_zero hG0) hG).comp
      (subst_injective_of_leftInverse (isIntegralNoConstant_of_isAutFixingOrigin hv).hasSubst hv'A.hasSubst h2))

theorem eq_map_subst_of_subst_isArtinSchreierTower_eq {p : ℕ} (hp : 2 ≤ p) {r : ℕ} {towT : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E} (hT : IsArtinSchreierTower p r towT)
    (σ : E →+* E) {h s : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E} (hh0 : ∀ m, constantCoeff (h m) = 0)
    (hs0 : ∀ m, constantCoeff (s m) = 0) (hhs : ∀ m, subst h (s m) = X m)
    (hsh : ∀ m, subst s (h m) = X m) {F tn : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E}
    (heq : subst (fun a => subst towT (map σ (h a))) tn = subst towT (map σ F)) :
    tn = map σ (subst s F) := by
  have hTA := isIntegralNoConstant_of_isArtinSchreierTower (by omega : 1 ≤ p) hT
  have hHσ : HasSubst fun m => map σ (h m) :=
    hasSubst_of_constantCoeff_zero fun m => by rw [constantCoeff_map, hh0, map_zero]
  have hSσ : HasSubst fun m => map σ (s m) :=
    hasSubst_of_constantCoeff_zero fun m => by rw [constantCoeff_map, hs0, map_zero]
  have hH : HasSubst h := hasSubst_of_constantCoeff_zero hh0
  have hS : HasSubst s := hasSubst_of_constantCoeff_zero hs0
  have key : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E, subst (fun a => subst towT (map σ (h a))) f =
      subst towT (subst (fun m => map σ (h m)) f) := fun f =>
    (subst_comp_subst_apply hHσ hTA.hasSubst f).symm
  have hl : ∀ m, subst (fun m => map σ (s m)) (map σ (h m)) = X m := fun m => by
    rw [← map_subst hS, hsh, map_X]
  have hr : ∀ m, subst (fun m => map σ (h m)) (map σ (s m)) = X m := fun m => by
    rw [← map_subst hH, hhs, map_X]
  have inj : Function.Injective fun f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E => subst towT (subst (fun m => map σ (h m)) f) :=
    (subst_injective_of_isArtinSchreierTower hp hT).comp (subst_injective_of_leftInverse hHσ hSσ hl)
  apply inj
  simp only
  rw [← key, heq, map_subst hS, subst_comp_subst_apply hSσ hHσ,
    show (fun m => subst (fun m => map σ (h m)) (map σ (s m))) = (X : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E) from
      funext hr, subst_self]
  rfl

end

section
variable {E H : Type u} [NormedField E] [NormedField H] [IsUltrametricDist H]

lemma isIsometric_of_norm_sub_le (T ι : E →+* H) (hι : IsIsometric ι) {ρ : ℝ} (h1 : ρ < 1)
    (hT : ∀ a, ‖T a - ι a‖ ≤ ρ * ‖a‖) : IsIsometric T := by
  intro a
  by_cases ha : a = 0
  · simp [ha]
  have hlt : ‖T a - ι a‖ < ‖ι a‖ := by
    rw [hι]; exact (hT a).trans_lt (mul_lt_of_lt_one_left (norm_pos_iff.2 ha) h1)
  apply le_antisymm
  · have e : T a = (T a - ι a) + ι a := by ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by rw [← hι]; exact hlt.le)
      (hι a).le)
  · have := norm_le_norm_sub_of_norm_lt (a := ι a) (b := ι a - T a) (by rwa [norm_sub_rev])
    rw [sub_sub_cancel, hι] at this; exact this

variable [CompleteSpace H]

lemma apply_eq_of_norm_sub_le_of_forall_exists_pow_eq {p : ℕ} [Fact p.Prime] [CharP H p] (T ι : E →+* H) {ρ : ℝ} (h0 : 0 ≤ ρ)
    (h1 : ρ < 1) (hT : ∀ a, ‖T a - ι a‖ ≤ ρ * ‖a‖) {c : E} (hc : ∀ N : ℕ, ∃ d : E, d ^ (p ^ N) = c) :
    T c = ι c := by
  rw [← sub_eq_zero]
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_norm_le_mul_pow (A := ‖c‖) h0 h1 (fun N => ?_)
  obtain ⟨d, hd⟩ := hc N
  rw [← hd, map_pow, map_pow, ← sub_pow_char_pow, norm_pow]
  have hN : N ≤ p ^ N := (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le
  calc ‖T d - ι d‖ ^ p ^ N ≤ (ρ * ‖d‖) ^ p ^ N := pow_le_pow_left₀ (norm_nonneg _) (hT d) _
    _ = ρ ^ p ^ N * ‖d ^ p ^ N‖ := by rw [mul_pow, norm_pow]
    _ ≤ ρ ^ N * ‖d ^ p ^ N‖ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one h0 h1.le hN) (norm_nonneg _)
    _ = ‖d ^ p ^ N‖ * ρ ^ N := mul_comm _ _

variable [IsUltrametricDist E]

noncomputable def evalTaylorRingHom (ι : E →+* H) (hι : IsIsometric ι) (tay : E →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E)
    (htay : ∀ a I, ‖coeff I (tay a)‖ ≤ ‖a‖) (e : Fin j → H) (he : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc e) : E →+* H where
  toFun a := Desingularization.NonarchimedeanAnalysis.evalTsum e (map ι (tay a))
  map_one' := by rw [map_one, map_one, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_one]
  map_mul' a b := by
    rw [map_mul, map_mul, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul he (hasBoundedCoeffs_map ι hι ⟨_, htay a⟩) (hasBoundedCoeffs_map ι hι ⟨_, htay b⟩)]
  map_zero' := by rw [map_zero, map_zero, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero]
  map_add' a b := by
    rw [map_add, map_add, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add he (hasBoundedCoeffs_map ι hι ⟨_, htay a⟩) (hasBoundedCoeffs_map ι hι ⟨_, htay b⟩)]

lemma evalTaylorRingHom_apply (ι : E →+* H) (hι : IsIsometric ι) (tay : E →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E)
    (htay : ∀ a I, ‖coeff I (tay a)‖ ≤ ‖a‖) (e : Fin j → H) (he : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc e) (a : E) :
    evalTaylorRingHom ι hι tay htay e he a = Desingularization.NonarchimedeanAnalysis.evalTsum e (map ι (tay a)) := rfl

end
end Desingularization.LogResolution.FiberSystems.ArtinSchreierMapFiber

end SubstitutionInjective

section GraphPointsFiniteSeparated

open scoped NNReal
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.FiberSystems.ArtinSchreierMapFiber

universe u
namespace Desingularization.LogResolution.FiberSystems

theorem graphPointsFiniteSeparated {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] : GraphPointsFiniteSeparated k p := by
  intro j P _ _ _ G β hHomogeneousPolydisc Kh γ l L _ _ hβK hl0 hl hγ0 hγ1
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hPbig := hHomogeneousPolydisc.big
  have : IsAlgClosed P := hPbig.ac
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : CharP G.E p := charP_of_injective_ringHom (G.ψ.comp (algebraMap P G.O)).injective p
  set W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E := fun m => G.taylor (G.ψ (L.w m)) - C (G.ψ (L.w m)) with hW
  have hWA : IsIntegralNoConstant W := isIntegralNoConstant_of_isArtinSchreierTower (by omega : 1 ≤ p) L.towT
  have hlg : l / γ < γ := by
    rw [div_lt_iff₀ hγ0]; nlinarith
  have hc0 : 0 ≤ l / γ := div_nonneg hl0.le hγ0.le
  have hc1 : l / γ < 1 := hlg.trans hγ1
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := exists_lt_one_norm_le_of_isArtinSchreierTower hp2 L.towT (l / γ) hc0 hc1
  obtain ⟨s₀, hs₀, hsep⟩ := exists_pos_le_norm_sub_of_isArtinSchreierTower L.towT
  refine ⟨ρ, s₀, hρ1, hs₀, fun H _ _ _ ι x hι hx => ?_⟩
  have : CharP H p := charP_of_injective_ringHom ι.injective p
  have hxm : ∀ m, ‖x m‖ ≤ l := fun m => (norm_le_pi_norm x m).trans hx
  obtain ⟨c0, hc0n⟩ := hPbig.onto (γ ^ 2) (by positivity)
  have hcn : ‖ι (G.ψ (algebraMap P G.O c0))‖ = γ ^ 2 := by
    rw [hι, G.iso]
    show Desingularization.NonarchimedeanAnalysis.supNorm (algebraMap P (MvPowerSeries (Fin j) P) c0) = _
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_C, hc0n]
  have hσ : IsIsometric L.σ := L.sig.1
  have hισ : IsIsometric (ι.comp L.σ) := fun a => by rw [RingHom.comp_apply, hι, hσ]
  have hs0 : ∀ m, constantCoeff (L.s m) = 0 := fun m => (L.s_inv m).1
  have hsH0 : ∀ m, constantCoeff (map (ι.comp L.σ) (L.s m)) = 0 := fun m => by
    rw [constantCoeff_map, hs0, map_zero]
  have hsHb : ∀ m I, ‖coeff I (map (ι.comp L.σ) (L.s m))‖ * γ ^ (2 * I.degree) ≤ γ :=
    fun m I => by rw [coeff_map, hισ]; exact L.s_le m I
  obtain ⟨hzb, hzs⟩ := evalTsum_subst_of_weighted_coeff_le hsH0 hγ0 hγ1.le hsHb hl0.le hl hcn hxm
  set z : Fin j → H := fun m => Desingularization.NonarchimedeanAnalysis.evalTsum x (map (ι.comp L.σ) (L.s m)) with hz
  have hzD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z := fun m => (hzb m).trans_lt hc1
  have hbd : ∀ (f : G.E →+* H), IsIsometric f → ∀ a, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map f (G.taylor a)) := fun f hf a =>
    hasBoundedCoeffs_map f hf ⟨‖a‖, G.norm_coeff_taylor_le a⟩
  have hTσ : ∀ e, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc e → evalMapped ι W e = z → ∀ a,
      Desingularization.NonarchimedeanAnalysis.evalTsum e (map ι (G.taylor (L.σ a))) = Desingularization.NonarchimedeanAnalysis.evalTsum z (map (ι.comp L.σ) (G.taylor a)) := by
    intro e he hez a
    rw [L.sig.2.2 a, evalTsum_map_subst ι hι hWA (hasBoundedCoeffs_map L.σ hσ ⟨‖a‖, G.norm_coeff_taylor_le a⟩) he]
    change Desingularization.NonarchimedeanAnalysis.evalTsum (evalMapped ι W e) _ = _
    rw [hez, map_map]
  have hset : {e | ∃ T, L.IsGraphPoint ι x e T} = fiberInOpenPolydisc ι W z := by
    ext e
    constructor
    · rintro ⟨T, he, hez', -⟩; exact ⟨he, funext hez'⟩
    · rintro ⟨he, hez⟩
      exact ⟨evalTaylorRingHom ι hι G.taylor G.norm_coeff_taylor_le e he, he, fun m => congrFun hez m, fun a => rfl⟩
  refine ⟨fun e T hPt => ?_, ?_, fun hAC => ?_⟩
  rotate_left
  · rw [hset]; exact encard_fiberInOpenPolydisc_le_of_isArtinSchreierTower hp2 hι L.towT z
  · rw [hset]; exact encard_fiberInOpenPolydisc_eq_of_isArtinSchreierTower hι L.towT z hzD
  obtain ⟨he, hez', hT⟩ := hPt
  have hez : evalMapped ι W e = z := funext hez'
  have heρ : ∀ m, ‖e m‖ ≤ ρ := hρ H ι hι e he (fun m => by rw [hez]; exact hzb m)
  have hTι : ∀ a, ‖T a - ι a‖ ≤ ρ * ‖a‖ := fun a => by
    rw [hT a]
    have := norm_evalTsum_sub_constantCoeff_le (F := map ι (G.taylor a)) (norm_nonneg a)
      (fun I => by rw [coeff_map, hι]; exact G.norm_coeff_taylor_le a I) hρ0 hρ1 heρ
    rwa [constantCoeff_map, G.constantCoeff_taylor, mul_comm] at this
  have hTσ' : ∀ a, T (L.σ a) = Desingularization.NonarchimedeanAnalysis.evalTsum z (map (ι.comp L.σ) (G.taylor a)) := fun a => by
    rw [hT, hTσ e he hez a]
  refine ⟨(pi_norm_le_iff_of_nonneg hρ0).2 heρ, isIsometric_of_norm_sub_le T ι hι hρ1 hTι, hTι, ?_, ?_, ?_, ?_, ?_⟩
  · intro c
    apply apply_eq_of_norm_sub_le_of_forall_exists_pow_eq T ι hρ0 hρ1 hTι
    intro N
    obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq c (pow_pos (Fact.out : p.Prime).pos N)
    exact ⟨G.ψ (algebraMap P G.O d), by rw [← map_pow, ← map_pow, hd]⟩
  · intro m
    obtain ⟨b', hb'⟩ := RingHom.mem_fieldRange.1 (L.Kh_le (hβK m))
    have hsig : ∀ a, G.taylor (L.σ a) = subst W (map L.σ (G.taylor a)) := L.sig.2.2
    have hh0 : ∀ a, constantCoeff (G.taylor (G.ψ (L.U a)) - C (G.ψ (L.U a))) = 0 := fun a => by
      rw [map_sub, G.constantCoeff_taylor, constantCoeff_C, sub_self]
    have hhs : ∀ a, subst (fun a => G.taylor (G.ψ (L.U a)) - C (G.ψ (L.U a))) (L.s a) = X a :=
      fun a => (L.s_inv a).2.2
    have hsh : ∀ a, subst L.s (G.taylor (G.ψ (L.U a)) - C (G.ψ (L.U a))) = X a :=
      fun a => (L.s_inv a).2.1
    have hg : (fun a => G.taylor (L.σ (G.ψ (L.U a))) - C (L.σ (G.ψ (L.U a)))) =
        fun a => subst W (map L.σ (G.taylor (G.ψ (L.U a)) - C (G.ψ (L.U a)))) := by
      funext a
      rw [map_sub, map_C, subst_sub hWA.hasSubst, subst_C, ← hsig]
    have heq : subst (fun a => subst W (map L.σ (G.taylor (G.ψ (L.U a)) - C (G.ψ (L.U a)))))
        (L.tn m) = subst W (map L.σ (G.taylor b')) := by
      rw [← hg, ← L.tn_eq m, ← hb', hsig]
    have htn := eq_map_subst_of_subst_isArtinSchreierTower_eq hp2 L.towT L.σ hh0 hs0 hhs hsh heq
    rw [hT, ← hb', hTσ e he hez b', htn, map_map, map_subst (hasSubst_of_constantCoeff_zero hs0),
      hzs _ (hbd _ hισ b')]
  · intro m
    rw [hTσ' (G.ψ (L.U m))]
    have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (G.taylor (G.ψ (L.U m)) - C (G.ψ (L.U m))) :=
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub ⟨_, G.norm_coeff_taylor_le _⟩ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _)
    have e1 : G.taylor (G.ψ (L.U m)) = C (G.ψ (L.U m)) + (G.taylor (G.ψ (L.U m)) - C (G.ψ (L.U m))) := by
      ring
    rw [e1, map_add, map_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hzD (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (hasBoundedCoeffs_map _ hισ hb), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C,
      RingHom.comp_apply]
    congr 1
    rw [← hzs _ (hasBoundedCoeffs_map _ hισ hb), ← map_subst (hasSubst_of_constantCoeff_zero hs0),
      (L.s_inv m).2.1, map_X, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]
  · intro a
    rw [hTσ' a]
    have := norm_evalTsum_sub_constantCoeff_le (F := map (ι.comp L.σ) (G.taylor a)) (norm_nonneg a)
      (fun I => by rw [coeff_map, hισ]; exact G.norm_coeff_taylor_le a I) hc0 hc1 hzb
    rwa [constantCoeff_map, G.constantCoeff_taylor, mul_comm, RingHom.comp_apply] at this
  · intro e' T' hPt' hne
    obtain ⟨he', hez'', -⟩ := hPt'
    exact hsep H ι hι e e' he he' (by rw [hez]; exact (funext hez'').symm) hne

end Desingularization.LogResolution.FiberSystems

end GraphPointsFiniteSeparated
