module

public import Desingularization.LogResolution.ContractionFlows.PolydiscPowerApproximation
public import Desingularization.LogResolution.ContractionFlows.CoefficientMap
public import Desingularization.HahnEmbedding.HahnSeriesAlgClosed

@[expose] public section

section BoundedSubstitutionSum

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.MonomialSubstitution

section
variable {P Q : Type u} [NormedField P] [IsUltrametricDist P] [NormedField Q] [IsUltrametricDist Q]
  {j d p : ℕ}

lemma hasBoundedCoeffs_monomial (I : Fin j →₀ ℕ) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (monomial I 1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := ⟨1, fun K => by
  classical
  rw [coeff_monomial]; split_ifs <;> simp⟩

lemma supNorm_monomial_one_le_one (I : Fin j →₀ ℕ) : Desingularization.NonarchimedeanAnalysis.supNorm (monomial I 1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ≤ 1 :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one fun K => by
    classical
    rw [coeff_monomial]; split_ifs <;> simp

lemma sum_subst_map_C_mul_map_eq (i : P →+* Q) {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hw0 : ∀ m, constantCoeff (w m) = 0)
    {bas : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (c : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (a : Q) :
    ∑ k, subst (fun m => map i (w m)) (C a * map i (c k)) * map i (bas k) =
      C a * map i (∑ k, subst w (c k) * bas k) := by
  have hs := hasSubst_of_constantCoeff_zero hw0
  have hw' : ∀ m, constantCoeff (map i (w m)) = 0 := fun m => by
    rw [constantCoeff_map, hw0 m, map_zero]
  have hs' := hasSubst_of_constantCoeff_zero hw'
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [subst_mul hs', subst_C, map_mul, map_subst hs]
  ring

theorem exists_sum_subst_map_eq_of_hasBoundedCoeffs (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) [CompleteSpace Q] [Fact p.Prime] [CharP P p]
    {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {bas : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hw : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (w m) ∧ constantCoeff (w m) = 0)
    (hspan : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → ∃ c : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, (∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c i)) ∧
      f = ∑ i, subst w (c i) * bas i)
    (hiso : ∀ c : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, (∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c i)) → ∀ i,
      Desingularization.NonarchimedeanAnalysis.supNorm (c i) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ i', subst w (c i') * bas i'))
    {e : ℕ} {c0 : ℝ} (hc1 : c0 < 1)
    (hrad : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f → ∃ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g ∧ Desingularization.NonarchimedeanAnalysis.supNorm (f ^ p ^ e - subst w g) ≤ c0)
    (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : ∃ c : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q, (∀ k, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c k)) ∧
      f = ∑ k, subst (fun m => map i (w m)) (c k) * map i (bas k) := by
  classical
  have hw0 : ∀ m, constantCoeff (w m) = 0 := fun m => (hw m).2
  have hw' : ∀ m, constantCoeff (map i (w m)) = 0 := fun m => by
    rw [constantCoeff_map, hw0 m, map_zero]
  choose cI hcb hcI using fun I => hspan (monomial I 1) (hasBoundedCoeffs_monomial I)
  have hcInt : ∀ I k J, ‖coeff J (cI I k)‖ ≤ 1 := fun I k J =>
    (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hcb I k) J).trans ((hiso (cI I) (hcb I) k).trans (by
      rw [← hcI I]; exact supNorm_monomial_one_le_one I))
  have hdec := finite_setOf_le_norm_coeff_coord_monomial hw hc1 hspan hiso hrad cI hcb hcI
  obtain ⟨B, hB⟩ := hf
  set B0 := max B 0 with hB0
  have hB0n : 0 ≤ B0 := le_max_right _ _
  have hfB : ∀ I, ‖coeff I f‖ ≤ B0 := fun I => (hB I).trans (le_max_left _ _)
  let t : Fin d → (Fin j →₀ ℕ) → (Fin j →₀ ℕ) → Q := fun k J I => coeff I f * i (coeff J (cI I k))
  have hsum : ∀ k J, Summable (t k J) := by
    intro k J
    refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_of_finite_setOf_le_norm fun ε hε => ?_
    refine (hdec k J (ε / (B0 + 1)) (by positivity)).subset fun I hI => ?_
    simp only [Set.mem_ofPred_eq] at hI ⊢
    rw [div_le_iff₀ (by positivity)]
    calc ε ≤ ‖t k J I‖ := hI
      _ = ‖coeff I f‖ * ‖coeff J (cI I k)‖ := by simp only [t, norm_mul, hi]
      _ ≤ (B0 + 1) * ‖coeff J (cI I k)‖ :=
          mul_le_mul_of_nonneg_right ((hfB I).trans (by linarith)) (norm_nonneg _)
      _ = _ := mul_comm _ _
  let c : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q := fun k J => ∑' I, t k J I
  have hcoef : ∀ k J, coeff J (c k) = ∑' I, t k J I := fun k J => rfl
  refine ⟨c, fun k => ⟨B0, fun J => ?_⟩, ?_⟩
  · rw [hcoef]
    refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le hB0n fun I => ?_
    simp only [t, norm_mul, hi]
    calc ‖coeff I f‖ * ‖coeff J (cI I k)‖ ≤ B0 * 1 :=
          mul_le_mul (hfB I) (hcInt I k J) (norm_nonneg _) hB0n
      _ = B0 := mul_one _
  ext K
  obtain ⟨D, β, hform⟩ := exists_coeff_sum_subst_mul_eq_sum (fun m => map i (w m)) hw' (fun k => map i (bas k)) K
  rw [hform c]
  have hI : ∀ I, ∑ k, ∑ e ∈ D, t k e I * β k e = if I = K then coeff K f else 0 := by
    intro I
    have h1 := hform (fun k => C (coeff I f) * map i (cI I k))
    rw [sum_subst_map_C_mul_map_eq i hw0 (cI I) (coeff I f), ← hcI I, coeff_C_mul, coeff_map, coeff_monomial,
      apply_ite i, map_one, map_zero, mul_ite, mul_one, mul_zero] at h1
    rw [show (∑ k, ∑ e ∈ D, t k e I * β k e) = ∑ k, ∑ e ∈ D,
        coeff e (C (coeff I f) * map i (cI I k)) * β k e by
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun e _ => ?_
      rw [coeff_C_mul, coeff_map]]
    rw [← h1]
    by_cases hKI : K = I
    · subst hKI; simp
    · rw [if_neg (Ne.symm hKI), if_neg hKI]
  have hsw : ∀ k e, ∑' I, t k e I * β k e = (∑' I, t k e I) * β k e := fun k e => tsum_mul_right
  simp_rw [hcoef, ← hsw]
  have step1 : ∀ k, ∑ e ∈ D, ∑' I, t k e I * β k e = ∑' I, ∑ e ∈ D, t k e I * β k e := fun k =>
    (Summable.tsum_finsetSum fun e _ => (hsum k e).mul_right _).symm
  rw [Finset.sum_congr rfl fun k _ => step1 k,
    ← Summable.tsum_finsetSum (fun k _ => summable_sum fun e _ => (hsum k e).mul_right _)]
  rw [tsum_congr hI, tsum_ite_eq]

end
end Desingularization.LogResolution.ArtinSchreierFlows.MonomialSubstitution

end BoundedSubstitutionSum

section IntegralCoefficients

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.MonomialSubstitution

section
variable {P Q : Type u} [NormedField P] [IsUltrametricDist P] [NormedField Q] [IsUltrametricDist Q]
  {j d p : ℕ}

lemma hasIntegralCoeffs_mul {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (f * g) := by
  classical
  intro I
  simpa using Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_mul_le zero_le_one zero_le_one hf hg I

lemma hasIntegralCoeffs_pow {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) (n : ℕ) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (f ^ n) := by
  induction n with
  | zero =>
    classical
    intro I
    rw [pow_zero, coeff_one]
    split_ifs
    · simp
    · simp
  | succ n ih =>
    rw [pow_succ]
    exact hasIntegralCoeffs_mul ih hf

lemma hasIntegralCoeffs_sum {ι : Type} (s : Finset ι) (f : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) (h : ∀ x ∈ s, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (f x)) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (∑ x ∈ s, f x) := fun I => by
  rw [map_sum]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun x hx => h x hx I

theorem exists_supNorm_pow_sub_subst_map_le (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) [CompleteSpace Q] [Fact p.Prime] [CharP P p]
    [CharP Q p] (hP : Desingularization.AbsorbingWords.SphericallyComplete P) (honto : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r)
    {w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {bas : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hw : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (w m) ∧ constantCoeff (w m) = 0) (hbas : ∀ k, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (bas k))
    (hspan : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → ∃ c : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, (∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c i)) ∧
      f = ∑ i, subst w (c i) * bas i)
    (hiso : ∀ c : Fin d → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, (∀ i, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (c i)) → ∀ i,
      Desingularization.NonarchimedeanAnalysis.supNorm (c i) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ i', subst w (c i') * bas i'))
    {e : ℕ} {c0 : ℝ} (hc1 : c0 < 1)
    (hrad : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f → ∃ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g ∧ Desingularization.NonarchimedeanAnalysis.supNorm (f ^ p ^ e - subst w g) ≤ c0)
    (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) :
    ∃ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g ∧ Desingularization.NonarchimedeanAnalysis.supNorm (f ^ p ^ e - subst (fun m => map i (w m)) g) ≤ c0 := by
  have := charP_polydiscSeries (P := Q) (j := j) (p := p)
  have hc0 := nonneg_of_supNorm_pow_sub_subst_le hrad
  have hw0 : ∀ m, constantCoeff (w m) = 0 := fun m => (hw m).2
  have hs := hasSubst_of_constantCoeff_zero hw0
  have hw' : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (map i (w m)) ∧ constantCoeff (map i (w m)) = 0 := fun m =>
    ⟨Desingularization.LogResolution.FiberSystems.QuotientPolydiscHomogeneity.hasIntegralCoeffs_map i hi (hw m).1, by rw [constantCoeff_map, (hw m).2, map_zero]⟩
  have hs' := hasSubst_of_constantCoeff_zero fun m => (hw' m).2
  obtain ⟨c, hcb, hfc⟩ := exists_sum_subst_map_eq_of_hasBoundedCoeffs i hi hw hspan hiso hc1 hrad f ⟨1, hf⟩
  have hcI : ∀ k, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (c k) := fun k J =>
    (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hcb k) J).trans ((supNorm_le_supNorm_sum_subst_map_mul i hi hP honto hw hbas hiso c hcb k).trans (by
      rw [← hfc]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one hf))
  choose g hg hgc using fun k => hrad (bas k) (hbas k)
  refine ⟨∑ k, c k ^ p ^ e * map i (g k), hasIntegralCoeffs_sum _ _ fun k _ =>
    hasIntegralCoeffs_mul (hasIntegralCoeffs_pow (hcI k) _) (Desingularization.LogResolution.FiberSystems.QuotientPolydiscHomogeneity.hasIntegralCoeffs_map i hi (hg k)), ?_⟩
  have heq : f ^ p ^ e - subst (fun m => map i (w m)) (∑ k, c k ^ p ^ e * map i (g k)) =
      ∑ k, subst (fun m => map i (w m)) (c k ^ p ^ e) *
        map i (bas k ^ p ^ e - subst w (g k)) := by
    rw [hfc, sum_pow_char_pow, ← coe_substAlgHom hs', map_sum, coe_substAlgHom,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [subst_mul hs', mul_pow, subst_pow hs', map_sub, map_subst hs, map_pow]
    ring
  rw [heq]
  have hrb : ∀ k, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (bas k ^ p ^ e - subst w (g k)) := fun k =>
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow ⟨1, hbas k⟩ _) (Desingularization.NilpotentDerivations.OrderIdeals.hasBoundedCoeffs_subst hw ⟨1, hg k⟩)
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le hc0 fun K => ?_
  rw [map_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hc0 fun k _ => ?_
  classical
  have h1 := Desingularization.NilpotentDerivations.OrderIdeals.hasIntegralCoeffs_subst hw' (hasIntegralCoeffs_pow (hcI k) (p ^ e))
  have h2 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_mul_le zero_le_one hc0 h1 (fun I => by
    rw [Desingularization.LogResolution.FiberSystems.QuotientPolydiscHomogeneity.norm_coeff_map i hi]; exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hrb k) I).trans (hgc k)) K
  simpa using h2

end
end Desingularization.LogResolution.ArtinSchreierFlows.MonomialSubstitution

end IntegralCoefficients

section QuotientBaseChange

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.DeckTransformations Desingularization.FiniteGeneration

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows

theorem quotientStableUnderBaseChange_of_charP {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] : QuotientStableUnderBaseChange k p := by
  intro j P _ _ _ w E hP hq
  obtain ⟨hw, hjac, ⟨d, bas, hbas, hspan, hiso⟩, ⟨e, c0, hc1, hrad⟩⟩ := hq
  have hi : ∀ x, ‖(E.i : P →+* E.Q) x‖ = ‖x‖ := E.iso
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : CharP E.Q p := charP_of_injective_algebraMap (algebraMap k E.Q).injective p
  have : CompleteSpace E.Q := Desingularization.AbsorbingWords.HahnSeriesApproximation.completeSpace_of_sphericallyComplete E.big.sph
  refine ⟨fun m => ⟨Desingularization.LogResolution.FiberSystems.QuotientPolydiscHomogeneity.hasIntegralCoeffs_map _ hi (hw m).1,
    by rw [constantCoeff_map, (hw m).2, map_zero]⟩, ?_,
    ⟨d, fun k => map (E.i : P →+* E.Q) (bas k), fun k => Desingularization.LogResolution.FiberSystems.QuotientPolydiscHomogeneity.hasIntegralCoeffs_map _ hi (hbas k),
      MonomialSubstitution.exists_sum_subst_map_eq_of_hasBoundedCoeffs _ hi hw hspan hiso hc1 hrad,
      MonomialSubstitution.supNorm_le_supNorm_sum_subst_map_mul _ hi hP.sph hP.onto hw hbas hiso⟩,
    ⟨e, c0, hc1, MonomialSubstitution.exists_supNorm_pow_sub_subst_map_le _ hi hP.sph hP.onto hw hbas hspan hiso hc1 hrad⟩⟩
  rw [← Desingularization.LogResolution.FiberSystems.QuotientPolydiscHomogeneity.map_jacobian]
  refine ⟨?_, fun I => ?_⟩
  · rw [constantCoeff_map]
    exact fun h0 => hjac.1 ((map_eq_zero_iff _ (E.i : P →+* E.Q).injective).1 h0)
  · rw [coeff_map, constantCoeff_map, hi, hi]
    exact hjac.2 I

end Desingularization.LogResolution.ArtinSchreierFlows

end QuotientBaseChange
