module

public import Desingularization.LogResolution.IsometricExtensions.HullExpansionSupNorm
public import Desingularization.LogResolution.IsometricExtensions.ResidueFieldCardinalityBound

@[expose] public section

section SupNormPreservingFiberSystem

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.TranslationComposition

section
variable {k : Type u} [Field k] {p : ℕ} {L P : Type u} [Field L] [Algebra k L] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {m : ℕ} {B : IntermediateField k L} {y : Fin m → L}
  {η : L →ₐ[k] P} {Ψ : L →ₐ[k] MvPowerSeries (Fin m) P} [CompleteSpace P]

lemma comp_translate_sum_smul {b : Fin m → P} (hb : ∀ l, ‖b l‖ ≤ 1) {r : ℕ} (c : Fin r → P)
    (f : Fin r → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) (hf : ∀ s, Desingularization.NonarchimedeanAnalysis.IsRestricted (f s)) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp (translate b) (∑ s, c s • f s) = ∑ s, c s • Desingularization.NonarchimedeanAnalysis.Polydisc.comp (translate b) (f s) := by
  classical
  have key : ∀ t : Finset (Fin r),
      Desingularization.NonarchimedeanAnalysis.Polydisc.comp (translate b) (∑ s ∈ t, c s • f s) = ∑ s ∈ t, c s • Desingularization.NonarchimedeanAnalysis.Polydisc.comp (translate b) (f s) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp [comp_zero]
    | insert a t ha ih =>
      have hR : Desingularization.NonarchimedeanAnalysis.IsRestricted (∑ s ∈ t, c s • f s) := by
        show _ ∈ tateAlgebra (Fin m) P
        exact Subalgebra.sum_mem _ fun s _ => Subalgebra.smul_mem _ (hf s) _
      rw [Finset.sum_insert ha, Finset.sum_insert ha,
        comp_add (coeffNormLeOne_translate hb) (isRestricted_smul _ (hf a)) hR, ih,
        smul_eq_C_mul, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C_mul, smul_eq_C_mul]
  exact key Finset.univ

theorem isFiberSystem_comp_and_fixesAndPreservesSupNorm [Fact p.Prime] [CharP k p] (hvol : FiberSystemBaseChangeAndVolume k p) (hBig : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (hR : IsRelativePBasis B y) (hF : IsFiberSystem B y η Ψ)
    (hSm : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range η)) (H : Hull η Ψ) {b : Fin m → P} (hb : ∀ l, ‖b l‖ ≤ 1) (g : P ≃ₐ[k] P) (hg : Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g)
    (hgη : ∀ h, g (η h) = Desingularization.NonarchimedeanAnalysis.evalTsum b (H.ex h)) :
    IsFiberSystem B y ((g : P →ₐ[k] P).comp η) (translateAlgHom H.ex H.restr b hb) ∧ FixesAndPreservesSupNorm B η Ψ g := by
  have giso := isIsometric_of_trivialOnGraded hg
  have giso' : IsIsometric ((g : P →ₐ[k] P) : P →+* P) := giso
  have hc := isContractingPolydisc_expansion H hF
  have hfix : ∀ b' ∈ B, g (η b') = η b' := fun b' hb' => by rw [hgη, hc.cst b' hb', Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C]
  have hctr : IsContractingPolydisc B ((g : P →ₐ[k] P).comp η) (translateAlgHom H.ex H.restr b hb) :=
    { const := fun h => by
        rw [translateAlgHom_apply, constantCoeff_comp_translate, AlgHom.comp_apply]; exact (hgη h).symm
      contr := fun h I => by
        rw [translateAlgHom_apply, AlgHom.comp_apply]
        calc ‖coeff I (Desingularization.NonarchimedeanAnalysis.Polydisc.comp (translate b) (H.ex h))‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (H.ex h) :=
              norm_coeff_comp_le (coeffNormLeOne_translate hb) (IsRestricted.hasBoundedCoeffs (H.restr h)) I
          _ ≤ ‖η h‖ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (norm_nonneg _) (hc.contr h)
          _ = ‖(g : P →ₐ[k] P) (η h)‖ := (giso (η h)).symm
      cst := fun b' hb' => by
        rw [translateAlgHom_apply, hc.cst b' hb', Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C, AlgHom.comp_apply]
        exact congrArg C (hfix b' hb').symm }
  obtain ⟨hbase, -, -, -⟩ := hvol L P m B y η Ψ hBig hR hF hSm
  obtain ⟨Ψg, hΨg, hFg⟩ := hbase P (g : P →ₐ[k] P) giso
  obtain ⟨-, -, hvolg, -⟩ := hvol L P m B y _ Ψg hBig hR hFg (Desingularization.LogResolution.FiberSystems.ResidueFieldCardAlgEquiv.cardLtResidueField_range_comp_algEquiv η g hSm)
  have hlin : ‖jacobianAtOrigin fun a => Ψg (y a)‖ ≤ ‖jacobianAtOrigin fun a => translateAlgHom H.ex H.restr b hb (y a)‖ := by
    rw [norm_jacobianAtOrigin_translateAlgHom p H hF hR hb]
    simp only [hΨg]
    rw [jacobianAtOrigin_map, giso']
  have hfib := (hvolg _ hctr).2 hlin
  refine ⟨hfib, hg, hfix, fun r c h => ?_⟩
  have k1 : ∀ c' : Fin r → P, Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c' s • translateAlgHom H.ex H.restr b hb (h s)) =
      Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c' s • Ψ (h s)) := by
    intro c'
    simp only [translateAlgHom_apply]
    rw [← comp_translate_sum_smul hb c' _ (fun s => H.restr _), supNorm_comp_translate hb (isRestricted_sum_smul_expansion H c' h),
      ← supNorm_sum_smul_eq_supNorm_sum_smul_expansion]
  have k2 : ∀ c' : Fin r → P, Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c' s • Ψg (h s)) =
      Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, g.symm (c' s) • Ψ (h s)) := by
    intro c'
    have e : ∑ s, c' s • Ψg (h s) =
        map ((g : P →ₐ[k] P) : P →+* P) (∑ s, g.symm (c' s) • Ψ (h s)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_smul, hΨg]
      congr 1
      simp
    rw [e, supNorm_map_of_isIsometric giso']
  have k3 := supNorm_sum_smul_eq_of_isFiberSystem hfib hFg (fun s => g (c s)) h
  rw [← k1 (fun s => g (c s)), k3, k2]
  simp

end

end Desingularization.LogResolution.FiberSystems.TranslationComposition

end SupNormPreservingFiberSystem

section SupNormPreservingTranslation

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.TranslationComposition

section
variable {k : Type u} [Field k] {L P : Type u} [Field L] [Algebra k L] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {m : ℕ} {B : IntermediateField k L} {y : Fin m → L}
  {η : L →ₐ[k] P} {Ψ : L →ₐ[k] MvPowerSeries (Fin m) P} [CompleteSpace P]

theorem exists_trivialOnGraded_apply_eq_evalTsum (hL : Desingularization.AbsorbingWords.SmallEmbeddingExtendsToRingEquiv.{u}) (hBig : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (hF : IsFiberSystem B y η Ψ) (H : Hull η Ψ)
    {b : Fin m → P} (hb : ∀ l, ‖b l‖ ≤ 1) :
    ∃ g : P ≃ₐ[k] P, Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g ∧ ∀ h, g (η h) = Desingularization.NonarchimedeanAnalysis.evalTsum b (H.ex h) := by
  haveI := hBig.ac
  set Qb := evalAlgHom H.ex H.restr b hb
  set f : L →+* P := (η : L →+* P)
  set E := f.rangeRestrictFieldEquiv
  let σ : f.fieldRange →+* P := (Qb : L →+* P).comp E.symm.toRingHom
  have hσ : ∀ x : f.fieldRange, x ≠ 0 → ‖σ x - x‖ < ‖(x : P)‖ := by
    intro x hx
    have hx' : f (E.symm x) = x := f.rangeRestrictFieldEquiv_apply_symm_apply x
    have h0 : E.symm x ≠ 0 := by
      intro h0; apply hx; rw [← E.apply_symm_apply x, h0, map_zero]
    have := norm_evalTsum_expansion_sub_lt H hF hb h0
    rw [← hx']
    exact this
  obtain ⟨ρ, hρ, hρσ⟩ := hL P hBig.sph f.fieldRange σ hσ
  have hρη : ∀ h, ρ (η h) = Desingularization.NonarchimedeanAnalysis.evalTsum b (H.ex h) := by
    intro h
    have := hρσ (E h)
    have e1 : ((E h : f.fieldRange) : P) = η h := rfl
    rw [e1] at this
    rw [this]
    show Qb (E.symm (E h)) = _
    rw [E.symm_apply_apply]; rfl
  have hk : ∀ c : k, ρ (algebraMap k P c) = algebraMap k P c := by
    intro c
    have := hρη (algebraMap k L c)
    rw [η.commutes, ← evalAlgHom_apply H.ex H.restr b hb, AlgHom.commutes] at this
    exact this
  refine ⟨AlgEquiv.ofRingEquiv (f := ρ) hk, fun a ha => hρ a ha, fun h => hρη h⟩

lemma sum_eq_sum_equivFin_symm {α M : Type*} [AddCommMonoid M] (s : Finset α) (F : α → M) :
    ∑ x ∈ s, F x = ∑ i : Fin s.card, F (s.equivFin.symm i) := by
  rw [← Finset.sum_coe_sort s]
  exact Fintype.sum_equiv s.equivFin _ _ (fun x => by simp)

theorem exists_translate_of_fixesAndPreservesSupNorm (H : Hull η Ψ) (hF : IsFiberSystem B y η Ψ) {g : P ≃ₐ[k] P} (hg : FixesAndPreservesSupNorm B η Ψ g) :
    ∃ b : Fin m → P, (∀ l, ‖b l‖ ≤ 1) ∧ ∀ h, g (η h) = Desingularization.NonarchimedeanAnalysis.evalTsum b (H.ex h) := by
  classical
  have giso := isIsometric_of_trivialOnGraded hg.1
  have key : ∀ (r : ℕ) (c : Fin r → P) (h : Fin r → L),
      ‖∑ s, c s * g (η (h s))‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • H.ex (h s)) := by
    intro r c h
    have e1 : ∑ s, c s * g (η (h s)) = g (∑ s, g.symm (c s) * η (h s)) := by
      simp [map_sum, map_mul]
    have e2 : ∑ s, g.symm (c s) * η (h s) = constantCoeff (∑ s, g.symm (c s) • Ψ (h s)) := by
      simp [map_sum, smul_eq_C_mul, hF.ctr.const]
    have hbd : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ s, g.symm (c s) • Ψ (h s)) :=
      hasBoundedCoeffs_sum_smul _ _ fun s => ⟨_, hF.ctr.contr (h s)⟩
    have e3 := hg.2.2 r (fun s => g.symm (c s)) h
    simp only [AlgEquiv.apply_symm_apply] at e3
    rw [e1, giso, e2, ← supNorm_sum_smul_eq_supNorm_sum_smul_expansion, e3, ← coeff_zero_eq_constantCoeff_apply]
    exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hbd 0
  let E := MonoidAlgebra.lift P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) L (H.ex : L →* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P)
  let T := MonoidAlgebra.lift P P L (((g : P →+* P) : P →* P).comp (η : L →* P))
  have bound : ∀ z : MonoidAlgebra P L, ‖T z‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (E z) := by
    intro z
    have hk := key _ (fun i => z.coeff (z.coeff.support.equivFin.symm i))
      (fun i => z.coeff.support.equivFin.symm i)
    simp only [T, E, MonoidAlgebra.lift_apply, Finsupp.sum]
    rw [sum_eq_sum_equivFin_symm z.coeff.support, sum_eq_sum_equivFin_symm z.coeff.support]
    simpa [smul_eq_mul] using hk
  choose c hc using fun l => Finsupp.mem_span_range_iff_exists_finsupp.1 (X_mem_span_range_expansion H l)
  let z : Fin m → MonoidAlgebra P L := fun l => MonoidAlgebra.ofCoeff (c l)
  have hEz : ∀ l, E (z l) = X l := fun l => by
    simp only [E, MonoidAlgebra.lift_apply]; exact hc l
  set b : Fin m → P := fun l => T (z l)
  have hb : ∀ l, ‖b l‖ ≤ 1 := fun l => by
    have := bound (z l); rwa [hEz, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_X] at this
  have hE : ∀ q : MvPolynomial (Fin m) P, E (MvPolynomial.aeval z q) = (q : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) := by
    intro q
    have : E.comp (MvPolynomial.aeval z) = MvPolynomial.coeToMvPowerSeries.algHom P := by
      apply MvPolynomial.algHom_ext
      intro l
      rw [AlgHom.comp_apply, MvPolynomial.aeval_X, hEz]
      simp
    exact congrArg (fun F => F q) this
  have hT : ∀ q : MvPolynomial (Fin m) P, T (MvPolynomial.aeval z q) = MvPolynomial.eval b q := by
    intro q
    have : T.comp (MvPolynomial.aeval z) = MvPolynomial.aeval b := by
      apply MvPolynomial.algHom_ext
      intro l
      rw [AlgHom.comp_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    rw [← AlgHom.comp_apply, this]; rfl
  refine ⟨b, hb, fun h => ?_⟩
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_norm_le_mul (B := 2) fun ε hε => ?_
  obtain ⟨q, hq, -⟩ := exists_mvPolynomial_norm_coeff_sub_lt (H.restr h) hε
  have hs : Desingularization.NonarchimedeanAnalysis.supNorm (H.ex h - (q : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P)) ≤ ε := supNorm_le_of_forall_lt hε hq
  have hRq : Desingularization.NonarchimedeanAnalysis.IsRestricted (H.ex h - (q : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P)) := isRestricted_sub (H.restr h) (isRestricted_coe q)
  have t1 : T (MonoidAlgebra.single h 1 - MvPolynomial.aeval z q) = g (η h) - MvPolynomial.eval b q := by
    rw [map_sub, hT, MonoidAlgebra.lift_single, one_smul]; rfl
  have t2 : E (MonoidAlgebra.single h 1 - MvPolynomial.aeval z q) = H.ex h - (q : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) := by
    rw [map_sub, hE, MonoidAlgebra.lift_single, one_smul]; rfl
  have n1 := bound (MonoidAlgebra.single h 1 - MvPolynomial.aeval z q)
  rw [t1, t2] at n1
  have e4 : Desingularization.NonarchimedeanAnalysis.evalTsum b (H.ex h) - MvPolynomial.eval b q = Desingularization.NonarchimedeanAnalysis.evalTsum b (H.ex h - (q : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P)) := by
    rw [← evalTsum_coe, sub_eq_iff_eq_add, ← evalTsum_add hb hRq (isRestricted_coe q), sub_add_cancel]
  have n2 := norm_evalTsum_le hb (IsRestricted.hasBoundedCoeffs hRq)
  rw [← e4] at n2
  have e5 : g (η h) - Desingularization.NonarchimedeanAnalysis.evalTsum b (H.ex h) =
      (g (η h) - MvPolynomial.eval b q) - (Desingularization.NonarchimedeanAnalysis.evalTsum b (H.ex h) - MvPolynomial.eval b q) := by ring
  rw [e5]
  calc _ ≤ ‖g (η h) - MvPolynomial.eval b q‖ + ‖Desingularization.NonarchimedeanAnalysis.evalTsum b (H.ex h) - MvPolynomial.eval b q‖ :=
        norm_sub_le _ _
    _ ≤ ε * 2 := by linarith

end

end Desingularization.LogResolution.FiberSystems.TranslationComposition

end SupNormPreservingTranslation

section HullFiberProperties

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.FiberSystems.TranslationComposition

universe u
namespace Desingularization.LogResolution.FiberSystems

theorem hullFiberProperties_of_smallEmbeddingExtendsToRingEquiv {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hL : Desingularization.AbsorbingWords.SmallEmbeddingExtendsToRingEquiv.{u}) (hvol : FiberSystemBaseChangeAndVolume k p) : HullFiberProperties k := by
  intro L P _ _ _ _ _ m B y η Ψ hBig hR hF hSm H
  haveI : CompleteSpace P := completeSpace_of_sphericallyComplete hBig.sph
  refine ⟨isFiberSystem_expansion H hF, fun r c h => supNorm_sum_smul_eq_supNorm_sum_smul_expansion H c h, fun b hb => ?_, fun g hg hfix => ?_,
    fun Q _ _ _ i hi Ψ' hΨ' => exists_hull_map_of_isIsometric H Q i hi Ψ' hΨ'⟩
  · obtain ⟨g, hg, hgη⟩ := exists_trivialOnGraded_apply_eq_evalTsum hL hBig hF H hb
    obtain ⟨hfib, hgh⟩ := isFiberSystem_comp_and_fixesAndPreservesSupNorm hvol hBig hR hF hSm H hb g hg hgη
    exact ⟨g, translateAlgHom H.ex H.restr b hb, hgh, hgη, fun h => rfl, hfib⟩
  · constructor
    · rintro ⟨b, hb, hgη⟩
      exact (isFiberSystem_comp_and_fixesAndPreservesSupNorm hvol hBig hR hF hSm H hb g hg hgη).2
    · intro hgh
      exact exists_translate_of_fixesAndPreservesSupNorm H hF hgh

end Desingularization.LogResolution.FiberSystems

end HullFiberProperties
