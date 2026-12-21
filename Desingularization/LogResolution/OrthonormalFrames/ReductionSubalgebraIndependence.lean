import Desingularization.LogResolution.OrthonormalFrames.GeneratedSubringReduction

section FrameVector

open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.LogResolution.DeckTransformations.AdjoinRangeClosure
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NilpotentDerivations.Reduction

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {m : ℕ}

lemma exists_map_unitBall_eq_of_norm_coeff_le_one {τ : Type*} (G : MvPolynomial τ P) (hG : ∀ I, ‖G.coeff I‖ ≤ 1) :
    ∃ G' : MvPolynomial τ (Desingularization.NilpotentDerivations.Reduction.unitBall P), MvPolynomial.map (Desingularization.NilpotentDerivations.Reduction.unitBall P).subtype G' = G := by
  obtain ⟨G', -, h, -⟩ := exists_unitBall_lift_and_reduction (⊤ : Subfield P) G fun I => ⟨trivial, hG I⟩
  exact ⟨G', h⟩

lemma reduction_coe_map_subtype (G' : MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.unitBall P)) :
    Desingularization.NilpotentDerivations.Reduction.reduction ((MvPolynomial.map (Desingularization.NilpotentDerivations.Reduction.unitBall P).subtype G' : MvPolynomial (Fin m) P) : MvPowerSeries (Fin m) P) =
      ((MvPolynomial.map (IsLocalRing.residue (Desingularization.NilpotentDerivations.Reduction.unitBall P)) G' : MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) :
        MvPowerSeries (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) := by
  have e : ((MvPolynomial.map (Desingularization.NilpotentDerivations.Reduction.unitBall P).subtype G' : MvPolynomial (Fin m) P) : MvPowerSeries (Fin m) P) =
      MvPowerSeries.map (Desingularization.NilpotentDerivations.Reduction.unitBall P).subtype (G' : MvPowerSeries (Fin m) (Desingularization.NilpotentDerivations.Reduction.unitBall P)) := by
    ext I; simp [MvPolynomial.coeff_coe, MvPolynomial.coeff_map]
  rw [e, Desingularization.NilpotentDerivations.Reduction.reduction_map_subtype]
  ext I; simp [MvPolynomial.coeff_coe, MvPolynomial.coeff_map]

lemma reduction_zero : Desingularization.NilpotentDerivations.Reduction.reduction (0 : MvPowerSeries (Fin m) P) = 0 :=
  (Desingularization.NilpotentDerivations.Reduction.reduction_eq_zero_iff (fun I => by simp)).2 fun I => by simp

lemma reduction_sum_and_hasIntegralCoeffs_sum {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries (Fin m) P) (hf : ∀ i, Desingularization.NilpotentDerivations.Reduction.HasIntegralCoeffs (f i)) :
    Desingularization.NilpotentDerivations.Reduction.reduction (∑ i ∈ s, f i) = ∑ i ∈ s, Desingularization.NilpotentDerivations.Reduction.reduction (f i) ∧ Desingularization.NilpotentDerivations.Reduction.HasIntegralCoeffs (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using reduction_zero, fun I => by simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨by rw [Desingularization.NilpotentDerivations.Reduction.reduction_add (hf a) ih.2, ih.1], Desingularization.NilpotentDerivations.Reduction.hasIntegralCoeffs_add (hf a) ih.2⟩

lemma reduction_eval₂_subtype_eq_aeval {τ : Type*} (c' : MvPolynomial τ (Desingularization.NilpotentDerivations.Reduction.unitBall P)) (f : τ → MvPowerSeries (Fin m) P)
    (hf : ∀ i, Desingularization.NilpotentDerivations.Reduction.HasIntegralCoeffs (f i)) (F : τ → MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P))
    (hF : ∀ i, (F i : MvPowerSeries (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) = Desingularization.NilpotentDerivations.Reduction.reduction (f i)) :
    Desingularization.NilpotentDerivations.Reduction.reduction (MvPolynomial.eval₂ ((C : P →+* MvPowerSeries (Fin m) P).comp (Desingularization.NilpotentDerivations.Reduction.unitBall P).subtype) f c') =
      ((MvPolynomial.aeval F (MvPolynomial.map (IsLocalRing.residue (Desingularization.NilpotentDerivations.Reduction.unitBall P)) c') :
        MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) : MvPowerSeries (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) := by
  rw [reduction_eval₂ c' f hf]
  simp_rw [← hF]
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, ← MvPolynomial.coeToMvPowerSeries.ringHom_apply,
    MvPolynomial.eval₂_comp_left]
  congr 1
  refine RingHom.ext fun c => ?_
  simp only [RingHom.comp_apply, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
    MvPolynomial.algebraMap_eq, MvPolynomial.coe_C]

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ}
variable {T : SettingWithHull p η n n' j m} {M : ℕ} {h : Fin M → K} {A : Matrix (Fin M) (Fin M) P}

def frameVector (η : K →ₐ[k] P) (h : Fin M → K) (A : Matrix (Fin M) (Fin M) P) (a : Fin M) : P :=
  ∑ l, A a l * η (h l)

lemma frameVector_mem_ambientField (hOrthonormalFlag : IsOrthonormalFlagBasis T.toUltrametricSetting h A) (a : Fin M) : frameVector η h A a ∈ T.KK :=
  Subfield.sum_mem _ fun l _ => Subfield.mul_mem _ (T.le₂ (hOrthonormalFlag.mem a l)) (T.L_le (h l))

def frameVectorAmbient (hOrthonormalFlag : IsOrthonormalFlagBasis T.toUltrametricSetting h A) (a : Fin M) : T.KK := ⟨frameVector η h A a, frameVector_mem_ambientField hOrthonormalFlag a⟩

lemma frameVector_mem_generatedSubring (hOrthonormalFlag : IsOrthonormalFlagBasis T.toUltrametricSetting h A) (a : Fin M) : frameVector η h A a ∈ generatedSubring T.toUltrametricSetting :=
  Subring.sum_mem _ fun l _ => Subring.mul_mem _ (mem_generatedSubring_of_mem_coeffField (hOrthonormalFlag.mem a l)) (apply_mem_generatedSubring (h l))

lemma frameVector_mem_adjoinRangeClosure (hOrthonormalFlag : IsOrthonormalFlagBasis T.toUltrametricSetting h A) (a : Fin M) : frameVector η h A a ∈ T.toUltrametricSetting.adjoinRangeClosure :=
  mem_adjoinRangeClosure_of_mem_generatedSubring (frameVector_mem_generatedSubring hOrthonormalFlag a)

lemma norm_frameVector_le_one (hOrthonormalFlag : IsOrthonormalFlagBasis T.toUltrametricSetting h A) (a : Fin M) : ‖frameVector η h A a‖ ≤ 1 := hOrthonormalFlag.le a

variable (hR : RestrictTaylorProperties T) (hOrthonormalFlag : IsOrthonormalFlagBasis T.toUltrametricSetting h A)
include hR hOrthonormalFlag

lemma restrictTaylor_frameVectorAmbient (a : Fin M) : T.restrictTaylor (frameVectorAmbient hOrthonormalFlag a) = T.hullRestriction h A a := by
  rw [← restrictTaylorHom_apply hR]
  have : frameVectorAmbient hOrthonormalFlag a = ∑ l, (⟨A a l, T.le₂ (hOrthonormalFlag.mem a l)⟩ : T.KK) * ⟨η (h l), T.L_le (h l)⟩ := by
    apply Subtype.ext; simp [frameVectorAmbient, frameVector]
  rw [this, map_sum, SettingWithHull.hullRestriction]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul, restrictTaylorHom_apply hR, restrictTaylorHom_apply hR, hR.cst _ (hOrthonormalFlag.mem a l), restrictTaylor_apply_eq_expansion hR, smul_eq_C_mul]

noncomputable def frameVectorReduction (a : Fin M) : MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P) :=
  Classical.choose (exists_mvPolynomial_eq_reduction_restrictTaylor hR (frameVector_mem_adjoinRangeClosure hOrthonormalFlag a) (norm_frameVector_le_one hOrthonormalFlag a) (x := frameVectorAmbient hOrthonormalFlag a))

lemma coe_frameVectorReduction_eq_reduction (a : Fin M) :
    (frameVectorReduction hR hOrthonormalFlag a : MvPowerSeries (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) = Desingularization.NilpotentDerivations.Reduction.reduction (T.restrictTaylor (frameVectorAmbient hOrthonormalFlag a)) :=
  Classical.choose_spec (exists_mvPolynomial_eq_reduction_restrictTaylor hR (frameVector_mem_adjoinRangeClosure hOrthonormalFlag a) (norm_frameVector_le_one hOrthonormalFlag a) (x := frameVectorAmbient hOrthonormalFlag a))

lemma frameVectorReduction_mem_reductionSubalgebra (a : Fin M) : frameVectorReduction hR hOrthonormalFlag a ∈ reductionSubalgebra hR :=
  ⟨frameVectorAmbient hOrthonormalFlag a, frameVector_mem_adjoinRangeClosure hOrthonormalFlag a, norm_frameVector_le_one hOrthonormalFlag a, coe_frameVectorReduction_eq_reduction hR hOrthonormalFlag a⟩

lemma finite_adjoin_frameVectorReduction (hReductionFinite : T.ReductionFinite h A) :
    Module.Finite (Algebra.adjoin (Desingularization.NilpotentDerivations.Reduction.residueField P) (Set.range (frameVectorReduction hR hOrthonormalFlag)))
      (MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) := by
  classical
  obtain ⟨s, b, hb1, hb⟩ := hReductionFinite
  choose b' hb' using fun i => exists_map_unitBall_eq_of_norm_coeff_le_one (b i) (hb1 i)
  let bb : Fin s → MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P) := fun i => MvPolynomial.map (IsLocalRing.residue (Desingularization.NilpotentDerivations.Reduction.unitBall P)) (b' i)
  have hxr : ∀ a, Desingularization.NilpotentDerivations.Reduction.HasIntegralCoeffs (T.hullRestriction h A a) := fun a => by rw [← restrictTaylor_frameVectorAmbient hR hOrthonormalFlag]; exact hasIntegralCoeffs_restrictTaylor hR (norm_frameVector_le_one hOrthonormalFlag a)
  refine ⟨⟨Finset.univ.image bb, eq_top_iff.2 fun Gb _ => ?_⟩⟩
  obtain ⟨G', rfl⟩ := MvPolynomial.map_surjective _ IsLocalRing.residue_surjective Gb
  obtain ⟨c, hc1, hlt⟩ := hb (MvPolynomial.map (Desingularization.NilpotentDerivations.Reduction.unitBall P).subtype G') fun I => by
    rw [MvPolynomial.coeff_map]; exact Desingularization.NilpotentDerivations.Reduction.norm_coe_unitBall_le_one _
  choose c' hc' using fun i => exists_map_unitBall_eq_of_norm_coeff_le_one (c i) (hc1 i)
  have e1 : ∀ i, MvPolynomial.aeval (T.hullRestriction h A) (c i) = MvPolynomial.eval₂
      ((C : P →+* MvPowerSeries (Fin m) P).comp (Desingularization.NilpotentDerivations.Reduction.unitBall P).subtype) (T.hullRestriction h A) (c' i) := by
    intro i
    rw [← hc' i, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]; rfl
  have hbi : ∀ i, Desingularization.NilpotentDerivations.Reduction.HasIntegralCoeffs ((MvPolynomial.map (Desingularization.NilpotentDerivations.Reduction.unitBall P).subtype (b' i) : MvPolynomial (Fin m) P) :
      MvPowerSeries (Fin m) P) := fun i I => by
    rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_map]; exact Desingularization.NilpotentDerivations.Reduction.norm_coe_unitBall_le_one _
  have hterm : ∀ i, Desingularization.NilpotentDerivations.Reduction.reduction (MvPolynomial.aeval (T.hullRestriction h A) (c i) * ((b i : MvPolynomial (Fin m) P) :
      MvPowerSeries (Fin m) P)) = ((MvPolynomial.aeval (frameVectorReduction hR hOrthonormalFlag) (MvPolynomial.map
        (IsLocalRing.residue (Desingularization.NilpotentDerivations.Reduction.unitBall P)) (c' i)) * bb i : MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) :
          MvPowerSeries (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) := by
    intro i
    have hF : ∀ a, ((frameVectorReduction hR hOrthonormalFlag a : MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) : MvPowerSeries (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) =
        Desingularization.NilpotentDerivations.Reduction.reduction (T.hullRestriction h A a) := fun a => by rw [coe_frameVectorReduction_eq_reduction, restrictTaylor_frameVectorAmbient hR hOrthonormalFlag]
    rw [e1 i, ← hb' i, Desingularization.NilpotentDerivations.Reduction.reduction_mul (hasIntegralCoeffs_eval₂ _ _ hxr) (hbi i), reduction_eval₂_subtype_eq_aeval (c' i) _ hxr _ hF,
      reduction_coe_map_subtype, MvPolynomial.coe_mul]
  have hint : ∀ i, Desingularization.NilpotentDerivations.Reduction.HasIntegralCoeffs (MvPolynomial.aeval (T.hullRestriction h A) (c i) * ((b i : MvPolynomial (Fin m) P) :
      MvPowerSeries (Fin m) P)) := by
    intro i
    rw [e1 i, ← hb' i]; exact Desingularization.NilpotentDerivations.Reduction.hasIntegralCoeffs_mul (hasIntegralCoeffs_eval₂ _ _ hxr) (hbi i)
  have hG : Desingularization.NilpotentDerivations.Reduction.HasIntegralCoeffs ((MvPolynomial.map (Desingularization.NilpotentDerivations.Reduction.unitBall P).subtype G' : MvPolynomial (Fin m) P) :
      MvPowerSeries (Fin m) P) := fun I => by
    rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_map]; exact Desingularization.NilpotentDerivations.Reduction.norm_coe_unitBall_le_one _
  obtain ⟨hs1, hs2⟩ := reduction_sum_and_hasIntegralCoeffs_sum Finset.univ _ hint
  have hdiff := Desingularization.NilpotentDerivations.Reduction.hasIntegralCoeffs_sub hG hs2
  have h0 := (Desingularization.NilpotentDerivations.Reduction.reduction_eq_zero_iff hdiff).2 fun I =>
    lt_of_le_of_lt (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm ⟨1, hdiff⟩ I) hlt
  rw [Desingularization.NilpotentDerivations.Reduction.reduction_sub hG hs2, sub_eq_zero, reduction_coe_map_subtype, hs1] at h0
  simp_rw [hterm] at h0
  have h0' : ((MvPolynomial.map (IsLocalRing.residue (Desingularization.NilpotentDerivations.Reduction.unitBall P)) G' : MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) :
      MvPowerSeries (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) = ((∑ i, MvPolynomial.aeval (frameVectorReduction hR hOrthonormalFlag)
        (MvPolynomial.map (IsLocalRing.residue (Desingularization.NilpotentDerivations.Reduction.unitBall P)) (c' i)) * bb i : MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) :
          MvPowerSeries (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) := by
    rw [h0]; exact (map_sum (MvPolynomial.coeToMvPowerSeries.ringHom (σ := Fin m) (R := Desingularization.NilpotentDerivations.Reduction.residueField P)) _ _).symm
  have h1 := MvPolynomial.coe_inj.1 h0'
  rw [h1]
  refine Submodule.sum_mem _ fun i _ => ?_
  have hmem : MvPolynomial.aeval (frameVectorReduction hR hOrthonormalFlag) (MvPolynomial.map (IsLocalRing.residue (Desingularization.NilpotentDerivations.Reduction.unitBall P)) (c' i)) ∈
      Algebra.adjoin (Desingularization.NilpotentDerivations.Reduction.residueField P) (Set.range (frameVectorReduction hR hOrthonormalFlag)) := by
    rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨_, rfl⟩
  have : MvPolynomial.aeval (frameVectorReduction hR hOrthonormalFlag) (MvPolynomial.map (IsLocalRing.residue (Desingularization.NilpotentDerivations.Reduction.unitBall P)) (c' i)) * bb i =
      (⟨_, hmem⟩ : Algebra.adjoin (Desingularization.NilpotentDerivations.Reduction.residueField P) (Set.range (frameVectorReduction hR hOrthonormalFlag))) • bb i := rfl
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ}
variable {T : SettingWithHull p η n n' j m}

lemma exists_mem_coeffField_norm_eq : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ T.K', ‖x‖ = r := fun r hr => by
  obtain ⟨x, hx, hxr⟩ := T.P₀_onto r hr
  exact ⟨x, T.le₁ hx, hxr⟩

lemma algebraicIndependent_of_isGaussVariables {r : ℕ} {z : Fin r → P} (hG : IsGaussVariables T.K' z) : AlgebraicIndependent T.K' z := by
  rw [algebraicIndependent_iff]
  intro Q hQ
  ext I
  have h := hG.2 (MvPolynomial.map T.K'.subtype Q) (fun J => by
    rw [MvPolynomial.coeff_map]; exact (Q.coeff J).2) I
  have h2 : MvPolynomial.eval₂ T.K'.subtype z Q = 0 := hQ
  rw [MvPolynomial.eval_map, h2, norm_zero, MvPolynomial.coeff_map] at h
  have : ((Q.coeff I : T.K') : P) = 0 := norm_le_zero_iff.1 h
  rw [MvPolynomial.coeff_zero]; exact_mod_cast this

lemma eval_mem_generatedSubring {T : UltrametricSetting p η n n' j} {r : ℕ} (W : MvPolynomial (Fin r) P) (hW : ∀ I, W.coeff I ∈ T.K')
    (xs : Fin r → P) (hxs : ∀ a, xs a ∈ generatedSubring T) : MvPolynomial.eval xs W ∈ generatedSubring T := by
  rw [MvPolynomial.eval_eq']
  exact Subring.sum_mem _ fun I _ => Subring.mul_mem _ (mem_generatedSubring_of_mem_coeffField (hW I))
    (Subring.prod_mem _ fun i _ => Subring.pow_mem _ (hxs i) _)

variable (hR : RestrictTaylorProperties T)
include hR

lemma isGaussVariables_of_algebraicIndependent_reduction {r : ℕ} (xs : Fin r → T.KK) (hxs : ∀ a, ‖(xs a : P)‖ ≤ 1)
    (F : Fin r → MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P))
    (hF : ∀ a, (F a : MvPowerSeries (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) = Desingularization.NilpotentDerivations.Reduction.reduction (T.restrictTaylor (xs a)))
    (hind : AlgebraicIndependent (residueSubfield T.K') F) : IsGaussVariables T.K' (fun a => (xs a : P)) := by
  refine ⟨hxs, fun G hG I => ?_⟩
  have hind' : AlgebraicIndependent (residueSubfield T.K') (fun a => Desingularization.NilpotentDerivations.Reduction.reduction (T.restrictTaylor (xs a))) := by
    have := hind.map' (f := ((MvPolynomial.coeToMvPowerSeries.algHom (Desingularization.NilpotentDerivations.Reduction.residueField P)).restrictScalars
      (residueSubfield T.K') : MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P) →ₐ[residueSubfield T.K'] MvPowerSeries (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)))
      (MvPolynomial.coe_injective _ _)
    convert this using 1
    funext a; rw [← hF a]; rfl
  have h := norm_coeff_le_supNorm_eval₂_of_reduction_indep T.K' exists_mem_coeffField_norm_eq (fun a => T.restrictTaylor (xs a)) (fun a => hasIntegralCoeffs_restrictTaylor hR (hxs a)) hind' G hG I
  rw [← restrictTaylor_evalAmbient hR G hG xs, supNorm_restrictTaylor hR, coe_evalAmbient] at h
  exact h

end

end Desingularization.LogResolution.DeckTransformations.AdjoinRangeClosure

end FrameVector

section ReductionSubalgebraIndependence

open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.LogResolution.DeckTransformations.AdjoinRangeClosure
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NilpotentDerivations.Reduction Desingularization.LogResolution.DeckTransformations.TateFractionField

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ}
variable {T : SettingWithHull p η n n' j m} {M : ℕ} {h : Fin M → K} {A : Matrix (Fin M) (Fin M) P}
variable (hR : RestrictTaylorProperties T) (hOrthonormalFlag : IsOrthonormalFlagBasis T.toUltrametricSetting h A)
include hR hOrthonormalFlag

lemma exists_polynomial_lift_of_mem_adjoin_frameVectorReduction {r : ℕ} (wb : Fin r → MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P))
    (hwb : ∀ i, wb i ∈ Algebra.adjoin (residueSubfield T.K') (Set.range (frameVectorReduction hR hOrthonormalFlag))) :
    ∃ (W : Fin r → MvPolynomial (Fin M) P) (hW : ∀ i I, (W i).coeff I ∈ T.K' ∧ ‖(W i).coeff I‖ ≤ 1),
      ∀ i, Desingularization.NilpotentDerivations.Reduction.reduction (T.restrictTaylor (evalAmbient (W i) (fun I => (hW i I).1) (frameVectorAmbient hOrthonormalFlag))) =
        (wb i : MvPowerSeries (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) := by
  have hQ : ∀ i, ∃ Q : MvPolynomial (Fin M) (residueSubfield T.K'), MvPolynomial.aeval (frameVectorReduction hR hOrthonormalFlag) Q = wb i := by
    intro i
    have := hwb i
    rw [Algebra.adjoin_range_eq_range_aeval] at this
    exact this
  choose Q hQ using hQ
  choose Q' hQ'K hQ'r using fun i => exists_unitBall_lift_of_residueSubfield T.K' (Q i)
  refine ⟨fun i => MvPolynomial.map (Desingularization.NilpotentDerivations.Reduction.unitBall P).subtype (Q' i), fun i I => ⟨?_, ?_⟩, fun i => ?_⟩
  · rw [MvPolynomial.coeff_map]; exact hQ'K i I
  · rw [MvPolynomial.coeff_map]; exact Desingularization.NilpotentDerivations.Reduction.norm_coe_unitBall_le_one _
  · rw [reduction_restrictTaylor_evalAmbient hR (frameVectorAmbient hOrthonormalFlag) (norm_frameVector_le_one hOrthonormalFlag) (frameVectorReduction hR hOrthonormalFlag) (coe_frameVectorReduction_eq_reduction hR hOrthonormalFlag) _
      (fun I => ⟨by rw [MvPolynomial.coeff_map]; exact hQ'K i I,
        by rw [MvPolynomial.coeff_map]; exact Desingularization.NilpotentDerivations.Reduction.norm_coe_unitBall_le_one _⟩) (Q' i) (Q i) rfl (hQ'r i), hQ i]

lemma norm_evalAmbient_le_one (W : MvPolynomial (Fin M) P) (hW : ∀ I, W.coeff I ∈ T.K' ∧ ‖W.coeff I‖ ≤ 1) :
    ‖(evalAmbient W (fun I => (hW I).1) (frameVectorAmbient hOrthonormalFlag) : P)‖ ≤ 1 := by
  rw [coe_evalAmbient]
  exact norm_eval_le_of_norm_coeff_le (fun a => norm_frameVector_le_one hOrthonormalFlag a) W zero_le_one fun I => (hW I).2

omit hR in
lemma evalAmbient_mem_generatedSubring (W : MvPolynomial (Fin M) P) (hW : ∀ I, W.coeff I ∈ T.K') :
    (evalAmbient W hW (frameVectorAmbient hOrthonormalFlag) : P) ∈ generatedSubring T.toUltrametricSetting := by
  rw [coe_evalAmbient]
  exact eval_mem_generatedSubring W hW _ fun a => frameVector_mem_generatedSubring hOrthonormalFlag a

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ}
variable {T : SettingWithHull p η n n' j m} {M : ℕ} {h : Fin M → K} {A : Matrix (Fin M) (Fin M) P}
variable (hR : RestrictTaylorProperties T) (hOrthonormalFlag : IsOrthonormalFlagBasis T.toUltrametricSetting h A)
include hR

lemma exists_lift_of_mem_reductionSubalgebra (G : MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) (hG : G ∈ reductionSubalgebra hR) :
    ∃ z : T.KK, (z : P) ∈ generatedSubring T.toUltrametricSetting ∧ ‖(z : P)‖ ≤ 1 ∧
      Desingularization.NilpotentDerivations.Reduction.reduction (T.restrictTaylor z) = (G : MvPowerSeries (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) := by
  obtain ⟨y, hyA, hy1, hyr⟩ := hG
  obtain ⟨z, hzS, hz⟩ := exists_mem_generatedSubring_norm_sub_lt hyA one_pos
  have hzK : z ∈ T.KK := hR.sub z (mem_adjoinRangeClosure_of_mem_generatedSubring hzS)
  have hz1 : ‖z‖ ≤ 1 := by
    have e : z = (y : P) + (z - y) := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hy1 ?_)
    rw [norm_sub_rev]; exact hz.le
  refine ⟨⟨z, hzK⟩, hzS, hz1, ?_⟩
  rw [hyr]
  exact reduction_restrictTaylor_eq_of_norm_sub_lt_one hR hz1 hy1 (by rw [norm_sub_rev]; exact hz)

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ}
variable {T : SettingWithHull p η n n' j m}

lemma charP_of_charP_baseField [CharP k p] : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p

lemma charP_residueField [hp : Fact p.Prime] [CharP P p] : CharP (Desingularization.NilpotentDerivations.Reduction.residueField P) p := by
  rw [CharP.charP_iff_prime_eq_zero hp.out]
  have : ((p : Desingularization.NilpotentDerivations.Reduction.unitBall P) : P) = 0 := by push_cast; exact CharP.cast_eq_zero P p
  have h0 : (p : Desingularization.NilpotentDerivations.Reduction.unitBall P) = 0 := Subtype.ext this
  rw [← map_natCast (IsLocalRing.residue (Desingularization.NilpotentDerivations.Reduction.unitBall P)), h0, map_zero]

lemma isFFinite_residueSubfield [hp : Fact p.Prime] [CharP P p] : IsFFinite p (residueSubfield T.K') := by
  classical
  have hopb := T.opb
  let e := Fintype.equivFin (Fin j → Fin p)
  have hmono : ∀ I : Fin j → Fin p, ‖∏ i, ((T.u i : T.K') : P) ^ (I i : ℕ)‖ ≤ 1 := fun I => by
    rw [norm_prod]
    exact Finset.prod_le_one (fun _ _ => norm_nonneg _) fun i _ => by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) ((hopb.2 (fun _ => 0) I).2 i)
  have hmK : ∀ I : Fin j → Fin p, ∏ i, ((T.u i : T.K') : P) ^ (I i : ℕ) ∈ T.K' := fun I =>
    Subfield.prod_mem _ fun i _ => Subfield.pow_mem _ (T.u i).2 _
  let b : Fin (Fintype.card (Fin j → Fin p)) → residueSubfield T.K' := fun i =>
    ⟨IsLocalRing.residue (Desingularization.NilpotentDerivations.Reduction.unitBall P) ⟨_, Desingularization.NilpotentDerivations.Reduction.mem_unitBall.2 (hmono (e.symm i))⟩, residue_mem_residueSubfield _ (hmK _)⟩
  refine ⟨_, b, fun x => ?_⟩
  obtain ⟨a, haK, hax⟩ := mem_residueSubfield.1 x.2
  obtain ⟨c, hc⟩ := hopb.1 ⟨a, haK⟩
  have hc1 : ∀ I, ‖((c I : T.K') : P)‖ ≤ 1 := fun I => by
    have h1 := (hopb.2 c I).1
    rw [← hc] at h1
    have h2 : ‖((c I : T.K') : P)‖ ^ p ≤ 1 := h1.trans (Desingularization.NilpotentDerivations.Reduction.norm_coe_unitBall_le_one a)
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) hp.out.ne_zero).1 h2
  refine ⟨fun i => ⟨IsLocalRing.residue (Desingularization.NilpotentDerivations.Reduction.unitBall P) ⟨_, Desingularization.NilpotentDerivations.Reduction.mem_unitBall.2 (hc1 (e.symm i))⟩,
    residue_mem_residueSubfield _ (c (e.symm i)).2⟩, ?_⟩
  apply Subtype.ext
  have ha : a = ∑ I, (⟨_, Desingularization.NilpotentDerivations.Reduction.mem_unitBall.2 (hmono I)⟩ : Desingularization.NilpotentDerivations.Reduction.unitBall P) * (⟨_, Desingularization.NilpotentDerivations.Reduction.mem_unitBall.2 (hc1 I)⟩ : Desingularization.NilpotentDerivations.Reduction.unitBall P) ^ p := by
    apply Subtype.ext
    have := congrArg (fun t : T.K' => (t : P)) hc
    simp only at this
    rw [this]
    push_cast
    rfl
  rw [← hax, ha, map_sum]
  push_cast
  rw [← e.symm.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow]

end

end Desingularization.LogResolution.DeckTransformations.AdjoinRangeClosure

end ReductionSubalgebraIndependence
