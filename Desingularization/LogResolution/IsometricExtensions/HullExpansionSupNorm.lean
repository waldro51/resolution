module

public import Desingularization.LogResolution.IsometricExtensions.PartialDerivativeCombination

@[expose] public section

section HullExpansion

section RestrictedJacobianInverse

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.TranslationComposition

section
variable {m : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] {k L : Type u} [Field k]
  [Field L] [Algebra k L] [Algebra k P]

lemma isRestricted_det (M : Matrix (Fin m) (Fin m) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P)) (h : ∀ i j, Desingularization.NonarchimedeanAnalysis.IsRestricted (M i j)) :
    Desingularization.NonarchimedeanAnalysis.IsRestricted M.det := by
  show M.det ∈ tateAlgebra (Fin m) P
  rw [Matrix.det_apply]
  refine Subalgebra.sum_mem _ fun s _ => ?_
  rw [Units.smul_def]
  exact zsmul_mem (Subalgebra.prod_mem _ fun i _ => h _ _) _

lemma isRestricted_finsupp_sum_smul (c : L →₀ P) (g : L → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) (hg : ∀ h, Desingularization.NonarchimedeanAnalysis.IsRestricted (g h)) :
    Desingularization.NonarchimedeanAnalysis.IsRestricted (c.sum fun h t => t • g h) := by
  show _ ∈ tateAlgebra (Fin m) P
  exact Subalgebra.sum_mem _ fun h _ => Subalgebra.smul_mem _ (hg h) _

theorem isRestricted_jacobian_and_exists_inverse (ex : L →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) (y : Fin m → L) (hr : ∀ h, Desingularization.NonarchimedeanAnalysis.IsRestricted (ex h))
    (hg : ∀ h, PderivCombinationOf ex y h) (hX : ∀ l, (X l : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) ∈ Submodule.span P (Set.range ex)) :
    Desingularization.NonarchimedeanAnalysis.IsRestricted (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian fun a => ex (y a)) ∧
      ∃ φ, Desingularization.NonarchimedeanAnalysis.IsRestricted φ ∧ Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (fun a => ex (y a)) * φ = 1 := by
  classical
  choose e he using hg
  choose c hc using fun l => Finsupp.mem_span_range_iff_exists_finsupp.1 (hX l)
  let M : Matrix (Fin m) (Fin m) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) :=
    Matrix.of fun l a => (c l).sum fun h t => t • ex (e h a)
  let J : Matrix (Fin m) (Fin m) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) := Matrix.of fun a j => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv j (ex (y a))
  have hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (fun a => ex (y a)) = J.det := rfl
  have key : ∀ l j, (M * J) l j = ∑ h ∈ (c l).support, c l h • MvPowerSeries.pderiv (R := P) j (ex h) := by
    intro l j
    rw [Matrix.mul_apply]
    simp only [M, J, Matrix.of_apply, Finsupp.sum, Finset.sum_mul, smul_mul_assoc, formalPartialDeriv_eq_pderiv]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [he h j, Finset.smul_sum]
  have hMJ : M * J = 1 := by
    ext l j
    rw [key, Matrix.one_apply]
    have := congrArg (MvPowerSeries.pderiv (R := P) j) (hc l)
    rw [Finsupp.sum, map_sum] at this
    try simp only [Derivation.map_smul, map_smul] at this
    rw [this, MvPowerSeries.pderiv_X, Pi.single_apply]
  have hdet : M.det * J.det = 1 := by rw [← Matrix.det_mul, hMJ, Matrix.det_one]
  refine ⟨?_, M.det, ?_, by rw [hJ, mul_comm, hdet]⟩
  · rw [hJ]; exact isRestricted_det J fun a j => isRestricted_formalPartialDeriv j (hr _)
  · exact isRestricted_det M fun l a => isRestricted_finsupp_sum_smul _ _ fun h => hr _

end

end Desingularization.LogResolution.FiberSystems.TranslationComposition

end RestrictedJacobianInverse

section HullExpansion

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.TranslationComposition

section
variable {k : Type u} [Field k] {L P : Type u} [Field L] [Algebra k L] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {m : ℕ} {B : IntermediateField k L} {y : Fin m → L}
  {η : L →ₐ[k] P} {Ψ : L →ₐ[k] MvPowerSeries (Fin m) P}

lemma constantCoeff_subst_of_constantCoeff_eq_zero {σ' : Type} {R : Type u} [CommRing R]
    {a : Fin m → MvPowerSeries σ' R} (h0 : ∀ l, constantCoeff (a l) = 0) (f : MvPowerSeries (Fin m) R) :
    constantCoeff (subst a f) = constantCoeff f := by
  have hs := hasSubst_of_constantCoeff_zero h0
  have e : f = C (constantCoeff f) + (f - C (constantCoeff f)) := by ring
  rw [e, subst_add hs, subst_C, map_add, constantCoeff_subst_eq_zero hs h0 (by simp)]
  simp

lemma norm_coeff_map_of_isIsometric {Q : Type u} [NormedField Q] {i : P →+* Q} (hi : IsIsometric i) {σ : Type}
    (f : MvPowerSeries σ P) (I : σ →₀ ℕ) : ‖coeff I (map i f)‖ = ‖coeff I f‖ := by
  rw [coeff_map, hi]

lemma exists_subst_inverse_coords (H : Hull η Ψ) : ∃ τ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P, (∀ l, constantCoeff (τ l) = 0) ∧
    (∀ l, CoeffNormLeOne (τ l)) ∧ ∀ f, subst τ (subst H.hv f) = f := by
  obtain ⟨τ, h0, hI, hs⟩ := exists_subst_eq_X_of_norm_jacobianAtOrigin_eq_one H.zero H.le H.jac
  exact ⟨τ, h0, hI, subst_subst_eq_self_of_subst_eq_X H.zero h0 hs⟩

lemma isContractingPolydisc_expansion (H : Hull η Ψ) (hF : IsFiberSystem B y η Ψ) : IsContractingPolydisc B η H.ex where
  const h := by rw [← hF.ctr.const h, ← H.eq h, constantCoeff_subst_of_constantCoeff_eq_zero H.zero]
  contr h I := by
    have hc : constantCoeff (H.ex h) = η h := by
      rw [← hF.ctr.const h, ← H.eq h, constantCoeff_subst_of_constantCoeff_eq_zero H.zero]
    by_cases h0 : h = 0
    · subst h0; simp
    by_cases hI : I = 0
    · subst hI; rw [coeff_zero_eq_constantCoeff_apply, hc]
    · exact (H.cls h h0 I hI).le
  cst b hb := by
    obtain ⟨τ, -, -, hinv⟩ := exists_subst_inverse_coords H
    rw [← hinv (H.ex b), H.eq b, hF.ctr.cst b hb, subst_C]

theorem isFiberSystem_expansion (H : Hull η Ψ) (hF : IsFiberSystem B y η Ψ) : IsFiberSystem B y η H.ex where
  ctr := isContractingPolydisc_expansion H hF
  et := by
    have := jacobianAtOrigin_subst H.zero (fun a => H.ex (y a))
    simp only [H.eq] at this
    intro h0
    rw [h0, zero_mul] at this
    exact hF.et this
  univ := by
    intro Q _ _ _ i hi σ' _ Ψ' hc
    obtain ⟨τ0, hτ0, hΨ'⟩ := hF.univ Q i hi σ' Ψ' hc
    have hm0 : ∀ l, constantCoeff (map (i : P →+* Q) (H.hv l)) = 0 := fun l => by
      rw [constantCoeff_map, H.zero, map_zero]
    refine ⟨fun l => subst τ0 (map (i : P →+* Q) (H.hv l)), fun l => ⟨?_, ?_⟩, fun h => ?_⟩
    · exact coeffNormLeOne_subst (fun s => (hτ0 s).2) (fun s => (hτ0 s).1)
        (fun I => by rw [norm_coeff_map_of_isIsometric (i := (i : P →+* Q)) hi]; exact H.le l I)
    · rw [constantCoeff_subst_of_constantCoeff_eq_zero (fun s => (hτ0 s).2), hm0]
    · rw [hΨ' h, ← H.eq h, map_subst (hasSubst_of_constantCoeff_zero H.zero),
        subst_comp_subst_apply (hasSubst_of_constantCoeff_zero hm0)
          (hasSubst_of_constantCoeff_zero fun s => (hτ0 s).2)]

lemma subst_coords_sum_smul_expansion (H : Hull η Ψ) {r : ℕ} (c : Fin r → P) (h : Fin r → L) :
    subst H.hv (∑ s, c s • H.ex (h s)) = ∑ s, c s • Ψ (h s) := by
  have hs := hasSubst_of_constantCoeff_zero H.zero
  rw [← substAlgHom_apply hs, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [AlgHom.map_smul_of_tower, substAlgHom_apply, H.eq]

lemma isRestricted_sum_smul_expansion (H : Hull η Ψ) {r : ℕ} (c : Fin r → P) (h : Fin r → L) :
    Desingularization.NonarchimedeanAnalysis.IsRestricted (∑ s, c s • H.ex (h s)) := by
  show _ ∈ tateAlgebra (Fin m) P
  exact Subalgebra.sum_mem _ fun s _ => Subalgebra.smul_mem _ (H.restr _) _

theorem supNorm_sum_smul_eq_supNorm_sum_smul_expansion (H : Hull η Ψ) {r : ℕ} (c : Fin r → P) (h : Fin r → L) :
    Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • Ψ (h s)) = Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • H.ex (h s)) := by
  obtain ⟨τ, h0, hI, hinv⟩ := exists_subst_inverse_coords H
  have hb := IsRestricted.hasBoundedCoeffs (isRestricted_sum_smul_expansion H c h)
  rw [← subst_coords_sum_smul_expansion H c h]
  have h1 := hasBoundedCoeffs_subst_and_supNorm_le H.zero H.le hb
  refine le_antisymm h1.2 ?_
  calc Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • H.ex (h s)) = Desingularization.NonarchimedeanAnalysis.supNorm (subst τ (subst H.hv (∑ s, c s • H.ex (h s)))) := by
        rw [hinv]
    _ ≤ _ := (hasBoundedCoeffs_subst_and_supNorm_le h0 hI h1.1).2

noncomputable def mapCoeffs {Q : Type u} [NormedField Q] [Algebra k Q] (i : P →ₐ[k] Q) {σ : Type}
    (ex : L →ₐ[k] MvPowerSeries σ P) : L →ₐ[k] MvPowerSeries σ Q :=
  { (MvPowerSeries.map (i : P →+* Q)).comp ex.toRingHom with
    commutes' := fun c => by
      simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
        MonoidHom.coe_coe, RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, AlgHom.commutes, MvPowerSeries.algebraMap_apply, map_C] }

lemma mapCoeffs_apply {Q : Type u} [NormedField Q] [Algebra k Q] (i : P →ₐ[k] Q) {σ : Type}
    (ex : L →ₐ[k] MvPowerSeries σ P) (h : L) : mapCoeffs i ex h = map (i : P →+* Q) (ex h) := rfl

lemma map_smul {Q : Type u} [NormedField Q] (i : P →+* Q) {σ : Type} (a : P)
    (f : MvPowerSeries σ P) : map i (a • f) = i a • map i f := by
  ext I; simp [coeff_smul]

theorem exists_hull_map_of_isIsometric (H : Hull η Ψ) (Q : Type u) [NormedField Q] [IsUltrametricDist Q] [Algebra k Q]
    (i : P →ₐ[k] Q) (hi : IsIsometric i) (Ψ' : L →ₐ[k] MvPowerSeries (Fin m) Q)
    (hΨ' : ∀ h, Ψ' h = map (i : P →+* Q) (Ψ h)) :
    ∃ H' : Hull (i.comp η) Ψ', (∀ l, H'.hv l = map (i : P →+* Q) (H.hv l)) ∧
      ∀ h, H'.ex h = map (i : P →+* Q) (H.ex h) := by
  have hi' : IsIsometric (i : P →+* Q) := hi
  refine ⟨{ hv := fun l => map (i : P →+* Q) (H.hv l)
            mem := fun l => ?_
            zero := fun l => by rw [constantCoeff_map, H.zero, map_zero]
            le := fun l I => by rw [norm_coeff_map_of_isIsometric hi']; exact H.le l I
            jac := by rw [jacobianAtOrigin_map, hi', H.jac]
            ex := mapCoeffs i H.ex
            restr := fun h ε hε => by
              simpa only [mapCoeffs_apply, norm_coeff_map_of_isIsometric hi'] using H.restr h ε hε
            eq := fun h => by
              rw [mapCoeffs_apply, hΨ', ← H.eq h, map_subst (hasSubst_of_constantCoeff_zero H.zero)]
            cls := fun h h0 I hI => by
              rw [mapCoeffs_apply, norm_coeff_map_of_isIsometric hi', AlgHom.comp_apply, hi]
              exact H.cls h h0 I hI }, fun l => rfl, fun h => rfl⟩
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (H.mem l)
  rw [← hc, Finsupp.sum, map_sum]
  refine Submodule.sum_mem _ fun h _ => ?_
  rw [map_smul, ← hΨ']
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨h, rfl⟩)

end

end Desingularization.LogResolution.FiberSystems.TranslationComposition

end HullExpansion

end HullExpansion

section PartialDerivativeCombinationPBasis

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.FiberSystems.PderivCombinationRelativePBasis
open Desingularization.LogResolution.FiberSystems.TranslationComposition

theorem pderivCombinationOf_of_isRelativePBasis {k L P : Type u} [Field k] [Field L] [Algebra k L] [Field P] [Algebra k P] {m n : ℕ}
    (p : ℕ) [Fact p.Prime] [CharP k p] {ex : L →ₐ[k] MvPowerSeries (Fin m) P} {y : Fin n → L}
    (B : IntermediateField k L) (hR : Desingularization.LogResolution.FiberSystems.IsRelativePBasis B y)
    (hB : ∀ b ∈ B, ∀ j, MvPowerSeries.pderiv (R := P) j (ex b) = 0) (h : L) : PderivCombinationOf ex y h := by
  classical
  obtain ⟨l, tb, hBeq, hpb⟩ := hR
  haveI : CharP L p := charP_of_injective_algebraMap (algebraMap k L).injective p
  haveI : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have hq : ringExpChar L = p := ringExpChar.eq L p
  obtain ⟨a, ha, -⟩ := hpb h
  have hzero : PderivCombinationOf ex y (0 : L) := pderivCombinationOf_of_pderiv_eq_zero fun j => by simp
  have hone : PderivCombinationOf ex y (1 : L) := pderivCombinationOf_of_pderiv_eq_zero fun j => by simp
  have hτ : ∀ i, PderivCombinationOf ex y (Sum.elim tb y i) := by
    rintro (i | i)
    · refine pderivCombinationOf_of_pderiv_eq_zero fun j => hB _ ?_ j
      rw [hBeq]; exact IntermediateField.subset_adjoin k _ ⟨i, rfl⟩
    · exact pderivCombinationOf_generator i
  have hpow : ∀ {g : L} (e : ℕ), PderivCombinationOf ex y g → PderivCombinationOf ex y (g ^ e) := by
    intro g e hg
    induction e with
    | zero => simpa using hone
    | succ e ih => rw [pow_succ]; exact pderivCombinationOf_mul ih hg
  have hfrob : ∀ g : L, PderivCombinationOf ex y (g ^ ringExpChar L) := by
    intro g
    refine pderivCombinationOf_of_pderiv_eq_zero fun j => ?_
    rw [hq, map_pow, Derivation.leibniz_pow, ← Nat.cast_smul_eq_nsmul P, CharP.cast_eq_zero, zero_smul]
  have hsum : ∀ {α : Type} (s : Finset α) (f : α → L), (∀ x ∈ s, PderivCombinationOf ex y (f x)) →
      PderivCombinationOf ex y (∑ x ∈ s, f x) := by
    intro α s f hf
    induction s using Finset.induction_on with
    | empty => simpa using hzero
    | insert x s hx ih =>
      rw [Finset.sum_insert hx]
      exact pderivCombinationOf_add (hf x (Finset.mem_insert_self x s)) (ih fun z hz => hf z (Finset.mem_insert_of_mem hz))
  have hprod : ∀ {α : Type} (s : Finset α) (f : α → L), (∀ x ∈ s, PderivCombinationOf ex y (f x)) →
      PderivCombinationOf ex y (∏ x ∈ s, f x) := by
    intro α s f hf
    induction s using Finset.induction_on with
    | empty => simpa using hone
    | insert x s hx ih =>
      rw [Finset.prod_insert hx]
      exact pderivCombinationOf_mul (hf x (Finset.mem_insert_self x s)) (ih fun z hz => hf z (Finset.mem_insert_of_mem hz))
  rw [ha]
  exact hsum _ _ fun I _ => pderivCombinationOf_mul (hprod _ _ fun i _ => hpow _ (hτ i)) (hfrob _)

end Desingularization.LogResolution.FiberSystems.PderivCombinationRelativePBasis

end PartialDerivativeCombinationPBasis

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.TranslationComposition

section
variable {k : Type u} [Field k] {L P : Type u} [Field L] [Algebra k L] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {m : ℕ} {B : IntermediateField k L} {y : Fin m → L}
  {η : L →ₐ[k] P} {Ψ : L →ₐ[k] MvPowerSeries (Fin m) P}

lemma supNorm_map_of_isIsometric {Q : Type u} [NormedField Q] {i : P →+* Q} (hi : IsIsometric i) {σ : Type}
    (f : MvPowerSeries σ P) : Desingularization.NonarchimedeanAnalysis.supNorm (map i f) = Desingularization.NonarchimedeanAnalysis.supNorm f := by
  unfold Desingularization.NonarchimedeanAnalysis.supNorm
  congr 1
  ext I
  exact norm_coeff_map_of_isIsometric hi f I

lemma isIsometric_of_trivialOnGraded {g : P ≃ₐ[k] P} (hg : Desingularization.NonarchimedeanAnalysis.TrivialOnGraded g) : IsIsometric g := fun x => by
  by_cases hx : x = 0
  · simp [hx]
  · exact norm_eq_of_sub_lt (hg x hx)

lemma hasBoundedCoeffs_sum_smul {σ : Type} {r : ℕ} (c : Fin r → P) (f : Fin r → MvPowerSeries σ P)
    (hf : ∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f s)) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ s, c s • f s) :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun s _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ (hf s)

lemma map_coe_algHomId {σ : Type} (f : MvPowerSeries σ P) :
    map ((AlgHom.id k P : P →ₐ[k] P) : P →+* P) f = f := by
  ext I
  simp

lemma supNorm_sum_smul_le_of_isContractingPolydisc {η' : L →ₐ[k] P} {Ψ₁ Ψ₂ : L →ₐ[k] MvPowerSeries (Fin m) P}
    (h₁ : IsFiberSystem B y η' Ψ₁) (h₂ : IsContractingPolydisc B η' Ψ₂) {r : ℕ} (c : Fin r → P) (h : Fin r → L) :
    Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • Ψ₂ (h s)) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • Ψ₁ (h s)) := by
  have hc : IsContractingPolydisc B ((AlgHom.id k P).comp η') Ψ₂ := by
    rw [AlgHom.id_comp]
    exact h₂
  obtain ⟨τ, hτ, hΨ⟩ := h₁.univ P (AlgHom.id k P) (fun x => rfl) (Fin m) Ψ₂ hc
  have hs := hasSubst_of_constantCoeff_zero fun s => (hτ s).2
  have e : ∑ s, c s • Ψ₂ (h s) = subst τ (∑ s, c s • Ψ₁ (h s)) := by
    rw [← substAlgHom_apply hs, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [AlgHom.map_smul_of_tower, substAlgHom_apply, hΨ, map_coe_algHomId]
  rw [e]
  exact (hasBoundedCoeffs_subst_and_supNorm_le (fun s => (hτ s).2) (fun s => (hτ s).1)
    (hasBoundedCoeffs_sum_smul c _ fun s => ⟨_, h₁.ctr.contr (h s)⟩)).2

lemma supNorm_sum_smul_eq_of_isFiberSystem {η' : L →ₐ[k] P} {Ψ₁ Ψ₂ : L →ₐ[k] MvPowerSeries (Fin m) P}
    (h₁ : IsFiberSystem B y η' Ψ₁) (h₂ : IsFiberSystem B y η' Ψ₂) {r : ℕ} (c : Fin r → P) (h : Fin r → L) :
    Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • Ψ₁ (h s)) = Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • Ψ₂ (h s)) :=
  le_antisymm (supNorm_sum_smul_le_of_isContractingPolydisc h₂ h₁.ctr c h) (supNorm_sum_smul_le_of_isContractingPolydisc h₁ h₂.ctr c h)

variable [CompleteSpace P]

lemma evalTsum_det {n : ℕ} {b : Fin m → P} (hb : ∀ l, ‖b l‖ ≤ 1)
    (M : Matrix (Fin n) (Fin n) (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P)) (hM : ∀ i j, Desingularization.NonarchimedeanAnalysis.IsRestricted (M i j)) :
    Desingularization.NonarchimedeanAnalysis.evalTsum b M.det = (Matrix.of fun i j => Desingularization.NonarchimedeanAnalysis.evalTsum b (M i j)).det := by
  let Mr : Matrix (Fin n) (Fin n) (tateAlgebra (Fin m) P) := Matrix.of fun i j => ⟨M i j, hM i j⟩
  have h1 : M.det = ((tateAlgebra (Fin m) P).val : tateAlgebra (Fin m) P →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) Mr.det := by
    rw [RingHom.map_det]
    rfl
  have h2 : Desingularization.NonarchimedeanAnalysis.evalTsum b M.det = evalTateRingHom b hb Mr.det := by
    rw [h1]
    rfl
  rw [h2, RingHom.map_det]
  rfl

lemma pderivCombinationOf_expansion (p : ℕ) [Fact p.Prime] [CharP k p] (H : Hull η Ψ) (hF : IsFiberSystem B y η Ψ) (hR : IsRelativePBasis B y) (h : L) :
    PderivCombinationOf H.ex y h :=
  Desingularization.LogResolution.FiberSystems.PderivCombinationRelativePBasis.pderivCombinationOf_of_isRelativePBasis (k := k) (P := P) (ex := H.ex) p B hR
    (fun b hb j => by rw [(isContractingPolydisc_expansion H hF).cst b hb, MvPowerSeries.pderiv_C]) h

lemma X_mem_span_range_expansion (H : Hull η Ψ) (l : Fin m) :
    (X l : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) ∈ Submodule.span P (Set.range H.ex) := by
  obtain ⟨τ, h0, -, hinv⟩ := exists_subst_inverse_coords H
  have hs := hasSubst_of_constantCoeff_zero h0
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (H.mem l)
  have e : (X l : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) = subst τ (H.hv l) := by
    rw [← subst_X (R := P) (S := P) (hasSubst_of_constantCoeff_zero H.zero) l, hinv]
  rw [e, ← hc, Finsupp.sum, ← substAlgHom_apply hs, map_sum]
  refine Submodule.sum_mem _ fun h _ => ?_
  rw [AlgHom.map_smul_of_tower, substAlgHom_apply, ← H.eq h, hinv]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨h, rfl⟩)

theorem norm_jacobianAtOrigin_translateAlgHom (p : ℕ) [Fact p.Prime] [CharP k p] (H : Hull η Ψ) (hF : IsFiberSystem B y η Ψ) (hR : IsRelativePBasis B y) {b : Fin m → P}
    (hb : ∀ l, ‖b l‖ ≤ 1) :
    ‖jacobianAtOrigin (fun a => translateAlgHom H.ex H.restr b hb (y a))‖ = ‖jacobianAtOrigin (fun a => Ψ (y a))‖ := by
  obtain ⟨hψ, φ, hφ, h1⟩ := isRestricted_jacobian_and_exists_inverse H.ex y H.restr (pderivCombinationOf_expansion p H hF hR) (X_mem_span_range_expansion H)
  have e1 : jacobianAtOrigin (fun a => translateAlgHom H.ex H.restr b hb (y a)) = Desingularization.NonarchimedeanAnalysis.evalTsum b (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian fun a => H.ex (y a)) := by
    unfold Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian jacobianAtOrigin
    rw [evalTsum_det hb (Matrix.of fun a j => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv j (H.ex (y a))) (fun a j => isRestricted_formalPartialDeriv j (H.restr _))]
    congr 1
    ext a j
    simp only [Matrix.of_apply, translateAlgHom_apply]
    exact coeff_single_one_comp_translate hb (H.restr _) j
  have e2 : jacobianAtOrigin (fun a => Ψ (y a)) = jacobianAtOrigin (fun a => H.ex (y a)) * jacobianAtOrigin H.hv := by
    rw [← jacobianAtOrigin_subst H.zero]
    simp only [H.eq]
  rw [e1, e2, norm_mul, H.jac, mul_one, norm_evalTsum_eq_norm_constantCoeff_of_mul_eq_one hψ hφ h1 hb, constantCoeff_jacobian]

lemma exists_lt_forall_norm_coeff_le {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (hf : Desingularization.NonarchimedeanAnalysis.IsRestricted f) {c : ℝ} (hc : 0 < c)
    (h : ∀ I, I ≠ 0 → ‖coeff I f‖ < c) : ∃ c' < c, 0 ≤ c' ∧ ∀ I, I ≠ 0 → ‖coeff I f‖ ≤ c' := by
  classical
  set S := (hf (c / 2) (half_pos hc)).toFinset.filter (· ≠ 0) with hS
  have memS : ∀ I, I ≠ 0 → c / 2 ≤ ‖coeff I f‖ → I ∈ S := fun I hI h2 =>
    Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2 h2, hI⟩
  by_cases hne : S.Nonempty
  · refine ⟨max (c / 2) (S.sup' hne fun I => ‖coeff I f‖),
      max_lt (by linarith) ((Finset.sup'_lt_iff hne).2 fun I hI => h I (Finset.mem_filter.1 hI).2),
      le_max_of_le_left (by linarith), fun I hI => ?_⟩
    by_cases hIS : c / 2 ≤ ‖coeff I f‖
    · exact le_max_of_le_right (Finset.le_sup' (fun I => ‖coeff I f‖) (memS I hI hIS))
    · exact le_max_of_le_left (not_le.1 hIS).le
  · refine ⟨c / 2, by linarith, by linarith, fun I hI => ?_⟩
    by_contra hIS
    exact hne ⟨I, memS I hI (not_le.1 hIS).le⟩

lemma norm_evalTsum_expansion_sub_lt (H : Hull η Ψ) (hF : IsFiberSystem B y η Ψ) {b : Fin m → P} (hb : ∀ l, ‖b l‖ ≤ 1)
    {h : L} (h0 : h ≠ 0) : ‖Desingularization.NonarchimedeanAnalysis.evalTsum b (H.ex h) - η h‖ < ‖η h‖ := by
  classical
  have hη : 0 < ‖η h‖ := norm_pos_iff.2 ((map_ne_zero η).2 h0)
  obtain ⟨c', hc', hc0, hle⟩ := exists_lt_forall_norm_coeff_le (H.restr h) hη (H.cls h h0)
  have hc : constantCoeff (H.ex h) = η h := (isContractingPolydisc_expansion H hF).const h
  have h0' : coeff 0 (H.ex h) * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval b 0 = constantCoeff (H.ex h) := by simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval_zero]
  have e : Desingularization.NonarchimedeanAnalysis.evalTsum b (H.ex h) - η h =
      ∑' I, (if I = 0 then 0 else coeff I (H.ex h) * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval b I) := by
    rw [← hc, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, (summable_coeff_mul_monomialEval hb (H.restr h)).tsum_eq_add_tsum_ite 0, h0',
      add_sub_cancel_left]
  rw [e]
  refine lt_of_le_of_lt (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le hc0 fun I => ?_) hc'
  split_ifs with hI
  · simp [hc0]
  · rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_monomialEval_le_one hb I)).trans (hle I hI)

end

end Desingularization.LogResolution.FiberSystems.TranslationComposition
