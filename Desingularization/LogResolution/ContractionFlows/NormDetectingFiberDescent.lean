module

public import Desingularization.LogResolution.ContractionFlows.FiberSystemOfTangentModel

@[expose] public section

section IntegralSpanCoeffBound

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.FiberSystem

lemma aeval_algHom_apply {σ : Type*} {R A B : Type*} [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R B] (φ : A →ₐ[R] B) (x : σ → A) (G : MvPolynomial σ R) :
    MvPolynomial.aeval (fun i => φ (x i)) G = φ (MvPolynomial.aeval x G) :=
  (AlgHom.congr_fun (MvPolynomial.comp_aeval x φ) G).symm

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P]

theorem isStrictContraction_of_isCoeffwiseInjectiveSubst (η : K →ₐ[k] P) (M : IntermediateField k K) {m : ℕ} (Ψ₀ : M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P)
    (Ψ : K →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) (c : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) (hc : IsCoeffwiseInjectiveSubst c)
    (hΨc : ∀ h, Ψ (M.val h) = subst c (Ψ₀ h))
    (hcontr : ∀ (h : M) I, ‖coeff I (Ψ₀ h)‖ ≤ ‖η h‖) (hconst : ∀ h : K, constantCoeff (Ψ h) = η h)
    (hcc : ∀ h : K, h ≠ 0 → ∀ I, I ≠ 0 → ‖coeff I (Ψ h)‖ < ‖η h‖) : DeckTransformations.IsStrictContraction η Ψ₀ := by
  intro h hh I hI
  have hs : HasSubst c := hasSubst_of_constantCoeff_zero fun l => (hc.1 l).2
  have hbd : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Ψ₀ h - C (η h)) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub ⟨_, hcontr h⟩ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _)
  obtain ⟨I', hI'⟩ := hc.2 _ hbd I
  have hK : (h : K) ≠ 0 := by simpa using hh
  have hpos : 0 < ‖η h‖ := norm_pos_iff.2 ((map_ne_zero η).2 hK)
  have hsub : subst c (Ψ₀ h - C (η h)) = Ψ (M.val h) - C (η h) := by
    rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C, ← coe_substAlgHom hs, map_sub, AlgHom.commutes, coe_substAlgHom hs,
      ← hΨc]
  rw [hsub, map_sub, map_sub, coeff_C, if_neg hI, sub_zero] at hI'
  by_cases h0' : I' = 0
  · subst h0'
    rw [coeff_C, if_pos rfl, coeff_zero_eq_constantCoeff_apply, hconst] at hI'
    rw [show η (M.val h) = η (h : K) from rfl, sub_self, norm_zero] at hI'
    exact lt_of_le_of_lt hI' hpos
  · rw [coeff_C, if_neg h0', sub_zero] at hI'
    exact lt_of_le_of_lt hI' (hcc _ hK I' h0')

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P]

def IntegralSpanCoeffBound {σ : Type} (S : Set (MvPowerSeries σ P)) (x : σ → MvPowerSeries σ P) : Prop :=
  (∀ l, x l ∈ Submodule.span P S ∧ CoeffNormLeOne (x l)) ∧
    ∀ (G : MvPolynomial σ P) I, ∃ I', ‖G.coeff I‖ ≤ ‖coeff I' (MvPolynomial.aeval x G)‖

theorem integralSpanCoeffBound_rename {σ τ : Type} (e : σ ≃ τ) {S : Set (MvPowerSeries τ P)}
    {y : τ → MvPowerSeries τ P} (hy : IntegralSpanCoeffBound S y) :
    IntegralSpanCoeffBound (rename e.symm '' S) (fun l => rename e.symm (y (e l))) := by
  refine ⟨fun l => ⟨?_, fun I => ?_⟩, fun G I => ?_⟩
  · show _ ∈ Submodule.span P ((rename (R := P) e.symm).toLinearMap '' S)
    rw [Submodule.span_image]
    exact Submodule.mem_map_of_mem (hy.1 (e l)).1
  · rw [coeff_rename_symm]; exact (hy.1 (e l)).2 _
  · obtain ⟨I', hI'⟩ := hy.2 (MvPolynomial.rename e G) (Finsupp.mapDomain e I)
    refine ⟨Finsupp.mapDomain e.symm I', ?_⟩
    rw [MvPolynomial.coeff_rename_mapDomain e e.injective] at hI'
    have : MvPolynomial.aeval (fun l => rename e.symm (y (e l))) G =
        rename e.symm (MvPolynomial.aeval y (MvPolynomial.rename e G)) := by
      rw [MvPolynomial.aeval_rename, ← aeval_algHom_apply]; rfl
    rw [this, coeff_rename_symm, ← Finsupp.mapDomain_comp, Equiv.self_comp_symm,
      Finsupp.mapDomain_id]
    exact hI'

theorem integralSpanCoeffBound_subst {m : ℕ} {S : Set (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P)} {x : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (hx : IntegralSpanCoeffBound S x)
    (c : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) (hc : IsCoeffwiseInjectiveSubst c) : IntegralSpanCoeffBound (subst c '' S) (fun l => subst c (x l)) := by
  have hs : HasSubst c := hasSubst_of_constantCoeff_zero fun l => (hc.1 l).2
  refine ⟨fun l => ⟨?_, ?_⟩, fun G I => ?_⟩
  · rw [← coe_substAlgHom hs]
    show _ ∈ Submodule.span P ((MvPowerSeries.substAlgHom (R := P) hs).toLinearMap '' S)
    rw [Submodule.span_image]
    exact Submodule.mem_map_of_mem (hx.1 l).1
  · exact Desingularization.LogResolution.FiberSystems.VirtualCoordinateFiberSystem.coeffNormLeOne_subst (fun i => Desingularization.LogResolution.FiberSystems.VirtualCoordinateFiberSystem.hasOrderAtLeast_one_iff.2 (hc.1 i).2)
      (fun i => (hc.1 i).1) (hx.1 l).2
  · have : MvPolynomial.aeval (fun l => subst c (x l)) G = subst c (MvPolynomial.aeval x G) := by
      rw [← coe_substAlgHom hs, aeval_algHom_apply]
    rw [this]
    obtain ⟨I', h1⟩ := hx.2 G I
    obtain ⟨I'', h2⟩ := hc.2 _ (hasBoundedCoeffs_aeval (fun l => ⟨1, (hx.1 l).2⟩) G) I'
    exact ⟨I'', h1.trans h2⟩

end

section
variable {k L P : Type u} [Field k] [Field L] [Algebra k L] [NormedField P] [IsUltrametricDist P]
  [Algebra k P]

theorem exists_integral_subst_of_isFiberSystem {m : ℕ} {B : IntermediateField k L} {y y' : Fin m → L} {η : L →ₐ[k] P}
    {Ψ Ψg : L →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (hF : IsFiberSystem B y η Ψ) (hG : IsFiberSystem B y' η Ψg) :
    ∃ τ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P, (∀ l, CoeffNormLeOne (τ l) ∧ constantCoeff (τ l) = 0) ∧
      (∀ h, Ψg h = subst τ (Ψ h)) ∧ ∀ (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) I, ∃ I', ‖coeff I g‖ ≤ ‖coeff I' (subst τ g)‖ := by
  have hctr : ∀ {Ψ₁ : L →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P}, IsFiberSystem B y' η Ψ₁ ∨ IsFiberSystem B y η Ψ₁ →
      IsContractingPolydisc B ((AlgHom.id k P).comp η) Ψ₁ := by
    intro Ψ₁ h
    rw [AlgHom.id_comp]
    rcases h with h | h
    · exact h.ctr
    · exact h.ctr
  obtain ⟨τ, hτ, heq⟩ := hF.univ P (AlgHom.id k P) (fun x => rfl) (Fin m) Ψg (hctr (Or.inl hG))
  obtain ⟨τ', hτ', heq'⟩ := hG.univ P (AlgHom.id k P) (fun x => rfl) (Fin m) Ψ (hctr (Or.inr hF))
  have e1 : ∀ h, Ψg h = subst τ (Ψ h) := fun h => by simpa [map_id] using heq h
  have e2 : ∀ h, Ψ h = subst τ' (Ψg h) := fun h => by simpa [map_id] using heq' h
  have hs : HasSubst τ := hasSubst_of_constantCoeff_zero fun l => (hτ l).2
  have hs' : HasSubst τ' := hasSubst_of_constantCoeff_zero fun l => (hτ' l).2
  set ρ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P := fun s => subst τ' (τ s)
  have hρ0 : ∀ s, constantCoeff (ρ s) = 0 := fun s =>
    constantCoeff_subst_eq_zero hs' (fun l => (hτ' l).2) (hτ s).2
  have hfixΨ : ∀ h, subst ρ (Ψ h) = Ψ h := fun h => by
    rw [← subst_comp_subst_apply hs hs', ← e1, ← e2]
  set E : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P := fun a => Ψ (y a) - C (η (y a))
  have hE0 : ∀ a, constantCoeff (E a) = 0 := fun a => by
    simp [E, hF.ctr.const]
  have hsρ : HasSubst ρ := hasSubst_of_constantCoeff_zero hρ0
  have hfix : ∀ a, subst ρ (E a) = E a := fun a => by
    simp only [E]
    rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C, ← coe_substAlgHom hsρ, map_sub, AlgHom.commutes, coe_substAlgHom hsρ,
      hfixΨ]
  have hdet : (Matrix.of fun a b => coeff (Finsupp.single b 1) (E a)).det ≠ 0 := by
    have h := hF.et
    unfold jacobianAtOrigin at h
    convert h using 3
    ext a b
    simp [E, coeff_C]
  have hρX := eq_X_of_subst_eq_self E hE0 hdet ρ hρ0 hfix
  have hid : ∀ g, subst τ' (subst τ g) = g := fun g => by
    rw [subst_comp_subst_apply hs hs']
    have : ρ = fun s => (X s : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) := funext hρX
    show subst ρ g = g
    rw [this]
    exact congrFun subst_self g
  refine ⟨τ, hτ, e1, fun g I => ?_⟩
  obtain ⟨I', hI'⟩ := exists_norm_coeff_subst_le (fun l => (hτ' l).2) (fun l => (hτ' l).1) (subst τ g) I
  exact ⟨I', by rwa [hid] at hI'⟩

end

end Desingularization.LogResolution.ArtinSchreierFlows.FiberSystem

end IntegralSpanCoeffBound

section FrobeniusIntegralSpanBound

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.FiberSystem

variable {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma aeval_pow_frobenius (p : ℕ) [hp : Fact p.Prime] [CharP P p] [PerfectRing P p] {m : ℕ} (a : ℕ)
    (x : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) (G₁ : MvPolynomial (Fin m) P) :
    haveI : ExpChar P p := ExpChar.prime hp.out
    (MvPolynomial.aeval x (MvPolynomial.map ((iterateFrobeniusEquiv P p a).symm : P →+* P) G₁)) ^ p ^ a =
      MvPolynomial.aeval (fun l => x l ^ p ^ a) G₁ := by
  have : ExpChar P p := ExpChar.prime hp.out
  have : CharP (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) p := charP_of_injective_algebraMap (algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P)).injective p
  have : ExpChar (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) p := ExpChar.prime hp.out
  set Fr := iterateFrobeniusEquiv P p a
  set G₂ := MvPolynomial.map (Fr.symm : P →+* P) G₁
  have hG : MvPolynomial.map (Fr : P →+* P) G₂ = G₁ := by
    ext J
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map]
    exact Fr.apply_symm_apply _
  have hcomp : (iterateFrobenius (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) p a).comp (algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P)) =
      (algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P)).comp (Fr : P →+* P) := by
    ext r : 1
    simp [Fr, iterateFrobenius_def]
  rw [← iterateFrobenius_def (R := Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P), MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left,
    hcomp, ← MvPolynomial.eval₂_map, hG, MvPolynomial.aeval_def]
  rfl

theorem integralSpanCoeffBound_of_pow_eq_subst (p : ℕ) [hp : Fact p.Prime] [CharP P p] [PerfectRing P p] {m : ℕ} (a : ℕ)
    {S₀ : Set (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P)} (hS₀ : ∀ f ∈ S₀, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) (c τ : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) (hc : IsCoeffwiseInjectiveSubst c)
    (hτ : ∀ l, CoeffNormLeOne (τ l) ∧ constantCoeff (τ l) = 0)
    (hτinj : ∀ (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) I, ∃ I', ‖coeff I g‖ ≤ ‖coeff I' (subst τ g)‖)
    {S : Set (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P)} {x x' : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (hx : IntegralSpanCoeffBound S x)
    (hx' : ∀ l, x' l ∈ Submodule.span P S₀) (heq : ∀ l, x l ^ p ^ a = subst τ (subst c (x' l))) :
    IntegralSpanCoeffBound S₀ x' := by
  have : ExpChar P p := ExpChar.prime hp.out
  have hsc : HasSubst c := hasSubst_of_constantCoeff_zero fun l => (hc.1 l).2
  have hsτ : HasSubst τ := hasSubst_of_constantCoeff_zero fun l => (hτ l).2
  refine ⟨fun l => ⟨hx' l, fun I => ?_⟩, fun G₁ J => ?_⟩
  · obtain ⟨I₁, h1⟩ := hc.2 (x' l) (hasBoundedCoeffs_of_mem_span hS₀ (hx' l)) I
    obtain ⟨I₂, h2⟩ := hτinj (subst c (x' l)) I₁
    rw [← heq] at h2
    exact h1.trans (h2.trans (coeffNormLeOne_pow (hx.1 l).2 _ I₂))
  · set Fr := iterateFrobeniusEquiv P p a
    set G₂ := MvPolynomial.map (Fr.symm : P →+* P) G₁
    obtain ⟨I₁, h1⟩ := hx.2 G₂ J
    have hkey := aeval_pow_frobenius p a x G₁
    have hcoef : coeff (p ^ a • I₁) (MvPolynomial.aeval (fun l => x l ^ p ^ a) G₁) =
        coeff I₁ (MvPolynomial.aeval x G₂) ^ p ^ a := by
      rw [← hkey, coeff_pow_char_pow]
    have hG : ‖G₁.coeff J‖ = ‖G₂.coeff J‖ ^ p ^ a := by
      rw [← norm_pow, MvPolynomial.coeff_map]
      congr 1
      have := Fr.apply_symm_apply (G₁.coeff J)
      rw [iterateFrobeniusEquiv_apply, iterateFrobenius_def] at this
      exact this.symm
    have hsub : MvPolynomial.aeval (fun l => x l ^ p ^ a) G₁ =
        subst τ (subst c (MvPolynomial.aeval x' G₁)) := by
      simp only [heq]
      rw [← coe_substAlgHom hsc, ← coe_substAlgHom hsτ, ← aeval_algHom_apply, ← aeval_algHom_apply]
    obtain ⟨I₃, h3⟩ := exists_norm_coeff_subst_le (fun l => (hτ l).2) (fun l => (hτ l).1)
      (subst c (MvPolynomial.aeval x' G₁)) (p ^ a • I₁)
    obtain ⟨I₄, h4⟩ := exists_norm_coeff_subst_le (fun l => (hc.1 l).2) (fun l => (hc.1 l).1)
      (MvPolynomial.aeval x' G₁) I₃
    refine ⟨I₄, ?_⟩
    calc ‖G₁.coeff J‖ = ‖G₂.coeff J‖ ^ p ^ a := hG
      _ ≤ ‖coeff I₁ (MvPolynomial.aeval x G₂)‖ ^ p ^ a :=
          pow_le_pow_left₀ (norm_nonneg _) h1 _
      _ = ‖coeff (p ^ a • I₁) (MvPolynomial.aeval (fun l => x l ^ p ^ a) G₁)‖ := by
          rw [hcoef, norm_pow]
      _ ≤ ‖coeff I₃ (subst c (MvPolynomial.aeval x' G₁))‖ := by rw [hsub]; exact h3
      _ ≤ _ := h4

lemma IntegralSpanCoeffBound.mono {σ : Type} {S S' : Set (MvPowerSeries σ P)} {x : σ → MvPowerSeries σ P}
    (hx : IntegralSpanCoeffBound S x) (hS : S ⊆ S') : IntegralSpanCoeffBound S' x :=
  ⟨fun l => ⟨Submodule.span_mono hS (hx.1 l).1, (hx.1 l).2⟩, hx.2⟩

end Desingularization.LogResolution.ArtinSchreierFlows.FiberSystem

end FrobeniusIntegralSpanBound

section NormDetectingFiberDescent

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.ArtinSchreierFlows.FiberSystem

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows

theorem fiberIsPolydisc_of_contractionHigherCoeffNormLt {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hSep : IntermediateFieldHasRelativePBasis k p) (hVC : VirtualCoordinatesIsFiberSystem k p) (hFiberSysExtInsep : RadicialExtensionFibration k p) (hCC : ContractionHigherCoeffNormLt k p) (hHom : FiberSystemHomogeneous k) :
    DeckTransformations.FiberIsPolydisc k p := by
  intro K P _ _ _ _ _ v G η _ _ hη hSm n t s e' j _ S hfr hsj hP
  have hsep : IsSeparatingBasis k t := by
    haveI : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
    unfold Desingularization.LogResolution.AlgClosedValuedFields.IsSeparatingBasis Desingularization.LogResolution.AlgClosedValuedFields.IsPBasis
    rw [ringExpChar.eq K p]
    exact hfr.sep
  obtain ⟨B, yM, Ψ₀, Ψ, c, hco, hmap, hrelM, hfibM, hfibK, hc, hΨc⟩ :=
    exists_isFiberSystem_of_tangentModelData hSep hVC hFiberSysExtInsep η ⟨n, t, hsep⟩ hP hSm t hsep S
  have hcc : ∀ h : K, h ≠ 0 → ∀ I, I ≠ 0 → ‖coeff I (Ψ h)‖ < ‖η h‖ :=
    hCC K P v n s t (DeckTransformations.baseSubfield k t j) η (Fin (n - j)) Ψ hfr.gr hη
      (fun m => IntermediateField.subset_adjoin k _ ⟨m.1, lt_of_lt_of_le m.2 hsj, rfl⟩) hfibK.ctr
  have hΨ₀ : ∀ h, Ψ₀ h = rename (verticalIndexEquiv n j).symm (restrictToFiber (j := j) (S.Φ h)) := fun h => by
    ext I; rw [hco, coeff_rename_symm]
  have hBle : DeckTransformations.baseSubfield k t j ≤ S.M := by
    rw [← hmap]; rintro _ ⟨x, -, rfl⟩; exact x.2
  have hBmem : ∀ h : S.M, (h : K) ∈ DeckTransformations.baseSubfield k t j ↔ (AlgEquiv.refl : S.M ≃ₐ[k] S.M) h ∈ B := by
    intro h
    rw [← hmap, IntermediateField.mem_map]
    constructor
    · rintro ⟨x, hx, hxh⟩
      have : x = h := Subtype.ext hxh
      rw [← this]; exact hx
    · intro hh; exact ⟨h, hh, rfl⟩
  have e1 : η.comp (S.M.val.comp (AlgEquiv.refl : S.M ≃ₐ[k] S.M).symm.toAlgHom) = η.comp S.M.val :=
    AlgHom.ext fun _ => rfl
  have hP0 := isUniversalPolydisc_of_isFiberSystem hHom η S.M (DeckTransformations.baseSubfield k t j) AlgEquiv.refl B yM Ψ₀ hP hBle hBmem hrelM
    (e1.symm ▸ hfibM)
  have e2 : Ψ₀.comp (AlgEquiv.refl : S.M ≃ₐ[k] S.M).toAlgHom = Ψ₀ := AlgHom.ext fun _ => rfl
  rw [e2] at hP0
  have e3 : η.comp ((⊤ : IntermediateField k K).val.comp
      (IntermediateField.topEquiv (F := k) (E := K)).symm.toAlgHom) = η :=
    AlgHom.ext fun x => by simp
  have hBtop : ∀ h : (⊤ : IntermediateField k K), (h : K) ∈ DeckTransformations.baseSubfield k t j ↔
      IntermediateField.topEquiv h ∈ DeckTransformations.baseSubfield k t j := fun _ => Iff.rfl
  have hPt := isUniversalPolydisc_of_isFiberSystem hHom η ⊤ (DeckTransformations.baseSubfield k t j) IntermediateField.topEquiv (DeckTransformations.baseSubfield k t j) _ Ψ hP
    le_top hBtop (isRelativePBasis_baseSubfield_of_isSeparatingBasis t hsep j) (e3.symm ▸ hfibK)
  refine ⟨verticalIndexEquiv n j, Ψ₀, Ψ.comp (IntermediateField.topEquiv (F := k) (E := K)).toAlgHom, hco, hP0 hSm,
    hPt hSm, isStrictContraction_of_isCoeffwiseInjectiveSubst η S.M Ψ₀ Ψ c hc.1 hΨc (fun h I => hfibM.ctr.contr h I) hfibK.ctr.const hcc,
    fun h hh I hI => ?_, fun hJ => ?_⟩
  · have h2 : ((Ψ.comp (IntermediateField.topEquiv (F := k) (E := K)).toAlgHom) h) = Ψ (h : K) :=
      rfl
    rw [h2]
    exact hcc _ (by simpa using hh) I hI
  · obtain ⟨yS, hyS⟩ := hJ
    have hd : IntegralSpanCoeffBound (Set.range fun h : S.M => restrictToFiber (j := j) (S.Φ h)) yS := hyS
    have hd0 := (integralSpanCoeffBound_rename (verticalIndexEquiv n j) hd).mono (S' := Set.range Ψ₀) (by
      rintro _ ⟨_, ⟨h, rfl⟩, rfl⟩; exact ⟨h, hΨ₀ h⟩)
    refine ⟨⟨_, hd0⟩, ⟨_, (integralSpanCoeffBound_subst hd0 c hc.1).mono ?_⟩⟩
    rintro _ ⟨_, ⟨h, rfl⟩, rfl⟩
    refine ⟨IntermediateField.topEquiv.symm (S.M.val h), ?_⟩
    simpa using hΨc h

theorem hasNormDetectingFibersDescent_of_radicialExtensionFibration {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [hp : Fact p.Prime] [CharP k p]
    (hSep : IntermediateFieldHasRelativePBasis k p) (hVC : VirtualCoordinatesIsFiberSystem k p) (hFiberSysExtInsep : RadicialExtensionFibration k p) : NormDetectingFibersDescent k p := by
  intro K P _ _ _ _ _ v G η _ _ _ hSm n t j _ S y Ψg hP ht _ hfib hJ
  obtain ⟨B, yM, Ψ₀, Ψ, c, hco, hmap, hrelM, hfibM, hfibK, hc, hΨc⟩ :=
    exists_isFiberSystem_of_tangentModelData hSep hVC hFiberSysExtInsep η ⟨n, t, ht⟩ hP hSm t ht S
  obtain ⟨x, hx⟩ := hJ
  have hxd : IntegralSpanCoeffBound (Set.range Ψg) x := hx
  obtain ⟨τ, hτ, hτeq, hτinj⟩ := exists_integral_subst_of_isFiberSystem hfibK hfib
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : PerfectRing P p := by have := hP.ac; infer_instance
  have : CharP (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P) p :=
    charP_of_injective_algebraMap (algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P)).injective p
  have hsc : HasSubst c := hasSubst_of_constantCoeff_zero fun l => (hc.1.1 l).2
  have hsτ : HasSubst τ := hasSubst_of_constantCoeff_zero fun l => (hτ l).2
  set T : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P →ₐ[P] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P := (substAlgHom hsτ).comp (substAlgHom hsc)
  have hT : ∀ f, T f = subst τ (subst c f) := fun f => by
    simp only [T, AlgHom.comp_apply, coe_substAlgHom]
  have hq : ∀ z ∈ Submodule.span P (Set.range Ψg),
      z ^ p ^ S.a ∈ Submodule.span P (T.toLinearMap '' Set.range Ψ₀) := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨h, rfl⟩ := hf
      refine Submodule.subset_span ⟨Ψ₀ ⟨h ^ p ^ S.a, S.pow_mem h⟩, ⟨_, rfl⟩, ?_⟩
      rw [AlgHom.toLinearMap_apply, hT, ← hΨc, ← hτeq, ← map_pow]
      rfl
    | zero => rw [zero_pow (pow_ne_zero _ hp.out.ne_zero)]; exact zero_mem _
    | add f g _ _ hf hg => rw [add_pow_char_pow]; exact add_mem hf hg
    | smul r f _ hf => rw [smul_pow]; exact Submodule.smul_mem _ _ hf
  have hpow : ∀ l, ∃ x', x' ∈ Submodule.span P (Set.range Ψ₀) ∧
      x l ^ p ^ S.a = subst τ (subst c x') := by
    intro l
    have := hq _ (hxd.1 l).1
    rw [Submodule.span_image, Submodule.mem_map] at this
    obtain ⟨x', hx', hxe⟩ := this
    exact ⟨x', hx', by rw [← hxe, AlgHom.toLinearMap_apply, hT]⟩
  choose x' hx'S hx'eq using hpow
  have hbdd : ∀ f ∈ Set.range Ψ₀, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f := by
    rintro _ ⟨h, rfl⟩; exact ⟨_, hfibM.ctr.contr h⟩
  have hd := integralSpanCoeffBound_of_pow_eq_subst p S.a hbdd c τ hc.1 hτ hτinj hxd hx'S hx'eq
  have hΨ₀ : ∀ h, Ψ₀ h = rename (verticalIndexEquiv n j).symm (restrictToFiber (j := j) (S.Φ h)) := fun h => by
    ext I; rw [hco, coeff_rename_symm]
  have hd2 := (integralSpanCoeffBound_rename (verticalIndexEquiv n j).symm hd).mono
    (S' := Set.range fun h : S.M => restrictToFiber (j := j) (S.Φ h)) (by
      rintro _ ⟨_, ⟨h, rfl⟩, rfl⟩
      refine ⟨h, ?_⟩
      rw [hΨ₀, Equiv.symm_symm, rename_rename_symm])
  exact ⟨_, hd2⟩

end Desingularization.LogResolution.ArtinSchreierFlows

end NormDetectingFiberDescent
