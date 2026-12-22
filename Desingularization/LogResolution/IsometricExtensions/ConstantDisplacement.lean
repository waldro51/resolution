module

public import Desingularization.LogResolution.IsometricExtensions.AutomorphismGroupInverse

@[expose] public section

section SeparatingInvariants

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.LogResolution.FiberSystems.ConstantDisplacement

section
variable {P : Type u} [Field P]

lemma coeff_sum_C_mul_X_pow {j : ℕ} (v : Fin j → P) (l0 : Fin j) :
    (∑ l : Fin j, Polynomial.C (v l) * Polynomial.X ^ (l : ℕ)).coeff l0 = v l0 := by
  rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single l0]
  · simp
  · intro l _ hl
    rw [Polynomial.coeff_C_mul_X_pow, if_neg]
    exact fun h => hl (Fin.ext h.symm)
  · simp

lemma exists_linear_sum_ne_zero [Infinite P] {j : ℕ} (V : Finset (Fin j → P)) (hV : ∀ v ∈ V, v ≠ 0) :
    ∃ ℓ : Fin j → P, ∀ v ∈ V, ∑ l, ℓ l * v l ≠ 0 := by
  classical
  let q : (Fin j → P) → Polynomial P :=
    fun v => ∑ l : Fin j, Polynomial.C (v l) * Polynomial.X ^ (l : ℕ)
  have hq : ∀ v ∈ V, q v ≠ 0 := by
    intro v hv h0
    apply hV v hv
    funext l
    have := coeff_sum_C_mul_X_pow v l
    simp only [q] at h0
    rw [h0, Polynomial.coeff_zero] at this
    exact this.symm
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset (V.biUnion fun v => (q v).roots.toFinset)
  refine ⟨fun l => t ^ (l : ℕ), fun v hv h0 => ht ?_⟩
  rw [Finset.mem_biUnion]
  refine ⟨v, hv, ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (hq v hv), Polynomial.IsRoot.def]
  simp only [q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  rw [← h0]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma hasBoundedCoeffs_coe (p : MvPolynomial (Fin j) P) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (p : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  classical
  refine ⟨∑ I ∈ p.support, ‖p.coeff I‖, fun I => ?_⟩
  rw [MvPolynomial.coeff_coe]
  by_cases hI : I ∈ p.support
  · exact Finset.single_le_sum (f := fun I => ‖p.coeff I‖) (fun _ _ => norm_nonneg _) hI
  · rw [MvPolynomial.notMem_support_iff.1 hI, norm_zero]
    exact Finset.sum_nonneg fun _ _ => norm_nonneg _

variable [CompleteSpace P]

lemma evalTsum_prod {ι : Type*} [DecidableEq ι] {x : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) (s : Finset ι)
    (F : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (h : ∀ i ∈ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (F i)) :
    Desingularization.NonarchimedeanAnalysis.evalTsum x (∏ i ∈ s, F i) = ∏ i ∈ s, Desingularization.NonarchimedeanAnalysis.evalTsum x (F i) := by
  induction s using Finset.induction_on with
  | empty => simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul hx (h a (Finset.mem_insert_self a s))
        (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_prod s F fun i hi => h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

lemma comp_prod {ι : Type*} [DecidableEq ι] {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : IsIntegralConstantCoeffLtOne τ) (s : Finset ι)
    (F : ι → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (h : ∀ i ∈ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (F i)) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (∏ i ∈ s, F i) = ∏ i ∈ s, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (F i) := by
  obtain ⟨ρ, h0, h1, hτ', -, -⟩ := exists_isAdmissibleSubst_of_isIntegralConstantCoeffLtOne hτ hτ (inOpenUnitPolydisc_zero (P := P))
  induction s using Finset.induction_on with
  | empty => simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_mul hτ' h0 h1 (h a (Finset.mem_insert_self a s))
        (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_prod s F fun i hi => h i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]

lemma mapPoint_idTuple (x : Fin j → P) : mapPoint idTuple x = x := by funext m; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X x m

theorem exists_comp_invariant_evalTsum_ne_of_not_mem [Infinite P] (hinv : ExistsInverseOfIsAut.{u}) {Δ Γ : Set (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)} {ρ : ℝ}
    (hΔ : IsFreeAutGroup Δ ρ) (hΓΔ : Γ ⊆ Δ) (hΓ : IsFreeAutGroup Γ ρ) {σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hσ : σ ∈ Δ)
    (hσΓ : σ ∉ Γ) :
    ∃ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f ∧ (∀ γ ∈ Γ, Desingularization.NonarchimedeanAnalysis.Polydisc.comp γ f = f) ∧ Desingularization.NonarchimedeanAnalysis.evalTsum (mapPoint σ 0) f ≠ Desingularization.NonarchimedeanAnalysis.evalTsum 0 f := by
  classical
  have hadσ := isIntegralConstantCoeffLtOne_of_mem hΔ hσ
  set c := mapPoint σ 0 with hc
  have hne : ∀ γ ∈ Γ, mapPoint γ 0 ≠ c := by
    intro γ hγ heq
    obtain ⟨γi, hγi, h1, h2⟩ := exists_inverse_mem hinv hΓ hγ
    have hadγ := isIntegralConstantCoeffLtOne_of_mem hΓ hγ
    have hadγi := isIntegralConstantCoeffLtOne_of_mem hΓ hγi
    have hδ : comp σ γi ∈ Δ := comp_mem hΔ hσ (hΓΔ hγi)
    have h0 : ∀ m, constantCoeff (comp σ γi m) = 0 := by
      intro m
      have e : mapPoint (comp σ γi) 0 = 0 := by
        rw [mapPoint_comp hadσ hadγi inOpenUnitPolydisc_zero, ← hc, ← heq, ← mapPoint_comp hadγ hadγi inOpenUnitPolydisc_zero, h1,
          mapPoint_idTuple]
      have := congrFun e m
      rwa [mapPoint_zero] at this
    have hid : comp σ γi = idTuple := hΔ.free _ hδ h0
    apply hσΓ
    have : σ = γ := by
      have e := comp_assoc hadσ hadγi hadγ
      rw [h2, comp_idTuple] at e
      rw [e, hid, idTuple_comp]
    rw [this]; exact hγ
  set S := hΓ.fin.toFinset with hS
  obtain ⟨ℓ, hℓ⟩ := exists_linear_sum_ne_zero (S.image fun γ => fun l => mapPoint γ 0 l - c l) (by
    intro v hv h0
    obtain ⟨γ, hγ, rfl⟩ := Finset.mem_image.1 hv
    apply hne γ (hΓ.fin.mem_toFinset.1 hγ)
    funext l; have := congrFun h0 l; simp only [Pi.zero_apply] at this
    exact sub_eq_zero.1 this)
  set φp : MvPolynomial (Fin j) P :=
    ∑ l, MvPolynomial.C (ℓ l) * (MvPolynomial.X l - MvPolynomial.C (c l)) with hφp
  set φ : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := (φp : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) with hφ
  have hφb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs φ := hasBoundedCoeffs_coe φp
  have hφv : ∀ x, Desingularization.NonarchimedeanAnalysis.evalTsum x φ = ∑ l, ℓ l * (x l - c l) := fun x => by
    rw [hφ, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_coe]; simp [hφp, map_sum]
  have hb : ∀ γ ∈ S, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.comp γ φ) := fun γ hγ =>
    hasBoundedCoeffs_comp (isIntegralConstantCoeffLtOne_of_mem hΓ (hΓ.fin.mem_toFinset.1 hγ)) hφb
  refine ⟨∏ γ ∈ S, Desingularization.NonarchimedeanAnalysis.Polydisc.comp γ φ, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_prod _ _ hb, ?_, ?_⟩
  · intro γ' hγ'
    have had' := isIntegralConstantCoeffLtOne_of_mem hΓ hγ'
    obtain ⟨γ'i, hγ'i, h1, h2⟩ := exists_inverse_mem hinv hΓ hγ'
    rw [comp_prod had' S _ hb]
    refine Finset.prod_nbij' (fun γ => comp γ' γ) (fun γ => comp γ'i γ) ?_ ?_ ?_ ?_ ?_
    · intro γ hγ; simp only [hS, Set.Finite.mem_toFinset] at hγ ⊢
      exact comp_mem hΓ hγ' hγ
    · intro γ hγ; simp only [hS, Set.Finite.mem_toFinset] at hγ ⊢
      exact comp_mem hΓ hγ'i hγ
    · intro γ hγ; simp only [hS, Set.Finite.mem_toFinset] at hγ
      show comp γ'i (comp γ' γ) = γ
      rw [comp_assoc (isIntegralConstantCoeffLtOne_of_mem hΓ hγ'i) had' (isIntegralConstantCoeffLtOne_of_mem hΓ hγ), h2, idTuple_comp]
    · intro γ hγ; simp only [hS, Set.Finite.mem_toFinset] at hγ
      show comp γ' (comp γ'i γ) = γ
      rw [comp_assoc had' (isIntegralConstantCoeffLtOne_of_mem hΓ hγ'i) (isIntegralConstantCoeffLtOne_of_mem hΓ hγ), h1, idTuple_comp]
    · intro γ hγ; simp only [hS, Set.Finite.mem_toFinset] at hγ
      exact comp_comp_of_hasBoundedCoeffs had' (isIntegralConstantCoeffLtOne_of_mem hΓ hγ) hφb
  · have hcD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc c := inOpenUnitPolydisc_mapPoint hadσ inOpenUnitPolydisc_zero
    rw [evalTsum_prod hcD S _ hb, evalTsum_prod inOpenUnitPolydisc_zero S _ hb]
    have hidS : (idTuple : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ∈ S := hΓ.fin.mem_toFinset.2 hΓ.one
    rw [Finset.prod_eq_zero hidS (by rw [evalTsum_comp isIntegralConstantCoeffLtOne_idTuple hcD hφb, mapPoint_idTuple, hφv]; simp)]
    refine (Finset.prod_ne_zero_iff.2 fun γ hγ => ?_).symm
    rw [evalTsum_comp (isIntegralConstantCoeffLtOne_of_mem hΓ (hΓ.fin.mem_toFinset.1 hγ)) inOpenUnitPolydisc_zero hφb, hφv]
    exact hℓ _ (Finset.mem_image_of_mem _ hγ)

end

end Desingularization.LogResolution.FiberSystems.ConstantDisplacement

end SeparatingInvariants

section InvariantDisplacement

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.LogResolution.FiberSystems.ConstantDisplacement

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

def integralInvariants (Γ : Set (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) : Set (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := {f | HasIntegralCoeffs f ∧ ∀ γ ∈ Γ, Desingularization.NonarchimedeanAnalysis.Polydisc.comp γ f = f}

noncomputable def invariantDisplacement (Γ : Set (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (x y : Fin j → P) : ℝ :=
  sSup ((fun f => ‖Desingularization.NonarchimedeanAnalysis.evalTsum x f - Desingularization.NonarchimedeanAnalysis.evalTsum y f‖) '' integralInvariants Γ)

noncomputable def mapByRingEquiv (g : P ≃+* P) (δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P :=
  fun l => map (g : P →+* P) (δ l)

lemma mapPoint_mapByRingEquiv_zero (g : P ≃+* P) (δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    mapPoint (mapByRingEquiv g δ) 0 = fun l => g (mapPoint δ 0 l) := by
  rw [mapPoint_zero, mapPoint_zero]
  funext l
  rw [mapByRingEquiv, ← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply]

variable [CompleteSpace P]

lemma image_map_ringHom_id (Δ : Set (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) :
    ((fun δ m => map (RingHom.id P) (δ m)) '' Δ) = Δ := by
  simp [MvPowerSeries.map_id]

section
variable (g : P ≃+* P) (hg : ∀ x, ‖g x‖ = ‖x‖) {τa : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτa : IsIntegralConstantCoeffLtOne τa)
include hg hτa

lemma evalTsum_zero_map_symm_comp {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    Desingularization.NonarchimedeanAnalysis.evalTsum 0 (map (g.symm : P →+* P) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τa f)) = g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum (mapPoint τa 0) f) := by
  rw [evalTsum_zero, ← coeff_zero_eq_constantCoeff_apply, coeff_map,
    coeff_zero_eq_constantCoeff_apply, ← evalTsum_zero, evalTsum_comp hτa inOpenUnitPolydisc_zero hf]

lemma evalTsum_map_symm_comp {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) {x : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) :
    Desingularization.NonarchimedeanAnalysis.evalTsum x (map (g.symm : P →+* P) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τa f)) = g.symm (Desingularization.NonarchimedeanAnalysis.evalTsum (mapPoint τa fun l => g (x l)) f) := by
  have hx' : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (fun l => g (x l)) := inOpenUnitPolydisc_map g hg hx
  have e : x = fun l => g.symm (g (x l)) := by
    funext l
    simp
  conv_lhs => rw [e]
  rw [evalTsum_map g.symm (norm_symm_apply g hg), evalTsum_comp hτa hx' hf]

end

end

section
variable {k : Type u} [Field k] {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
  [CompleteSpace P] [Algebra k P]

theorem exists_invariantDisplacement_eq_at_zero (hinv : ExistsInverseOfIsAut.{u}) (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    {Δ Γ : Set (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)} {ρ : ℝ} (hΔ : IsFreeAutGroup Δ ρ) (hH : Desingularization.NonarchimedeanAnalysis.Polydisc.IsHomogeneousEverywhere k β Δ) (hΓ : Γ ⊆ Δ)
    {σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hσ : σ ∈ Δ) {a : Fin j → P} (ha : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a) :
    ∃ Γ0 ⊆ Δ, ∃ σ0 ∈ Δ, invariantDisplacement Γ (mapPoint σ a) a = invariantDisplacement Γ0 (mapPoint σ0 0) 0 := by
  obtain ⟨g, τa, hc, hconj⟩ := hH P (RingHom.id P) hP (fun x => rfl) a ha
  obtain ⟨hg, hτA, -, -, h3⟩ := hconj
  rw [image_map_ringHom_id] at h3
  have hτa : IsIntegralConstantCoeffLtOne τa := isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism hτA
  obtain ⟨τi, hτi, hai, hia⟩ := hinv j P τa hτA
  have hpa : mapPoint τa 0 = a := by
    rw [mapPoint_zero]
    funext l
    exact hc l
  have h3' : ∀ δ' ∈ Δ, ∃ δ ∈ Δ, comp τa δ' = comp (mapByRingEquiv g δ) τa := fun δ' hδ' => by
    obtain ⟨δ, hδ, hR⟩ := h3 δ' hδ'
    exact ⟨δ, hδ, funext hR⟩
  obtain ⟨σ0, hσ0, hRσ⟩ := h3' σ hσ
  set Γ0 : Set (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := {δ | δ ∈ Δ ∧ ∃ γ ∈ Γ, comp τa γ = comp (mapByRingEquiv g δ) τa} with hΓ0
  refine ⟨Γ0, fun δ hδ => hδ.1, σ0, hσ0, ?_⟩
  have hadσ := isIntegralConstantCoeffLtOne_of_mem hΔ hσ
  have hadσ0 := isIntegralConstantCoeffLtOne_of_mem hΔ hσ0
  have hpt : mapPoint τa (fun l => g (mapPoint σ0 0 l)) = mapPoint σ a := by
    have e := congrArg (fun t => mapPoint t 0) hRσ
    rw [mapPoint_comp hτa hadσ inOpenUnitPolydisc_zero,
      mapPoint_comp (show IsIntegralConstantCoeffLtOne (mapByRingEquiv g σ0) from isIntegralConstantCoeffLtOne_map g hg hadσ0) hτa inOpenUnitPolydisc_zero, hpa, mapPoint_mapByRingEquiv_zero] at e
    exact e.symm
  have hx0 : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (mapPoint σ0 0) := inOpenUnitPolydisc_mapPoint hadσ0 inOpenUnitPolydisc_zero
  have hval : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f →
      ‖Desingularization.NonarchimedeanAnalysis.evalTsum (mapPoint σ0 0) (map (g.symm : P →+* P) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τa f)) -
          Desingularization.NonarchimedeanAnalysis.evalTsum 0 (map (g.symm : P →+* P) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τa f))‖
        = ‖Desingularization.NonarchimedeanAnalysis.evalTsum (mapPoint σ a) f - Desingularization.NonarchimedeanAnalysis.evalTsum a f‖ := fun f hf => by
    rw [evalTsum_map_symm_comp g hg hτa hf hx0, evalTsum_zero_map_symm_comp g hg hτa hf, hpt, hpa, ← map_sub, norm_symm_apply g hg]
  unfold invariantDisplacement
  congr 1
  ext v
  simp only [Set.mem_image]
  constructor
  · rintro ⟨f, ⟨hfI, hfinv⟩, rfl⟩
    have hfb := hasBoundedCoeffs_of_hasIntegralCoeffs hfI
    refine ⟨map (g.symm : P →+* P) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τa f),
      ⟨hasIntegralCoeffs_map g.symm (norm_symm_apply g hg) (hasIntegralCoeffs_comp hτa hfI), ?_⟩, hval f hfb⟩
    rintro δ ⟨hδΔ, γ, hγ, hR⟩
    have hadδ := isIntegralConstantCoeffLtOne_of_mem hΔ hδΔ
    have key : map (g : P →+* P) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (map (g.symm : P →+* P) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τa f))) =
        map (g : P →+* P) (map (g.symm : P →+* P) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τa f)) := by
      rw [map_comp g hg, map_map_symm]
      change Desingularization.NonarchimedeanAnalysis.Polydisc.comp (mapByRingEquiv g δ) (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τa f) = _
      rw [comp_comp_of_hasBoundedCoeffs (show IsIntegralConstantCoeffLtOne (mapByRingEquiv g δ) from isIntegralConstantCoeffLtOne_map g hg hadδ) hτa hfb]
      rw [← hR, ← comp_comp_of_hasBoundedCoeffs hτa (isIntegralConstantCoeffLtOne_of_mem hΔ (hΓ hγ)) hfb, hfinv γ hγ]
    have := congrArg (map (g.symm : P →+* P)) key
    rwa [map_symm_map, map_symm_map] at this
  · rintro ⟨φ, ⟨hφI, hφinv⟩, rfl⟩
    have hφb := hasBoundedCoeffs_of_hasIntegralCoeffs hφI
    have hgφ : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map (g : P →+* P) φ) := hasBoundedCoeffs_map g hg hφb
    set f := Desingularization.NonarchimedeanAnalysis.Polydisc.comp τi (map (g : P →+* P) φ) with hfdef
    have hfb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f := hasBoundedCoeffs_comp hτi hgφ
    have hτf : Desingularization.NonarchimedeanAnalysis.Polydisc.comp τa f = map (g : P →+* P) φ := by
      rw [hfdef, comp_comp_of_hasBoundedCoeffs hτa hτi hgφ, hai]
      exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self _
    have hback : ∀ F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F → Desingularization.NonarchimedeanAnalysis.Polydisc.comp τi (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τa F) = F := fun F hF => by
      rw [comp_comp_of_hasBoundedCoeffs hτi hτa hF, hia]
      exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self _
    refine ⟨f, ⟨hasIntegralCoeffs_comp hτi (hasIntegralCoeffs_map g hg hφI), fun γ hγ => ?_⟩, ?_⟩
    · obtain ⟨δ, hδΔ, hR⟩ := h3' γ (hΓ hγ)
      have hadδ := isIntegralConstantCoeffLtOne_of_mem hΔ hδΔ
      have hγad := isIntegralConstantCoeffLtOne_of_mem hΔ (hΓ hγ)
      have e1 : Desingularization.NonarchimedeanAnalysis.Polydisc.comp τa (Desingularization.NonarchimedeanAnalysis.Polydisc.comp γ f) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp τa f := by
        rw [comp_comp_of_hasBoundedCoeffs hτa hγad hfb, hR,
          ← comp_comp_of_hasBoundedCoeffs (show IsIntegralConstantCoeffLtOne (mapByRingEquiv g δ) from isIntegralConstantCoeffLtOne_map g hg hadδ) hτa hfb, hτf]
        change Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun l => map (g : P →+* P) (δ l)) (map (g : P →+* P) φ) = _
        rw [← map_comp g hg, hφinv δ ⟨hδΔ, γ, hγ, hR⟩]
      rw [← hback _ (hasBoundedCoeffs_comp hγad hfb), e1, hback _ hfb]
    · rw [← hval f hfb, hτf, map_symm_map]

end

end Desingularization.LogResolution.FiberSystems.ConstantDisplacement

end InvariantDisplacement

section MaximumModulusPrinciple

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Filter Topology

universe u
namespace Desingularization.LogResolution.FiberSystems.ConstantDisplacement

def MaximumModulusPrinciple (k : Type u) [Field k] : Prop :=
  ∀ (j : ℕ) (P : Type u) [NormedField P] [IsUltrametricDist P] [Algebra k P], Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P →
    ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → ∀ c : ℝ, (∀ a, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a → ‖Desingularization.NonarchimedeanAnalysis.evalTsum a f‖ ≤ c) → ∀ I, ‖coeff I f‖ ≤ c

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

noncomputable def rescale (π : P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun I => π ^ I.degree * coeff I f

lemma coeff_rescale (π : P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (I : Fin j →₀ ℕ) : coeff I (rescale π f) = π ^ I.degree * coeff I f :=
  rfl

lemma monomialEval_const_mul (π : P) (x : Fin j → P) (I : Fin j →₀ ℕ) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (fun l => π * x l) I = π ^ I.degree * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval x I := by
  classical
  simp only [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval, Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finsupp.degree_apply,
    Finset.prod_pow_eq_pow_sum]

lemma evalTsum_rescale (π : P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (x : Fin j → P) :
    Desingularization.NonarchimedeanAnalysis.evalTsum x (rescale π f) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => π * x l) f := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]
  congr 1
  funext I
  rw [coeff_rescale, monomialEval_const_mul]
  ring

lemma hasBoundedCoeffs_rescale {π : P} (hπ : ‖π‖ ≤ 1) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (rescale π f) := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨C, fun I => ?_⟩
  rw [coeff_rescale, norm_mul, norm_pow]
  have h1 : ‖π‖ ^ I.degree ≤ 1 := pow_le_one₀ (norm_nonneg _) hπ
  nlinarith [norm_nonneg (coeff I f), hC I, pow_nonneg (norm_nonneg π) I.degree]

lemma norm_coeff_mul_pow_le_of_norm_evalTsum_le {k : Type u} [Field k] [Algebra k P] (hMM : MaximumModulusPrinciple k) (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) {π : P} (hπ0 : π ≠ 0) (hπ : ‖π‖ ≤ 1) {c : ℝ}
    (h : ∀ z : Fin j → P, (∀ l, ‖z l‖ < ‖π‖) → ‖Desingularization.NonarchimedeanAnalysis.evalTsum z f‖ ≤ c) (I : Fin j →₀ ℕ) :
    ‖coeff I f‖ * ‖π‖ ^ I.degree ≤ c := by
  have key := hMM j P hP (rescale π f) (hasBoundedCoeffs_rescale hπ hf) c (fun a ha => by
    rw [evalTsum_rescale]
    refine h _ fun l => ?_
    rw [norm_mul]
    have hal := ha l
    have hp : 0 < ‖π‖ := norm_pos_iff.2 hπ0
    nlinarith) I
  rw [coeff_rescale, norm_mul, norm_pow] at key
  linarith

end

section
variable {k : Type u} [Field k] {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
  [Algebra k P] [CompleteSpace P]

def WeightedCoeffNormLe (h : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (δ0 r : ℝ) : Prop := ∀ m I, ‖coeff I (h m)‖ * r ^ I.degree ≤ δ0

lemma weightedCoeffNormLe_zero {h : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {δ0 : ℝ} (hδ0 : ∀ m, ‖constantCoeff (h m)‖ ≤ δ0)
    (hnn : 0 ≤ δ0) : WeightedCoeffNormLe h δ0 0 := by
  intro m I
  by_cases hI : I = 0
  · subst hI
    simpa [coeff_zero_eq_constantCoeff_apply] using hδ0 m
  · have hd : I.degree ≠ 0 := fun h' => hI ((Finsupp.degree_eq_zero_iff I).1 h')
    rw [zero_pow hd, mul_zero]
    exact hnn

lemma weightedCoeffNormLe_mono {h : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {δ0 r r' : ℝ} (hg : WeightedCoeffNormLe h δ0 r) (h0 : 0 ≤ r') (hle : r' ≤ r) :
    WeightedCoeffNormLe h δ0 r' := fun m I =>
  (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hle _) (norm_nonneg _)).trans (hg m I)

lemma exists_gt_weightedCoeffNormLe (hMM : MaximumModulusPrinciple k) (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) {h : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hh : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (h m))
    {δ0 s1 : ℝ} (hnn : 0 ≤ δ0) (hs1 : δ0 < s1)
    (hgap : ∀ z, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z → ∀ t, t < s1 → (∀ m, ‖Desingularization.NonarchimedeanAnalysis.evalTsum z (h m)‖ ≤ t) → ∀ m, ‖Desingularization.NonarchimedeanAnalysis.evalTsum z (h m)‖ ≤ δ0)
    {r : ℝ} (hg : WeightedCoeffNormLe h δ0 r) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ r', r < r' ∧ r' < 1 ∧ WeightedCoeffNormLe h δ0 r' := by
  set t := (δ0 + s1) / 2 with ht
  have htpos : 0 < t := by rw [ht]; linarith
  have hts : t < s1 := by rw [ht]; linarith
  have hδt : δ0 < t := by rw [ht]; linarith
  set r1 := (r + 1) / 2 with hr1def
  have hrr1 : r < r1 := by rw [hr1def]; linarith
  have hr11 : r1 < 1 := by rw [hr1def]; linarith
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one htpos hr11
  have hF : {I : Fin j →₀ ℕ | I.degree ≤ N}.Finite := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.finite_setOf_degree_le N
  have hev : ∀ᶠ r' in 𝓝 r, (∀ m, ∀ I ∈ {I : Fin j →₀ ℕ | I.degree ≤ N},
      ‖coeff I (h m)‖ * r' ^ I.degree < t) ∧ r' < r1 := by
    refine Filter.Eventually.and (Filter.eventually_all.2 fun m => (Filter.eventually_all_finite hF).2
      fun I _ => ?_) (Iio_mem_nhds hrr1)
    exact ContinuousAt.eventually_lt (f := fun r' : ℝ => ‖coeff I (h m)‖ * r' ^ I.degree)
      (continuous_const.mul (continuous_pow _)).continuousAt continuousAt_const
      (lt_of_le_of_lt (hg m I) hδt)
  obtain ⟨r', ⟨hsmall, hr'1⟩, hrr'⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi r))).exists
  have hrr' : r < r' := hrr'
  have hr'0 : 0 ≤ r' := hr0.trans hrr'.le
  have hr'lt1 : r' < 1 := hr'1.trans hr11
  have hall : ∀ m I, ‖coeff I (h m)‖ * r' ^ I.degree ≤ t := by
    intro m I
    by_cases hI : I.degree ≤ N
    · exact (hsmall m I hI).le
    · push Not at hI
      have h1 : ‖coeff I (h m)‖ ≤ 1 := hh m I
      have h2 : r' ^ I.degree ≤ r1 ^ N :=
        (pow_le_pow_left₀ hr'0 hr'1.le _).trans (pow_le_pow_of_le_one (hr0.trans hrr1.le) hr11.le hI.le)
      have h3 : 0 ≤ r' ^ I.degree := pow_nonneg hr'0 _
      nlinarith [norm_nonneg (coeff I (h m))]
  obtain ⟨π, hπ⟩ := hP.onto r' hr'0
  have hπ0 : π ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hπ
    linarith
  refine ⟨r', hrr', hr'lt1, fun m I => ?_⟩
  rw [← hπ]
  refine norm_coeff_mul_pow_le_of_norm_evalTsum_le hMM hP (hasBoundedCoeffs_of_hasIntegralCoeffs (hh m)) hπ0 (by rw [hπ]; exact hr'lt1.le) (fun z hz => ?_) I
  have hzD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z := fun l => lt_of_lt_of_le (hz l) (by rw [hπ]; exact hr'lt1.le)
  refine hgap z hzD t hts (fun m' => ?_) m
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq]
  refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le htpos.le fun I' => ?_
  rw [norm_mul]
  have hm := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_monomialEval_le_pow_degree (a := z) hr'0 (fun l => (hz l).le.trans hπ.le) I'
  exact (mul_le_mul_of_nonneg_left hm (norm_nonneg _)).trans (hall m' I')

theorem norm_coeff_le_of_norm_constantCoeff_le (hMM : MaximumModulusPrinciple k) (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) {h : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hh : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (h m))
    {δ0 s1 : ℝ} (hδ0 : ∀ m, ‖constantCoeff (h m)‖ ≤ δ0) (hnn : 0 ≤ δ0) (hs1 : δ0 < s1)
    (hgap : ∀ z, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z → ∀ t, t < s1 → (∀ m, ‖Desingularization.NonarchimedeanAnalysis.evalTsum z (h m)‖ ≤ t) → ∀ m, ‖Desingularization.NonarchimedeanAnalysis.evalTsum z (h m)‖ ≤ δ0) :
    ∀ m I, ‖coeff I (h m)‖ ≤ δ0 := by
  set T : Set ℝ := {r | 0 ≤ r ∧ r < 1 ∧ WeightedCoeffNormLe h δ0 r} with hT
  have h0T : (0 : ℝ) ∈ T := ⟨le_rfl, zero_lt_one, weightedCoeffNormLe_zero hδ0 hnn⟩
  have hbdd : BddAbove T := ⟨1, fun r hr => hr.2.1.le⟩
  have hne : T.Nonempty := ⟨0, h0T⟩
  have below : ∀ r, 0 ≤ r → r < sSup T → WeightedCoeffNormLe h δ0 r := fun r hr0 hr => by
    obtain ⟨r'', hr''T, hlt⟩ := exists_lt_of_lt_csSup hne hr
    exact weightedCoeffNormLe_mono hr''T.2.2 hr0 hlt.le
  have hR1 : 1 ≤ sSup T := by
    by_contra hlt
    push Not at hlt
    have hR0 : 0 ≤ sSup T := le_csSup hbdd h0T
    have hgR : WeightedCoeffNormLe h δ0 (sSup T) := by
      rcases hR0.eq_or_lt with h' | h'
      · rw [← h']
        exact weightedCoeffNormLe_zero hδ0 hnn
      · intro m I
        have ht : Tendsto (fun r : ℝ => ‖coeff I (h m)‖ * r ^ I.degree) (𝓝[<] (sSup T))
            (𝓝 (‖coeff I (h m)‖ * (sSup T) ^ I.degree)) :=
          ((continuous_const.mul (continuous_pow _)).tendsto _).mono_left nhdsWithin_le_nhds
        refine le_of_tendsto ht ?_
        filter_upwards [Ioo_mem_nhdsLT h'] with r hr
        exact below r hr.1.le hr.2 m I
    obtain ⟨r', hr', hr'1, hg'⟩ := exists_gt_weightedCoeffNormLe hMM hP hh hnn hs1 hgap hgR hR0 hlt
    have hle : r' ≤ sSup T := le_csSup hbdd ⟨hR0.trans hr'.le, hr'1, hg'⟩
    linarith
  intro m I
  apply Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.le_of_forall_mul_pow_le (n := I.degree)
  intro r hr0 hr1
  exact below r hr0.le (lt_of_lt_of_le hr1 hR1) m I

end

end Desingularization.LogResolution.FiberSystems.ConstantDisplacement

end MaximumModulusPrinciple

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems.GenericTaylorFiberSystem

universe u
namespace Desingularization.LogResolution.FiberSystems.ConstantDisplacement

lemma exists_gt_and_forall_le_or_ge_of_finite {S : Set ℝ} (hS : S.Finite) (d : ℝ) : ∃ s1, d < s1 ∧ ∀ s ∈ S, s ≤ d ∨ s1 ≤ s := by
  classical
  set F := (hS.subset (Set.inter_subset_left (t := Set.Ioi d))).toFinset with hF
  by_cases hne : F.Nonempty
  · refine ⟨F.min' hne, ?_, fun s hs => ?_⟩
    · exact ((Set.Finite.mem_toFinset _).1 (F.min'_mem hne)).2
    · by_cases hsd : s ≤ d
      · exact Or.inl hsd
      · right
        exact F.min'_le _ ((Set.Finite.mem_toFinset _).2 ⟨hs, lt_of_not_ge hsd⟩)
  · refine ⟨d + 1, by linarith, fun s hs => Or.inl ?_⟩
    by_contra hsd
    exact hne ⟨s, (Set.Finite.mem_toFinset _).2 ⟨hs, lt_of_not_ge hsd⟩⟩

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma norm_sub_le_max (a b : P) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  rw [sub_eq_add_neg, ← norm_neg b]
  exact IsUltrametricDist.norm_add_le_max _ _

lemma hasIntegralCoeffs_sub {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (f - g) := fun I => by
  rw [map_sub]
  exact (norm_sub_le_max _ _).trans (max_le (hf I) (hg I))

variable [CompleteSpace P]

lemma bddAbove_norm_evalTsum_sub_integralInvariants (Γ : Set (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) {x y : Fin j → P} (hx : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc x) (hy : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y) :
    BddAbove ((fun f => ‖Desingularization.NonarchimedeanAnalysis.evalTsum x f - Desingularization.NonarchimedeanAnalysis.evalTsum y f‖) '' integralInvariants Γ) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨f, ⟨hf, -⟩, rfl⟩
  have h1 := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_supNorm (fun m => (hx m).le) f (hasBoundedCoeffs_of_hasIntegralCoeffs hf)).trans (supNorm_le_one hf)
  have h2 := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_supNorm (fun m => (hy m).le) f (hasBoundedCoeffs_of_hasIntegralCoeffs hf)).trans (supNorm_le_one hf)
  exact (norm_sub_le_max _ _).trans (max_le h1 h2)

lemma nonempty_norm_evalTsum_sub_integralInvariants (Γ : Set (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (x y : Fin j → P) :
    ((fun f => ‖Desingularization.NonarchimedeanAnalysis.evalTsum x f - Desingularization.NonarchimedeanAnalysis.evalTsum y f‖) '' integralInvariants Γ).Nonempty :=
  ⟨_, 0, ⟨fun I => by simp, fun γ _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_zero γ⟩, rfl⟩

end

lemma existsInverseOfIsAut : ExistsInverseOfIsAut.{u} := by
  intro j P _ _ _ τ hτ
  obtain ⟨σ', hσ', h1, h2⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_inverse_of_isPolydiscAutomorphism hτ
  exact ⟨σ', isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism hσ', funext h1, funext h2⟩

lemma maximumModulusPrinciple {k : Type u} [Field k] : MaximumModulusPrinciple k := by
  intro j P _ _ _ hP f hf c h I
  by_contra hlt
  push Not at hlt
  obtain ⟨a, ha, hca⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_norm_evalTsum_of_isLargeValuedField hP hf (lt_of_lt_of_le hlt (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hf I))
  exact absurd (h a ha) (not_le.2 hca)

theorem constantDisplacementOnQuotient_of_maximumModulusPrinciple {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hT : TowerProperties.{u} p) (hinv : ExistsInverseOfIsAut.{u}) (hMM : MaximumModulusPrinciple k) : ConstantDisplacementOnQuotient k p := by
  intro j P _ _ _ hP β Δ Γ ρ r w σ hρ hΔ hH hΓΔ hΓ hw hinvw hσ hσΓ hnorm
  have : CompleteSpace P := Desingularization.LogResolution.FiberSystems.GenericTaylorFiberSystem.completeSpace_of_sphericallyComplete hP.sph
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : IsAlgClosed P := hP.ac
  have hMaxi : IsMaximalValuedField P := ⟨hP.ac, hP.sph, hP.onto⟩
  obtain ⟨hQ, hIso, -, hBC⟩ := hT j P hMaxi r w hw
  have hne : Nonempty (Fin j) := by
    rcases Nat.eq_zero_or_pos j with hj | hj
    · exfalso
      apply hσΓ
      subst hj
      convert hΓ.one using 1
    · exact ⟨⟨0, hj⟩⟩
  have hwI : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (w m) := fun m => (hQ.1 m).1
  have hwb : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (w m) := fun m => hasBoundedCoeffs_of_hasIntegralCoeffs (hwI m)
  have hw0 : ∀ m, constantCoeff (w m) = 0 := fun m => (hQ.1 m).2
  have hadw : IsIntegralConstantCoeffLtOne w := fun m => ⟨hwI m, by rw [hw0]; simp⟩
  have hsub : ∀ g, subst w g = Desingularization.NonarchimedeanAnalysis.Polydisc.comp w g := fun g => (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hw0 g).symm
  have hptw0 : mapPoint w 0 = 0 := by
    rw [mapPoint_zero]
    funext m
    exact hw0 m
  have hsurj : ∀ z, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z → ∃ a, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc a ∧ mapPoint w a = z := by
    intro z hz
    obtain ⟨-, -, hcard⟩ := hBC P (RingHom.id P) (fun x => rfl)
    have := hcard ‹IsAlgClosed P› z hz
    simp only [MvPowerSeries.map_id, RingHom.id_apply] at this
    have hne' : {a | InOpenUnitPolydisc a ∧ ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum a (w m) = z m}.Nonempty := by
      rw [← Set.encard_pos, this]
      exact_mod_cast pow_pos (Fact.out : p.Prime).pos r
    obtain ⟨a, ha, hza⟩ := hne'
    exact ⟨a, ha, funext hza⟩
  have hwinv : ∀ m, ∀ γ ∈ Γ, Desingularization.NonarchimedeanAnalysis.Polydisc.comp γ (w m) = w m := fun m =>
    (hinvw (w m) (hwb m)).2 ⟨X m, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m, by rw [hsub, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X]⟩
  have hadσ := isIntegralConstantCoeffLtOne_of_mem hΔ hσ
  have hex : ∀ m, ∃ t : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs t ∧ Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ (w m) = subst w t := fun m =>
    (hinvw _ (hasBoundedCoeffs_comp hadσ (hwb m))).1 fun γ hγ => by
      have hadγ := isIntegralConstantCoeffLtOne_of_mem hΔ (hΓΔ hγ)
      obtain ⟨γ', hγ', he⟩ := hnorm γ hγ
      rw [comp_comp_of_hasBoundedCoeffs hadγ hadσ (hwb m)]
      have : comp γ σ = comp σ γ' := funext he
      rw [this, ← comp_comp_of_hasBoundedCoeffs hadσ (isIntegralConstantCoeffLtOne_of_mem hΔ (hΓΔ hγ')) (hwb m), hwinv m γ' hγ']
  choose τ hτb hτeq using hex
  have hτeq' : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ (w m) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp w (τ m) := fun m => by rw [hτeq, hsub]
  have hτI : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (τ m) := fun m => hasIntegralCoeffs_of_supNorm_le_one (hτb m) (by
    rw [← (hIso (τ m) (hτb m)).2, ← hτeq]
    exact (supNorm_comp_le hadσ (hwb m)).trans (supNorm_le_one (hwI m)))
  have hτ0 : ∀ m, constantCoeff (τ m) = Desingularization.NonarchimedeanAnalysis.evalTsum (mapPoint σ 0) (w m) := fun m => by
    have e := congrArg (Desingularization.NonarchimedeanAnalysis.evalTsum (0 : Fin j → P)) (hτeq' m)
    rw [evalTsum_comp hadσ inOpenUnitPolydisc_zero (hwb m), evalTsum_comp hadw inOpenUnitPolydisc_zero (hτb m), hptw0,
      evalTsum_zero] at e
    exact e.symm
  have hσ0ρ : ∀ l, ‖mapPoint σ 0 l‖ ≤ ρ := fun l => by
    rw [mapPoint_zero]
    have h1 := ((hΔ.aut σ hσ).2 l)
    have h2 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hasBoundedCoeffs_of_hasIntegralCoeffs (hadσ l).1) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X l)) 0
    rw [map_sub, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
      constantCoeff_X, sub_zero] at h2
    exact h2.trans h1
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans (hσ0ρ (Classical.arbitrary _))
  have hτ0ρ : ∀ m, ‖constantCoeff (τ m)‖ ≤ ρ := fun m => by
    have := norm_evalTsum_sub_evalTsum_le (hwI m) (inOpenUnitPolydisc_mapPoint hadσ inOpenUnitPolydisc_zero) inOpenUnitPolydisc_zero hρ0 (fun l => by simpa using hσ0ρ l)
    rwa [evalTsum_zero, hw0, sub_zero, ← hτ0] at this
  have hadτ : IsIntegralConstantCoeffLtOne τ := fun m => ⟨hτI m, lt_of_le_of_lt (hτ0ρ m) hρ⟩
  have hjac : ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian τ)‖ = 1 := by
    have e : comp σ w = comp w τ := funext hτeq'
    have e2 : constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (comp σ w)) = constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (comp w τ)) := by rw [e]
    rw [jacobian_comp hadσ hadw, jacobian_comp hadw hadτ, map_mul, map_mul,
      constantCoeff_comp hadσ (hasBoundedCoeffs_jacobian hwb),
      constantCoeff_comp hadw (hasBoundedCoeffs_jacobian fun m => hasBoundedCoeffs_of_hasIntegralCoeffs (hτI m))] at e2
    have hw0' : (fun m => constantCoeff (w m)) = 0 := funext hw0
    rw [hw0', evalTsum_zero] at e2
    have hcn := hQ.2.1
    have h1 := norm_evalTsum_of_hasConstantNorm hcn (a := fun m => constantCoeff (σ m)) (fun m => (hadσ m).2)
    have h2 := (hΔ.aut σ hσ).1.2
    have hA : ‖constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian w)‖ ≠ 0 := norm_ne_zero_iff.2 hcn.1
    have e3 := congrArg norm e2
    rw [norm_mul, norm_mul, h1, h2, mul_one] at e3
    exact mul_right_cancel₀ hA (e3.symm.trans (one_mul _).symm)
  have hτA : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism τ := ⟨fun m => ⟨hτI m, (hadτ m).2⟩, hjac⟩
  have hτ0ne : ∃ m, constantCoeff (τ m) ≠ 0 := by
    by_contra hall
    push Not at hall
    obtain ⟨f, hfb, hfinv, hfne⟩ := exists_comp_invariant_evalTsum_ne_of_not_mem hinv hΔ hΓΔ hΓ hσ hσΓ
    obtain ⟨g, hgb, rfl⟩ := (hinvw f hfb).1 hfinv
    apply hfne
    rw [hsub, evalTsum_comp hadw (inOpenUnitPolydisc_mapPoint hadσ inOpenUnitPolydisc_zero) hgb, evalTsum_comp hadw inOpenUnitPolydisc_zero hgb, hptw0]
    congr 1
    funext m
    show Desingularization.NonarchimedeanAnalysis.evalTsum (mapPoint σ 0) (w m) = 0
    rw [← hτ0]
    exact hall m
  obtain ⟨a₀, ha₀⟩ := Finite.exists_max (fun m => ‖constantCoeff (τ m)‖)
  obtain ⟨m₁, hm₁⟩ := hτ0ne
  have hδpos : 0 < ‖constantCoeff (τ a₀)‖ := lt_of_lt_of_le (norm_pos_iff.2 hm₁) (ha₀ m₁)
  refine ⟨τ, a₀, hτA, hτeq, norm_pos_iff.1 hδpos, hτ0ρ a₀, ?_⟩
  set δ0 := ‖constantCoeff (τ a₀)‖ with hδ0
  set h : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun m => τ m - X m with hh
  have hhI : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (h m) := fun m => hasIntegralCoeffs_sub (hτI m) (hasIntegralCoeffs_X m)
  have hhc : ∀ m, constantCoeff (h m) = constantCoeff (τ m) := fun m => by simp [hh]
  have hhv : ∀ z, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z → ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum z (h m) = Desingularization.NonarchimedeanAnalysis.evalTsum z (τ m) - z m := fun z hz m => by
    rw [hh]
    simp only
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_sub hz (hasBoundedCoeffs_of_hasIntegralCoeffs (hτI m)) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X]
  set Sset : Set ℝ := (fun q : Set (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) × (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) => invariantDisplacement q.1 (mapPoint q.2 0) 0) ''
    ({Γ' | Γ' ⊆ Δ} ×ˢ Δ) with hSset
  have hSfin : Sset.Finite := ((hΔ.fin.finite_subsets).prod hΔ.fin).image _
  obtain ⟨s1, hs1, hgap1⟩ := exists_gt_and_forall_le_or_ge_of_finite hSfin δ0
  have hgap : ∀ z, Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z → ∀ t, t < s1 → (∀ m, ‖Desingularization.NonarchimedeanAnalysis.evalTsum z (h m)‖ ≤ t) →
      ∀ m, ‖Desingularization.NonarchimedeanAnalysis.evalTsum z (h m)‖ ≤ δ0 := by
    intro z hz t ht hb
    obtain ⟨a, ha, rfl⟩ := hsurj z hz
    have hwa : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (mapPoint w a) := inOpenUnitPolydisc_mapPoint hadw ha
    have hσa : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (mapPoint σ a) := inOpenUnitPolydisc_mapPoint hadσ ha
    have ht0 : 0 ≤ t := (norm_nonneg _).trans (hb (Classical.arbitrary _))
    have hval : ∀ m, ‖Desingularization.NonarchimedeanAnalysis.evalTsum (mapPoint σ a) (w m) - Desingularization.NonarchimedeanAnalysis.evalTsum a (w m)‖ = ‖Desingularization.NonarchimedeanAnalysis.evalTsum (mapPoint w a) (h m)‖ :=
      fun m => by
        rw [hhv _ hwa, ← evalTsum_comp hadσ ha (hwb m), hτeq', evalTsum_comp hadw ha (hτb m)]
        rfl
    have hle : ∀ m, ‖Desingularization.NonarchimedeanAnalysis.evalTsum (mapPoint w a) (h m)‖ ≤ invariantDisplacement Γ (mapPoint σ a) a := fun m => by
      rw [← hval]
      exact le_csSup (bddAbove_norm_evalTsum_sub_integralInvariants Γ hσa ha) ⟨w m, ⟨hwI m, hwinv m⟩, rfl⟩
    have hddt : invariantDisplacement Γ (mapPoint σ a) a ≤ t := by
      refine csSup_le (nonempty_norm_evalTsum_sub_integralInvariants Γ _ _) ?_
      rintro _ ⟨f, ⟨hfI, hfinv⟩, rfl⟩
      obtain ⟨g, hgb, rfl⟩ := (hinvw f (hasBoundedCoeffs_of_hasIntegralCoeffs hfI)).1 hfinv
      have hgI : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g := hasIntegralCoeffs_of_supNorm_le_one hgb (by rw [← (hIso g hgb).2]; exact supNorm_le_one hfI)
      show ‖Desingularization.NonarchimedeanAnalysis.evalTsum (mapPoint σ a) (subst w g) - Desingularization.NonarchimedeanAnalysis.evalTsum a (subst w g)‖ ≤ t
      rw [hsub, evalTsum_comp hadw hσa hgb, evalTsum_comp hadw ha hgb]
      have hpt : mapPoint w (mapPoint σ a) = mapPoint τ (mapPoint w a) := by
        rw [← mapPoint_comp hadσ hadw ha, ← mapPoint_comp hadw hadτ ha]
        congr 1
        exact funext hτeq'
      rw [hpt]
      refine norm_evalTsum_sub_evalTsum_le hgI (inOpenUnitPolydisc_mapPoint hadτ hwa) hwa ht0 fun l => ?_
      have := hb l
      rwa [hhv _ hwa] at this
    have hmem : invariantDisplacement Γ (mapPoint σ a) a ∈ Sset := by
      obtain ⟨Γ0, hΓ0, σ0, hσ0, he⟩ := exists_invariantDisplacement_eq_at_zero hinv hP hΔ hH hΓΔ hσ ha
      exact ⟨(Γ0, σ0), ⟨hΓ0, hσ0⟩, he.symm⟩
    intro m
    rcases hgap1 _ hmem with h' | h'
    · exact (hle m).trans h'
    · linarith
  have hNormCoeffLe := norm_coeff_le_of_norm_constantCoeff_le hMM hP hhI (fun m => by rw [hhc]; exact ha₀ m) (norm_nonneg _) hs1 hgap
  intro m
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (norm_nonneg _) (hNormCoeffLe m)

end Desingularization.LogResolution.FiberSystems.ConstantDisplacement

namespace Desingularization.LogResolution.FiberSystems

theorem constantDisplacementOnQuotient_of_towerProperties {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hT : TowerProperties.{u} p) : ConstantDisplacementOnQuotient k p :=
  ConstantDisplacement.constantDisplacementOnQuotient_of_maximumModulusPrinciple hT ConstantDisplacement.existsInverseOfIsAut ConstantDisplacement.maximumModulusPrinciple

end Desingularization.LogResolution.FiberSystems
