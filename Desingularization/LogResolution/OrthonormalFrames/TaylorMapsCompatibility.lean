module

public import Desingularization.LogResolution.OrthonormalFrames.TateFiniteness
public import Desingularization.LogResolution.IsometricExtensions.TaylorMapCharacterization
public import Desingularization.LogResolution.AdditivePolynomials.TaylorProperties
public import Desingularization.LogResolution.AdditivePolynomials.BaseInclusion

@[expose] public section

section PerfectSubfieldCoefficients

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.PerfectSubfieldCoefficients
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} [hp : Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n n' j : ℕ}

lemma apply_lt_pow_degree_succ (J : Fin j →₀ ℕ) : ∀ i, J i < p ^ (J.degree + 1) := fun i => by
  have h1 := Nat.lt_pow_self (n := J.degree + 1) hp.out.one_lt
  have h2 := Finsupp.le_degree i J
  omega

lemma coeff_pow_char_pow_eq_zero_of_lt (N : ℕ) (Q : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (J : Fin j →₀ ℕ) (hJ : ∀ i, J i < p ^ N) (h0 : J ≠ 0) :
    coeff J (Q ^ p ^ N) = 0 := by
  have := Desingularization.LogResolution.FiberSystems.TaylorLevelComponents.coeff_mul_pow_char_pow (p := p) N (1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) Q J hJ
  rw [one_mul] at this
  rw [this, coeff_one, if_neg h0, zero_mul]

lemma exists_pow_pow_eq_of_mem_perfectSubfield (T : UltrametricSetting p η n n' j) : ∀ N : ℕ, ∀ x ∈ T.P₀, ∃ y ∈ T.P₀, y ^ p ^ N = x
  | 0 => fun x hx => ⟨x, hx, by simp⟩
  | N + 1 => fun x hx => by
    obtain ⟨y, hy, rfl⟩ := exists_pow_pow_eq_of_mem_perfectSubfield T N x hx
    obtain ⟨z, hz, rfl⟩ := T.P₀_perf y hy
    exact ⟨z, hz, by rw [← pow_mul, ← pow_succ']⟩

theorem ringHom_apply_eq_C_of_mem_perfectSubfield (T : UltrametricSetting p η n n' j) (tay' : T.K' →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    (htc : ∀ x, constantCoeff (tay' x) = x) (x : T.K') (hx : (x : P) ∈ T.P₀) :
    tay' x = C (x : P) := by
  ext J
  by_cases h0 : J = 0
  · subst h0; rw [coeff_zero_eq_constantCoeff_apply, htc, coeff_zero_C]
  · obtain ⟨y, hy, hyx⟩ := exists_pow_pow_eq_of_mem_perfectSubfield T (J.degree + 1) _ hx
    have e : x = (⟨y, T.le₁ hy⟩ : T.K') ^ p ^ (J.degree + 1) := Subtype.ext (by simp [hyx])
    rw [e, map_pow, coeff_pow_char_pow_eq_zero_of_lt _ _ J (apply_lt_pow_degree_succ J) h0, coeff_C, if_neg h0]

theorem coeff_ringHom_apply_mem_coeffField (T : UltrametricSetting p η n n' j) (tay' : T.K' →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    (htc : ∀ x, constantCoeff (tay' x) = x) (htu : ∀ m, tay' (T.u m) = C (T.u m : P) + X m)
    (x : T.K') (J : Fin j →₀ ℕ) : coeff J (tay' x) ∈ T.K' := by
  have : CharP T.K' p := ⟨fun x => by
    rw [← CharP.cast_eq_zero_iff P p x]
    exact ⟨fun h => by simpa using congrArg Subtype.val h, fun h => Subtype.ext (by simpa using h)⟩⟩
  have hx := Desingularization.LogResolution.FiberSystems.TaylorLevelComponents.eq_sum_monomial_mul_levelComponents_pow (p := p) T.u T.opb J.degree x
  have hmon : ∀ e : Fin j → ℕ, tay' (Desingularization.LogResolution.FiberSystems.TaylorLevelComponents.monomial T.u e) =
      map T.K'.subtype (Desingularization.LogResolution.FiberSystems.TaylorLevelComponents.addXPow T.u e) := by
    intro e
    simp [Desingularization.LogResolution.FiberSystems.TaylorLevelComponents.monomial, Desingularization.LogResolution.FiberSystems.TaylorLevelComponents.addXPow, map_prod, map_pow, htu]
  rw [hx, map_sum, map_sum]
  refine T.K'.sum_mem fun I _ => ?_
  rw [map_mul, map_pow, hmon, Desingularization.LogResolution.FiberSystems.TaylorLevelComponents.coeff_mul_pow_char_pow (p := p) (J.degree + 1) _ _ J (apply_lt_pow_degree_succ J),
    htc, coeff_map]
  exact T.K'.mul_mem (SetLike.coe_mem _) (T.K'.pow_mem (SetLike.coe_mem _) _)

end
end Desingularization.LogResolution.DeckTransformations.PerfectSubfieldCoefficients

end PerfectSubfieldCoefficients

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

theorem taylorMapsCompatible_of_perfectBaseField {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (κ : QuotientKind) : TaylorMapsCompatible k p κ := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hv hfr hsj Y hsF heF hkap
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : CharP Y.P₀ p := charP_of_injective_algebraMap (algebraMap k Y.P₀).injective p
  have : IsAlgClosed Y.P₀ := Y.big₀.ac
  obtain ⟨hTay, hKK, hOnly⟩ :=
    Desingularization.LogResolution.AnalyticFrames.taylorProperties (k := k) (p := p) κ K P v G η n t s e' j hj hv hfr hsj Y hsF heF hkap
  refine ⟨?_, fun h => ⟨hKK h, hTay h _ rfl⟩, hOnly,
    fun x hx => PerfectSubfieldCoefficients.ringHom_apply_eq_C_of_mem_perfectSubfield Y.T.toUltrametricSetting Y.tay' Y.tay'_c x hx,
    fun x I => PerfectSubfieldCoefficients.coeff_ringHom_apply_mem_coeffField Y.T.toUltrametricSetting Y.tay' Y.tay'_c Y.tay'_u x I, ?_⟩
  · intro f f' I hf'
    let ξ' : Y.O →+* Y.KKj := Y.ξ.codRestrict Y.KKj Y.O_le
    have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (hasseDeriv I (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Y.P₀)) :=
      Desingularization.LogResolution.AnalyticFrames.RootComponentDecomposition.hasBoundedCoeffs_hasseDeriv I ((Y.O_eq _).1 f.2)
    have hT := Desingularization.LogResolution.AnalyticFrames.RootComponentDecomposition.coeff_taylor_eq_hasseDeriv (p := p) Y.O Y.O_eq Y.ξ (Y.tayj.comp ξ')
      (fun g => by rw [RingHom.comp_apply, Y.tayj_c]; rfl)
      (fun m hm => by
        have : ξ' ⟨X m, hm⟩ = Y.εj m := Subtype.ext ((Y.εj_eq m ⟨X m, hm⟩ rfl).symm)
        rw [RingHom.comp_apply, this, Y.tayj_ε, ← (Y.εj_eq m ⟨X m, hm⟩ rfl)])
      (fun x => IsAlgClosed.exists_pow_nat_eq x (Fact.out : p.Prime).pos) f I ((Y.O_eq _).2 hb)
    have e1 : (⟨Y.ξ f, Y.O_le f⟩ : Y.KKj) = ξ' f := rfl
    rw [e1, ← RingHom.comp_apply, hT]
    exact congrArg Y.ξ (Subtype.ext hf'.symm)
  · intro m x hx
    have hm : ((Fin.castLE hj m : Fin n) : ℕ) < j := by simp
    let b : Desingularization.NonarchimedeanAnalysis.FinBelow n j := ⟨Fin.castLE hj m, hm⟩
    let h : Y.S.M := ⟨t (Fin.castLE hj m), Y.S.base_mem b⟩
    have hxKj : (x : P) ∈ Y.Kj := by rw [Y.Kj_eq]; exact (le_sup_left : Y.T.K' ≤ _) x.2
    have hxKKj : (x : P) ∈ Y.KKj := Y.Kj_le hxKj
    have h1 : Y.tayj ⟨x, hxKKj⟩ = Y.S.Φ h := hTay h _ hx
    have h2 : Y.S.Φ h = baseToAll hj (baseMap Y.S hj m) :=
      Desingularization.LogResolution.AnalyticFrames.FiberAtZero.eq_baseToAll_fiberCoeff_zero_of_varsSubset hj (Y.S.base b)
    have h3 : baseMap Y.S hj m = subst Y.w (Y.β' m) := (Y.st.fac m).2
    have hw : HasSubst Y.w := hasSubst_of_constantCoeff_zero fun i => (Y.st.quot.1 i).2
    have hc : HasSubst Y.c := hasSubst_of_constantCoeff_zero fun i => (Y.c_int i).2
    have hst : HasSubst Y.T.st := hasSubst_of_constantCoeff_zero fun i => by
      rw [Y.T.st_eq, map_sub, Y.T.constantCoeff_taylor, constantCoeff_C, sub_self]
    have hupw : HasSubst fun i => baseToAll hj (Y.w i) := hasSubst_of_constantCoeff_zero fun i => by
      rw [Desingularization.LogResolution.AnalyticFrames.FiberAtZero.constantCoeff_baseToAll, (Y.st.quot.1 i).2]
    have hup : baseToAll hj (subst Y.w (Y.β' m)) = subst (fun i => baseToAll hj (Y.w i)) (Y.β' m) := by
      simp only [baseToAll]
      rw [subst_comp_subst_apply hw (Desingularization.LogResolution.AnalyticFrames.FiberAtZero.hasSubst_X_castLE hj)]
    have key : subst Y.T.st (Y.tay' x) = subst Y.T.st (Y.β' m) := by
      calc subst Y.T.st (Y.tay' x) = Y.T.taylor ⟨x, Y.T.le₂ x.2⟩ := (Y.tay'_eq x).symm
        _ = subst Y.c (Y.tayj ⟨x, hxKKj⟩) := Y.taylor_eq_subst_coordSeries_taylorCompleted ⟨x, hxKKj⟩ (Y.T.le₂ x.2)
        _ = subst Y.c (subst (fun i => baseToAll hj (Y.w i)) (Y.β' m)) := by rw [h1, h2, h3, hup]
        _ = subst (fun i => subst Y.c (baseToAll hj (Y.w i))) (Y.β' m) :=
          subst_comp_subst_apply hupw hc _
        _ = subst Y.T.st (Y.β' m) := by
          congr 1; funext i; exact (Y.w_eq i).symm
    have hbd : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Y.tay' x - Y.β' m) :=
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub ⟨‖x‖, Y.tay'_le x⟩ (Y.st.fac m).1
    have hs0 : subst Y.T.st (Y.tay' x - Y.β' m) = 0 := by
      rw [← coe_substAlgHom hst, map_sub, coe_substAlgHom hst, key, sub_self]
    have hiso := Y.T.st_iso _ hbd
    rw [hs0, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_zero] at hiso
    exact sub_eq_zero.1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_supNorm_eq_zero hbd hiso.symm)

end Desingularization.LogResolution.DeckTransformations
