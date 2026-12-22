module

public import Desingularization.LogResolution.IsometricExtensions.AdmissibleTupleGroup
public import Mathlib.GroupTheory.IndexNormal

@[expose] public section

section PrimePowerCardinality

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {Δ : Set (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)} {ρ : ℝ}

lemma evalPoint_idTuple_zero : evalPoint (idTuple : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) 0 = 0 := by
  rw [evalPoint_zero]; funext m; simp [idTuple]

lemma norm_evalTsum_sub_sub_constantCoeff_le (hΔ : IsFreeAutGroup Δ ρ) {δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hδ : δ ∈ Δ) {R : ℝ} (hR0 : 0 ≤ R)
    (hR1 : R ≤ 1) (hρ0 : 0 ≤ ρ) {y : Fin j → P} (hyD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y) (hy : ∀ m, ‖y m‖ ≤ R) (m : Fin j) :
    ‖Desingularization.NonarchimedeanAnalysis.evalTsum y (δ m) - y m - constantCoeff (δ m)‖ ≤ ρ * R := by
  set c := constantCoeff (δ m) with hc
  set g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := δ m - X m - C c with hg
  have hδb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (δ m) := hasBoundedCoeffs_of_hasIntegralCoeffs ((hΔ.aut δ hδ).1.1 m).1
  have hD : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (δ m - X m) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hδb (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m)
  have hgb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub hD (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C c)
  have hfil : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsCoeffBoundedPow R ρ 1 g := by
    intro J
    by_cases hJ : J = 0
    · subst hJ
      have : coeff (0 : Fin j →₀ ℕ) g = 0 := by
        rw [hg, coeff_zero_eq_constantCoeff_apply]; simp [hc]
      rw [this, norm_zero]; positivity
    · have hdeg : 1 - J.degree = 0 := by
        have : J.degree ≠ 0 := by
          intro h0; exact hJ ((Finsupp.degree_eq_zero_iff J).1 h0)
        omega
      rw [hdeg, pow_zero, mul_one]
      have : coeff J g = coeff J (δ m - X m) := by
        rw [hg, map_sub, coeff_C, if_neg hJ, sub_zero]
      rw [this]
      exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hD J).trans ((hΔ.aut δ hδ).2 m)
  have hev : Desingularization.NonarchimedeanAnalysis.evalTsum y (δ m) = y m + c + Desingularization.NonarchimedeanAnalysis.evalTsum y g := by
    have e : δ m = (X m + C c) + g := by rw [hg]; ring
    rw [e, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hyD (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_add (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C c)) hgb,
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add hyD (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C c), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C]
  rw [hev, show y m + c + Desingularization.NonarchimedeanAnalysis.evalTsum y g - y m - c = Desingularization.NonarchimedeanAnalysis.evalTsum y g by ring]
  simpa using Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_of_isCoeffBoundedPow hR0 hR1 hy hρ0 hfil

lemma nonneg_of_mem (hΔ : IsFreeAutGroup Δ ρ) {δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hδ : δ ∈ Δ) (m : Fin j) :
    0 ≤ ρ := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _).trans ((hΔ.aut δ hδ).2 m)

theorem natCast_eq_zero_of_pow_eq_one (hΔ : IsFreeAutGroup Δ ρ) (hρ : ρ < 1) (x : Δ) (n : ℕ)
    (hx : letI := group hΔ; x ≠ 1) (hn : letI := group hΔ; x ^ n = 1)
    (htriv : ∀ n : ℕ, (n : P) ≠ 0 → ‖(n : P)‖ = 1) : (n : P) = 0 := by
  letI := group hΔ
  set π : Fin j → P := fun m => constantCoeff (x.1 m) with hπ
  have hne : ∃ m, π m ≠ 0 := by
    by_contra h
    push Not at h
    apply hx
    apply Subtype.ext
    rw [coe_one]
    exact hΔ.free x.1 x.2 h
  obtain ⟨m₁, hm₁⟩ := hne
  haveI : Nonempty (Fin j) := ⟨m₁⟩
  obtain ⟨a₀, ha₀⟩ := Finite.exists_max fun m => ‖π m‖
  set R := ‖π a₀‖ with hR
  have hRpos : 0 < R := lt_of_lt_of_le (norm_pos_iff.2 hm₁) (ha₀ m₁)
  have hρ0 : 0 ≤ ρ := nonneg_of_mem hΔ x.2 m₁
  have hR1 : R < 1 := by
    have := (hΔ.aut x.1 x.2).1.1 a₀
    exact this.2
  have hπR : ∀ m, ‖π m‖ ≤ R := ha₀
  have hρR : ρ * R ≤ R := by nlinarith
  have key : ∀ t : ℕ, (∀ m, ‖evalPoint (x ^ t).1 0 m‖ ≤ R) ∧
      ‖evalPoint (x ^ t).1 0 a₀ - (t : P) * π a₀‖ ≤ ρ * R := by
    intro t
    induction t with
    | zero =>
      rw [pow_zero, coe_one, evalPoint_idTuple_zero]
      refine ⟨fun m => by simp [hRpos.le], by simp; positivity⟩
    | succ t ih =>
      rw [evalPoint_pow]
      set y := evalPoint (x ^ t).1 0 with hy
      have hyD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y := fun m => (ih.1 m).trans_lt hR1
      have he := fun m => norm_evalTsum_sub_sub_constantCoeff_le hΔ x.2 hRpos.le hR1.le hρ0 hyD ih.1 m
      refine ⟨fun m => ?_, ?_⟩
      · show ‖Desingularization.NonarchimedeanAnalysis.evalTsum y (x.1 m)‖ ≤ R
        have e : Desingularization.NonarchimedeanAnalysis.evalTsum y (x.1 m) = y m + π m + (Desingularization.NonarchimedeanAnalysis.evalTsum y (x.1 m) - y m - π m) := by ring
        rw [e]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((IsUltrametricDist.norm_add_le_max _ _).trans
          (max_le (ih.1 m) (hπR m))) ((he m).trans hρR))
      · show ‖Desingularization.NonarchimedeanAnalysis.evalTsum y (x.1 a₀) - ((t + 1 : ℕ) : P) * π a₀‖ ≤ ρ * R
        have e : Desingularization.NonarchimedeanAnalysis.evalTsum y (x.1 a₀) - ((t + 1 : ℕ) : P) * π a₀ =
            (y a₀ - (t : P) * π a₀) + (Desingularization.NonarchimedeanAnalysis.evalTsum y (x.1 a₀) - y a₀ - π a₀) := by
          push_cast; ring
        rw [e]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ih.2 (he a₀))
  have hn' := (key n).2
  rw [hn, coe_one, evalPoint_idTuple_zero] at hn'
  by_contra hne0
  have : ‖(0 : Fin j → P) a₀ - (n : P) * π a₀‖ = R := by
    simp [norm_mul, htriv n hne0, hR]
  rw [this] at hn'
  have : ρ * R < R := by nlinarith
  linarith

theorem card_eq_prime_pow (hΔ : IsFreeAutGroup Δ ρ) (hρ : ρ < 1) {p : ℕ} [Fact p.Prime] [CharP P p]
    (htriv : ∀ n : ℕ, (n : P) ≠ 0 → ‖(n : P)‖ = 1) : ∃ N : ℕ, Nat.card Δ = p ^ N := by
  letI := group hΔ
  haveI : Finite Δ := hΔ.fin.to_subtype
  refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' fun {d} hd hdvd => ?_⟩
  haveI := Fact.mk hd
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' d hdvd
  have h1 : x ≠ 1 := by
    intro h; rw [h, orderOf_one] at hx; exact hd.one_lt.ne hx
  have h2 : x ^ d = 1 := hx ▸ pow_orderOf_eq_one x
  have h3 := natCast_eq_zero_of_pow_eq_one hΔ hρ x d h1 h2 htriv
  rw [CharP.cast_eq_zero_iff P p] at h3
  exact ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) hd).1 h3).symm

end

end Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup

end PrimePowerCardinality

section JacobianAtOrigin

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]

lemma jacobianAtOrigin_eq_constantCoeff_jacobian (f : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : jacobianAtOrigin f = constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian f) := by
  unfold jacobianAtOrigin Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian
  rw [RingHom.map_det]
  congr 1
  ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  rw [← coeff_zero_eq_constantCoeff_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv]
  simp

lemma norm_jacobianAtOrigin_le_one {f : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (f m)) : ‖jacobianAtOrigin f‖ ≤ 1 := by
  rw [jacobianAtOrigin_eq_constantCoeff_jacobian]
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_constantCoeff_le_one_of_hasIntegralCoeffs (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasIntegralCoeffs_jacobian h)

lemma jacobianAtOrigin_comp [CompleteSpace P] {τ σ' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hτ : IsAdmissible τ)
    (h0 : ∀ m, constantCoeff (τ m) = 0) (hσ : IsAdmissible σ') : jacobianAtOrigin (comp τ σ') = jacobianAtOrigin σ' * jacobianAtOrigin τ := by
  obtain ⟨ρ', h0', h1', hτ', hσ'', -⟩ := exists_isAdmissibleSubst_of_isAdmissible hτ hσ (inOpenUnitPolydisc_zero (P := P))
  rw [jacobianAtOrigin_eq_constantCoeff_jacobian, jacobianAtOrigin_eq_constantCoeff_jacobian, jacobianAtOrigin_eq_constantCoeff_jacobian]
  show constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian fun a => Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (σ' a)) = _
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.jacobian_comp hτ' hσ'' h0' h1', map_mul,
    constantCoeff_comp hτ (hasBoundedCoeffs_of_hasIntegralCoeffs (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasIntegralCoeffs_jacobian fun m => (hσ m).1))]
  have : (fun m => constantCoeff (τ m)) = (0 : Fin j → P) := funext h0
  rw [this, evalTsum_zero]

lemma hasIntegralCoeffs_C {c : P} (hc : ‖c‖ ≤ 1) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (C c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := fun I => by
  rw [coeff_C]
  split_ifs
  · exact hc
  · simp

lemma isPolydiscAutomorphism_idTuple : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism (idTuple : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  have e : (idTuple : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = fun m => X m := rfl
  refine ⟨fun m => ⟨hasIntegralCoeffs_X m, by simp [idTuple]⟩, ?_⟩
  rw [e, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.jacobian_X]
  simp

lemma isAutFixingOrigin_X : IsAutFixingOrigin (fun m => X m : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :=
  ⟨isPolydiscAutomorphism_idTuple, fun m => constantCoeff_X m⟩

end

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] (p : ℕ)

lemma constantCoeff_artinSchreierSubst (hp : p ≠ 0) (a m : Fin j) (π : P) : constantCoeff (artinSchreierSubst p a π m) = 0 := by
  unfold artinSchreierSubst
  split_ifs <;> simp [constantCoeff_X, zero_pow hp]

lemma isAdmissible_artinSchreierSubst (hp : p ≠ 0) (a : Fin j) {π : P} (hπ : ‖π‖ ≤ 1) : IsAdmissible (artinSchreierSubst p a π) := by
  intro m
  refine ⟨?_, by rw [constantCoeff_artinSchreierSubst p hp]; simp⟩
  unfold artinSchreierSubst
  split_ifs
  · exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.integralSeries j P).sub_mem ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.integralSeries j P).pow_mem (hasIntegralCoeffs_X m) _)
      ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.integralSeries j P).mul_mem (hasIntegralCoeffs_C (by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hπ))
        (hasIntegralCoeffs_X m))
  · exact hasIntegralCoeffs_X m

lemma charP_polydiscSeries [CharP P p] : CharP (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) p :=
  charP_of_injective_algebraMap (algebraMap P (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)).injective p

lemma formalPartialDeriv_X (b m : Fin j) : Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = if b = m then 1 else 0 := by
  classical
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_eq_pderiv, pderiv_X]
  split_ifs <;> simp_all

lemma formalPartialDeriv_artinSchreierSubst [Fact p.Prime] [CharP P p] (a b m : Fin j) (π : P) :
    Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (artinSchreierSubst p a π m) = if b = m then (if m = a then -C (π ^ (p - 1)) else 1) else 0 := by
  classical
  have := charP_polydiscSeries (j := j) (P := P) p
  by_cases h : m = a
  · subst h
    rw [show artinSchreierSubst p m π m = X m ^ p - C (π ^ (p - 1)) * X m by simp [artinSchreierSubst], Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_eq_pderiv, map_sub,
      Derivation.leibniz, pderiv_pow, pderiv_C, ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.formalPartialDeriv_eq_pderiv, formalPartialDeriv_X]
    simp only [CharP.cast_eq_zero, zero_mul, smul_eq_mul]
    split_ifs <;> simp_all
  · rw [show artinSchreierSubst p a π m = X m by simp [artinSchreierSubst, h], formalPartialDeriv_X]
    simp [h]

lemma jacobian_artinSchreierSubst [Fact p.Prime] [CharP P p] (a : Fin j) (π : P) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (artinSchreierSubst p a π) = -C (π ^ (p - 1)) := by
  classical
  unfold Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian
  have : (Matrix.of fun m b => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (artinSchreierSubst p a π m)) =
      Matrix.diagonal (fun m => if m = a then -C (π ^ (p - 1)) else 1) := by
    ext m b
    rw [Matrix.of_apply, formalPartialDeriv_artinSchreierSubst, Matrix.diagonal_apply]
    by_cases h : m = b
    · subst h
      simp
    · rw [if_neg (Ne.symm h), if_neg h]
  rw [this, Matrix.det_diagonal]
  simp [Finset.prod_ite_eq']

lemma jacobianAtOrigin_artinSchreierSubst [Fact p.Prime] [CharP P p] (a : Fin j) (π : P) : jacobianAtOrigin (artinSchreierSubst p a π) = -π ^ (p - 1) := by
  rw [jacobianAtOrigin_eq_constantCoeff_jacobian, jacobian_artinSchreierSubst, map_neg, constantCoeff_C]

end

end Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup

end JacobianAtOrigin

section ArtinSchreierTowerExtension

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup

theorem exists_isArtinSchreierTower_succ {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {j : ℕ} {P : Type u} [NormedField P]
    [IsUltrametricDist P] [Algebra k P] [CharP P p] (hT : TowerProperties.{u} p) (hC : OrderPAutIsTranslation.{u} p)
    (hD : ConstantDisplacementOnQuotient k p) (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {Δ Γ Γ' : Set (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)}
    {ρ : ℝ} (hρ : ρ < 1) (hΔ : IsFreeAutGroup Δ ρ) (hβ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsHomogeneousEverywhere k β Δ) (hΓ : Γ ⊆ Δ) (hΓf : IsFreeAutGroup Γ ρ)
    {r : ℕ} {w σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hw : IsArtinSchreierTower p r w) (hinv : InvariantsAreSeriesIn Γ w) (hσ : σ ∈ Δ)
    (hσΓ : σ ∉ Γ) (hnorm : ∀ γ ∈ Γ, ∃ γ' ∈ Γ, ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp γ (σ m) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ (γ' m))
    (hord : ∀ m, (Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ)^[p] (w m) = w m)
    (hK : ∀ f, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → ((∀ δ ∈ Γ', Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ f = f) ↔ (∀ δ ∈ Γ, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ f = f) ∧ Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ f = f)) :
    ∃ w' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, IsArtinSchreierTower p (r + 1) w' ∧ InvariantsAreSeriesIn Γ' w' ∧ ‖jacobianAtOrigin w'‖ ≤ ρ ^ (p - 1) := by
  haveI := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hP.sph
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hM : IsMaximalValuedField P := ⟨hP.ac, hP.sph, hP.onto⟩
  obtain ⟨τ, a₀, hτA, hτw, hτ0, hτρ, hτd⟩ :=
    hD j P hP β Δ Γ ρ r w σ hρ hΔ hβ hΓ hΓf hw hinv hσ hσΓ hnorm
  obtain ⟨hwQ, hwI, hwC, -⟩ := hT j P hM r w hw
  have hw0 : ∀ m, constantCoeff (w m) = 0 := fun m => (hwQ.1 m).2
  have hwAd : IsAdmissible w := fun m => ⟨(hwQ.1 m).1, by rw [hw0]; simp⟩
  have hwS : HasSubst w := hasSubst_of_constantCoeff_zero hw0
  have hsc : ∀ g, subst w g = Desingularization.NonarchimedeanAnalysis.Polydisc.comp w g := fun g => (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hw0 g).symm
  have hτAd : IsAdmissible τ := isAdmissible_of_isPolydiscAutomorphism hτA
  have hσAd : IsAdmissible σ := isAdmissible_of_mem hΔ hσ
  have chain : ∀ g, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g → Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ (subst w g) = subst w (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ g) := by
    intro g hg
    rw [hsc, hsc, comp_comp hσAd hwAd hg, comp_comp hwAd hτAd hg]
    congr 1; funext m; show Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ (w m) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp w (τ m); rw [hτw, hsc]
  have inj : ∀ a b : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs a → Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs b → subst w a = subst w b → a = b := by
    intro a b ha hb h
    have hab := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub ha hb
    rw [← sub_eq_zero, ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_eq_zero_iff hab, ← (hwI _ hab).2, subst_sub hwS, h, sub_self,
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_zero]
  have iter : ∀ (i : ℕ) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g →
      Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs ((Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ)^[i] g) ∧ (Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ)^[i] (subst w g) = subst w ((Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ)^[i] g) := by
    intro i
    induction i with
    | zero => intro g hg; exact ⟨hg, rfl⟩
    | succ i ih =>
      intro g hg
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply, chain g hg]
      exact ih _ (hasBoundedCoeffs_comp hτAd hg)
  have hτp : ∀ m, (Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ)^[p] (X m) = X m := by
    intro m
    apply inj _ _ (iter p _ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m)).1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m)
    rw [← (iter p _ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m)).2, subst_X hwS, hord]
  obtain ⟨v, a, π, hv, hπ, hcyc, hinvτ⟩ := hC j P hM τ a₀ hτA hτ0 hτd hτp
  have hπne : π ≠ 0 := by
    intro h; rw [h, norm_zero] at hπ; exact hτ0 (norm_eq_zero.1 hπ.symm)
  have hπρ : ‖π‖ ≤ ρ := hπ ▸ hτρ
  have hπ1 : ‖π‖ < 1 := hπρ.trans_lt hρ
  have hASs : HasSubst (artinSchreierSubst p a π : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :=
    hasSubst_of_constantCoeff_zero (constantCoeff_artinSchreierSubst p hp0 a · π)
  set u₁ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun m => subst v (subst (artinSchreierSubst p a π : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
    with hu₁def
  have hu₁ : IsArtinSchreierTower p 1 u₁ :=
    IsArtinSchreierTower.step 0 v a π (fun m => X m) (IsArtinSchreierTower.base v hv) hπne hπ1 isAutFixingOrigin_X
  have hu₁eq : (fun m => subst v (artinSchreierSubst p a π m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) = u₁ := by
    funext m; simp only [hu₁def]; rw [subst_X hASs]
  obtain ⟨huQ, huI, -, -⟩ := hT j P hM 1 u₁ hu₁
  have hu0 : ∀ m, constantCoeff (u₁ m) = 0 := fun m => (huQ.1 m).2
  have huS : HasSubst u₁ := hasSubst_of_constantCoeff_zero hu0
  have huAd : IsAdmissible u₁ := fun m => ⟨(huQ.1 m).1, by rw [hu0]; simp⟩
  refine ⟨fun m => subst w (u₁ m), hwC 1 u₁ hu₁, ?_, ?_⟩
  · intro f hf
    constructor
    · intro hfi
      obtain ⟨hΓi, hσi⟩ := (hK f hf).1 hfi
      obtain ⟨g, hg, rfl⟩ := (hinv f hf).1 hΓi
      have h1 : Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ g = g := inj _ _ (hasBoundedCoeffs_comp hτAd hg) hg (by rw [← chain g hg, hσi])
      obtain ⟨h, hh, rfl⟩ := (hinvτ g hg).1 (by
        intro δ hδ; rw [Set.mem_singleton_iff.1 hδ]; exact h1)
      refine ⟨h, hh, ?_⟩
      rw [hu₁eq, subst_comp_subst_apply huS hwS]
    · rintro ⟨h, hh, rfl⟩
      have hgb := (huI h hh).1
      rw [← subst_comp_subst_apply huS hwS] at hf ⊢
      apply (hK _ hf).2
      refine ⟨(hinv _ hf).2 ⟨_, hgb, rfl⟩, ?_⟩
      rw [chain _ hgb, (hinvτ _ hgb).2 ⟨h, hh, by rw [hu₁eq]⟩ τ rfl]
  · have hv0 : ∀ m, constantCoeff (v m) = 0 := hv.2
    have hvAd : IsAdmissible v := isAdmissible_of_isPolydiscAutomorphism hv.1
    have e1 : (fun m => subst w (u₁ m)) = comp w u₁ := by
      funext m; exact hsc _
    have e2 : u₁ = comp v (artinSchreierSubst p a π) := by
      rw [← hu₁eq]; funext m; exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hv0 _).symm
    rw [e1, jacobianAtOrigin_comp hwAd hw0 huAd, e2, jacobianAtOrigin_comp hvAd hv0 (isAdmissible_artinSchreierSubst p hp0 a hπ1.le), jacobianAtOrigin_artinSchreierSubst,
      norm_mul, norm_mul, norm_neg, norm_pow]
    have hlv : ‖jacobianAtOrigin v‖ = 1 := by rw [jacobianAtOrigin_eq_constantCoeff_jacobian]; exact hv.1.2
    rw [hlv, mul_one]
    have hlw := norm_jacobianAtOrigin_le_one fun m => (hwQ.1 m).1
    calc ‖π‖ ^ (p - 1) * ‖jacobianAtOrigin w‖ ≤ ‖π‖ ^ (p - 1) * 1 :=
          mul_le_mul_of_nonneg_left hlw (pow_nonneg (norm_nonneg _) _)
      _ ≤ ρ ^ (p - 1) := by rw [mul_one]; exact pow_le_pow_left₀ (norm_nonneg _) hπρ _

end Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup

end ArtinSchreierTowerExtension

section SeriesTuples

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup

section
variable {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P]
  {Δ : Set (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)} {ρ : ℝ}

noncomputable def seriesTuples (hΔ : IsFreeAutGroup Δ ρ) (H : @Subgroup Δ (group hΔ)) : Set (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :=
  Subtype.val '' (H : Set Δ)

lemma seriesTuples_subset (hΔ : IsFreeAutGroup Δ ρ) (H : @Subgroup Δ (group hΔ)) : seriesTuples hΔ H ⊆ Δ := by
  rintro _ ⟨x, -, rfl⟩
  exact x.2

lemma val_mem_seriesTuples_iff (hΔ : IsFreeAutGroup Δ ρ) (H : @Subgroup Δ (group hΔ)) (x : Δ) :
    x.1 ∈ seriesTuples hΔ H ↔ x ∈ H := by
  constructor
  · rintro ⟨y, hy, hyx⟩
    rwa [← Subtype.ext hyx]
  · intro h
    exact ⟨x, h, rfl⟩

lemma isFreeAutGroup_seriesTuples (hΔ : IsFreeAutGroup Δ ρ) (H : @Subgroup Δ (group hΔ)) : IsFreeAutGroup (seriesTuples hΔ H) ρ := by
  letI := group hΔ
  refine ⟨hΔ.fin.subset (seriesTuples_subset hΔ H), ⟨1, H.one_mem, rfl⟩,
    fun δ hδ => hΔ.aut δ (seriesTuples_subset hΔ H hδ), ?_,
    fun δ hδ h0 => hΔ.free δ (seriesTuples_subset hΔ H hδ) h0⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact ⟨x * y, H.mul_mem hx hy, rfl⟩

lemma forall_mem_seriesTuples_comp_eq_iff_le_stabilizer (hΔ : IsFreeAutGroup Δ ρ) (H : @Subgroup Δ (group hΔ)) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) :
    (∀ δ ∈ seriesTuples hΔ H, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ f = f) ↔ H ≤ stabilizer hΔ f hf := by
  constructor
  · intro h x hx
    exact h x.1 ⟨x, hx, rfl⟩
  · rintro h _ ⟨x, hx, rfl⟩
    exact h hx

lemma invariantsAreSeriesIn_seriesTuples_bot (hΔ : IsFreeAutGroup Δ ρ) :
    InvariantsAreSeriesIn (seriesTuples hΔ (@Bot.bot _ (@Subgroup.instBot Δ (group hΔ)))) (fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) := by
  letI := group hΔ
  intro f hf
  refine iff_of_true ?_ ⟨f, hf, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [Subgroup.mem_bot.1 hx, coe_one]
    exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self f
  · rw [subst_self]
    rfl

end

end Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup

end SeriesTuples

section ArtinSchreierTowerOfPGroup

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

universe u
namespace Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup

theorem exists_isArtinSchreierTower_of_card_eq_pow {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] {j : ℕ} {P : Type u}
    [NormedField P] [IsUltrametricDist P] [Algebra k P] [CharP P p] [CompleteSpace P]
    (hT : TowerProperties.{u} p) (hC : OrderPAutIsTranslation.{u} p) (hD : ConstantDisplacementOnQuotient k p) (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P)
    {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {Δ : Set (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)} {ρ : ℝ} (hρ : ρ < 1) (hΔ : IsFreeAutGroup Δ ρ)
    (hβ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsHomogeneousEverywhere k β Δ) {N : ℕ} (hN : Nat.card Δ = p ^ N) :
    ∀ n ≤ N, ∃ H : @Subgroup Δ (group hΔ), Nat.card H = p ^ n ∧ ∃ w : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P,
      IsArtinSchreierTower p n w ∧ InvariantsAreSeriesIn (seriesTuples hΔ H) w ∧ (n ≠ 0 → ‖jacobianAtOrigin w‖ ≤ ρ ^ (p - 1)) := by
  letI := group hΔ
  haveI : Finite Δ := hΔ.fin.to_subtype
  have pp : p.Prime := Fact.out
  have hM : IsMaximalValuedField P := ⟨hP.ac, hP.sph, hP.onto⟩
  intro n
  induction n with
  | zero =>
    intro _
    exact ⟨⊥, by simp, fun m => X m, IsArtinSchreierTower.base _ isAutFixingOrigin_X, invariantsAreSeriesIn_seriesTuples_bot hΔ, fun h => absurd rfl h⟩
  | succ n ih =>
    intro hn
    obtain ⟨H, hH, w, hw, hinv, -⟩ := ih (by omega)
    obtain ⟨K, hK, hHK⟩ := Sylow.exists_subgroup_card_pow_succ
      (by rw [hN]; exact pow_dvd_pow p hn) hH
    have hlt : H < K := by
      refine lt_of_le_of_ne hHK fun h => ?_
      rw [h, hK] at hH
      have := Nat.pow_right_injective pp.two_le hH
      omega
    obtain ⟨σ, hσK, hσH⟩ := SetLike.exists_of_lt hlt
    set Nn := H.subgroupOf K with hNn
    have hNcard : Nat.card Nn = p ^ n := by
      rw [← hH]; exact Nat.card_congr (Subgroup.subgroupOfEquivOfLe hHK).toEquiv
    have hidx : Nn.index = p := by
      have := Nn.card_mul_index
      rw [hNcard, hK, pow_succ] at this
      exact Nat.eq_of_mul_eq_mul_left (pow_pos pp.pos n) this
    have hnormal : Nn.Normal := Subgroup.normal_of_index_eq_minFac_card
      (by rw [hidx, hK, Nat.Prime.pow_minFac pp (by omega)])
    have hσp : σ ^ p ∈ H := by
      have h1 : ((QuotientGroup.mk (⟨σ, hσK⟩ : K) : K ⧸ Nn)) ^ p = 1 := by
        rw [← hidx]; exact pow_card_eq_one'
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf] at h1
      simpa using h1
    have hnorm : ∀ γ ∈ seriesTuples hΔ H, ∃ γ' ∈ seriesTuples hΔ H, ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp γ (σ.1 m) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ.1 (γ' m) := by
      rintro _ ⟨x, hx, rfl⟩
      have hxN : (⟨x, hHK hx⟩ : K) ∈ Nn := by rw [Subgroup.mem_subgroupOf]; exact hx
      have hc := hnormal.conj_mem _ hxN (⟨σ, hσK⟩ : K)⁻¹
      rw [Subgroup.mem_subgroupOf, inv_inv] at hc
      simp only [Subgroup.coe_mul, Subgroup.coe_inv] at hc
      refine ⟨(σ⁻¹ * x * σ).1, ⟨_, hc, rfl⟩, fun m => ?_⟩
      have e : x * σ = σ * (σ⁻¹ * x * σ) := by group
      exact congrFun (congrArg Subtype.val e) m
    have hσΓ : σ.1 ∉ seriesTuples hΔ H := fun h => hσH ((val_mem_seriesTuples_iff hΔ H σ).1 h)
    obtain ⟨hwQ, -, -, -⟩ := hT j P hM n w hw
    have hord : ∀ m, (Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ.1)^[p] (w m) = w m := by
      intro m
      have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (w m) := hasBoundedCoeffs_of_hasIntegralCoeffs (hwQ.1 m).1
      rw [← comp_pow hΔ σ hb p]
      have hwS : HasSubst w := hasSubst_of_constantCoeff_zero fun m => (hwQ.1 m).2
      have := (hinv (w m) hb).2 ⟨X m, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m, (subst_X hwS m).symm⟩
      exact this _ ⟨σ ^ p, hσp, rfl⟩
    have hKc : ∀ f, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f → ((∀ δ ∈ seriesTuples hΔ K, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ f = f) ↔
        (∀ δ ∈ seriesTuples hΔ H, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ f = f) ∧ Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ.1 f = f) := by
      intro f hf
      rw [forall_mem_seriesTuples_comp_eq_iff_le_stabilizer hΔ K hf, forall_mem_seriesTuples_comp_eq_iff_le_stabilizer hΔ H hf]
      constructor
      · intro h; exact ⟨hHK.trans h, h hσK⟩
      · rintro ⟨h1, h2⟩
        have hLK : H ⊔ Subgroup.zpowers σ ≤ K := sup_le hHK ((Subgroup.zpowers_le).2 hσK)
        have hLeSupZpowers : H ≤ H ⊔ Subgroup.zpowers σ := le_sup_left
        have hσL : σ ∈ H ⊔ Subgroup.zpowers σ := (le_sup_right : Subgroup.zpowers σ ≤ _)
          (Subgroup.mem_zpowers σ)
        obtain ⟨e, he, hLc⟩ := (Nat.dvd_prime_pow pp).1 (hK ▸ Subgroup.card_dvd_of_le hLK)
        have hne : n ≤ e := by
          have := Subgroup.card_dvd_of_le hLeSupZpowers
          rw [hH, hLc] at this
          exact (Nat.pow_dvd_pow_iff_le_right pp.one_lt).1 this
        have hKL : K = H ⊔ Subgroup.zpowers σ := by
          rcases Nat.lt_or_ge e (n + 1) with h | h
          · have he' : e = n := by omega
            have heq := Subgroup.eq_of_le_of_card_ge hLeSupZpowers (by rw [hLc, hH, he'])
            exact absurd (by rw [heq]; exact hσL) hσH
          · symm
            exact Subgroup.eq_of_le_of_card_ge hLK
              (by rw [hK, hLc]; exact Nat.pow_le_pow_right pp.pos h)
        rw [hKL]; exact sup_le h1 ((Subgroup.zpowers_le).2 h2)
    obtain ⟨w', hw', hinv', hlin⟩ := exists_isArtinSchreierTower_succ hT hC hD hP hρ hΔ hβ (seriesTuples_subset hΔ H) (isFreeAutGroup_seriesTuples hΔ H)
      hw hinv σ.2 hσΓ hnorm hord hKc
    exact ⟨K, hK, w', hw', hinv', fun _ => hlin⟩

end Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup

end ArtinSchreierTowerOfPGroup

section QuotientIsTower

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems.AdmissibleSeriesGroup

universe u
namespace Desingularization.LogResolution.FiberSystems

theorem quotientIsTower_of_towerProperties {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hT : TowerProperties.{u} p) (hC : OrderPAutIsTranslation.{u} p) (hD : ConstantDisplacementOnQuotient k p) : QuotientIsTower k p := by
  intro j P _ _ _ hP β Δ ρ hρ hΔ hβ
  haveI := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hP.sph
  haveI : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  letI := group hΔ
  haveI : Finite Δ := hΔ.fin.to_subtype
  have htriv : ∀ n : ℕ, (n : P) ≠ 0 → ‖(n : P)‖ = 1 := by
    intro n hn
    rw [← map_natCast (algebraMap k P)] at hn ⊢
    exact hP.triv _ fun h => hn (by rw [h, map_zero])
  obtain ⟨N, hN⟩ := card_eq_prime_pow hΔ hρ htriv
  obtain ⟨H, hH, w, hw, hinv, hlin⟩ := exists_isArtinSchreierTower_of_card_eq_pow hT hC hD hP hρ hΔ hβ hN N le_rfl
  have htop : H = ⊤ := Subgroup.eq_top_of_card_eq H (by rw [hH, hN])
  have hs : seriesTuples hΔ H = Δ := by
    rw [htop]; simp [seriesTuples]
  refine ⟨N, w, hw, ?_, hs ▸ hinv, hlin⟩
  rw [← hΔ.fin.cast_ncard_eq, ← Nat.card_coe_set_eq, hN]

end Desingularization.LogResolution.FiberSystems

end QuotientIsTower
