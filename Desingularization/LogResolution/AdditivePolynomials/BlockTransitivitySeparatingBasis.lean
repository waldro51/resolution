module

public import Desingularization.LogResolution.AdditivePolynomials.UltrametricSetting
public import Desingularization.CompleteValuedFields.SupNormEvalTsum
public import Desingularization.LogResolution.UniformizationStates.OrthoPBasis
public import Desingularization.LogResolution.AdditivePolynomials.SeparatingPBasis
public import Desingularization.LogResolution.AdditivePolynomials.BlockJacobian
public import Desingularization.LogResolution.AdditivePolynomials.TangentModelTriangularAutomorphism
public import Desingularization.LogResolution.AdditivePolynomials.SupportedBelow
public import Desingularization.LogResolution.AdditivePolynomials.ResidueFieldCardinality

@[expose] public section

section ExtensionByZero

open MvPowerSeries
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AnalyticFrames.BlockHomogeneity
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section

theorem completeSpace_of_sphericallyComplete {F : Type*} [PseudoMetricSpace F] (h : Desingularization.AbsorbingWords.SphericallyComplete F) :
    CompleteSpace F := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  choose M hM using fun n : ℕ => Metric.cauchySeq_iff'.1 hu (1 / ((n : ℝ) + 1)) (by positivity)
  obtain ⟨z, hz⟩ := h (Set.range fun n : ℕ => (u (M n), 1 / ((n : ℝ) + 1))) (Set.range_nonempty _) (by
    rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩
    exact ⟨u (max (M n) (M m)), (hM n _ (le_max_left _ _)).le, (hM m _ (le_max_right _ _)).le⟩)
  refine ⟨z, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
  refine ⟨M n, fun m hm => ?_⟩
  have h1 := hM n m hm
  have h2 : dist z (u (M n)) ≤ 1 / ((n : ℝ) + 1) := Set.mem_iInter₂.1 hz _ ⟨n, rfl⟩
  have := dist_triangle_right (u m) z (u (M n))
  linarith

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {n j : ℕ}

lemma baseToAll_C (hj : j ≤ n) (c : P) : baseToAll hj (C c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = C c := by
  classical
  ext I
  rw [coeff_baseToAll, coeff_C]
  by_cases hI : IsSupportedBelow j I
  · rw [if_pos hI, coeff_C]
    by_cases h0 : I = 0
    · subst h0; rw [if_pos rfl, if_pos]; ext m; simp [restrictBase_apply]
    · rw [if_neg h0, if_neg]; intro h; apply h0; rw [← mapDomain_castLE_restrictBase hj hI, h, Finsupp.mapDomain_zero]
  · rw [if_neg hI, coeff_C, if_neg]; rintro rfl; exact hI (fun m hm => by simp at hm)

lemma monomialSubst_single {k : ℕ} (τ : Fin k → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries k P) (s : Fin k) (e : ℕ) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst τ (Finsupp.single s e) = τ s ^ e := by
  unfold Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst; exact Finsupp.prod_single_index (by simp)

lemma baseToAll_injective (hj : j ≤ n) : Function.Injective (baseToAll (P := P) hj) := by
  intro f g h; ext d; rw [← coeff_mapDomain_castLE_baseToAll hj f d, h, coeff_mapDomain_castLE_baseToAll]

lemma map_baseToAll (hj : j ≤ n) (g : P →+* P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : map g (baseToAll hj f) = baseToAll hj (map g f) := by
  ext I; rw [coeff_map, coeff_baseToAll, coeff_baseToAll]; split_ifs <;> simp [coeff_map]

lemma monomialSubst_mapDomain_castLE (hj : j ≤ n) (A : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) (B : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    (hA : ∀ m, A (Fin.castLE hj m) = baseToAll hj (B m)) (d : Fin j →₀ ℕ) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst A (Finsupp.mapDomain (Fin.castLE hj) d) = baseToAll hj (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst B d) := by
  classical
  induction d using Finsupp.induction with
  | zero => simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst_zero, ← baseToAllHom_apply]
  | single_add a b f ha hb ih =>
    rw [Finsupp.mapDomain_add, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst_add, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst_add, ih, Finsupp.mapDomain_single,
      monomialSubst_single, monomialSubst_single, hA, ← baseToAllHom_apply, ← baseToAllHom_apply, ← baseToAllHom_apply,
      map_mul, map_pow]

variable [CompleteSpace P]

lemma compose_baseToAll (hj : j ≤ n) {A : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} {B : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hA : ∀ m, A (Fin.castLE hj m) = baseToAll hj (B m)) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.comp A (baseToAll hj f) = baseToAll hj (Desingularization.NonarchimedeanAnalysis.Polydisc.comp B f) := by
  ext J
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp, coeff_baseToAll]
  rw [← (Finsupp.mapDomain_injective (castLE_injective hj)).tsum_eq (f := fun I =>
    coeff I (baseToAll hj f) * coeff J (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialSubst A I))]
  · simp only [coeff_mapDomain_castLE_baseToAll, monomialSubst_mapDomain_castLE hj A B hA]
    split_ifs with hJ
    · rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_comp]
      congr 1; funext d; rw [coeff_baseToAll, if_pos hJ]
    · simp [coeff_baseToAll, hJ]
  · intro I hI
    rw [Function.mem_support] at hI
    by_cases h : IsSupportedBelow j I
    · exact ⟨restrictBase hj I, mapDomain_castLE_restrictBase hj h⟩
    · exact absurd (by rw [coeff_baseToAll, if_neg h, zero_mul]) hI

lemma compose_C_add_X {ρ : ℝ} {τ : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P} (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (c : P) (m : Fin n) : Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (C c + X m) = C c + τ m := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add hτ hρ0 hρ1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C c) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X]

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] [CompleteSpace P] {n j : ℕ}

def extendByZero (c : Fin j → P) : Fin n → P := fun i => if h : (i : ℕ) < j then c ⟨i, h⟩ else 0

lemma extendByZero_castLE (hj : j ≤ n) (c : Fin j → P) (m : Fin j) : extendByZero (n := n) c (Fin.castLE hj m) = c m := by
  simp [extendByZero, m.2]

lemma inOpenUnitPolydisc_extendByZero {c : Fin j → P} (hc : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc c) : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (extendByZero (n := n) c) := by
  intro i; unfold extendByZero; split_ifs
  · exact hc _
  · simp

lemma map_extendByZero (g : P →+* P) (c : Fin j → P) : (fun i => g (extendByZero (n := n) c i)) = extendByZero (fun m => g (c m)) := by
  funext i; unfold extendByZero; split_ifs <;> simp

lemma map_monomialEval {σ : Type} (g : P →+* P) (b : σ → P) (I : σ →₀ ℕ) :
    g (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval b I) = Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (fun i => g (b i)) I := by
  unfold Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval Finsupp.prod; rw [map_prod]; simp [map_pow]

lemma evalTsum_map {g : P →+* P} (hg : ∀ x, ‖g x‖ = ‖x‖) {b : Fin n → P} (hb : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b) {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P}
    (hf : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs f) : Desingularization.NonarchimedeanAnalysis.evalTsum (fun i => g (b i)) (map g f) = g (Desingularization.NonarchimedeanAnalysis.evalTsum b f) := by
  have hcont : Continuous g := (AddMonoidHomClass.isometry_of_norm g hg).continuous
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.summable_coeff_mul_monomialEval hb hf).hasSum.map g hcont).tsum_eq.symm]
  congr 1; funext I
  simp only [Function.comp, map_mul, coeff_map, map_monomialEval]

lemma monomialEval_extendByZero_mapDomain (hj : j ≤ n) (c : Fin j → P) (d : Fin j →₀ ℕ) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (extendByZero (n := n) c) (Finsupp.mapDomain (Fin.castLE hj) d) = Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval c d := by
  unfold Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval
  rw [Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  simp [extendByZero_castLE]

lemma evalTsum_baseToAll_extendByZero (hj : j ≤ n) (c : Fin j → P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :
    Desingularization.NonarchimedeanAnalysis.evalTsum (extendByZero (n := n) c) (baseToAll hj f) = Desingularization.NonarchimedeanAnalysis.evalTsum c f := by
  rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_eq,
    ← (Finsupp.mapDomain_injective (castLE_injective hj)).tsum_eq (f := fun I =>
      coeff I (baseToAll hj f) * Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.monomialEval (extendByZero (n := n) c) I)]
  · simp only [coeff_mapDomain_castLE_baseToAll, monomialEval_extendByZero_mapDomain]
  · intro I hI
    rw [Function.mem_support] at hI
    by_cases h : IsSupportedBelow j I
    · exact ⟨restrictBase hj I, mapDomain_castLE_restrictBase hj h⟩
    · exact absurd (by rw [coeff_baseToAll, if_neg h, zero_mul]) hI

end

end Desingularization.LogResolution.AnalyticFrames.BlockHomogeneity

end ExtensionByZero

section BlockTransitivity

open MvPowerSeries
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AnalyticFrames.BlockHomogeneity
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K}

noncomputable def mapAlgHom (g : P ≃ₐ[k] P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P :=
  { MvPowerSeries.map (g : P →+* P) with
    commutes' := fun c => by
      simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
        MonoidHom.coe_coe, MvPowerSeries.algebraMap_apply, MvPowerSeries.map_C]
      simp }

lemma mapAlgHom_apply (g : P ≃ₐ[k] P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) : mapAlgHom g f = map (g : P →+* P) f := rfl

lemma smul_eq_C_mul (c : P) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) : c • f = C c * f := by
  ext I
  simp [coeff_C_mul]

noncomputable def mapIsometry (S : TangentModelData p η t j) (g : P ≃ₐ[k] P) (hg : ∀ x, ‖g x‖ = ‖x‖) :
    TangentModelData p ((g : P →ₐ[k] P).comp η) t j where
  M := S.M
  a := S.a
  pow_mem := S.pow_mem
  base_mem := S.base_mem
  Φ := (mapAlgHom g).comp S.Φ
  vc :=
    { const := fun h => by
        simp only [AlgHom.comp_apply, mapAlgHom_apply, MvPowerSeries.constantCoeff_map, S.vc.const h]
        rfl
      contr := fun h I => by
        simp only [AlgHom.comp_apply, mapAlgHom_apply, coeff_map]
        rw [show ∀ x, ‖(g : P →+* P) x‖ = ‖x‖ from hg]
        exact (S.vc.contr h I).trans (le_of_eq (hg _).symm)
      gen := fun N m c hc => by
        obtain ⟨r, h, a, hb, hco⟩ := S.vc.gen N m c hc
        refine ⟨r, h, fun s => g (a s), fun s => ?_, fun I hI => ?_⟩
        · show ‖g (a s)‖ * ‖g (η ((h s : K)))‖ ≤ c
          rw [hg, hg]; exact hb s
        · have e : ∑ s, g (a s) • (mapAlgHom g).comp S.Φ (h s) = map (g : P →+* P) (∑ s, a s • S.Φ (h s)) := by
            rw [map_sum]; congr 1; funext s
            rw [AlgHom.comp_apply, mapAlgHom_apply, smul_eq_C_mul, smul_eq_C_mul, map_mul, MvPowerSeries.map_C]; rfl
          rw [e, coeff_map, hco I hI]
          classical
          rw [coeff_X]; split_ifs <;> simp }
  base := fun m I hI => S.base m I (by
    intro h0; apply hI
    simp only [AlgHom.comp_apply, mapAlgHom_apply, coeff_map, h0, map_zero])

end

section
variable {k : Type u} [Field k] {p : ℕ}

lemma hasIntegralCoeffs_C_add {m : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] {c : P} (hc : ‖c‖ ≤ 1)
    {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (C c + f) := fun I => by
  classical
  rw [map_add, coeff_C]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (hf I))
  split_ifs <;> simp [hc]

lemma jacobian_C_add {m : ℕ} {P : Type u} [NormedField P] (c : Fin m → P) (F : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m P) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (fun l => C (c l) + F l) = Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian F := by
  unfold Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian
  refine congrArg Matrix.det (Matrix.ext fun a b => ?_)
  ext I
  show ((I b + 1 : ℕ) : P) * coeff _ (C (c a) + F a) = ((I b + 1 : ℕ) : P) * coeff _ (F a)
  rw [map_add, coeff_C, if_neg (by simp), zero_add]

theorem isometriesTransitiveOnBlocks_of_isometriesPermuteFibers [Desingularization.PerfectBaseField k] [hp : Fact p.Prime] [CharP k p] (hT : TangentModelsDifferByTriangularAut k p) (hP : IsometriesPermuteFibersOfSeparatingBasis k p)
    {K P : Type u} [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    (v : Valuation K ℝ≥0) (G : GroundField p K v) (η : K →ₐ[k] P) (hvff : ∃ x : K, v x ≠ 0 ∧ v x ≠ 1)
    (hth : Desingularization.LogResolution.ThickLocalUniformization.IsThick p v) (hv : ∀ g, ‖η g‖ = v g) (hsm : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range η)) {n : ℕ} (t : Fin n → K) {j : ℕ} (hj : j ≤ n) (S : TangentModelData p η t j) (hBig : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P)
    (ht : IsSeparatingBasis k t) : IsometriesTransitiveOnBlocks S hj := by
  intro g a hgiso ha hga
  have : CompleteSpace P := completeSpace_of_sphericallyComplete hBig.sph
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have hgiso' : ∀ x, ‖(g : P →+* P) x‖ = ‖x‖ := hgiso
  have hv₁ : ∀ x, ‖((g : P →ₐ[k] P).comp η) x‖ = v x := fun x => by
    show ‖g (η x)‖ = v x
    rw [hgiso, hv]
  obtain ⟨-, hT2⟩ := hT K P v G η hvff hth hv hsm n t j hj hBig ht
  obtain ⟨Q, S'', hM'', hQn, hQ, hΦ''⟩ := hT2 S a ha
  have hQη : Q = (g : P →ₐ[k] P).comp η := by
    ext x
    apply iterateFrobenius_inj P p S.a
    rw [iterateFrobenius_def, iterateFrobenius_def, ← map_pow, ← map_pow]
    have hx := S.pow_mem x
    rw [show x ^ p ^ S.a = ((⟨x ^ p ^ S.a, hx⟩ : S.M) : K) from rfl, hQ, ← hga]
    rfl
  subst hQη
  obtain ⟨hT1, -⟩ := hT K P v G ((g : P →ₐ[k] P).comp η) hvff hth hv₁
    (Desingularization.LogResolution.AnalyticFrames.IsometryResidueCardinal.cardLtResidueField_range_comp_of_isometry η (g : P →ₐ[k] P) hgiso hsm) n t j hj hBig ht
  let Sg := mapIsometry S g hgiso
  obtain ⟨τ, τu, hτ, hτu, hτ0, hτup, hsub⟩ := hT1 S'' Sg (by rw [hM'']; rfl)
  obtain ⟨ρ, hρ0, hρ1, hρa⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le ha
  have hτA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ := fun m => ⟨(hτ.1 m).1, by rw [hτ0, norm_zero]; exact hρ0⟩
  have hrA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ (fun l => C (a l) + X l) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_translateSubst hρ1.le hρa
  set σ' : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P := fun l => C (a l) + τ l with hσ'
  have hσA : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ σ' := fun m =>
    ⟨hasIntegralCoeffs_C_add (ha m).le (hτ.1 m).1, by simp [σ', hτ0, hρa m]⟩
  have hrel : ∀ h : S.M, map (g : P →+* P) (S.Φ h) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ' (S.Φ h) := by
    intro h
    have e1 := hsub ⟨h, by rw [hM'']; exact h.2⟩ h rfl
    have e2 := hΦ'' h ⟨h, by rw [hM'']; exact h.2⟩ rfl
    rw [e2] at e1
    change map (g : P →+* P) (S.Φ h) = _ at e1
    rw [e1, ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hτ0, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp hτA hrA hρ0 hρ1 (hasBoundedCoeffs_coordinateSeries S h)]
    congr 1
    funext l
    exact compose_C_add_X hτA hρ0 hρ1 (a l) l
  let τb : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun m => C (a (Fin.castLE hj m)) + τu m
  have hτu0 : ∀ m, constantCoeff (τu m) = 0 := fun m => by
    rw [← constantCoeff_baseToAll hj, ← hτup, hτ0]
  have hσb : ∀ m, σ' (Fin.castLE hj m) = baseToAll hj (τb m) := fun m => by
    simp only [σ', τb]
    rw [hτup, ← baseToAllHom_apply, ← baseToAllHom_apply, map_add, baseToAllHom_apply, baseToAllHom_apply, baseToAll_C]
  refine ⟨τb, ⟨fun m => ⟨hasIntegralCoeffs_C_add (ha _).le (hτu.1 m).1, by simp [τb, hτu0, ha]⟩,
    by rw [jacobian_C_add]; exact hτu.2⟩, fun m => by simp [τb, hτu0], fun m => ?_, fun a₀ ha₀ r c h => ?_⟩
  · apply baseToAll_injective hj
    rw [← compose_baseToAll hj hσb, ← coordinateSeries_base_eq_baseToAll S hj m, ← hrel, coordinateSeries_base_eq_baseToAll S hj m, map_baseToAll]
  · have hFiberPreserved := (hP K P v G η hvff hth hv hsm n t j hj S hBig ht).1 g a hgiso ha hga
    have hga0 : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun m => g (a₀ m) := fun m => by rw [hgiso]; exact ha₀ m
    obtain ⟨ρ2, hρ20, hρ21, hρ2a, hρ2b⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_norm_le_of_two_inOpenUnitPolydisc ha (inOpenUnitPolydisc_extendByZero (n := n) hga0)
    have hσA2 : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ2 σ' := fun m => ⟨(hσA m).1, by simp [σ', hτ0]; exact hρ2a m⟩
    let b : Fin n → P := extendByZero (n := n) a₀
    let b' : Fin n → P := fun m => Desingularization.NonarchimedeanAnalysis.evalTsum (extendByZero (n := n) fun i => g (a₀ i)) (σ' m)
    have hb : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b := inOpenUnitPolydisc_extendByZero ha₀
    have hb' : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b' := fun m =>
      (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_apply_le hσA2 hρ20 hρ21.le hρ2b m).trans_lt hρ21
    have hgb : (fun i => (g : P →+* P) (b i)) = extendByZero fun i => g (a₀ i) := map_extendByZero (g : P →+* P) a₀
    have hrelb : ∀ h : S.M, g (Desingularization.NonarchimedeanAnalysis.evalTsum b (S.Φ h)) = Desingularization.NonarchimedeanAnalysis.evalTsum b' (S.Φ h) := by
      intro h
      have e := evalTsum_map hgiso' hb (hasBoundedCoeffs_coordinateSeries S h)
      rw [hgb, hrel h, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_comp hσA2 hρ20 hρ21 hρ2b (hasBoundedCoeffs_coordinateSeries S h)] at e
      exact e.symm
    have key := (hFiberPreserved.2 b b' b b' hb hb' hb hb' hrelb hrelb).2 r c h
    have e1 : (fun m => b' (Fin.castLE hj m)) = fun m => Desingularization.NonarchimedeanAnalysis.evalTsum (fun i => g (a₀ i)) (τb m) := by
      funext m
      simp only [b']
      rw [hσb, evalTsum_baseToAll_extendByZero]
    have e2 : (fun m => b (Fin.castLE hj m)) = a₀ := by
      funext m
      exact extendByZero_castLE hj a₀ m
    rw [e1, e2] at key
    exact key

end

end Desingularization.LogResolution.AnalyticFrames.BlockHomogeneity

end BlockTransitivity

open MvPowerSeries
universe u
namespace Desingularization.LogResolution.AnalyticFrames
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.AnalyticFrames.BlockHomogeneity

theorem isometriesTransitiveOnBlocksOfSeparatingBasis {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hV : FiberSystems.VirtualCoordinatesIsFiberSystem k p) (hH : FiberSystems.FiberSystemHomogeneous k) (hT : TangentModelsDifferByTriangularAut k p) (hP : IsometriesPermuteFibersOfSeparatingBasis k p) : IsometriesTransitiveOnBlocksOfSeparatingBasis k p := by
  intro K P _ _ _ _ _ v G η hvff hth hv hsm n t j hj S hBig ht
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  obtain ⟨x, hx, hxb⟩ := Desingularization.LogResolution.AnalyticFrames.FrobeniusPBasis.exists_isPBasis_intermediateField_of_pow_mem (p := p) hj ht S.M S.a S.pow_mem
    (fun m => S.base_mem ⟨Fin.castLE hj m, m.2⟩)
  have hsmM : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range (η.comp S.M.val)) :=
    ⟨(Cardinal.mk_le_mk_of_subset (by rintro _ ⟨y, rfl⟩; exact ⟨(y : K), rfl⟩)).trans_lt hsm.1,
      hsm.2⟩
  have hfib : FiberSystems.IsFiberSystem ⊥ x (η.comp S.M.val) S.Φ :=
    (hV S.M P n (η.comp S.M.val) S.Φ S.vc hsmM).1 x hx
  obtain ⟨hC, hpt⟩ := hH S.M P n ⊥ x (η.comp S.M.val) S.Φ hBig (relSeparable_bot_of_isSepBasis hx) hfib hsmM
  refine ⟨isometriesTransitiveOnBlocks_of_isometriesPermuteFibers hT hP v G η hvff hth hv hsm t hj S hBig ht, hasConstantNorm_jacobian_baseCoordinate S hj x hxb hC, hasBoundedCoeffs_baseCoordinate S hj,
    fun a ha => ?_⟩
  obtain ⟨g, τ, Ψa, hg, hgη, -⟩ := hpt a ha
  exact ⟨g, hg, fun h => hgη h⟩

end Desingularization.LogResolution.AnalyticFrames
