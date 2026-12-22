module

public import Desingularization.LogResolution.OrthonormalFrames.LiftedTaylorHom
public import Desingularization.CompleteValuedFields.PolydiscAutomorphism
public import Desingularization.HahnEmbedding.ResidueAutomorphism
public import Desingularization.LogResolution.UniformizationStates.BestApproximation

@[expose] public section

section HullSupNorm

section PolydiscAutomorphismSupNorm

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.OrthonormalFamilies
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E]

theorem hasBoundedCoeffs_subst_of_norm_coeff_le_one {σ τ : Type} [Finite σ] [DecidableEq τ] {a : σ → MvPowerSeries τ E}
    (ha0 : ∀ s, constantCoeff (a s) = 0) (ha : ∀ s J, ‖coeff J (a s)‖ ≤ 1)
    {F : MvPowerSeries σ E} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst a F) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (subst a F) ≤ Desingularization.NonarchimedeanAnalysis.supNorm F := by
  have h : ∀ J, ‖coeff J (subst a F)‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm F := fun J =>
    Desingularization.Ultralimits.CoefficientVanishing.norm_coeff_subst_le zero_le_one ha0 ha (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg F)
      (fun d => by rw [one_pow, mul_one]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hF d) J
  exact ⟨⟨_, h⟩, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg F) h⟩

theorem supNorm_subst_of_isPolydiscAutomorphism [CompleteSpace E] {m : ℕ} {c : Fin m → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m E} (hc : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism c) (h0 : ∀ l, constantCoeff (c l) = 0)
    {F : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m E} (hF : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs F) : Desingularization.NonarchimedeanAnalysis.supNorm (subst c F) = Desingularization.NonarchimedeanAnalysis.supNorm F := by
  classical
  have hint : ∀ l, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (c l) := fun l => (hc.1 l).1
  obtain ⟨hb, hle⟩ := hasBoundedCoeffs_subst_of_norm_coeff_le_one h0 (fun s J => hint s J) hF
  refine le_antisymm hle ?_
  have hlin : ∀ a' b, coeff (Finsupp.single b 1) (c a') = constantCoeff (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (c a')) := by
    intro a' b
    rw [← coeff_zero_eq_constantCoeff_apply, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv, zero_add]
    simp
  have hdet : ‖(Matrix.of fun a' b => coeff (Finsupp.single b 1) (c a')).det‖ = 1 := by
    have : (Matrix.of fun a' b => coeff (Finsupp.single b 1) (c a')) =
        (Matrix.of fun a' b => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (c a')).map constantCoeff := by
      ext a' b; rw [Matrix.of_apply, hlin]; rfl
    rw [this, show ((Matrix.of fun a' b => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (c a')).map constantCoeff).det =
      constantCoeff (Matrix.of fun a' b => Desingularization.NonarchimedeanAnalysis.formalPartialDeriv b (c a')).det from (RingHom.map_det _ _).symm]
    exact hc.2
  obtain ⟨G, hGA, -, hGc⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_inverse_of_constantCoeff_eq_zero hint h0 hdet
  have hG0 : ∀ l, constantCoeff (G l) = 0 := fun l => norm_le_zero_iff.1 (hGA l).2
  have hFe : subst G (subst c F) = F := by
    rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero h0) (hasSubst_of_constantCoeff_zero hG0)]
    have : (fun l => subst G (c l)) = fun l => (X l : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m E) := funext fun l => by
      rw [← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hG0]; exact hGc l
    rw [this]; exact congrFun subst_self F
  have := (hasBoundedCoeffs_subst_of_norm_coeff_le_one hG0 (fun s J => (hGA s).1 J) hb).2
  rwa [hFe] at this
end
end Desingularization.LogResolution.DeckTransformations.OrthonormalFamilies

end PolydiscAutomorphismSupNorm

section HullSupNorm

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.OrthonormalFamilies
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {σ : Type} {E : Type u} [NormedField E]

theorem supNorm_map_of_norm_map_eq_pow (φ : E →+* E) (q : ℕ) (hφ : ∀ x, ‖φ x‖ = ‖x‖ ^ q) {G : MvPowerSeries σ E}
    (hG : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs G) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map φ G) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (map φ G) = Desingularization.NonarchimedeanAnalysis.supNorm G ^ q := by
  have hc : ∀ I, ‖coeff I (map φ G)‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm G ^ q := fun I => by
    rw [coeff_map, hφ]
    exact pow_le_pow_left₀ (norm_nonneg _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hG I) q
  have hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (map φ G) := ⟨_, hc⟩
  refine ⟨hb, le_antisymm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (pow_nonneg (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg G) q) hc) ?_⟩
  refine le_of_forall_lt fun c hc' => ?_
  rcases lt_or_ge c 0 with h0 | h0
  · exact h0.trans_le (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)
  rcases Nat.eq_zero_or_pos q with hq | hq
  · subst hq
    rw [pow_zero] at hc'
    have h1 : ∀ I, ‖coeff I (map φ G)‖ = 1 := fun I => by rw [coeff_map, hφ, pow_zero]
    calc c < 1 := hc'
      _ = ‖coeff 0 (map φ G)‖ := (h1 0).symm
      _ ≤ _ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hb 0
  · have hroot : c ^ (1 / (q : ℝ)) < Desingularization.NonarchimedeanAnalysis.supNorm G := by
      have := Real.rpow_lt_rpow h0 hc' (by positivity : (0 : ℝ) < 1 / (q : ℝ))
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg G),
        mul_one_div_cancel (by exact_mod_cast hq.ne' : (q : ℝ) ≠ 0), Real.rpow_one] at this
    obtain ⟨I, hI⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_norm_coeff_of_lt_supNorm hG hroot
    have h2 : c < ‖coeff I G‖ ^ q := by
      have := pow_lt_pow_left₀ hI (Real.rpow_nonneg h0 _) hq.ne'
      rwa [← Real.rpow_natCast, ← Real.rpow_mul h0,
        one_div_mul_cancel (by exact_mod_cast hq.ne' : (q : ℝ) ≠ 0), Real.rpow_one] at this
    calc c < ‖coeff I G‖ ^ q := h2
      _ = ‖coeff I (map φ G)‖ := by rw [coeff_map, hφ]
      _ ≤ _ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hb I
end

section
variable {k : Type u} [Field k]

theorem subst_sum_smul {σ τ : Type} {R : Type u} [CommRing R] {a : σ → MvPowerSeries τ R}
    (ha : HasSubst a) {r : ℕ} (c : Fin r → R) (F : Fin r → MvPowerSeries σ R) :
    subst a (∑ s, c s • F s) = ∑ s, c s • subst a (F s) := by
  have := map_sum (substAlgHom (R := R) ha) (fun s => c s • F s) Finset.univ
  simpa only [map_smul, substAlgHom_apply] using this

theorem norm_coeff_expansion_le {K' Q : Type u} [Field K'] [Algebra k K'] [NormedField Q] [Algebra k Q]
    {η : K' →ₐ[k] Q} {M B₀ : IntermediateField k K'} {m : ℕ} (H : PolydiscHull η M B₀ m) (h : M) (I) :
    ‖coeff I (H.ex h)‖ ≤ ‖η h‖ := by
  by_cases h0 : h = 0
  · subst h0; simp
  by_cases hI : I = 0
  · subst hI; rw [coeff_zero_eq_constantCoeff_apply, H.const]
  · exact (H.cls h h0 I hI).le

theorem hasBoundedCoeffs_sum_smul_expansion {K' Q : Type u} [Field K'] [Algebra k K'] [NormedField Q] [IsUltrametricDist Q]
    [Algebra k Q]
    {η : K' →ₐ[k] Q} {M B₀ : IntermediateField k K'} {m : ℕ} (H : PolydiscHull η M B₀ m) {r : ℕ}
    (c : Fin r → Q) (h : Fin r → M) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ s, c s • H.ex (h s)) :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun s _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ ⟨_, norm_coeff_expansion_le H (h s)⟩

theorem supNorm_sum_smul_eq_of_isHullOver {K' Q : Type u} [Field K'] [Algebra k K'] [NormedField Q] [IsUltrametricDist Q]
    [CompleteSpace Q] [Algebra k Q]
    {η : K' →ₐ[k] Q} {M B₀ : IntermediateField k K'} {m : ℕ} (H : PolydiscHull η M B₀ m)
    {Ψ : M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q} (hov : IsHullOver H Ψ) {r : ℕ} (c : Fin r → Q) (h : Fin r → M) :
    Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • Ψ (h s)) = Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • H.ex (h s)) := by
  obtain ⟨c0, hc0, hc00, hc0e⟩ := hov
  have := supNorm_subst_of_isPolydiscAutomorphism hc0 hc00 (hasBoundedCoeffs_sum_smul_expansion H c h)
  rw [subst_sum_smul (hasSubst_of_constantCoeff_zero hc00)] at this
  simpa only [hc0e] using this
end
end Desingularization.LogResolution.DeckTransformations.OrthonormalFamilies

end HullSupNorm

end HullSupNorm

section SmoothModelHullComparison

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.OrthonormalFamilies
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : TangentModelData p ι t j} {hj : j ≤ n} {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
  {E : BigIsometricExtension k P} {L : FieldTower S₀ hj w₀ E} {Y : TaylorData L}

def idExtension (E : BigIsometricExtension k P) : BigIsometricExtension k E.Q where
  Q := E.Q
  big := E.big
  i := AlgHom.id k E.Q
  iso := fun _ => rfl

def iterateFrobeniusInto [hp : Fact p.Prime] [CharP K p] (M : IntermediateField k K) (a : ℕ)
    (hM : ∀ g : K, g ^ p ^ a ∈ M) : K →+* M where
  toFun g := ⟨g ^ p ^ a, hM g⟩
  map_one' := Subtype.ext (one_pow _)
  map_mul' x y := Subtype.ext (mul_pow x y _)
  map_zero' := Subtype.ext (zero_pow (pow_ne_zero _ hp.out.ne_zero))
  map_add' x y := by
    exact Subtype.ext (add_pow_char_pow x y p a)

theorem supNorm_sum_smul_smoothModelHull_le_originHull [hp : Fact p.Prime] [CharP k p] (hJ : Y.SmoothModelHull) (Z : Y.OriginHull) {r : ℕ}
    (c : Fin r → E.Q) (h : Fin r → Y.S.M) :
    Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • hJ.Hj.ex (h s)) ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • Z.H.ex ⟨(h s : K), trivial⟩) := by
  have : CharP E.Q p := charP_of_injective_algebraMap (algebraMap k E.Q).injective p
  have : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  have : ExpChar E.Q p := ExpChar.prime hp.out
  have : IsAlgClosed E.Q := E.big.ac
  have : PerfectRing E.Q p := PerfectField.toPerfectRing p
  have : CompleteSpace E.Q := Desingularization.AbsorbingWords.GaussPointIsometries.completeSpace_of_sphericallyComplete E.big.sph
  obtain ⟨e, Ψ0, hov0, -⟩ := hJ.Hj_over
  obtain ⟨Ψ, hov, hpoly⟩ := Z.ovr
  rw [← supNorm_sum_smul_eq_of_isHullOver hJ.Hj hov0 c h, ← supNorm_sum_smul_eq_of_isHullOver Z.H hov c (fun s => ⟨h s, trivial⟩)]
  obtain ⟨c0, hc0, hc00, hc0e⟩ := hov0
  have hs0 := hasSubst_of_constantCoeff_zero hc00
  have hΨ0c : ∀ g, constantCoeff (Ψ0 g) = L.η g := fun g => by
    rw [← hc0e, Desingularization.Ultralimits.CoefficientVanishing.constantCoeff_subst_of_constantCoeff_eq_zero hc00, hJ.Hj.const]
  have hΨ0le : ∀ g I, ‖coeff I (Ψ0 g)‖ ≤ ‖L.η g‖ := fun g I => by
    classical
    rw [← hc0e]
    exact Desingularization.Ultralimits.CoefficientVanishing.norm_coeff_subst_le zero_le_one hc00 (fun s J => (hc0.1 s).1 J)
      (norm_nonneg _) (fun d => by rw [one_pow, mul_one]; exact norm_coeff_expansion_le hJ.Hj g d) I
  have hΨ0b : ∀ g : Y.S.M, (g : K) ∈ baseSubfield k t j → Ψ0 g = C (L.η g) := fun g hg => by
    rw [← hc0e, hJ.Hj.base g hg, subst_C]
  set a := Y.S.a with ha
  set q := p ^ a with hq
  have hq0 : q ≠ 0 := pow_ne_zero _ hp.out.ne_zero
  let fM := iterateFrobeniusInto (k := k) Y.S.M a Y.S.pow_mem
  let finv : E.Q ≃+* E.Q := (iterateFrobeniusEquiv E.Q p a).symm
  have hfinv : ∀ x, finv x ^ q = x := fun x => by
    have := (iterateFrobeniusEquiv E.Q p a).apply_symm_apply x
    rwa [iterateFrobeniusEquiv_def] at this
  have hfinvq : ∀ x, finv (x ^ q) = x := fun x => by
    rw [hq, ← iterateFrobeniusEquiv_def]; exact (iterateFrobeniusEquiv E.Q p a).symm_apply_apply x
  have hnf : ∀ x, ‖finv x‖ ^ q = ‖x‖ := fun x => by rw [← norm_pow, hfinv]
  let ΨR : K →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) E.Q :=
    (MvPowerSeries.map (finv : E.Q →+* E.Q)).comp ((Ψ0 : Y.S.M →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) E.Q).comp fM)
  have hΨR : ∀ g, ΨR g = map (finv : E.Q →+* E.Q) (Ψ0 ⟨g ^ q, Y.S.pow_mem g⟩) := fun g => rfl
  let Ψ' : (⊤ : IntermediateField k K) →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) E.Q :=
    { ΨR.comp ((⊤ : IntermediateField k K).val : (⊤ : IntermediateField k K) →+* K) with
      commutes' := fun c => by
        simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
          MonoidHom.coe_coe, RingHom.coe_comp, Function.comp_apply, RingHom.coe_coe,
          AlgHom.commutes]
        rw [hΨR]
        have : (⟨(algebraMap k K c) ^ q, Y.S.pow_mem _⟩ : Y.S.M) = algebraMap k Y.S.M (c ^ q) :=
          Subtype.ext (by simp [map_pow])
        rw [this, AlgHom.commutes, MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply,
          map_C, map_pow]
        congr 1
        exact hfinvq _ }
  have hΨ' : ∀ g : (⊤ : IntermediateField k K), Ψ' g = map (finv : E.Q →+* E.Q)
      (Ψ0 ⟨(g : K) ^ q, Y.S.pow_mem g⟩) := fun g => rfl
  have hetaq : ∀ g : K, L.η g ^ q = L.η (g ^ q) := fun g => (map_pow _ _ _).symm
  have hmax1 : ∀ g : (⊤ : IntermediateField k K), constantCoeff (Ψ' g) = (idExtension E).i (L.η g) := by
    intro g
    rw [hΨ', constantCoeff_map, hΨ0c]
    show finv (L.η (g ^ q)) = L.η g
    rw [← hetaq, hfinvq]
  have hmax2 : ∀ (g : (⊤ : IntermediateField k K)) I, ‖coeff I (Ψ' g)‖ ≤ ‖L.η g‖ := by
    intro g I
    rw [hΨ', coeff_map]
    have h1 := hΨ0le ⟨(g : K) ^ q, Y.S.pow_mem g⟩ I
    have h2 : ‖finv (coeff I (Ψ0 ⟨(g : K) ^ q, Y.S.pow_mem g⟩))‖ ^ q ≤ ‖L.η g‖ ^ q := by
      rw [hnf, ← norm_pow, hetaq]; exact h1
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) hq0).1 h2
  have hmax3 : ∀ g : (⊤ : IntermediateField k K), (g : K) ∈ baseSubfield k t j →
      Ψ' g = C ((idExtension E).i (L.η g)) := by
    intro g hg
    rw [hΨ', hΨ0b _ (pow_mem hg q), map_C]
    show C (finv (L.η (g ^ q))) = C (L.η g)
    rw [← hetaq, hfinvq]
  obtain ⟨τ, hτ, hτe⟩ := hpoly.max (idExtension E) (n - j) Ψ' hmax1 hmax2 hmax3
  let τ' : Fin (n - j) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) E.Q := τ
  have hτe' : ∀ g, Ψ' g = subst τ' (Ψ g) := hτe
  have hτ' : ∀ l, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (τ' l) ∧ constantCoeff (τ' l) = 0 := hτ
  have hst := hasSubst_of_constantCoeff_zero (fun l => (hτ' l).2)
  have hFb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ s, c s • Ψ0 (h s)) :=
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun s _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ ⟨_, hΨ0le (h s)⟩
  have hGb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ s, c s • Ψ ⟨(h s : K), trivial⟩) :=
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun s _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_smul _ ⟨_, hpoly.contr ⟨h s, trivial⟩⟩
  have hF'eq : (∑ s, c s • Ψ' ⟨(h s : K), trivial⟩) =
      subst τ' (∑ s, c s • Ψ ⟨(h s : K), trivial⟩) := by
    rw [subst_sum_smul hst]; simp only [hτe']
  have hsub := hasBoundedCoeffs_subst_of_norm_coeff_le_one (fun l => (hτ' l).2) (fun l J => (hτ' l).1 J) hGb
  rw [← hF'eq] at hsub
  obtain ⟨hF'b, hF'le⟩ := hsub
  have hinj : Function.Injective (algebraMap E.Q (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) E.Q)) := fun x y hxy => by
    have := congrArg constantCoeff hxy
    rwa [MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply, constantCoeff_C,
      constantCoeff_C, Algebra.algebraMap_self, RingHom.id_apply, RingHom.id_apply] at this
  have hCS : CharP (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) E.Q) p := charP_of_injective_algebraMap hinj p
  let frob := iterateFrobenius E.Q p a
  have hfrob : ∀ x, frob x = x ^ q := fun x => iterateFrobenius_def p a x
  have hff : ∀ x, frob (finv x) = x := fun x => by rw [hfrob, hfinv]
  have hmapF' : map frob (∑ s, c s • Ψ' ⟨(h s : K), trivial⟩) = (∑ s, c s • Ψ0 (h s)) ^ q := by
    rw [map_sum, hq, sum_pow_char_pow]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [smul_pow, smul_eq_C_mul, smul_eq_C_mul, map_mul, map_C, hfrob, hΨ']
    congr 1
    have hmm : map frob (map (finv : E.Q →+* E.Q) (Ψ0 ⟨(h s : K) ^ q, Y.S.pow_mem _⟩)) =
        Ψ0 ⟨(h s : K) ^ q, Y.S.pow_mem _⟩ := by
      ext I; rw [coeff_map, coeff_map]; exact hff _
    rw [hmm, ← map_pow]
    rfl
  have hsF := (supNorm_map_of_norm_map_eq_pow frob q (fun x => by rw [hfrob, norm_pow]) hF'b).2
  rw [hmapF', Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_pow hFb q] at hsF
  have heq : Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • Ψ' ⟨(h s : K), trivial⟩) = Desingularization.NonarchimedeanAnalysis.supNorm (∑ s, c s • Ψ0 (h s)) :=
    ((pow_left_inj₀ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) hq0).1 hsF).symm
  rw [← heq]; exact hF'le
end
end Desingularization.LogResolution.DeckTransformations.OrthonormalFamilies

end SmoothModelHullComparison

section OrthonormalOver

open scoped NNReal

universe u
namespace Desingularization.LogResolution.DeckTransformations.OrthonormalFamilies
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {Q : Type u} [NormedField Q] [IsUltrametricDist Q] (F : Subfield Q)

def IsOrthonormalOver {m : ℕ} (w : Fin m → Q) : Prop :=
  ∀ y : Fin m → Q, (∀ b, y b ∈ F) → ∀ a, ‖y a‖ ≤ ‖∑ b, y b * w b‖

theorem smul_eq_coe_mul (c : F) (x : Q) : c • x = (c : Q) * x := rfl

theorem linearIndependent_of_isOrthonormalOver {m : ℕ} {w : Fin m → Q} (hw : IsOrthonormalOver F w) : LinearIndependent F w := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h1 := hw (fun b => (g b : Q)) (fun b => (g b).2) i
  have h0 : ∑ b, (g b : Q) * w b = 0 := by
    rw [← hg]; exact Finset.sum_congr rfl fun b _ => (smul_eq_coe_mul F _ _).symm
  rw [h0, norm_zero] at h1
  exact Subtype.ext (norm_le_zero_iff.mp h1)

theorem isOrthonormalOver_comp_equiv {m m' : ℕ} {w : Fin m → Q} (hw : IsOrthonormalOver F w) (e : Fin m' ≃ Fin m) : IsOrthonormalOver F (w ∘ e) := by
  intro y hy a
  have h1 := hw (y ∘ e.symm) (fun b => hy _) (e a)
  simp only [Function.comp_apply, Equiv.symm_apply_apply] at h1
  refine h1.trans (le_of_eq ?_)
  congr 1
  rw [← Equiv.sum_comp e]; simp

theorem exists_best_approximation (hF : Desingularization.AbsorbingWords.SphericallyComplete F) {m : ℕ} (w : Fin m → Q) (x : Q) :
    ∃ c : Fin m → F, ∀ c' : Fin m → F,
      ‖x - ∑ i, (c i : Q) * w i‖ ≤ ‖x - ∑ i, (c' i : Q) * w i‖ := by
  obtain ⟨c, hc⟩ := BestApproximation.exists_forall_norm_sub_sum_smul_le (N := 1) F hF m (fun i _ => w i) (fun _ => x)
  refine ⟨c, fun c' => ?_⟩
  have e : ∀ c : Fin m → F, ((fun _ : Fin 1 => x) - ∑ i, (c i : Q) • (fun _ : Fin 1 => w i)) =
      fun _ => x - ∑ i, (c i : Q) * w i := by
    intro c; funext z; simp [Finset.sum_apply]
  have h1 := hc c'
  rw [e, e, pi_norm_const, pi_norm_const] at h1
  exact h1

theorem sum_mul_mem_submodule {m : ℕ} (c : Fin m → F) (w : Fin m → Q) (V : Submodule F Q) (hw : ∀ i, w i ∈ V) :
    ∑ i, (c i : Q) * w i ∈ V :=
  V.sum_mem fun i _ => by rw [← smul_eq_coe_mul]; exact V.smul_mem _ (hw i)

theorem exists_isOrthonormalOver_snoc (hF : Desingularization.AbsorbingWords.SphericallyComplete F) (hv : ∀ s : ℝ, 0 < s → ∃ c ∈ F, ‖c‖ = s)
    {m : ℕ} {w : Fin m → Q} (hw : IsOrthonormalOver F w) (V : Submodule F Q) (hwV : ∀ i, w i ∈ V) {x : Q}
    (hxV : x ∈ V) (hx : x ∉ Submodule.span F (Set.range w)) :
    ∃ u ∈ V, ‖u‖ = 1 ∧ IsOrthonormalOver F (Fin.snoc w u : Fin (m + 1) → Q) := by
  obtain ⟨c, hc⟩ := exists_best_approximation F hF w x
  set u0 := x - ∑ i, (c i : Q) * w i with hu0
  have hu0ne : u0 ≠ 0 := by
    intro h0; apply hx
    rw [hu0, sub_eq_zero] at h0
    rw [h0]
    exact sum_mul_mem_submodule F c w _ fun i => Submodule.subset_span ⟨i, rfl⟩
  have hn0 : 0 < ‖u0‖ := norm_pos_iff.mpr hu0ne
  obtain ⟨e, heF, he⟩ := hv ‖u0‖ hn0
  have he0 : e ≠ 0 := by rintro rfl; rw [norm_zero] at he; exact hn0.ne he
  refine ⟨e⁻¹ * u0, ?_, ?_, ?_⟩
  · have h1 : e⁻¹ * u0 = ((⟨e⁻¹, F.inv_mem heF⟩ : F) : Q) * u0 := rfl
    rw [h1, ← smul_eq_coe_mul]
    exact V.smul_mem _ (V.sub_mem hxV (sum_mul_mem_submodule F c w V hwV))
  · rw [norm_mul, norm_inv, he, inv_mul_cancel₀ hn0.ne']
  · intro y hy a
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
    set S := ∑ i : Fin m, y (Fin.castSucc i) * w i with hS
    set z := y (Fin.last m) with hz
    have h1 : ‖z‖ ≤ ‖S + z * (e⁻¹ * u0)‖ := by
      by_cases hz0 : z = 0
      · rw [hz0, norm_zero]; exact norm_nonneg _
      · have hmem : ∀ i, e * z⁻¹ * y (Fin.castSucc i) ∈ F := fun i =>
          F.mul_mem (F.mul_mem heF (F.inv_mem (hy _))) (hy _)
        set c' : Fin m → F := fun i => c i - ⟨e * z⁻¹ * y (Fin.castSucc i), hmem i⟩ with hc'
        have hsum : ∑ i, (c' i : Q) * w i = ∑ i, (c i : Q) * w i - e * z⁻¹ * S := by
          rw [hS, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [hc', Subfield.coe_sub]
          ring
        have key : S + z * (e⁻¹ * u0) = (z * e⁻¹) * (x - ∑ i, (c' i : Q) * w i) := by
          rw [hsum, hu0]
          field_simp
          ring
        rw [key, norm_mul, norm_mul, norm_inv, he]
        have h2 := hc c'
        calc ‖z‖ = ‖z‖ * ‖u0‖⁻¹ * ‖u0‖ := by field_simp
          _ ≤ ‖z‖ * ‖u0‖⁻¹ * ‖x - ∑ i, (c' i : Q) * w i‖ := by gcongr
    have hzu : ‖z * (e⁻¹ * u0)‖ = ‖z‖ := by
      rw [norm_mul, norm_mul, norm_inv, he, inv_mul_cancel₀ hn0.ne', mul_one]
    have h2 : ‖S‖ ≤ ‖S + z * (e⁻¹ * u0)‖ := by
      have h3 := IsUltrametricDist.norm_add_le_max (S + z * (e⁻¹ * u0)) (-(z * (e⁻¹ * u0)))
      rw [← sub_eq_add_neg, add_sub_cancel_right, norm_neg, hzu] at h3
      exact h3.trans (max_le le_rfl h1)
    induction a using Fin.lastCases with
    | last => exact h1
    | cast i => exact (hw (fun b => y (Fin.castSucc b)) (fun b => hy _) i).trans h2

theorem exists_isOrthonormalOver_extend_of_finrank (hF : Desingularization.AbsorbingWords.SphericallyComplete F) (hv : ∀ s : ℝ, 0 < s → ∃ c ∈ F, ‖c‖ = s)
    (V : Submodule F Q) [FiniteDimensional F V] (R : ℕ) (hR : Module.finrank F V = R) :
    ∀ k m (w : Fin m → Q) (hk : m + k = R), IsOrthonormalOver F w → (∀ i, w i ∈ V) →
    ∃ w' : Fin R → Q, IsOrthonormalOver F w' ∧ (∀ i, w' i ∈ V) ∧
      (∀ i : Fin m, w' (Fin.castLE (Nat.le.intro hk) i) = w i) ∧
      ∀ i : Fin R, m ≤ (i : ℕ) → ‖w' i‖ = 1 := by
  intro k
  induction k with
  | zero =>
    intro m w hk hw hwV
    have e : R = m := by omega
    exact ⟨w ∘ finCongr e, isOrthonormalOver_comp_equiv F hw _, fun i => hwV _, fun i => congrArg w (Fin.ext rfl),
      fun i hi => absurd i.isLt (by omega)⟩
  | succ k ih =>
    intro m w hk hw hwV
    have hnot : ¬ V ≤ Submodule.span F (Set.range w) := by
      intro hle
      have : FiniteDimensional F (Submodule.span F (Set.range w)) :=
        FiniteDimensional.span_of_finite F (Set.finite_range w)
      have h1 := Submodule.finrank_mono hle
      rw [finrank_span_eq_card (linearIndependent_of_isOrthonormalOver F hw), Fintype.card_fin, hR] at h1
      omega
    obtain ⟨x, hxV, hx⟩ := SetLike.not_le_iff_exists.mp hnot
    obtain ⟨u, huV, hu1, hon⟩ := exists_isOrthonormalOver_snoc F hF hv hw V hwV hxV hx
    have hwV' : ∀ i, (Fin.snoc w u : Fin (m + 1) → Q) i ∈ V := by
      intro i
      induction i using Fin.lastCases with
      | last => simpa using huV
      | cast i => simpa using hwV i
    obtain ⟨w', h1, h2, h3, h4⟩ := ih (m + 1) (Fin.snoc w u) (by omega) hon hwV'
    refine ⟨w', h1, h2, fun i => ?_, fun i hi => ?_⟩
    · have := h3 (Fin.castSucc i)
      rw [Fin.snoc_castSucc] at this
      rw [← this]; exact congrArg w' (Fin.ext rfl)
    · rcases Nat.lt_or_ge m i with h | h
      · exact h4 i h
      · have e2 : w' i = (Fin.snoc w u : Fin (m + 1) → Q) (Fin.last m) := by
          rw [← h3 (Fin.last m)]; exact congrArg w' (Fin.ext (by simp; omega))
        rw [e2, Fin.snoc_last, hu1]

theorem exists_linearIndependent_subfamily_span_eq {T : ℕ} (g : Fin T → Q) : ∃ (R : ℕ) (a : Fin R → Fin T), LinearIndependent F (g ∘ a) ∧
    Submodule.span F (Set.range (g ∘ a)) = Submodule.span F (Set.range g) := by
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' F g
  have : Finite κ := Finite.of_injective a ha
  let e := Finite.equivFin κ
  refine ⟨Nat.card κ, a ∘ e.symm, hli.comp _ e.symm.injective, ?_⟩
  show Submodule.span F (Set.range ((g ∘ a) ∘ e.symm)) = _
  rw [e.symm.surjective.range_comp, hsp]

theorem exists_isOrthonormalOver_extending_in_span (hF : Desingularization.AbsorbingWords.SphericallyComplete F) (hv : ∀ s : ℝ, 0 < s → ∃ c ∈ F, ‖c‖ = s)
    {T N : ℕ} (g : Fin T → Q) (v : Fin N → Q) (hvON : IsOrthonormalOver F v)
    (hvV : ∀ b, v b ∈ Submodule.span F (Set.range g)) :
    ∃ (R : ℕ) (hNR : N ≤ R) (a : Fin R → Fin T) (w : Fin R → Q) (A' : Fin R → Fin R → F),
      IsOrthonormalOver F w ∧ (∀ b, w b = ∑ l, (A' b l : Q) * g (a l)) ∧ ∀ b : Fin N, w (Fin.castLE hNR b) = v b := by
  obtain ⟨R, a, hli, hsp⟩ := exists_linearIndependent_subfamily_span_eq F g
  have : FiniteDimensional F (Submodule.span F (Set.range g)) :=
    FiniteDimensional.span_of_finite F (Set.finite_range g)
  have hR : Module.finrank F (Submodule.span F (Set.range g)) = R := by
    rw [← hsp, finrank_span_eq_card hli, Fintype.card_fin]
  have hNR : N ≤ R := by
    have hle : Submodule.span F (Set.range v) ≤ Submodule.span F (Set.range g) :=
      Submodule.span_le.mpr (Set.range_subset_iff.mpr hvV)
    have h1 := Submodule.finrank_mono hle
    rw [finrank_span_eq_card (linearIndependent_of_isOrthonormalOver F hvON), Fintype.card_fin, hR] at h1
    exact h1
  obtain ⟨w, hw, hwV, hwv, -⟩ := exists_isOrthonormalOver_extend_of_finrank F hF hv _ R hR (R - N) N v (by omega) hvON hvV
  have hco : ∀ b, ∃ c : Fin R → F, ∑ l, c l • (g ∘ a) l = w b := by
    intro b
    have h1 := hwV b
    rw [← hsp] at h1
    exact (Submodule.mem_span_range_iff_exists_fun F).mp h1
  choose A' hA' using hco
  refine ⟨R, hNR, a, w, A', hw, fun b => ?_, fun b => hwv b⟩
  rw [← hA' b]; exact Finset.sum_congr rfl fun l _ => smul_eq_coe_mul F _ _

theorem exists_isOrthonormalOver_basis_of_span (hF : Desingularization.AbsorbingWords.SphericallyComplete F) (hv : ∀ s : ℝ, 0 < s → ∃ c ∈ F, ‖c‖ = s)
    {T : ℕ} (g : Fin T → Q) :
    ∃ (R : ℕ) (w : Fin R → Q) (A : Fin R → Fin T → F) (B : Fin T → Fin R → F),
      IsOrthonormalOver F w ∧ (∀ b, ‖w b‖ = 1) ∧ (∀ b, w b = ∑ l, (A b l : Q) * g l) ∧
      ∀ l, g l = ∑ b, (B l b : Q) * w b := by
  have : FiniteDimensional F (Submodule.span F (Set.range g)) :=
    FiniteDimensional.span_of_finite F (Set.finite_range g)
  obtain ⟨w, hw, hwV, -, hn⟩ := exists_isOrthonormalOver_extend_of_finrank F hF hv (Submodule.span F (Set.range g)) _ rfl
    (Module.finrank F (Submodule.span F (Set.range g))) 0 (fun i : Fin 0 => i.elim0) (by omega)
    (fun _ _ a => a.elim0) (fun i => i.elim0)
  have hsp : Submodule.span F (Set.range w) = Submodule.span F (Set.range g) :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.range_subset_iff.mpr hwV))
      (by rw [finrank_span_eq_card (linearIndependent_of_isOrthonormalOver F hw), Fintype.card_fin])
  choose A hA using fun b => (Submodule.mem_span_range_iff_exists_fun F).mp (hwV b)
  have hg : ∀ l, g l ∈ Submodule.span F (Set.range w) := fun l => by
    rw [hsp]; exact Submodule.subset_span ⟨l, rfl⟩
  choose B hB using fun l => (Submodule.mem_span_range_iff_exists_fun F).mp (hg l)
  refine ⟨_, w, A, B, hw, fun b => hn b (Nat.zero_le _), fun b => ?_, fun l => ?_⟩
  · rw [← hA b]; exact Finset.sum_congr rfl fun l _ => smul_eq_coe_mul F _ _
  · rw [← hB l]; exact Finset.sum_congr rfl fun b _ => smul_eq_coe_mul F _ _

end
end Desingularization.LogResolution.DeckTransformations.OrthonormalFamilies

end OrthonormalOver

section OrthonormalCoordinates

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.OrthonormalFamilies
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

theorem sum_smul_sum_smul_eq_sum_sum_mul_smul {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] {N T : ℕ}
    (y : Fin N → R) (a : Fin N → Fin T → R) (X : Fin T → M) :
    ∑ b, y b • ∑ l, a b l • X l = ∑ l, (∑ b, y b * a b l) • X l := by
  simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]; exact Finset.sum_comm

theorem sum_dite_lt_smul_eq_sum_castLE {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M] {N T : ℕ} (hNR : N ≤ T)
    (d : Fin N → R) (X : Fin T → M) :
    ∑ i : Fin T, (if h : (i : ℕ) < N then d ⟨i, h⟩ else 0) • X i = ∑ b, d b • X (Fin.castLE hNR b) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hNR
  rw [Fin.sum_univ_add]
  have h0 : ∑ i : Fin k, (if h : ((Fin.natAdd N i : Fin (N + k)) : ℕ) < N then d ⟨_, h⟩ else 0) •
      X (Fin.natAdd N i) = 0 := Finset.sum_eq_zero fun i _ => by simp
  rw [h0, add_zero]
  exact Finset.sum_congr rfl fun b _ => by simp; rfl

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : TangentModelData p ι t j} {hj : j ≤ n} {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
  {E : BigIsometricExtension k P} {L : FieldTower S₀ hj w₀ E} {Y : TaylorData L}

theorem baseField_le_firstVarsField (L : FieldTower S₀ hj w₀ E) : L.K' ≤ L.Kj := by rw [L.Kj_eq]; exact le_sup_left

theorem exists_mem_firstVarsField_norm_eq (L : FieldTower S₀ hj w₀ E) (hv : ∀ s : ℝ, 0 < s → ∃ c ∈ L.K', ‖c‖ = s) :
    ∀ s : ℝ, 0 < s → ∃ c ∈ L.Kj, ‖c‖ = s :=
  fun s hs => let ⟨c, hc, h⟩ := hv s hs; ⟨c, baseField_le_firstVarsField L hc, h⟩

theorem liftedTaylor_eq_sum_smul_expansion (Z : Y.OriginHull) {m : ℕ} (c : Fin m → E.Q) (hc : ∀ l, c l ∈ L.Kj) (g : Fin m → K)
    (x : L.KK) (hx : (x : E.Q) = ∑ l, c l * L.η (g l)) :
    liftedTaylor Z x = ∑ l, c l • Z.H.ex ⟨g l, trivial⟩ := by
  have e : x = ∑ l, (⟨c l, firstVarsField_le_completeField (hc l)⟩ : L.KK) * ⟨L.η (g l), Y.L_le (g l)⟩ := by
    apply Subtype.ext; rw [hx]; simp
  rw [e, ← liftedTaylorHom_apply, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul, liftedTaylorHom_apply, liftedTaylorHom_apply, liftedTaylor_firstVarsField Z _ (hc l), liftedTaylor_pointEmbedding, smul_eq_C_mul]

theorem exists_orthonormal_coords_span_pointEmbedding (hv : ∀ s : ℝ, 0 < s → ∃ c ∈ L.K', ‖c‖ = s) {T : ℕ} (g : Fin T → Y.S.M) :
    ∃ (N : ℕ) (A : Fin N → Fin T → E.Q), (∀ b l, A b l ∈ L.Kj) ∧
      (∀ y : Fin N → E.Q, (∀ b, y b ∈ L.Kj) → ∀ a, ‖y a‖ ≤ ‖∑ b, y b * ∑ l, A b l * L.η (g l)‖) ∧
      (∀ b, ‖∑ l, A b l * L.η (g l)‖ = 1) ∧
      ∃ B : Fin T → Fin N → E.Q, (∀ l b, B l b ∈ L.Kj) ∧
        ∀ l, L.η (g l) = ∑ b, B l b * ∑ l', A b l' * L.η (g l') := by
  obtain ⟨R, w, A, B, hw, hn, hA, hB⟩ := exists_isOrthonormalOver_basis_of_span L.Kj L.Kj_sph (exists_mem_firstVarsField_norm_eq L hv) (fun l => L.η (g l))
  have hA' : ∀ b, ∑ l, (A b l : E.Q) * L.η (g l) = w b := fun b => (hA b).symm
  refine ⟨R, fun b l => A b l, fun b l => (A b l).2, fun y hy a => ?_, fun b => ?_,
    fun l b => B l b, fun l b => (B l b).2, fun l => ?_⟩
  · simp only [hA']; exact hw y hy a
  · simp only [hA']; exact hn b
  · simp only [hA']; exact hB l
end
end Desingularization.LogResolution.DeckTransformations.OrthonormalFamilies

end OrthonormalCoordinates

section OrthonormalExpansionNormBound

open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.OrthonormalFamilies
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [Algebra k P]
  {p n j : ℕ} {ι : K →ₐ[k] P} {t : Fin n → K} {S₀ : TangentModelData p ι t j} {hj : j ≤ n} {w₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
  {E : BigIsometricExtension k P} {L : FieldTower S₀ hj w₀ E} {Y : TaylorData L}

theorem norm_le_supNorm_sum_smul_expansion_of_orthonormal [Fact p.Prime] [CharP k p] (hJ : Y.SmoothModelHull) (Z : Y.OriginHull)
    (hv : ∀ s : ℝ, 0 < s → ∃ c ∈ L.K', ‖c‖ = s) {N r : ℕ} (h : Fin r → Y.S.M)
    (A : Fin N → Fin r → E.Q) (hA : ∀ b l, A b l ∈ L.Kj)
    (hON : ∀ y : Fin N → E.Q, (∀ b, y b ∈ L.Kj) → ∀ a,
      ‖y a‖ ≤ ‖∑ b, y b * ∑ l, A b l * L.η (h l)‖) :
    ∀ (d : Fin N → E.Q) a, ‖d a‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (∑ b, d b • ∑ l, A b l • Z.H.ex ⟨(h l : K), trivial⟩) := by
  intro d a
  classical
  have hvV : ∀ b, (∑ l, A b l * L.η (h l)) ∈ Submodule.span L.Kj (Set.range fun l => L.η (h l)) :=
    fun b => sum_mul_mem_submodule L.Kj (fun l => ⟨A b l, hA b l⟩) (fun l => L.η (h l)) _
      fun l => Submodule.subset_span ⟨l, rfl⟩
  obtain ⟨R, hNR, a', w, A', hw, hwA, hwv⟩ := exists_isOrthonormalOver_extending_in_span L.Kj L.Kj_sph (exists_mem_firstVarsField_norm_eq L hv) (fun l => L.η (h l))
    (fun b => ∑ l, A b l * L.η (h l)) hON hvV
  have hcart := hJ.norm_le_supN_of_norm_le R (fun l => h (a' l)) (Matrix.of fun b l => A' b l) (fun y a => by
    have h1 := hw (fun b => (y b : E.Q)) (fun b => (y b).2) a
    simp only [hwA] at h1; exact h1)
  have h1 := hcart (fun i => if hi : (i : ℕ) < N then d ⟨i, hi⟩ else 0) (Fin.castLE hNR a)
  have hya : (if hi : ((Fin.castLE hNR a : Fin R) : ℕ) < N then d ⟨_, hi⟩ else 0) = d a := by simp
  rw [hya] at h1
  refine h1.trans ?_
  simp only [Matrix.of_apply]
  rw [sum_smul_sum_smul_eq_sum_sum_mul_smul]
  refine (supNorm_sum_smul_smoothModelHull_le_originHull hJ Z _ (fun l => h (a' l))).trans (le_of_eq ?_)
  rw [← sum_smul_sum_smul_eq_sum_sum_mul_smul, sum_dite_lt_smul_eq_sum_castLE hNR]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  congr 1
  have hmem : (∑ l, A b l * L.η (h l)) ∈ L.KK :=
    L.KK.sum_mem fun l _ => L.KK.mul_mem (firstVarsField_le_completeField (hA b l)) (Y.L_le _)
  rw [← liftedTaylor_eq_sum_smul_expansion Z (fun l => (A' (Fin.castLE hNR b) l : E.Q)) (fun l => (A' _ l).2)
      (fun l => (h (a' l) : K)) ⟨_, hmem⟩ ((hwv b).symm.trans (hwA _)),
    liftedTaylor_eq_sum_smul_expansion Z (A b) (hA b) (fun l => (h l : K)) ⟨_, hmem⟩ rfl]
end
end Desingularization.LogResolution.DeckTransformations.OrthonormalFamilies

end OrthonormalExpansionNormBound
