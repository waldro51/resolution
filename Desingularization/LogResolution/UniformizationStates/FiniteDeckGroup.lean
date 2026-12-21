module

public import Desingularization.LogResolution.UniformizationStates.ConjugateInvariantSeries
public import Desingularization.CompleteValuedFields.ScaledDifference

@[expose] public section

section OrthonormalPBasisExt

open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.PolydiscAutomorphisms
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {p j : ℕ} [hp : Fact p.Prime] {E : Type u} [NormedField E] [CharP E p]
  {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CharP Q p]

lemma hasOrderAtLeast_one_of_constantCoeff_eq_zero {D : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hD : constantCoeff D = 0) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast 1 D := fun J hJ => by
  have : J = 0 := (Finsupp.degree_eq_zero_iff J).1 (by omega)
  subst this
  rw [coeff_zero_eq_constantCoeff_apply, hD]

lemma coeff_mul_pow_prime_pow_eq {A B₁ B₂ : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hB : constantCoeff B₁ = constantCoeff B₂) (N : ℕ)
    {J : Fin j →₀ ℕ} (hJ : J.degree < p ^ N) :
    coeff J (A * B₁ ^ p ^ N) = coeff J (A * B₂ ^ p ^ N) := by
  have : CharP (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) p :=
    charP_of_injective_ringHom (MvPowerSeries.C_injective (σ := Fin j) (R := Q)) p
  have key : ∀ B : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q, coeff J (A * B ^ p ^ N) =
      coeff J (A * C (constantCoeff B ^ p ^ N)) := fun B => by
    have hsplit : B = C (constantCoeff B) + (B - C (constantCoeff B)) := by ring
    have hD : constantCoeff (B - C (constantCoeff B)) = 0 := by simp
    conv_lhs => rw [hsplit]
    rw [add_pow_char_pow, mul_add, map_add, ← map_pow]
    have h0 := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast.mul_left (by simpa using (hasOrderAtLeast_one_of_constantCoeff_eq_zero hD).pow (p ^ N)) A) J hJ
    rw [h0, add_zero]
  rw [key B₁, key B₂, hB]

theorem ringHom_ext_of_isOrthonormalPBasis {u : Fin j → E} (hu : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p u) (φ₁ φ₂ : E →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q)
    (hu' : ∀ m, φ₁ (u m) = φ₂ (u m)) (hc : ∀ x, constantCoeff (φ₁ x) = constantCoeff (φ₂ x)) :
    φ₁ = φ₂ := by
  ext x J
  obtain ⟨N, hN⟩ : ∃ N, J.degree < p ^ N := ⟨J.degree, Nat.lt_pow_self hp.out.one_lt⟩
  obtain ⟨b, hb, -⟩ := Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.exists_eq_sum_monomialEval_mul_pow_pow hu N x
  rw [hb]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun K _ => ?_
  have hm : φ₁ (Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.monomialEval u K) = φ₂ (Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.monomialEval u K) := by
    simp only [Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.monomialEval, map_prod, map_pow, hu']
  rw [RingHom.map_mul φ₁, RingHom.map_mul φ₂, RingHom.map_pow φ₁, RingHom.map_pow φ₂, hm]
  exact coeff_mul_pow_prime_pow_eq (hc _) N hN

end
end Desingularization.LogResolution.AlgClosedValuedFields.PolydiscAutomorphisms

end OrthonormalPBasisExt

section IsolatedInvariantPoint

open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.PolydiscAutomorphisms
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents

lemma norm_eq_of_norm_sub_lt {Q : Type u} [NormedField Q] [IsUltrametricDist Q] {a b : Q}
    (h : ‖a - b‖ < ‖b‖) : ‖a‖ = ‖b‖ := by
  have e : a = b + (a - b) := by ring
  rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne', max_eq_left h.le]

section
variable {p j : ℕ} [hp : Fact p.Prime] {P : Type u} [NormedField P] [IsUltrametricDist P] [CharP P p]
  [PerfectRing P p] {G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P} (β : Fin j → G.O)
  {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q] [IsAlgClosed Q] [CharP Q p]

theorem exists_comp_taylor_eq_self_of_isolated (hFB : Desingularization.NonarchimedeanAnalysis.OrthoPBasisPreservedBySeparableAdjoin.{u} p) (hFZ : Desingularization.NonarchimedeanAnalysis.FiniteSeparableCommonZeros.{u}) (hTay : Desingularization.LogResolution.FiberSystems.ExistsUniqueTaylorMap.{u} p)
    (hj : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian fun m => (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)))
    {ξ : G.E →+* Q} (hξ : ∀ x, ‖ξ x‖ = ‖x‖) {π : G.E} (hπ0 : 0 < ‖π‖) (hπ1 : ‖π‖ < 1)
    {e : Fin j → Q} (he : ∀ m, ‖e m‖ ≤ ‖π‖)
    (hfib : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum e (map ξ (G.taylor (G.ψ (β m)))) = ξ (G.ψ (β m)))
    (hsep : ∀ e' : Fin j → Q, (∀ m, ‖e' m‖ ≤ ‖π‖) →
      (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum e' (map ξ (G.taylor (G.ψ (β m)))) = ξ (G.ψ (β m))) →
      (∀ m, ‖e' m - e m‖ < ‖π‖) → e' = e) :
    ∃ ε : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q, Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.IsIntegralConstantCoeffLtOne ε ∧ (∀ m, constantCoeff (ε m) = e m) ∧
      (∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp ε (map ξ (G.taylor (G.ψ (β m)))) = map ξ (G.taylor (G.ψ (β m)))) ∧
      ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (ε m - X m) ≤ ‖π‖ := by
  have hE : CharP G.E p := Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.charP_field (G := G)
  have ha : ∀ m, ‖e m‖ < 1 := fun m => (he m).trans_lt hπ1
  set T : G.E →+* Q := Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.taylorPointHom G.norm_coeff_taylor_le hξ ha with hTdef
  have hTapp : ∀ x, T x = Desingularization.NonarchimedeanAnalysis.evalTsum e (map ξ (G.taylor x)) := fun x => rfl
  have hTu : ∀ m, T (G.ψ (G.u m)) = ξ (G.ψ (G.u m)) + e m := fun m =>
    Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.taylorPointHom_apply_of_taylor_eq G.norm_coeff_taylor_le hξ ha (fun m => G.taylor_coordinate m) m
  have hTsub : ∀ x, ‖T x - ξ x‖ ≤ ‖π‖ * ‖x‖ := fun x =>
    Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.norm_taylorPointHom_sub_le G.norm_coeff_taylor_le hξ ha G.constantCoeff_taylor (norm_nonneg _) hπ1.le he x
  have hTiso : ∀ x, ‖T x‖ = ‖x‖ := fun x => by
    by_cases hx : x = 0
    · simp [hx]
    · rw [← hξ x]
      refine norm_eq_of_norm_sub_lt ((hTsub x).trans_lt ?_)
      rw [hξ]
      exact mul_lt_of_lt_one_left (norm_pos_iff.2 hx) hπ1
  have hβT : ∀ i, T (G.ψ (β i)) = ξ (G.ψ (β i)) := fun i => by rw [hTapp]; exact hfib i
  have hr : ∀ m, ‖T (G.ψ (G.u m)) - ξ (G.ψ (G.u m))‖ ≤ ‖π‖ := fun m => by
    rw [hTu]; simpa using he m
  obtain ⟨hTL, hcl, hopb⟩ := Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.isClosed_and_isOrthonormalPBasis_subfieldAdjoin β hFB hFZ hj hξ hTiso (norm_nonneg _) hπ1 hTsub hβT π hπ0 hπ1
    hr (by
      intro hTL σ hσ hσA hbd m
      set T' : G.E →+* Q := σ.comp (T.codRestrict (Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.subfieldAdjoin ξ (Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.scaledDifference ξ T π)) hTL) with hT'def
      have hT'x : ∀ x, T' x = σ ⟨T x, hTL x⟩ := fun x => rfl
      have hσξ : ∀ x, σ ⟨ξ x, Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.apply_mem_subfieldAdjoin ξ T π x⟩ = ξ x := hσA
      have hT'sub : ∀ x, ‖T' x - ξ x‖ ≤ ‖π‖ * ‖x‖ := fun x => by
        rw [hT'x, ← hσξ x, ← map_sub, hσ]
        exact hTsub x
      have hT'le : ∀ x, ‖T' x‖ ≤ ‖x‖ := fun x => by rw [hT'x, hσ]; exact (hTiso x).le
      obtain ⟨ha', hT'eq⟩ := Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.exists_eq_taylorPointHom G.norm_coeff_taylor_le hξ G.constantCoeff_taylor G.opb (fun m => G.taylor_coordinate m) T' hT'le
        (norm_nonneg _) hπ1 hT'sub
      set e' : Fin j → Q := fun m => T' (G.ψ (G.u m)) - ξ (G.ψ (G.u m)) with he'def
      have he'v : ∀ m, e' m = σ ⟨T (G.ψ (G.u m)), hTL _⟩ - ξ (G.ψ (G.u m)) := fun m => rfl
      have hfib' : ∀ i, Desingularization.NonarchimedeanAnalysis.evalTsum e' (map ξ (G.taylor (G.ψ (β i)))) = ξ (G.ψ (β i)) := fun i => by
        have h1 : T' (G.ψ (β i)) = Desingularization.NonarchimedeanAnalysis.evalTsum e' (map ξ (G.taylor (G.ψ (β i)))) := by
          rw [hT'eq]; rfl
        rw [← h1, hT'x]
        have : (⟨T (G.ψ (β i)), hTL _⟩ : Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.subfieldAdjoin ξ (Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.scaledDifference ξ T π)) = ⟨ξ (G.ψ (β i)), Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.apply_mem_subfieldAdjoin ξ T π _⟩ :=
          Subtype.ext (hβT i)
        rw [this, hσξ]
      have hdiff : ∀ m, e' m - e m = σ ⟨T (G.ψ (G.u m)), hTL _⟩ - T (G.ψ (G.u m)) := fun m => by
        rw [he'v]; linear_combination hTu m
      have hnorm : ∀ m, ‖e' m‖ ≤ ‖π‖ := fun m => by
        rw [he'v, ← hσξ, ← map_sub, hσ]
        show ‖T (G.ψ (G.u m)) - ξ (G.ψ (G.u m))‖ ≤ ‖π‖
        exact hr m
      have := hsep e' hnorm hfib' (fun m => by rw [hdiff]; exact hbd m)
      have h3 : e' m - e m = 0 := sub_eq_zero.2 (congrFun this m)
      rw [hdiff] at h3
      exact sub_eq_zero.1 h3)
  set H := Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.subfieldAdjoin ξ (Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.scaledDifference ξ T π) with hHdef
  have hEH : ∀ x, ξ x ∈ H := fun x => Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.apply_mem_subfieldAdjoin ξ T π x
  have : CharP H p := charP_of_injective_ringHom (f := ξ.codRestrict H hEH) (RingHom.injective _) p
  have : CompleteSpace H := hcl.completeSpace_coe
  have hnc : ∀ x : H, ‖(x : Q)‖ = ‖x‖ := fun x => rfl
  set uH : Fin j → H := fun m => ⟨ξ (G.ψ (G.u m)), Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.apply_mem_subfieldAdjoin ξ T π _⟩ with huH
  obtain ⟨TH, hTH, -⟩ := hTay H (Fin j) uH hopb
  set eH : Fin j → H := fun m => ⟨T (G.ψ (G.u m)), hTL _⟩ - uH m with heH
  have heHv : ∀ m, (eH m : Q) = e m := fun m => by
    show T (G.ψ (G.u m)) - ξ (G.ψ (G.u m)) = e m
    rw [hTu]; ring
  set ε : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q := fun m => X m + map H.subtype (TH (eH m)) with hεdef
  have hcoeffT : ∀ m I, ‖coeff I (map H.subtype (TH (eH m)))‖ ≤ ‖π‖ := fun m I => by
    rw [coeff_map]
    exact (hTH.le (eH m) I).trans (by rw [← hnc, heHv]; exact he m)
  have hεc : ∀ m, constantCoeff (ε m) = e m := fun m => by
    simp only [hεdef, map_add, constantCoeff_X, zero_add, constantCoeff_map, hTH.const]
    exact heHv m
  have hε1 : Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.IsIntegralConstantCoeffLtOne ε := fun m => ⟨fun I => by
      simp only [hεdef, map_add]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [coeff_X]; split_ifs <;> simp
      · exact (hcoeffT m I).trans hπ1.le,
    by rw [hεc]; exact ha m⟩
  have hεd : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (ε m - X m) ≤ ‖π‖ := fun m => by
    have : ε m - X m = map H.subtype (TH (eH m)) := by simp [hεdef]
    rw [this]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (norm_nonneg _) (hcoeffT m)
  obtain ⟨ρ', h0, h1, hAdm, -⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.exists_isAdmissibleSubst_radius_lt_one hε1 (a := 0) (fun m => by simp)
  set bm : G.E →+* Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) Q :=
    ((MvPowerSeries.map ξ).comp G.taylor).codRestrict (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) Q) (fun x => Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.hasBoundedCoeffs_map G.norm_coeff_taylor_le hξ x) with hbm
  set B : G.E →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.substAlgHom hAdm h0 h1).toRingHom.comp bm with hBdef
  have hB : ∀ x, B x = Desingularization.NonarchimedeanAnalysis.Polydisc.comp ε (map ξ (G.taylor x)) := fun x => rfl
  set A : G.E →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q := (MvPowerSeries.map H.subtype).comp (TH.comp (T.codRestrict H hTL)) with hAdef
  have hA : ∀ x, A x = map H.subtype (TH ⟨T x, hTL x⟩) := fun x => rfl
  set A2 : G.E →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q := (MvPowerSeries.map H.subtype).comp (TH.comp (ξ.codRestrict H hEH)) with hA2def
  have hA2 : ∀ x, A2 x = map H.subtype (TH ⟨ξ x, hEH x⟩) := fun x => rfl
  set B2 : G.E →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q := (MvPowerSeries.map ξ).comp G.taylor with hB2def
  have hAB2 : A2 = B2 := by
    refine ringHom_ext_of_isOrthonormalPBasis G.opb A2 B2 (fun m => ?_) (fun x => ?_)
    · rw [hA2]
      have : (⟨ξ (G.ψ (G.u m)), hEH _⟩ : H) = uH m := rfl
      rw [this, hTH.gen]
      (simp [hB2def, G.taylor_coordinate, map_add, map_C, map_X]) <;> rfl
    · rw [hA2, constantCoeff_map, hTH.const]
      simp [hB2def, constantCoeff_map, G.constantCoeff_taylor]
  have hAB : A = B := by
    refine ringHom_ext_of_isOrthonormalPBasis G.opb A B (fun m => ?_) (fun x => ?_)
    · rw [hA, hB]
      have : (⟨T (G.ψ (G.u m)), hTL _⟩ : H) = uH m + eH m := by
        rw [heH]; ring
      rw [this, map_add, hTH.gen, G.taylor_coordinate]
      simp only [map_add, MvPowerSeries.map_C, MvPowerSeries.map_X]
      rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add hAdm h0 h1 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m), Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X, add_assoc]
      rfl
    · rw [hA, hB, constantCoeff_map, hTH.const, Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.constantCoeff_comp hε1 (Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.hasBoundedCoeffs_map G.norm_coeff_taylor_le hξ x)]
      have : (fun m => constantCoeff (ε m)) = e := funext hεc
      rw [this]; rfl
  refine ⟨ε, hε1, hεc, fun m => ?_, hεd⟩
  rw [← hB, ← hAB, hA]
  have : (⟨T (G.ψ (β m)), hTL _⟩ : H) = ⟨ξ (G.ψ (β m)), hEH _⟩ := Subtype.ext (hβT m)
  rw [this, ← hA2, hAB2]
  rfl

end
end Desingularization.LogResolution.AlgClosedValuedFields.PolydiscAutomorphisms

end IsolatedInvariantPoint

section PolydiscAutomorphism

open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.PolydiscAutomorphisms
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {F : Type u} [NormedField F] [IsUltrametricDist F]

lemma norm_det_eq_one_of_norm_sub_one_lt {n : ℕ} (M : Matrix (Fin n) (Fin n) F)
    (h : ∀ a b, ‖M a b - if a = b then 1 else 0‖ < 1) : ‖M.det‖ = 1 := by
  have hle : ∀ a b, ‖M a b‖ ≤ 1 := fun a b => by
    have e : M a b = (M a b - if a = b then 1 else 0) + (if a = b then 1 else 0) := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h a b).le ?_)
    split_ifs <;> simp
  set M' : Matrix (Fin n) (Fin n) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F) := fun a b => ⟨M a b, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.mem_ringOfIntegers.2 (hle a b)⟩ with hM'
  have hmap : (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F).subtype.mapMatrix M' = M := by ext a b; rfl
  have hdet : ((M'.det : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F) : F) = M.det := by
    rw [← hmap, ← RingHom.map_det]; rfl
  have hres : (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F)).mapMatrix M' = 1 := by
    ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.one_apply]
    rw [← sub_eq_zero, ← map_one (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F)),
      ← map_zero (IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F))]
    split_ifs with hab
    · rw [← map_sub]
      by_contra hne
      have h3 := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.residue_ne_zero_iff_norm_eq_one (M' a b - 1)).1 hne
      have h4 : ‖M a b - 1‖ = 1 := by simpa [hM'] using h3
      have h2 := h a b
      rw [if_pos hab] at h2
      linarith
    · rw [map_zero, sub_zero]
      by_contra hne
      have h3 := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.residue_ne_zero_iff_norm_eq_one (M' a b)).1 hne
      have h4 : ‖M a b‖ = 1 := h3
      have h2 := h a b
      rw [if_neg hab, sub_zero] at h2
      linarith
  have h1 : IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers F) M'.det ≠ 0 := by
    rw [RingHom.map_det, hres, Matrix.det_one]; exact one_ne_zero
  rw [← hdet]; exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.residue_ne_zero_iff_norm_eq_one _).1 h1

end

section
variable {j : ℕ} {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F]

lemma isPolydiscAutomorphism_of_supNorm_sub_X_le {δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j F} (hδ : Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.IsIntegralConstantCoeffLtOne δ) {ρ : ℝ} (hρ1 : ρ < 1)
    (hdisp : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (δ m - X m) ≤ ρ) : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ := by
  refine ⟨hδ, ?_⟩
  have e : constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian δ) =
      (Matrix.of fun a b => coeff (Finsupp.single b 1) (δ a)).det := by
    rw [Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian, RingHom.map_det]
    congr 1; ext a b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
    exact (coeff_single_eq_constantCoeff_formalPartialDeriv b (δ a)).symm
  rw [e]
  refine norm_det_eq_one_of_norm_sub_one_lt _ fun a b => ?_
  simp only [Matrix.of_apply]
  have hX : (if a = b then (1 : F) else 0) = coeff (Finsupp.single b 1) (X a : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j F) := by
    rw [coeff_X]
    by_cases hab : a = b
    · subst hab; simp
    · rw [if_neg hab, if_neg]; intro h; exact hab (Finsupp.single_left_injective one_ne_zero h).symm
  rw [hX, ← map_sub]
  exact ((Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hδ.hasBoundedCoeffs a) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X a)) _).trans (hdisp a)).trans_lt hρ1

lemma isPolydiscAutomorphism_X : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism (fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j F)) :=
  ⟨Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.isIntegralConstantCoeffLtOne_X, by rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.jacobian_X, map_one, norm_one]⟩

end
end Desingularization.LogResolution.AlgClosedValuedFields.PolydiscAutomorphisms

end PolydiscAutomorphism

section FiberThroughOrigin

open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.PolydiscAutomorphisms
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

lemma norm_comp_of_norm_map_eq {j : ℕ} {P Q : Type u} [NormedField P] [NormedField Q] (i : P →+* Q)
    (hi : ∀ x, ‖i x‖ = ‖x‖) (x : Fin j → P) : ‖(fun l => i (x l))‖ = ‖x‖ :=
  le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun l => by
      rw [hi]; exact norm_le_pi_norm x l)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun l => by
      rw [← hi]; exact norm_le_pi_norm (fun l => i (x l)) l)

lemma evalAtTuple_zero {j : ℕ} {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q]
    {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} : Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple τ 0 = fun m => constantCoeff (τ m) := by
  funext m
  exact Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalTsum_zero _

section
variable {k : Type u} [Field k] {p j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P} {β : Fin j → G.O}

lemma le_norm_sub_of_mem_fiberThroughOrigin (hH : Desingularization.NonarchimedeanAnalysis.Polydisc.IsHomogeneousPolydisc k p G β) {ρ : ℝ}
    (hρ : ∀ b ∈ Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin (fun m => (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)), b ≠ 0 → ρ ≤ ‖b‖)
    {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [Algebra k Q] (hQ : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k Q)
    (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖)
    (hF1 : Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin (fun m => map i (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) = (fun a m => i (a m)) '' Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin fun m => (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
    {z b : Fin j → Q} (hz : z ∈ Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin fun m => map i (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
    (hb : b ∈ Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin fun m => map i (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (hzb : z ≠ b) : ρ ≤ ‖z - b‖ := by
  have : CompleteSpace Q := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hQ.sph
  have hβ : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := fun m => (G.O_eq _).1 (β m).2
  set βQ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q := fun m => map i (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) with hβQdef
  have hβQ : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (βQ m) := fun m => Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.hasBoundedCoeffs_map i hi (hβ m)
  obtain ⟨g', τ', hτ'0, hC⟩ := hH.all Q i hQ hi b hb.1
  have hgI := hC.1
  have hτ' := hC.2.1
  have hconj : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ' (βQ m) = map (g' : Q →+* Q) (βQ m) := hC.2.2.1
  obtain ⟨τi, hτi, hl, hr⟩ := exists_inverse_evalAtTuple hτ'
  have hτi1 := Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism hτi
  have hτ'1 := Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism hτ'
  have h0b : Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple τ' 0 = b := by rw [evalAtTuple_zero]; funext m; exact hτ'0 m
  have hgc : ∀ m, g' (constantCoeff (βQ m)) = constantCoeff (βQ m) := fun m => by
    have := evalTsum_evalAtTuple_eq_map_evalTsum g' hgI hτ' hβQ hβQ hconj (w := 0) (fun l => by simp) m
    rw [h0b, hb.2 m] at this
    simp only [Pi.zero_apply, map_zero] at this
    rw [show (fun _ : Fin j => (0 : Q)) = 0 from rfl, Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalTsum_zero] at this; exact this.symm
  set w := Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple τi z with hw
  have hwD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc w := inOpenUnitPolydisc_evalAtTuple hτi1 hz.1
  set y : Fin j → Q := fun l => g'.symm (w l) with hy
  have hyD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc y := inOpenUnitPolydisc_symm_apply g' hgI hwD
  have hyF : y ∈ Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin βQ := ⟨hyD, fun m => by
    apply g'.injective
    rw [hgc, ← evalTsum_evalAtTuple_eq_map_evalTsum g' hgI hτ' hβQ hβQ hconj hwD m, hr z hz.1, hz.2 m]⟩
  have hy0 : y ≠ 0 := by
    intro h
    apply hzb
    have hw0 : w = 0 := by
      funext l
      have := congrFun h l
      simp only [hy, Pi.zero_apply] at this
      simpa using congrArg g' this
    rw [← hr z hz.1, ← hw, hw0, h0b]
  rw [hF1] at hyF
  obtain ⟨y₀, hy₀, hy₀e⟩ := hyF
  have hy₀0 : y₀ ≠ 0 := by
    rintro rfl; apply hy0; rw [← hy₀e]; funext l; simp
  have h1 : ρ ≤ ‖y‖ := by rw [← hy₀e, norm_comp_of_norm_map_eq i hi]; exact hρ y₀ hy₀ hy₀0
  refine h1.trans ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun l => ?_)
  have hτib : Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple τi b = 0 := by rw [← h0b, hl 0 (fun l => by simp)]
  have := Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.norm_evalAtTuple_sub_le hτi1 hb.1 hz.1 (norm_nonneg (z - b)) (fun m => norm_le_pi_norm (z - b) m) l
  rw [hτib] at this
  simp only [Pi.zero_apply, sub_zero] at this
  rw [hy, PolydiscAutomorphisms.norm_symm_apply g' hgI]
  exact this

end
end Desingularization.LogResolution.AlgClosedValuedFields.PolydiscAutomorphisms

end FiberThroughOrigin

section PolydiscAutomorphismInvariance

open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.PolydiscAutomorphisms
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {k : Type u} [Field k] {p j : ℕ} [hp : Fact p.Prime] {P : Type u} [NormedField P]
  [IsUltrametricDist P] [Algebra k P] [CharP P p] [PerfectRing P p] [CompleteSpace P]
  {G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P} {β : Fin j → G.O}

theorem exists_isPolydiscAutomorphism_comp_eq_self [CharP k p] (hH : Desingularization.NonarchimedeanAnalysis.Polydisc.IsHomogeneousPolydisc k p G β) (hFZ : Desingularization.NonarchimedeanAnalysis.FiniteSeparableCommonZeros.{u}) (hFB : Desingularization.NonarchimedeanAnalysis.OrthoPBasisPreservedBySeparableAdjoin.{u} p)
    (hTay : Desingularization.LogResolution.FiberSystems.ExistsUniqueTaylorMap.{u} p) (hN : Desingularization.LogResolution.FiberSystems.UltrametricInverseFunction.{u}) (hFE : Desingularization.LogResolution.FiberSystems.FibersUnderBaseChange k p)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hρ : ∀ b ∈ Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin (fun m => (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)), b ≠ 0 → ρ ≤ ‖b‖)
    {c : Fin j → P} (hc : c ∈ Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin fun m => (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (hcρ : ‖c‖ ≤ ρ) :
    ∃ D : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism D ∧ (∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (D m - X m) ≤ ρ) ∧
      (∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp D (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = β m) ∧ ∀ m, constantCoeff (D m) = c m := by
  have hP := hH.big
  have hβ : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := fun m => (G.O_eq _).1 (β m).2
  have hJ := hH.jc
  obtain ⟨Q, iN, iU, iA, ξ, g, τ, hQ, hξ, hτ0, hC⟩ := hH.gen
  have : CompleteSpace Q := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hQ.sph
  have : IsAlgClosed Q := hQ.ac
  have : CharP Q p := charP_of_injective_algebraMap (algebraMap k Q).injective p
  set i : P →+* Q := (ξ.comp G.ψ).comp (algebraMap P G.O) with hidef
  have hi : ∀ x, ‖i x‖ = ‖x‖ := fun x => by
    show ‖ξ (G.ψ (algebraMap P G.O x))‖ = ‖x‖
    rw [hξ, G.iso, Subalgebra.coe_algebraMap, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_C]
  set βQ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q := fun m => map i (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) with hβQdef
  set TB : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q := fun m => map ξ (G.taylor (G.ψ (β m))) with hTBdef
  have hβQ : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (βQ m) := fun m => Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.hasBoundedCoeffs_map i hi (hβ m)
  have hTaylorBoundedCoeffs : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (TB m) := fun m => Desingularization.NonarchimedeanAnalysis.FrobeniusRootComponents.hasBoundedCoeffs_map G.norm_coeff_taylor_le hξ _
  have hg := hC.1
  have hτ := hC.2.1
  have hconj : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (TB m) = map (g : Q →+* Q) (βQ m) := hC.2.2.1
  have hτ1 := Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism hτ
  have hτ00 : Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple τ 0 = 0 := by rw [evalAtTuple_zero]; funext m; exact hτ0 m
  set b : Fin j → Q := fun l => i (c l) with hbdef
  have hbD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc b := fun m => by rw [hi]; exact hc.1 m
  have hbF : b ∈ Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin βQ := ⟨hbD, fun m => by
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalTsum_map i hi hc.1 (hβ m), hc.2 m, ← constantCoeff_map]⟩
  have hgbD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc fun l => g (b l) := inOpenUnitPolydisc_apply g hg hbD
  set e : Fin j → Q := Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple τ fun l => g (b l) with hedef
  have hconstTB : ∀ m, constantCoeff (TB m) = ξ (G.ψ (β m)) := fun m => by
    rw [hTBdef]; simp only; rw [constantCoeff_map, G.constantCoeff_taylor]
  have hgc : ∀ m, g (constantCoeff (βQ m)) = constantCoeff (TB m) := fun m => by
    have := evalTsum_evalAtTuple_eq_map_evalTsum g hg hτ hβQ hTaylorBoundedCoeffs hconj (w := 0) (fun l => by simp) m
    rw [hτ00] at this
    simp only [Pi.zero_apply, map_zero] at this
    rw [show (fun _ : Fin j => (0 : Q)) = 0 from rfl, Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalTsum_zero, Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalTsum_zero] at this
    exact this.symm
  have hfibe : ∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum e (TB m) = ξ (G.ψ (β m)) := fun m => by
    rw [hedef, evalTsum_evalAtTuple_eq_map_evalTsum g hg hτ hβQ hTaylorBoundedCoeffs hconj hgbD m]
    simp only [RingEquiv.symm_apply_apply]
    rw [hbF.2 m, hgc, hconstTB]
  have he : ∀ m, ‖e m‖ ≤ ρ := fun m => by
    have h00 : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (0 : Fin j → Q) := fun l => by simp
    have := Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.norm_evalAtTuple_sub_le hτ1 h00 hgbD hρ0.le (fun l => by
      simp only [Pi.zero_apply, sub_zero]
      rw [hg, hi]; exact (norm_le_pi_norm c l).trans hcρ) m
    rw [hτ00] at this
    simpa using this
  obtain ⟨c0, hc0⟩ := hP.onto ρ hρ0.le
  set π : G.E := G.ψ (algebraMap P G.O c0) with hπdef
  have hπ : ‖π‖ = ρ := by
    rw [hπdef, G.iso, Subalgebra.coe_algebraMap, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_C, hc0]
  obtain ⟨τi, hτi, hl, hr⟩ := exists_inverse_evalAtTuple hτ
  have hτi1 := Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism hτi
  have hFE1 := (hFE j P G β hH).1 Q i hi
  have hsep : ∀ e' : Fin j → Q, (∀ m, ‖e' m‖ ≤ ‖π‖) →
      (∀ m, Desingularization.NonarchimedeanAnalysis.evalTsum e' (TB m) = ξ (G.ψ (β m))) → (∀ m, ‖e' m - e m‖ < ‖π‖) → e' = e := by
    intro e' he' hfib' hclose
    rw [hπ] at he' hclose
    have he'D : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc e' := fun m => (he' m).trans_lt hρ1
    have hwD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple τi e') := inOpenUnitPolydisc_evalAtTuple hτi1 he'D
    set z : Fin j → Q := fun l => g.symm (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple τi e' l) with hz
    have hzD : Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z := inOpenUnitPolydisc_symm_apply g hg hwD
    have hzF : z ∈ Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin βQ := ⟨hzD, fun m => by
      apply g.injective
      rw [hgc, hconstTB, ← hfib' m, ← hr e' he'D, evalTsum_evalAtTuple_eq_map_evalTsum g hg hτ hβQ hTaylorBoundedCoeffs hconj hwD m]⟩
    have hbe : Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple τi e = fun l => g (b l) := hl _ hgbD
    by_contra hne
    have hzb : z ≠ b := by
      intro h; apply hne
      rw [← hr e' he'D, ← hr e (inOpenUnitPolydisc_evalAtTuple hτ1 hgbD), hbe]
      congr 1; funext l
      have := congrFun h l
      simp only [hz] at this
      rw [← this, RingEquiv.apply_symm_apply]
    have h1 := le_norm_sub_of_mem_fiberThroughOrigin hH hρ hQ i hi hFE1 hzF hbF hzb
    have h2 : ‖e' - e‖ < ρ := (pi_norm_lt_iff hρ0).2 fun m => hclose m
    have h3 : ‖z - b‖ ≤ ‖e' - e‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun l => by
      have := Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.norm_evalAtTuple_sub_le hτi1 (inOpenUnitPolydisc_evalAtTuple hτ1 hgbD) he'D (norm_nonneg (e' - e))
        (fun m => norm_le_pi_norm (e' - e) m) l
      rw [hbe] at this
      have e1 : z l - b l = g.symm (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple τi e' l - g (b l)) := by
        show g.symm (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple τi e' l) - b l = _
        rw [map_sub, RingEquiv.symm_apply_apply]
      rw [Pi.sub_apply, e1, PolydiscAutomorphisms.norm_symm_apply g hg]
      exact this
    linarith
  have hπ0 : 0 < ‖π‖ := by rw [hπ]; exact hρ0
  have hπ1 : ‖π‖ < 1 := by rw [hπ]; exact hρ1
  have he' : ∀ m, ‖e m‖ ≤ ‖π‖ := fun m => by rw [hπ]; exact he m
  obtain ⟨ε, hε1, hεc, hεdeck, hεdisp⟩ :=
    exists_comp_taylor_eq_self_of_isolated β hFB hFZ hTay hJ hξ hπ0 hπ1 he' hfibe hsep
  rw [hπ] at hεdisp
  obtain ⟨κ, hκ1, hκdeck, hκdisp, hκid⟩ :=
    exists_comp_eq_self_of_conjugate hQ g hg hτ hβQ hTaylorBoundedCoeffs hconj hε1 hεdeck hρ0.le hεdisp
  have hκc : ∀ m, constantCoeff (κ m) = i (c m) := by
    have hgκ := isIntegralConstantCoeffLtOne_map g hg hκ1
    have key : e = Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple τ (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple (fun a => map (g : Q →+* Q) (κ a)) 0) := by
      funext m
      have := congrArg (Desingularization.NonarchimedeanAnalysis.evalTsum 0) (hκid m)
      rw [evalTsum_comp hτ1 (fun l => by simp) (hε1.hasBoundedCoeffs m),
        evalTsum_comp hgκ (fun l => by simp) (hτ1.hasBoundedCoeffs m), hτ00, Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalTsum_zero, hεc] at this
      exact this
    have h0 : Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.evalAtTuple (fun a => map (g : Q →+* Q) (κ a)) 0 = fun l => g (constantCoeff (κ l)) := by
      rw [evalAtTuple_zero]; funext l; rw [constantCoeff_map]; rfl
    rw [h0, hedef] at key
    have hinj := fun l => Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.norm_sub_le_of_norm_evalAtTuple_sub_le hτ hgbD (inOpenUnitPolydisc_apply g hg (fun l => (hκ1 l).2)) le_rfl
      (fun m => by rw [← key, sub_self, norm_zero]) l
    intro m
    have := hinj m
    rw [norm_le_zero_iff, sub_eq_zero] at this
    exact g.injective this
  obtain ⟨D, hD1, hDmap, hDc, hDdeck⟩ :=
    exists_map_eq_of_comp_map_eq_self i hi hN hP.onto hβ hJ hc.1 hc.2 hκ1 hκc hκdeck
  have hDdisp : ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (D m - X m) ≤ ρ := fun m =>
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le hρ0.le fun I => by
      have h1 : MvPowerSeries.map i (D m - X m) = κ m - X m := by rw [map_sub, hDmap, map_X]
      have := (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hκ1.hasBoundedCoeffs m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m)) I).trans (hκdisp m)
      rw [← h1, coeff_map, hi] at this
      exact this
  exact ⟨D, isPolydiscAutomorphism_of_supNorm_sub_X_le hD1 hρ1 hDdisp, hDdisp, hDdeck, hDc⟩

end
end Desingularization.LogResolution.AlgClosedValuedFields.PolydiscAutomorphisms

end PolydiscAutomorphismInvariance

section FiniteDeckGroup

open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields
open Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.AlgClosedValuedFields.PolydiscAutomorphisms Desingularization.NonarchimedeanAnalysis.PolydiscRecentering

lemma PolydiscAutomorphisms.formalPartialDeriv_map {j : ℕ} {P Q : Type u} [NormedField P] [NormedField Q] (i : P →+* Q)
    (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (m : Fin j) : Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m (MvPowerSeries.map i f) = MvPowerSeries.map i (Desingularization.NonarchimedeanAnalysis.formalPartialDeriv m f) := by
  ext K; rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv, coeff_map, coeff_map, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.coeff_formalPartialDeriv, map_mul, map_natCast]

lemma PolydiscAutomorphisms.hasConstantNorm_jacobian_map {j : ℕ} {P Q : Type u} [NormedField P] [NormedField Q]
    (i : P →+* Q) (hi : ∀ x, ‖i x‖ = ‖x‖) {β : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hβ : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (β m))
    (hJ : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β)) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasConstantNorm (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian fun m => MvPowerSeries.map i (β m)) := by
  have e : Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian (fun m => MvPowerSeries.map i (β m)) = MvPowerSeries.map i (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian β) := by
    rw [Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian, Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian, RingHom.map_det]
    congr 1; ext a b
    simp [PolydiscAutomorphisms.formalPartialDeriv_map]
  rw [e]
  refine ⟨by rw [constantCoeff_map]; exact (map_ne_zero i).2 hJ.1, fun I => ?_⟩
  rw [coeff_map, constantCoeff_map, hi, hi]; exact hJ.2 I

theorem firstBreakFiniteDeckGroup_of_finiteSeparableCommonZeros {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hFZ : Desingularization.NonarchimedeanAnalysis.FiniteSeparableCommonZeros.{u}) (hFB : Desingularization.NonarchimedeanAnalysis.OrthoPBasisPreservedBySeparableAdjoin.{u} p) (hTay : Desingularization.LogResolution.FiberSystems.ExistsUniqueTaylorMap.{u} p)
    (hN : Desingularization.LogResolution.FiberSystems.UltrametricInverseFunction.{u}) (hFE : Desingularization.LogResolution.FiberSystems.FibersUnderBaseChange k p) : Desingularization.NonarchimedeanAnalysis.Polydisc.FirstBreakFiniteDeckGroup k p := by
  intro j P _ _ _ G β hH a ha ha0
  have hP := hH.big
  have : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hP.sph
  have : IsAlgClosed P := hP.ac
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  have : PerfectRing P p := IsAlgClosed.perfectRing P p
  set βs : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := fun m => (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) with hβs
  have hβ : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (βs m) := fun m => (G.O_eq _).1 (β m).2
  have hJ := hH.jc
  have ha1 : ‖a‖ < 1 := (pi_norm_lt_iff one_pos).2 ha.1
  obtain ⟨hF1, hF2, -, -⟩ := hFE j P G β hH
  set S : Set (Fin j → P) := {b ∈ Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin βs | ‖b‖ ≤ ‖a‖} \ {0} with hSdef
  have hSfin : S.Finite := (hF2 ‖a‖ ha1).subset Set.diff_subset
  have haS : a ∈ S := ⟨⟨ha, le_rfl⟩, ha0⟩
  obtain ⟨b₀, hb₀S, hb₀min⟩ := Set.exists_min_image S (fun b => ‖b‖) hSfin ⟨a, haS⟩
  set ρ := ‖b₀‖ with hρdef
  have hb₀0 : b₀ ≠ 0 := hb₀S.2
  have hρ0 : 0 < ρ := norm_pos_iff.2 hb₀0
  have hρa : ρ ≤ ‖a‖ := hb₀min a haS
  have hρ1 : ρ < 1 := hρa.trans_lt ha1
  have hρ : ∀ b ∈ Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin βs, b ≠ 0 → ρ ≤ ‖b‖ := fun b hb hb0 => by
    by_cases h : ‖b‖ ≤ ‖a‖
    · exact hb₀min b ⟨⟨hb, h⟩, hb0⟩
    · exact hρa.trans (le_of_not_ge h)
  set Δ : Set (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :=
    {δ | IsPolydiscAutomorphism δ ∧ (∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (δ m - X m) ≤ ρ) ∧ ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ (βs m) = βs m} with hΔdef
  have EX : ∀ c ∈ Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin βs, ‖c‖ ≤ ρ → ∃ D ∈ Δ, ∀ m, constantCoeff (D m) = c m := fun c hc hcρ => by
    obtain ⟨D, h1, h2, h3, h4⟩ := exists_isPolydiscAutomorphism_comp_eq_self hH hFZ hFB hTay hN hFE hρ0 hρ1 hρ hc hcρ
    exact ⟨D, ⟨h1, h2, h3⟩, h4⟩
  have hX : (fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) ∈ Δ :=
    ⟨isPolydiscAutomorphism_X, fun m => by simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_zero, hρ0.le], fun m => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self _⟩
  have hdet : ∀ δ₁ ∈ Δ, ∀ δ₂ ∈ Δ, (∀ m, constantCoeff (δ₁ m) = constantCoeff (δ₂ m)) → δ₁ = δ₂ :=
    fun δ₁ h₁ δ₂ h₂ hc => eq_of_constantCoeff_eq_of_comp_eq_self hN hP.onto hβ hJ (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism h₁.1) (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism h₂.1) hc
      h₁.2.2 h₂.2.2
  have hcnorm : ∀ {F : Type u} [NormedField F] [IsUltrametricDist F] (δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j F),
      Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.IsIntegralConstantCoeffLtOne δ → (∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (δ m - X m) ≤ ρ) → ‖fun m => constantCoeff (δ m)‖ ≤ ρ :=
    fun δ hδ hd => (pi_norm_le_iff_of_nonneg hρ0.le).2 fun m => by
      have h := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hδ.hasBoundedCoeffs m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m)) 0
      rw [coeff_zero_eq_constantCoeff_apply, map_sub, constantCoeff_X, sub_zero] at h
      exact h.trans (hd m)
  have hconst : ∀ δ ∈ Δ, (fun m => constantCoeff (δ m)) ∈ Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin βs ∧
      ‖fun m => constantCoeff (δ m)‖ ≤ ρ := fun δ h =>
    ⟨⟨fun m => (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism h.1 m).2, evalTsum_constantCoeff_eq_of_comp_eq_self hβ (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism h.1) h.2.2⟩,
      hcnorm δ (Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism h.1) h.2.1⟩
  refine ⟨Δ, ρ, hρa, ?_, hX, ?_, fun δ => Iff.rfl, ?_, ?_⟩
  · refine Set.Finite.of_finite_image (f := fun δ m => constantCoeff (δ m))
      ((hF2 ρ hρ1).subset ?_) ?_
    · rintro _ ⟨δ, hδ, rfl⟩; exact ⟨(hconst δ hδ).1, (hconst δ hδ).2⟩
    · intro δ₁ h₁ δ₂ h₂ h
      exact hdet δ₁ h₁ δ₂ h₂ fun m => congrFun h m
  · obtain ⟨D, hD, hDc⟩ := EX b₀ hb₀S.1.1 le_rfl
    intro h
    have : D ∈ ({fun m => X m} : Set (Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) := h ▸ hD
    rw [Set.mem_singleton_iff] at this
    apply hb₀0
    funext m
    rw [← hDc m, this]; simp
  · intro δ hδ h0
    exact hdet δ hδ _ hX fun m => by rw [h0 m]; simp
  · intro Q _ _ _ i hQ hi a' ha'
    have : CompleteSpace Q := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete hQ.sph
    obtain ⟨g, τ, hτa, hC⟩ := hH.all Q i hQ hi a' ha'
    have hg := hC.1
    have hτ := hC.2.1
    set βQ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q := fun m => map i (βs m) with hβQdef
    have hconj : ∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ (βQ m) = map (g : Q →+* Q) (βQ m) := hC.2.2.1
    have hβQ : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (βQ m) := fun m => Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.hasBoundedCoeffs_map i hi (hβ m)
    have hF1Q := hF1 Q i hi
    have himg : ∀ D ∈ Δ, Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.IsIntegralConstantCoeffLtOne (fun m => MvPowerSeries.map i (D m)) ∧
        (∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp (fun m => MvPowerSeries.map i (D m)) (βQ m) = βQ m) ∧
        ∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (MvPowerSeries.map i (D m) - X m) ≤ ρ := fun D hD => by
      have hD1 := Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.isIntegralConstantCoeffLtOne_of_isPolydiscAutomorphism hD.1
      refine ⟨Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.isIntegralConstantCoeffLtOne_map i hi hD1, fun m => ?_, fun m => ?_⟩
      · rw [hβQdef]; simp only
        rw [← Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.map_comp i hi hD1 (hβ m), hD.2.2 m]
      · refine Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le hρ0.le fun I => ?_
        have e1 : MvPowerSeries.map i (D m) - X m = MvPowerSeries.map i (D m - X m) := by
          rw [map_sub, map_X]
        rw [e1, coeff_map, hi]
        exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (hD1.hasBoundedCoeffs m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m)) I).trans (hD.2.1 m)
    have memQ : ∀ δ' : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q, Desingularization.NonarchimedeanAnalysis.PolydiscRecentering.IsIntegralConstantCoeffLtOne δ' → (∀ m, Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ' (βQ m) = βQ m) →
        (∀ m, Desingularization.NonarchimedeanAnalysis.supNorm (δ' m - X m) ≤ ρ) → δ' ∈ (fun δ m => MvPowerSeries.map i (δ m)) '' Δ := by
      intro δ' h1 hdeck hdisp
      have hc'F : (fun m => constantCoeff (δ' m)) ∈ Desingularization.NonarchimedeanAnalysis.Polydisc.fiberThroughOrigin βQ :=
        ⟨fun m => (h1 m).2, evalTsum_constantCoeff_eq_of_comp_eq_self hβQ h1 hdeck⟩
      rw [hF1Q] at hc'F
      obtain ⟨c, hcF, hce⟩ := hc'F
      have hcρ : ‖c‖ ≤ ρ := by
        rw [← norm_comp_of_norm_map_eq i hi c]
        have hce' : (fun l => i (c l)) = fun m => constantCoeff (δ' m) := hce
        rw [hce']; exact hcnorm δ' h1 hdisp
      obtain ⟨D, hD, hDc⟩ := EX c hcF hcρ
      refine ⟨D, hD, ?_⟩
      obtain ⟨hD1, hDdeck, -⟩ := himg D hD
      have hce' : (fun l => i (c l)) = fun m => constantCoeff (δ' m) := hce
      refine eq_of_constantCoeff_eq_of_comp_eq_self hN hQ.onto hβQ (hasConstantNorm_jacobian_map i hi hβ hJ) hD1 h1 (fun m => ?_) hDdeck hdeck
      rw [constantCoeff_map, hDc m]; exact congrFun hce' m
    refine ⟨g, τ, hτa, hg, hτ, hconj, ?_, ?_⟩
    · rintro _ ⟨D, hD, rfl⟩
      obtain ⟨h1, hdeck, hdisp⟩ := himg D hD
      obtain ⟨δ', h1', hdeck', hdisp', hid⟩ :=
        exists_conjugate_comp_eq_self hQ g hg hτ hβQ hβQ hconj h1 hdeck hρ0.le hdisp
      exact ⟨δ', memQ δ' h1' hdeck' hdisp', hid⟩
    · rintro _ ⟨D, hD, rfl⟩
      obtain ⟨h1, hdeck, hdisp⟩ := himg D hD
      obtain ⟨κ, h1', hdeck', hdisp', hid⟩ :=
        exists_comp_eq_self_of_conjugate hQ g hg hτ hβQ hβQ hconj h1 hdeck hρ0.le hdisp
      exact ⟨κ, memQ κ h1' hdeck' hdisp', hid⟩

end Desingularization.LogResolution.AlgClosedValuedFields

end FiniteDeckGroup
