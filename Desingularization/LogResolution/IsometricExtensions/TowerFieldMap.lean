module

public import Desingularization.LogResolution.IsometricExtensions.ClosedFieldRange
public import Mathlib.FieldTheory.Relrank
public import Desingularization.LogResolution.IsometricExtensions.ArtinSchreierTowerFlattening
public import Desingularization.CompleteValuedFields.IntegralSeries
public import Desingularization.HahnEmbedding.HahnSeriesAlgClosed

@[expose] public section

section TaylorAutomorphismDeterminant

section FieldRangeFinrank

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.PartialDerivativeLeibniz

lemma constantCoeff_jacobian {j : ℕ} {R : Type u} [NormedField R] (τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j R) :
    constantCoeff (Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian τ) = (Matrix.of fun a b => coeff (Finsupp.single b 1) (τ a)).det := by
  unfold Desingularization.NonarchimedeanAnalysis.Polydisc.jacobian
  rw [RingHom.map_det]
  congr 1
  ext a b
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
    ← coeff_zero_eq_constantCoeff_apply]
  show ((0 : Fin j →₀ ℕ) b + 1 : ℕ) * coeff (0 + Finsupp.single b 1) (τ a) = _
  simp

lemma finrank_top_subfield {E : Type u} [Field E] : Module.finrank (⊤ : Subfield E) E = 1 := by
  rw [← Subfield.relfinrank_top_right, Subfield.relfinrank_self]

variable {p : ℕ} [hp : Fact p.Prime] {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
  [CharP P p] {G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P}

theorem fieldRange_eq_top_of_isAutFixingOrigin [CompleteSpace P] {v : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hv : IsAutFixingOrigin v) {σ : G.E →+* G.E}
    (hσ : IsIsometricSubstMap G v σ) (hb : ∀ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g → Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst v g))
    (hon : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r)
    (hrad : ∃ (e : ℕ) (c : ℝ), c < 1 ∧ ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f → ∃ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g ∧
      Desingularization.NonarchimedeanAnalysis.supNorm (f ^ p ^ e - subst v g) ≤ c) : σ.fieldRange = ⊤ := by
  have hdet : ‖(Matrix.of fun a b => coeff (Finsupp.single b 1) (v a)).det‖ = 1 := by
    rw [← constantCoeff_jacobian]; exact hv.1.2
  obtain ⟨Gi, hGi, hG1, -⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_inverse_of_constantCoeff_eq_zero (fun m => (hv.1.1 m).1) hv.2 hdet
  refine eq_top_of_fieldRange_le_of_isClosed hσ hb hon hrad le_rfl (fun m => ?_) (isClosed_fieldRange hσ)
  have hGb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Gi m) := hGi.hasBoundedCoeffs m
  refine ⟨G.ψ ⟨Gi m, (G.O_eq _).2 hGb⟩, hσ.2 _ _ ?_⟩
  rw [G.u_eq, ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hv.2]; exact (hG1 m).symm

open Polynomial in
theorem finrank_fieldRange_of_artinSchreierSubst [PerfectRing P p] {a : Fin j} {π : P} (hπ : ‖π‖ < 1) {σ : G.E →+* G.E}
    (hσ : IsIsometricSubstMap G (artinSchreierSubst p a π) σ) (hb : ∀ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g → Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst (artinSchreierSubst p a π) g))
    (hon : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r)
    (hrad : ∃ (e : ℕ) (c : ℝ), c < 1 ∧ ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f → ∃ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g ∧
      Desingularization.NonarchimedeanAnalysis.supNorm (f ^ p ^ e - subst (artinSchreierSubst p a π) g) ≤ c) :
    Module.finrank σ.fieldRange G.E = p := by
  set K := σ.fieldRange
  set ua := G.ψ (G.u a)
  have hcst : σ (constantToField G π) = constantToField G π := apply_constantToField hσ.2 π
  let ck : K := ⟨constantToField G π ^ (p - 1), ⟨constantToField G π ^ (p - 1), by rw [map_pow, hcst]⟩⟩
  let sk : K := ⟨σ ua, ⟨ua, rfl⟩⟩
  set q : K[X] := Polynomial.X ^ p - (Polynomial.C ck * Polynomial.X + Polynomial.C sk)
  have hdeg1 : (Polynomial.C ck * Polynomial.X + Polynomial.C sk).natDegree ≤ 1 := by
    refine (natDegree_add_le _ _).trans (max_le ?_ (by simp))
    exact (natDegree_C_mul_le _ _).trans natDegree_X_le
  have hp2 := hp.out.two_le
  have hqm : q.Monic := monic_X_pow_sub (by
    refine lt_of_le_of_lt (degree_le_of_natDegree_le hdeg1) ?_
    exact_mod_cast (by omega : 1 < p))
  have hqdeg : q.natDegree = p := by
    rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
    rw [natDegree_X_pow]; omega
  have hqroot : aeval ua q = 0 := by
    have h := map_coordinate_of_artinSchreierSubst hσ a
    rw [if_pos rfl] at h
    simp only [q, map_sub, map_add, map_mul, aeval_X_pow, aeval_X, aeval_C]
    show ua ^ p - ((constantToField G π ^ (p - 1)) * ua + σ ua) = 0
    rw [h]; ring
  have hint : IsIntegral K ua := ⟨q, hqm, by rwa [← aeval_def]⟩
  set F := (IntermediateField.adjoin K {ua}).toSubfield
  have hKF : K ≤ F := fun x hx => (IntermediateField.adjoin K {ua}).algebraMap_mem ⟨x, hx⟩
  have hF : F = ⊤ := by
    refine eq_top_of_fieldRange_le_of_isClosed hσ hb hon hrad hKF (fun m => ?_)
      (isClosed_adjoin_of_isIntegral K (isClosed_fieldRange hσ) (exists_mem_fieldRange_one_lt_norm hσ hon) hint)
    by_cases hm : m = a
    · subst hm; exact IntermediateField.subset_adjoin K {ua} (Set.mem_singleton _)
    · have h := map_coordinate_of_artinSchreierSubst hσ m
      rw [if_neg hm] at h
      exact hKF ⟨_, h⟩
  have hadj : IntermediateField.adjoin K {ua} = ⊤ := by
    ext x
    simp only [IntermediateField.mem_top, iff_true]
    have : x ∈ F := by rw [hF]; trivial
    exact this
  rw [← IntermediateField.finrank_top', ← hadj, IntermediateField.adjoin.finrank hint]
  apply le_antisymm
  · exact (natDegree_le_natDegree (minpoly.min K ua hqm hqroot)).trans hqdeg.le
  · by_contra hlt
    rw [not_le] at hlt
    set g := minpoly K ua
    set n := g.natDegree
    have hsum : ∑ i ∈ Finset.range (n + 1), ((g.coeff i : K) : G.E) * ua ^ i = 0 := by
      have := minpoly.aeval K ua
      rw [aeval_eq_sum_range] at this
      rw [← this]
      exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def]; rfl
    have := coeff_eq_zero_of_sum_mul_pow_coordinate_eq_zero hσ hπ (n + 1) (by omega) (fun i => ((g.coeff i : K) : G.E))
      (fun i => (g.coeff i).2) hsum n (Nat.lt_succ_self n)
    have hlc : g.coeff n = 1 := minpoly.monic hint
    rw [hlc] at this
    exact one_ne_zero this

end Desingularization.LogResolution.FiberSystems.PartialDerivativeLeibniz

end FieldRangeFinrank

section TaylorAutomorphismDeterminant

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.PartialDerivativeLeibniz

lemma norm_det_le_one_of_norm_entry_le_one {j : ℕ} {E : Type u} [NormedField E] [IsUltrametricDist E]
    (M : Matrix (Fin j) (Fin j) E) (h : ∀ a b, ‖M a b‖ ≤ 1) : ‖M.det‖ ≤ 1 := by
  have h1 := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasIntegralCoeffs_det (M.map (C : E →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E)) fun a b => fun I => by
    rw [Matrix.map_apply, coeff_C]; split_ifs
    · exact h a b
    · simp
  have h2 : (M.map (C : E →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j E)).det = C M.det := by
    rw [RingHom.map_det]; rfl
  have := h1 0
  rwa [h2, coeff_zero_C] at this

variable {p : ℕ} [hp : Fact p.Prime] {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
  [CharP P p] {G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P}

lemma coeff_single_one_sub_C (b : Fin j) (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E) (c : G.E) :
    coeff (Finsupp.single b 1) (f - C c) = coeff (Finsupp.single b 1) f := by
  rw [map_sub, coeff_C, if_neg (Finsupp.single_ne_zero.2 one_ne_zero), sub_zero]

theorem norm_det_linear_taylor_eq_one_of_isAutFixingOrigin [CompleteSpace P] {v : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hv : IsAutFixingOrigin v) {σ : G.E →+* G.E}
    (hσ : IsIsometricSubstMap G v σ) :
    ‖(Matrix.of fun a b => coeff (Finsupp.single b 1) (G.taylor (σ (G.ψ (G.u a))))).det‖ = 1 := by
  classical
  have hdet : ‖(Matrix.of fun a b => coeff (Finsupp.single b 1) (v a)).det‖ = 1 := by
    rw [← constantCoeff_jacobian]; exact hv.1.2
  obtain ⟨Gi, hGi, hG1, -⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_inverse_of_constantCoeff_eq_zero (fun m => (hv.1.1 m).1) hv.2 hdet
  let g : Fin j → G.O := fun m => ⟨Gi m, (G.O_eq _).2 (hGi.hasBoundedCoeffs m)⟩
  have hg : ∀ m, σ (G.ψ (g m)) = G.ψ (G.u m) := fun m => hσ.2 _ _ (by
    rw [G.u_eq, ← Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_eq_subst hv.2]; exact (hG1 m).symm)
  have hgn : ∀ m, ‖G.ψ (g m)‖ ≤ 1 := fun m => by
    rw [G.iso]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one (hGi m).1
  set M := Matrix.of fun a b => coeff (Finsupp.single b 1) (G.taylor (σ (G.ψ (G.u a))))
  set A := Matrix.of fun m c => coeff (Finsupp.single c 1) (G.taylor (G.ψ (g m)))
  have hW0 : ∀ c, constantCoeff (G.taylor (σ (G.ψ (G.u c))) - C (σ (G.ψ (G.u c)))) = 0 := fun c => by
    rw [map_sub, constantCoeff_taylor, constantCoeff_C, sub_self]
  have hmul : A.map σ * M = 1 := by
    ext m b
    have h1 := congrArg (coeff (Finsupp.single b 1)) (taylor_map_eq_subst σ (G.ψ (g m)))
    rw [hg, G.taylor_coordinate, coeff_single_one_subst hW0] at h1
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.map_apply, A, M, Matrix.of_apply]
    simp only [coeff_single_one_sub_C, coeff_map] at h1
    rw [← h1, map_add, coeff_C, if_neg (Finsupp.single_ne_zero.2 one_ne_zero), zero_add, coeff_X]
    by_cases hmb : m = b
    · subst hmb; simp
    · rw [if_neg (fun h => hmb (Finsupp.single_left_injective one_ne_zero h).symm), if_neg hmb]
  have hd := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_one, show (A.map σ).det = σ A.det from (RingHom.map_det σ A).symm] at hd
  have hn := congrArg norm hd
  rw [norm_mul, hσ.1, norm_one] at hn
  have hA : ‖A.det‖ ≤ 1 := norm_det_le_one_of_norm_entry_le_one A fun m c => (G.norm_coeff_taylor_le _ _).trans (hgn m)
  have hM : ‖M.det‖ ≤ 1 := norm_det_le_one_of_norm_entry_le_one M fun a b => (G.norm_coeff_taylor_le _ _).trans (by rw [hσ.1]; exact norm_embedding_coordinate_le_one G a)
  by_contra hne
  have : ‖M.det‖ < 1 := lt_of_le_of_ne hM hne
  nlinarith [norm_nonneg A.det, norm_nonneg M.det]

theorem isAutFixingOrigin_map_taylor_sub_C (σ0 : G.E →+* G.E) (hσ0 : ∀ x, ‖σ0 x‖ = ‖x‖) (y : Fin j → G.E) (hy : ∀ m, ‖y m‖ ≤ 1)
    (hdet : ‖(Matrix.of fun a b => coeff (Finsupp.single b 1) (G.taylor (y a))).det‖ = 1) :
    IsAutFixingOrigin (fun m => map σ0 (G.taylor (y m)) - C (σ0 (y m))) := by
  have hc : ∀ m, constantCoeff (map σ0 (G.taylor (y m)) - C (σ0 (y m))) = 0 := fun m => by
    rw [map_sub, constantCoeff_map, constantCoeff_taylor, constantCoeff_C, sub_self]
  refine ⟨⟨fun m => ⟨fun I => ?_, by rw [hc, norm_zero]; exact zero_lt_one⟩, ?_⟩, hc⟩
  · by_cases hI : I = 0
    · rw [hI, coeff_zero_eq_constantCoeff_apply, hc, norm_zero]; exact zero_le_one
    · rw [map_sub, coeff_C, if_neg hI, sub_zero, coeff_map, hσ0]
      exact (G.norm_coeff_taylor_le _ _).trans (hy m)
  · rw [constantCoeff_jacobian]
    have : (Matrix.of fun a b => coeff (Finsupp.single b 1)
        (map σ0 (G.taylor (y a)) - C (σ0 (y a)))) =
        (Matrix.of fun a b => coeff (Finsupp.single b 1) (G.taylor (y a))).map σ0 := by
      ext a b; simp [coeff_single_one_sub_C, coeff_map]
    rw [this, show ((Matrix.of fun a b => coeff (Finsupp.single b 1) (G.taylor (y a))).map σ0).det =
      σ0 (Matrix.of fun a b => coeff (Finsupp.single b 1) (G.taylor (y a))).det from
      (RingHom.map_det σ0 _).symm, hσ0, hdet]

end Desingularization.LogResolution.FiberSystems.PartialDerivativeLeibniz

end TaylorAutomorphismDeterminant

end TaylorAutomorphismDeterminant

section ArtinSchreierSubstTower

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.PartialDerivativeLeibniz

theorem finrank_fieldRange_comp {E : Type u} [Field E] (σ1 σ2 : E →+* E) :
    Module.finrank (σ1.comp σ2).fieldRange E =
      Module.finrank σ1.fieldRange E * Module.finrank σ2.fieldRange E := by
  have hA : (σ1.comp σ2).fieldRange = σ2.fieldRange.map σ1 :=
    (RingHom.map_fieldRange σ1 σ2).symm
  have hB : σ1.fieldRange = (⊤ : Subfield E).map σ1 := RingHom.fieldRange_eq_map σ1
  have hle : (σ1.comp σ2).fieldRange ≤ σ1.fieldRange := by
    intro y hy
    obtain ⟨x, rfl⟩ := RingHom.mem_fieldRange.mp hy
    exact RingHom.mem_fieldRange.mpr ⟨σ2 x, rfl⟩
  have h := Subfield.relfinrank_mul_finrank_top hle
  have hr : Subfield.relfinrank (σ1.comp σ2).fieldRange σ1.fieldRange =
      Module.finrank σ2.fieldRange E := by
    rw [hA, hB, Subfield.relfinrank_map_map, Subfield.relfinrank_top_right]
  rw [hr] at h
  rw [← h, mul_comm]

theorem isAutFixingOrigin_X {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] :
    IsAutFixingOrigin (fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) := by
  refine ⟨⟨fun m => ⟨fun I => ?_, by simp⟩, by rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.jacobian_X]; simp⟩, fun m => by simp⟩
  rw [coeff_X]
  split_ifs <;> simp

theorem isArtinSchreierTower_artinSchreierSubst (p : ℕ) [Fact p.Prime] {j : ℕ} {P : Type u} [NormedField P]
    [IsUltrametricDist P]
    (a : Fin j) {π : P} (h0 : π ≠ 0) (h1 : ‖π‖ < 1) : IsArtinSchreierTower p 1 (artinSchreierSubst p a π) := by
  have hc : ∀ m, constantCoeff (artinSchreierSubst p a π m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0 := by
    intro m
    unfold artinSchreierSubst
    split_ifs
    · have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
      simp [zero_pow hp]
    · simp
  have hs : HasSubst (artinSchreierSubst p a π : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := hasSubst_of_constantCoeff_zero hc
  have ht : IsArtinSchreierTower p (0 + 1) _ :=
    IsArtinSchreierTower.step 0 (fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) a π (fun m => X m)
      (IsArtinSchreierTower.base (p := p) _ isAutFixingOrigin_X) h0 h1 isAutFixingOrigin_X
  have he : (fun m => (subst (fun m => (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (subst (artinSchreierSubst p a π : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
      ((X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) = artinSchreierSubst p a π := by
    funext m
    rw [subst_X hs]
    exact congrFun (subst_self (R := P) (σ := Fin j)) _
  rw [he] at ht
  exact ht

theorem map_artinSchreierSubst (p : ℕ) {j : ℕ} {R S : Type u} [NormedField R] [NormedField S] (f : R →+* S)
    (a : Fin j) (π : R) (m : Fin j) :
    MvPowerSeries.map f (artinSchreierSubst p a π m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j R) = artinSchreierSubst p a (f π) m := by
  unfold artinSchreierSubst
  split_ifs <;> simp [map_X, map_C]

end Desingularization.LogResolution.FiberSystems.PartialDerivativeLeibniz

end ArtinSchreierSubstTower

section IsometricSubstMapExistence

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.PartialDerivativeLeibniz

variable {p : ℕ} [hp : Fact p.Prime] {j : ℕ} {P : Type u} [NormedField P]
  [IsUltrametricDist P] [CharP P p] {G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P}

lemma exists_isIsometricSubstMap_of_isArtinSchreierTower (hT : TowerProperties.{u} p) (hM : IsMaximalValuedField P) {r : ℕ} {W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}
    (hW : IsArtinSchreierTower p r W) : ∃ σ : G.E →+* G.E, IsIsometricSubstMap G W σ :=
  exists_ringHom_norm_eq_of_subst (fun m => ((hT j P hM r W hW).1.1 m).2) (hT j P hM r W hW).2.1

lemma finrank_fieldRange_eq_one_of_eq_top {E : Type u} [Field E] {σ : E →+* E} (h : σ.fieldRange = ⊤) :
    Module.finrank σ.fieldRange E = 1 := by
  rw [h]; exact finrank_top_subfield

theorem exists_isIsometricSubstMap_finrank_eq_pow [CompleteSpace P] [PerfectRing P p] (hT : TowerProperties.{u} p) (hM : IsMaximalValuedField P)
    {r : ℕ} {W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hW : IsArtinSchreierTower p r W) :
    ∃ σ : G.E →+* G.E, IsIsometricSubstMap G W σ ∧ Module.finrank σ.fieldRange G.E = p ^ r ∧
      IsArtinSchreierTower p r (fun m => G.taylor (σ (G.ψ (G.u m))) - C (σ (G.ψ (G.u m)))) := by
  induction hW with
  | base v hv =>
    obtain ⟨σ, hσ⟩ := exists_isIsometricSubstMap_of_isArtinSchreierTower (G := G) hT hM (IsArtinSchreierTower.base v hv)
    have hTv := hT j P hM 0 v (IsArtinSchreierTower.base v hv)
    refine ⟨σ, hσ, ?_, IsArtinSchreierTower.base _ ?_⟩
    · rw [pow_zero]
      exact finrank_fieldRange_eq_one_of_eq_top (fieldRange_eq_top_of_isAutFixingOrigin hv hσ (fun g hg => (hTv.2.1 g hg).1) hM.onto hTv.1.2.2.2)
    · have := isAutFixingOrigin_map_taylor_sub_C (RingHom.id G.E) (fun _ => rfl) (fun m => σ (G.ψ (G.u m)))
        (fun m => by rw [hσ.1]; exact norm_embedding_coordinate_le_one G m) (norm_det_linear_taylor_eq_one_of_isAutFixingOrigin hv hσ)
      simpa [map_id] using this
  | step r w a π v hw hπ0 hπ1 hv ih =>
    obtain ⟨σw, hσw, hfw, htw⟩ := ih
    have hTA := hT j P hM 1 _ (isArtinSchreierTower_artinSchreierSubst p a hπ0 hπ1)
    have hTv := hT j P hM 0 v (IsArtinSchreierTower.base v hv)
    have hTw := hT j P hM r w hw
    obtain ⟨σA, hσA⟩ := exists_isIsometricSubstMap_of_isArtinSchreierTower (G := G) hT hM (isArtinSchreierTower_artinSchreierSubst p a hπ0 hπ1)
    obtain ⟨σv, hσv⟩ := exists_isIsometricSubstMap_of_isArtinSchreierTower (G := G) hT hM (IsArtinSchreierTower.base v hv)
    have h0A : ∀ m, constantCoeff (artinSchreierSubst p a π m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0 := constantCoeff_artinSchreierSubst a π
    have h0v : ∀ m, constantCoeff (v m) = 0 := hv.2
    have h0w : ∀ m, constantCoeff (w m) = 0 := fun m => (hTw.1.1 m).2
    have h0Av : ∀ m, constantCoeff (subst (artinSchreierSubst p a π) (v m)) = 0 := fun m => by
      rw [constantCoeff_subst_of_constantCoeff_eq_zero h0A, h0v]
    refine ⟨σw.comp (σA.comp σv), ⟨fun x => by simp [hσw.1, hσA.1, hσv.1], fun f f' hf => ?_⟩, ?_, ?_⟩
    · let f1 : G.O := ⟨subst v (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), (G.O_eq _).2 ((hTv.2.1 _ (hasBoundedCoeffs_coe G f)).1)⟩
      let f2 : G.O := ⟨subst (artinSchreierSubst p a π) (f1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), (G.O_eq _).2 ((hTA.2.1 _ (hasBoundedCoeffs_coe G f1)).1)⟩
      have e1 : σv (G.ψ f) = G.ψ f1 := hσv.2 _ _ rfl
      have e2 : σA (G.ψ f1) = G.ψ f2 := hσA.2 _ _ rfl
      have e3 : σw (G.ψ f2) = G.ψ f' := hσw.2 _ _ (by
        rw [hf]
        show _ = subst w (subst (artinSchreierSubst p a π) (subst v (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)))
        rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero h0v)
            (hasSubst_of_constantCoeff_zero h0A),
          subst_comp_subst_apply (hasSubst_of_constantCoeff_zero h0Av)
            (hasSubst_of_constantCoeff_zero h0w)])
      simp only [RingHom.comp_apply, e1, e2, e3]
    · rw [finrank_fieldRange_comp, finrank_fieldRange_comp, hfw,
        finrank_fieldRange_eq_one_of_eq_top (fieldRange_eq_top_of_isAutFixingOrigin hv hσv (fun g hg => (hTv.2.1 g hg).1) hM.onto hTv.1.2.2.2),
        finrank_fieldRange_of_artinSchreierSubst hπ1 hσA (fun g hg => (hTA.2.1 g hg).1) hM.onto hTA.1.2.2.2, pow_succ]
      ring
    · set σ0 := σw.comp σA
      set V : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E := fun m => map σ0 (G.taylor (σv (G.ψ (G.u m)))) - C (σ0 (σv (G.ψ (G.u m))))
      have hV : IsAutFixingOrigin V := isAutFixingOrigin_map_taylor_sub_C σ0 (fun x => by simp [σ0, hσw.1, hσA.1]) (fun m => σv (G.ψ (G.u m)))
        (fun m => by rw [hσv.1]; exact norm_embedding_coordinate_le_one G m) (norm_det_linear_taylor_eq_one_of_isAutFixingOrigin hv hσv)
      have hcst0 : constantToField G π ≠ 0 := fun h => by
        have := norm_constantToField (G := G) π; rw [h, norm_zero] at this; exact hπ0 (norm_eq_zero.1 this.symm)
      have hcst1 : ‖constantToField G π‖ < 1 := by rw [norm_constantToField]; exact hπ1
      have hstep := IsArtinSchreierTower.step r _ a (constantToField G π) V htw hcst0 hcst1 hV
      convert hstep using 1
      funext m
      set z := σv (G.ψ (G.u m))
      have hAt : (fun b => G.taylor (σA (G.ψ (G.u b))) - C (σA (G.ψ (G.u b)))) = artinSchreierSubst p a (constantToField G π) :=
        funext (taylor_map_coordinate_sub_C_of_artinSchreierSubst hσA)
      have h0A' : ∀ b, constantCoeff (artinSchreierSubst p a (constantToField G π) b : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E) = 0 := constantCoeff_artinSchreierSubst a _
      have hmapA : (fun b => map σw (artinSchreierSubst p a (constantToField G π) b : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E)) = artinSchreierSubst p a (constantToField G π) := by
        funext b; rw [map_artinSchreierSubst, apply_constantToField hσw.2]
      have hWt0 : ∀ b, constantCoeff (G.taylor (σw (G.ψ (G.u b))) - C (σw (G.ψ (G.u b)))) = 0 := fun b => by
        rw [map_sub, constantCoeff_taylor, constantCoeff_C, sub_self]
      have hsplit : map σ0 (G.taylor z) = V m + C (σ0 z) := by simp [V, z]
      have hmm : map σw (map σA (G.taylor z)) = map σ0 (G.taylor z) := by
        rw [MvPowerSeries.map_comp]; rfl
      show G.taylor (σw (σA z)) - C (σw (σA z)) = _
      rw [taylor_map_eq_subst σw, taylor_map_eq_subst σA, hAt, map_subst (hasSubst_of_constantCoeff_zero h0A'), hmapA,
        hmm, hsplit,
        ← coe_substAlgHom (hasSubst_of_constantCoeff_zero h0A'), map_add, coe_substAlgHom, MvPowerSeries.subst_C,
        ← coe_substAlgHom (hasSubst_of_constantCoeff_zero hWt0), map_add, coe_substAlgHom, MvPowerSeries.subst_C]
      simp [σ0]

end Desingularization.LogResolution.FiberSystems.PartialDerivativeLeibniz

end IsometricSubstMapExistence

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems

theorem existsTowerFieldMap_of_towerProperties {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hT : TowerProperties.{u} p) : ExistsTowerFieldMap k p := by
  intro j P _ _ _ G hbig r w hw
  have : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  haveI : IsAlgClosed P := hbig.ac
  haveI : CompleteSpace P := Desingularization.AbsorbingWords.HahnSeriesApproximation.completeSpace_of_sphericallyComplete hbig.sph
  have hM : IsMaximalValuedField P := ⟨hbig.ac, hbig.sph, hbig.onto⟩
  obtain ⟨σ, hσ, hfin, htow⟩ := PartialDerivativeLeibniz.exists_isIsometricSubstMap_finrank_eq_pow (G := G) hT hM hw
  have h0 : ∀ m, constantCoeff ((w m : G.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0 :=
    fun m => ((hT j P hM r _ hw).1.1 m).2
  have hu : ∀ m, σ (G.ψ (G.u m)) = G.ψ (w m) := fun m =>
    hσ.2 _ _ (by rw [G.u_eq, subst_X (hasSubst_of_constantCoeff_zero h0)])
  have hfun : (fun m => G.taylor (G.ψ (w m)) - C (G.ψ (w m))) =
      fun m => G.taylor (σ (G.ψ (G.u m))) - C (σ (G.ψ (G.u m))) :=
    funext fun m => by rw [hu]
  refine ⟨hfun ▸ htow, σ, ⟨hσ.1, hσ.2, fun x => ?_⟩, hfin⟩
  rw [PartialDerivativeLeibniz.taylor_map_eq_subst σ x, hfun]

end Desingularization.LogResolution.FiberSystems
