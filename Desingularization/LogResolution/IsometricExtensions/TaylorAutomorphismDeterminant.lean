module

public import Desingularization.LogResolution.IsometricExtensions.ClosedFieldRange
public import Mathlib.FieldTheory.Relrank

@[expose] public section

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
