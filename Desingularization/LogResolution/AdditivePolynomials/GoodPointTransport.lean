module

public import Desingularization.LogResolution.AdditivePolynomials.BestApproximation
public import Desingularization.LogResolution.AdditivePolynomials.SeriesEvaluation

@[expose] public section

section BoundedSeriesEvaluation

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ContractiveFiniteSums
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FramedSeriesSetting k p η j)

lemma norm_coeff_le_norm_sum_mul_one : ∀ c : Fin 1 → P, (∀ i, c i ∈ U.K') → ∀ i,
    ‖c i‖ ≤ ‖∑ i, c i * ((fun _ => (1 : U.AA)) i : P)‖ := by
  intro c _ i
  rw [Fin.sum_univ_one, Subring.coe_one, mul_one, Subsingleton.elim i 0]

theorem norm_ofBoundedSeries (c : U.O) : ‖U.jO c‖ = Desingularization.NonarchimedeanAnalysis.supNorm (c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  have h := U.orthO 1 (fun _ => 1) (fun _ => by simp) (norm_coeff_le_norm_sum_mul_one U) (fun _ => c)
  simp only [Fin.sum_univ_one, map_one, mul_one] at h
  exact le_antisymm ((h _ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)).2 fun _ => le_rfl)
    ((h _ (norm_nonneg _)).1 le_rfl 0)

lemma exists_mem_coeffField_norm_eq : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ U.K', ‖x‖ = r := fun r hr => by
  obtain ⟨x, hx, hxr⟩ := U.scal.2 r hr
  exact ⟨x, U.le₁ hx, hxr⟩

lemma supNorm_taylor (g : U.K') : Desingularization.NonarchimedeanAnalysis.supNorm (U.taylor g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = ‖(g : P)‖ := by
  apply le_antisymm
  · exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le (norm_nonneg _) fun I => U.norm_coeff_taylor_le g I
  · have := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm ((U.O_eq _).1 (U.taylor g).2) 0
    rwa [coeff_zero_eq_constantCoeff_apply, U.constantCoeff_taylor] at this

def ofSubfield (g : U.K') : U.AA := ⟨g, U.aff.2.2.1 g.2⟩

theorem norm_ofAdjoinRange (y : U.AA) : ‖U.jA y‖ = ‖(y : P)‖ := by
  by_cases hy : (y : P) = 0
  · have : y = 0 := Subtype.ext hy
    rw [hy, norm_zero, this, map_zero, norm_zero]
  obtain ⟨a, haK, ha⟩ := exists_mem_coeffField_norm_eq U ‖(y : P)‖ (norm_nonneg _)
  have ha0 : a ≠ 0 := by rintro rfl; rw [norm_zero] at ha; exact hy (norm_eq_zero.1 ha.symm)
  set m : U.AA := ⟨a⁻¹ * y, U.AA.mul_mem (U.aff.2.2.1 (U.K'.inv_mem haK)) y.2⟩
  have hm1 : ‖(m : P)‖ = 1 := by
    show ‖a⁻¹ * (y : P)‖ = 1
    rw [norm_mul, norm_inv, ha, inv_mul_cancel₀ (norm_ne_zero_iff.2 hy)]
  have hym : y = ofSubfield U ⟨a, haK⟩ * m := by
    apply Subtype.ext
    show (y : P) = a * (a⁻¹ * y)
    rw [← mul_assoc, mul_inv_cancel₀ ha0, one_mul]
  have horth : ∀ c : Fin 1 → P, (∀ i, c i ∈ U.K') → ∀ i, ‖c i‖ ≤ ‖∑ i, c i * ((fun _ => m) i : P)‖ := by
    intro c _ i
    rw [Fin.sum_univ_one, norm_mul, hm1, mul_one, Subsingleton.elim i 0]
  have h := U.orthO 1 (fun _ => m) (fun _ => hm1.le) horth (fun _ => U.taylor ⟨a, haK⟩)
  simp only [Fin.sum_univ_one] at h
  rw [supNorm_taylor] at h
  have e : U.jA y = U.jO (U.taylor ⟨a, haK⟩) * U.jA m := by
    rw [hym, map_mul]; congr 1; exact U.compat _
  rw [e, ← ha]
  exact le_antisymm ((h _ (norm_nonneg _)).2 fun _ => le_rfl) ((h _ (norm_nonneg _)).1 le_rfl 0)

noncomputable def evalBounded [CompleteSpace P] (e : Fin j → P) (he : ∀ m, ‖e m‖ < 1) : U.O →+* P where
  toFun f := Desingularization.NonarchimedeanAnalysis.evalTsum e (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
  map_one' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_one e
  map_mul' f g := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_mul he ((U.O_eq _).1 f.2) ((U.O_eq _).1 g.2)
  map_zero' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_zero e
  map_add' f g := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add he ((U.O_eq _).1 f.2) ((U.O_eq _).1 g.2)

lemma evalBounded_apply [CompleteSpace P] (e : Fin j → P) (he : ∀ m, ‖e m‖ < 1) (f : U.O) :
    evalBounded U e he f = Desingularization.NonarchimedeanAnalysis.evalTsum e (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := rfl

lemma isContractive_evalBounded [CompleteSpace P] (e : Fin j → P) (he : ∀ m, ‖e m‖ < 1) :
    IsContractive (O := U.O) (evalBounded U e he) :=
  ⟨fun f => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_evalTsum_le_supNorm (fun m => (he m).le) _ ((U.O_eq _).1 f.2), fun b => by
    rw [evalBounded_apply, Subalgebra.coe_algebraMap, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C]⟩

lemma evalBounded_X [CompleteSpace P] (e : Fin j → P) (he : ∀ m, ‖e m‖ < 1) (l : Fin j) :
    evalBounded U e he ⟨X l, (U.O_eq _).2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X l)⟩ = e l := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X e l
end

end Desingularization.LogResolution.AnalyticFrames.ContractiveFiniteSums

end BoundedSeriesEvaluation

section SubfieldRestriction

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ContractiveFiniteSums
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FramedSeriesSetting k p η j)

def restrictSubfield (x : U.AA →+* P) : U.K' →+* P where
  toFun g := x (ofSubfield U g)
  map_one' := by rw [← x.map_one]; rfl
  map_mul' a b := by rw [← x.map_mul]; rfl
  map_zero' := by rw [← x.map_zero]; rfl
  map_add' a b := by rw [← x.map_add]; rfl

theorem norm_baseCoords_le_one (l : Fin j) : ‖((U.u l : U.K') : P)‖ ≤ 1 :=
  (U.opb.2 (fun _ => 0) (fun _ => ⟨0, (Fact.out : p.Prime).pos⟩)).2 l

theorem evalBounded_taylor [CompleteSpace P] (hUU : Desingularization.LogResolution.FiberSystems.RingHomUniqueAndDisplaced.{u} p) (x : U.AA →+* P) {cx : ℝ} (hcx : cx < 1)
    (hx1 : ∀ y : U.AA, ‖x y‖ ≤ ‖(y : P)‖)
    (hx2 : ∀ y : U.AA, (y : P) ∈ U.K' → ‖x y - y‖ ≤ cx * ‖(y : P)‖)
    (e : Fin j → P) (he_def : ∀ l, e l = x (ofSubfield U (U.u l)) - U.u l) (he : ∀ m, ‖e m‖ < 1) :
    ∀ g, evalBounded U e he (U.taylor g) = x (ofSubfield U g) := by
  set c0 := max cx 0
  have hc0 : 0 ≤ c0 := le_max_right _ _
  have hel : ∀ l, ‖e l‖ ≤ c0 := fun l => by
    rw [he_def]
    refine (hx2 _ (U.u l).2).trans ?_
    calc cx * ‖((U.u l : U.K') : P)‖ ≤ c0 * ‖((U.u l : U.K') : P)‖ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      _ ≤ c0 * 1 := mul_le_mul_of_nonneg_left (norm_baseCoords_le_one U l) hc0
      _ = c0 := mul_one _
  have hφ := (hUU (↥U.K') (Fin j) U.u U.opb P (restrictSubfield U x) (fun g => hx1 _)).1
    ((evalBounded U e he).comp U.taylor) c0 (max_lt hcx zero_lt_one) ?_ ?_
  · exact fun g => RingHom.congr_fun hφ g
  · intro g
    simp only [RingHom.comp_apply]
    have h1 := norm_sub_constantCoeff_le_mul_supNorm U.O_eq (isContractive_evalBounded U e he) hc0
      (fun l => by rw [evalBounded_X]; exact hel l) (U.taylor g)
    rw [U.constantCoeff_taylor, supNorm_taylor] at h1
    have h2 : ‖(g : P) - restrictSubfield U x g‖ ≤ c0 * ‖(g : P)‖ := by
      rw [norm_sub_rev]
      exact (hx2 (ofSubfield U g) g.2).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    have : evalBounded U e he (U.taylor g) - restrictSubfield U x g = (evalBounded U e he (U.taylor g) - g) + ((g : P) - restrictSubfield U x g) := by
      ring
    rw [this]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h2)
  · intro l
    simp only [RingHom.comp_apply]
    rw [evalBounded_apply, U.taylor_baseCoords, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_add he (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _),
      Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X, he_def]
    show _ = x (ofSubfield U (U.u l))
    ring

lemma ofAdjoinRange_ofSubfield (g : U.K') : U.jA (ofSubfield U g) = U.jO (U.taylor g) := U.compat g

theorem norm_sum_map_mul_le_norm_sum (ψ0 : U.O →+* P) (hψ0 : IsContractive (O := U.O) ψ0) (x : U.AA →+* P)
    (hx1 : ∀ y : U.AA, ‖x y‖ ≤ ‖(y : P)‖) (htay : ∀ g, ψ0 (U.taylor g) = x (ofSubfield U g))
    (s : ℕ) (c : Fin s → U.O) (m : Fin s → U.AA) :
    ‖∑ i, ψ0 (c i) * x (m i)‖ ≤ ‖∑ i, U.jO (c i) * U.jA (m i)‖ := by
  obtain ⟨t, b, hb, hbA, hsp⟩ := exists_isOrthonormal_spanning U.sph U.aff.2.2.1 (exists_mem_coeffField_norm_eq U) s (fun i => (m i : P))
    (fun i => (m i).2)
  choose a ha hm using hsp
  set B : Fin t → U.AA := fun l => ⟨b l, hbA l⟩
  set A : Fin s → Fin t → U.K' := fun i l => ⟨a i l, ha i l⟩
  have hmi : ∀ i, m i = ∑ l, ofSubfield U (A i l) * B l := fun i => by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finset_sum]
    exact hm i
  set d : Fin t → U.O := fun l => ∑ i, c i * U.taylor (A i l)
  have hv : ∑ i, U.jO (c i) * U.jA (m i) = ∑ l, U.jO (d l) * U.jA (B l) := by
    simp only [d, hmi, map_sum, map_mul, ofAdjoinRange_ofSubfield, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by ring
  have he : ∑ i, ψ0 (c i) * x (m i) = ∑ l, ψ0 (d l) * x (B l) := by
    simp only [d, hmi, map_sum, map_mul, ← htay, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by ring
  rw [he, hv]
  have hd := (U.orthO t B (fun l => hb.1 l) hb.2 d _ (norm_nonneg _)).1 le_rfl
  refine norm_sum_le_of_forall_le _ _ (norm_nonneg _) fun l _ => ?_
  rw [norm_mul]
  calc ‖ψ0 (d l)‖ * ‖x (B l)‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm ((d l : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) * 1 :=
        mul_le_mul (hψ0.1 _) ((hx1 _).trans (hb.1 l)) (norm_nonneg _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)
    _ ≤ _ := by rw [mul_one]; exact hd l

end

end Desingularization.LogResolution.AnalyticFrames.ContractiveFiniteSums

end SubfieldRestriction

section FiniteSum

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ContractiveFiniteSums
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FramedSeriesSetting k p η j)

noncomputable def finSum {s : ℕ} (c : Fin s → U.O) (m : Fin s → U.AA) : U.OO := ∑ i, U.jO (c i) * U.jA (m i)

noncomputable def finSumValue (ψ0 : U.O →+* P) (x : U.AA →+* P) {s : ℕ} (c : Fin s → U.O) (m : Fin s → U.AA) : P :=
  ∑ i, ψ0 (c i) * x (m i)

def IsFiniteSum (f : U.OO) : Prop := ∃ (s : ℕ) (c : Fin s → U.O) (m : Fin s → U.AA), f = finSum U c m

variable {U}

lemma finSum_append {s t : ℕ} (c : Fin s → U.O) (m : Fin s → U.AA) (c' : Fin t → U.O)
    (m' : Fin t → U.AA) : finSum U (Fin.append c c') (Fin.append m m') = finSum U c m + finSum U c' m' := by
  simp [finSum, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

lemma finSumValue_append (ψ0 : U.O →+* P) (x : U.AA →+* P) {s t : ℕ} (c : Fin s → U.O) (m : Fin s → U.AA)
    (c' : Fin t → U.O) (m' : Fin t → U.AA) :
    finSumValue U ψ0 x (Fin.append c c') (Fin.append m m') = finSumValue U ψ0 x c m + finSumValue U ψ0 x c' m' := by
  simp [finSumValue, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

lemma finSum_neg {s : ℕ} (c : Fin s → U.O) (m : Fin s → U.AA) :
    finSum U (fun i => -c i) m = -finSum U c m := by
  simp [finSum, Finset.sum_neg_distrib]

lemma finSumValue_neg (ψ0 : U.O →+* P) (x : U.AA →+* P) {s : ℕ} (c : Fin s → U.O) (m : Fin s → U.AA) :
    finSumValue U ψ0 x (fun i => -c i) m = -finSumValue U ψ0 x c m := by
  simp [finSumValue, Finset.sum_neg_distrib]

lemma finSum_mul {s t : ℕ} (c : Fin s → U.O) (m : Fin s → U.AA) (c' : Fin t → U.O)
    (m' : Fin t → U.AA) :
    finSum U (fun k => c (finProdFinEquiv.symm k).1 * c' (finProdFinEquiv.symm k).2)
      (fun k => m (finProdFinEquiv.symm k).1 * m' (finProdFinEquiv.symm k).2) =
      finSum U c m * finSum U c' m' := by
  simp only [finSum, map_mul]
  rw [Finset.sum_mul_sum, ← Finset.sum_product', Finset.univ_product_univ]
  exact Fintype.sum_equiv finProdFinEquiv.symm _ _ fun k => by ring

lemma finSumValue_mul (ψ0 : U.O →+* P) (x : U.AA →+* P) {s t : ℕ} (c : Fin s → U.O) (m : Fin s → U.AA)
    (c' : Fin t → U.O) (m' : Fin t → U.AA) :
    finSumValue U ψ0 x (fun k => c (finProdFinEquiv.symm k).1 * c' (finProdFinEquiv.symm k).2)
      (fun k => m (finProdFinEquiv.symm k).1 * m' (finProdFinEquiv.symm k).2) =
      finSumValue U ψ0 x c m * finSumValue U ψ0 x c' m' := by
  simp only [finSumValue, map_mul]
  rw [Finset.sum_mul_sum, ← Finset.sum_product', Finset.univ_product_univ]
  exact Fintype.sum_equiv finProdFinEquiv.symm _ _ fun k => by ring
end

end Desingularization.LogResolution.AnalyticFrames.ContractiveFiniteSums

end FiniteSum

section FiniteSumEvaluation

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ContractiveFiniteSums
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FramedSeriesSetting k p η j)

def finSumSubring : Subring U.OO where
  carrier := {f | IsFiniteSum U f}
  zero_mem' := ⟨0, Fin.elim0, Fin.elim0, by simp [finSum]⟩
  one_mem' := ⟨1, fun _ => 1, fun _ => 1, by simp [finSum]⟩
  add_mem' := by
    rintro _ _ ⟨s, c, m, rfl⟩ ⟨t, c', m', rfl⟩
    exact ⟨s + t, Fin.append c c', Fin.append m m', (finSum_append c m c' m').symm⟩
  neg_mem' := by
    rintro _ ⟨s, c, m, rfl⟩
    exact ⟨s, fun i => -c i, m, (finSum_neg c m).symm⟩
  mul_mem' := by
    rintro _ _ ⟨s, c, m, rfl⟩ ⟨t, c', m', rfl⟩
    exact ⟨s * t, _, _, (finSum_mul c m c' m').symm⟩

variable {U} (ψ0 : U.O →+* P) (x : U.AA →+* P)

noncomputable def finSumEval (f : finSumSubring U) : P :=
  Classical.epsilon fun z : P => ∃ (s : ℕ) (c : Fin s → U.O) (m : Fin s → U.AA),
    (f : U.OO) = finSum U c m ∧ z = finSumValue U ψ0 x c m

variable {ψ0 x}
variable (hb : ∀ (s : ℕ) (c : Fin s → U.O) (m : Fin s → U.AA), ‖finSumValue U ψ0 x c m‖ ≤ ‖finSum U c m‖)

include hb in
lemma finSumValue_congr {s t : ℕ} {c : Fin s → U.O} {m : Fin s → U.AA} {c' : Fin t → U.O} {m' : Fin t → U.AA}
    (h : finSum U c m = finSum U c' m') : finSumValue U ψ0 x c m = finSumValue U ψ0 x c' m' := by
  have := hb _ (Fin.append c fun i => -c' i) (Fin.append m m')
  rw [finSum_append, finSumValue_append, finSum_neg, finSumValue_neg, h, add_neg_cancel, norm_zero] at this
  rw [← sub_eq_zero, sub_eq_add_neg]
  exact norm_le_zero_iff.1 this

include hb in
lemma finSumEval_eq {f : finSumSubring U} {s : ℕ} {c : Fin s → U.O} {m : Fin s → U.AA} (h : (f : U.OO) = finSum U c m) :
    finSumEval ψ0 x f = finSumValue U ψ0 x c m := by
  have hex : ∃ z : P, ∃ (s : ℕ) (c : Fin s → U.O) (m : Fin s → U.AA),
      (f : U.OO) = finSum U c m ∧ z = finSumValue U ψ0 x c m := ⟨_, s, c, m, h, rfl⟩
  obtain ⟨s', c', m', h', hz⟩ := Classical.epsilon_spec hex
  rw [finSumEval, hz]
  exact finSumValue_congr hb (h'.symm.trans h)

noncomputable def finSumEvalHom : finSumSubring U →+* P where
  toFun := finSumEval ψ0 x
  map_one' := by
    rw [finSumEval_eq hb (s := 1) (c := fun _ => 1) (m := fun _ => 1) (by simp [finSum])]
    simp [finSumValue]
  map_mul' f g := by
    obtain ⟨s, c, m, hf⟩ := f.2
    obtain ⟨t, c', m', hg⟩ := g.2
    rw [finSumEval_eq hb hf, finSumEval_eq hb hg, finSumEval_eq hb (show ((f * g : finSumSubring U) : U.OO) = _ from by
      rw [Subring.coe_mul, hf, hg]; exact (finSum_mul c m c' m').symm), finSumValue_mul]
  map_zero' := by
    rw [finSumEval_eq hb (s := 0) (c := Fin.elim0) (m := Fin.elim0) (by simp [finSum])]
    simp [finSumValue]
  map_add' f g := by
    obtain ⟨s, c, m, hf⟩ := f.2
    obtain ⟨t, c', m', hg⟩ := g.2
    rw [finSumEval_eq hb hf, finSumEval_eq hb hg, finSumEval_eq hb (show ((f + g : finSumSubring U) : U.OO) = _ from by
      rw [Subring.coe_add, hf, hg]; exact (finSum_append c m c' m').symm), finSumValue_append]

include hb in
lemma norm_finSumEvalHom_le (f : finSumSubring U) : ‖finSumEvalHom hb f‖ ≤ ‖f‖ := by
  obtain ⟨s, c, m, hf⟩ := f.2
  show ‖finSumEval ψ0 x f‖ ≤ ‖(f : U.OO)‖
  rw [finSumEval_eq hb hf, hf]
  exact hb s c m
end

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  {U : FramedSeriesSetting k p η j}

theorem exists_ringHom_completedRing_of_norm_le [CompleteSpace P] {ψ0 : U.O →+* P} {x : U.AA →+* P}
    (hb : ∀ (s : ℕ) (c : Fin s → U.O) (m : Fin s → U.AA), ‖finSumValue U ψ0 x c m‖ ≤ ‖finSum U c m‖) :
    ∃ EV : U.OO →+* P, (∀ f, ‖EV f‖ ≤ ‖f‖) ∧ (∀ c, EV (U.jO c) = ψ0 c) ∧
      ∀ y, EV (U.jA y) = x y := by
  have ue : IsUniformInducing (finSumSubring U).subtype := isUniformInducing_val _
  have dr : DenseRange (finSumSubring U).subtype := by
    refine Metric.denseRange_iff.2 fun f r hr => ?_
    obtain ⟨s, c, g, h⟩ := U.dense f r hr
    refine ⟨⟨_, s, c, fun i => ⟨η (g i), U.hL _⟩, rfl⟩, ?_⟩
    rw [dist_eq_norm]; exact h
  have hf : UniformContinuous (finSumEvalHom hb) :=
    AddMonoidHomClass.uniformContinuous_of_bound (finSumEvalHom hb) 1 fun f => by
      rw [one_mul]; exact norm_finSumEvalHom_le hb f
  have hcont := (uniformContinuous_uniformly_extend ue dr hf).continuous
  set EV := IsDenseInducing.extendRingHom ue dr hf with hEV
  have hext : ∀ a : finSumSubring U, EV a = finSumEvalHom hb a := fun a =>
    (ue.isDenseInducing dr).extend_eq hf.continuous a
  have hEVc : Continuous EV := hcont
  refine ⟨EV, fun f => ?_, fun c => ?_, fun y => ?_⟩
  · refine DenseRange.induction_on dr f (isClosed_le (continuous_norm.comp hEVc) continuous_norm)
      fun a => ?_
    rw [show ((finSumSubring U).subtype a : U.OO) = (a : U.OO) from rfl, hext]
    exact norm_finSumEvalHom_le hb a
  · have hr : IsFiniteSum U (U.jO c) := ⟨1, fun _ => c, fun _ => 1, by simp [finSum]⟩
    have := hext ⟨_, hr⟩
    refine this.trans ?_
    show finSumEval ψ0 x ⟨_, hr⟩ = _
    rw [finSumEval_eq hb (s := 1) (c := fun _ => c) (m := fun _ => 1) (by simp [finSum])]
    simp [finSumValue]
  · have hr : IsFiniteSum U (U.jA y) := ⟨1, fun _ => 1, fun _ => y, by simp [finSum]⟩
    have := hext ⟨_, hr⟩
    refine this.trans ?_
    show finSumEval ψ0 x ⟨_, hr⟩ = _
    rw [finSumEval_eq hb (s := 1) (c := fun _ => 1) (m := fun _ => y) (by simp [finSum])]
    simp [finSumValue]
end

end Desingularization.LogResolution.AnalyticFrames.ContractiveFiniteSums

end FiniteSumEvaluation

section EquivariantContractivePair

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ContractiveFiniteSums
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FramedSeriesSetting k p η j)

lemma norm_sub_baseCoords_lt_one_of_isGoodPoint (x : U.AA →+* P) (hx : IsGoodPoint U.K' U.AA x) (l : Fin j) :
    ‖x (ofSubfield U (U.u l)) - ((U.u l : U.K') : P)‖ < 1 := by
  obtain ⟨cx, hcx, hx2⟩ := hx.2
  refine lt_of_le_of_lt (hx2 _ (U.u l).2) ?_
  calc cx * ‖((U.u l : U.K') : P)‖ ≤ max cx 0 * ‖((U.u l : U.K') : P)‖ :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
    _ ≤ max cx 0 * 1 := mul_le_mul_of_nonneg_left (norm_baseCoords_le_one U l) (le_max_right _ _)
    _ < 1 := by rw [mul_one]; exact max_lt hcx zero_lt_one

theorem exists_equivariant_contractive_pair [CompleteSpace P] (hUU : Desingularization.LogResolution.FiberSystems.RingHomUniqueAndDisplaced.{u} p) (h : P ≃ₐ[k] P) (H : U.OO ≃+* U.OO)
    (σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hiso : IsIsometryFixing (η.fieldRange : Set P) h) (hact : U.IsInducedAction h H σ)
    (x : U.AA →+* P) (hx : IsGoodPoint U.K' U.AA x) :
    ∃ (Φ EV : U.OO →+* P), (∀ f, ‖Φ f‖ ≤ ‖f‖) ∧ (∀ f, ‖EV f‖ ≤ ‖f‖) ∧ (∀ f, Φ (H f) = h (EV f)) ∧
      (∀ c, EV (U.jO c) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => x (ofSubfield U (U.u l)) - U.u l) (c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) ∧
      (∀ y, EV (U.jA y) = x y) ∧ IsContractive (O := U.O) (Φ.comp U.jO) := by
  set e : Fin j → P := fun l => x (ofSubfield U (U.u l)) - U.u l with he_def
  have he : ∀ l, ‖e l‖ < 1 := norm_sub_baseCoords_lt_one_of_isGoodPoint U x hx
  obtain ⟨cx, hcx, hx2⟩ := hx.2
  have htay := evalBounded_taylor U hUU x hcx hx.1 (fun y hy => hx2 y hy) e (fun l => rfl) he
  have hb := norm_sum_map_mul_le_norm_sum U (evalBounded U e he) (isContractive_evalBounded U e he) x hx.1 htay
  obtain ⟨EV, hEV1, hEV2, hEV3⟩ := exists_ringHom_completedRing_of_norm_le (U := U) hb
  set Φ : U.OO →+* P := (h : P →+* P).comp (EV.comp (H.symm : U.OO →+* U.OO)) with hΦ
  have hΦapp : ∀ f, Φ f = h (EV (H.symm f)) := fun f => rfl
  have hΦ1 : ∀ f, ‖Φ f‖ ≤ ‖f‖ := fun f => by
    rw [hΦapp, hiso.1]
    refine (hEV1 _).trans (le_of_eq ?_)
    have := hact.1 (H.symm f)
    rw [RingEquiv.apply_symm_apply] at this
    exact this.symm
  refine ⟨Φ, EV, hΦ1, hEV1, fun f => by rw [hΦapp, RingEquiv.symm_apply_apply], hEV2, hEV3, ?_, ?_⟩
  · intro f
    simp only [RingHom.comp_apply]
    exact (hΦ1 _).trans (norm_ofBoundedSeries U f).le
  · intro b
    simp only [RingHom.comp_apply]
    have hH : H (U.jO (algebraMap P U.O (h.symm b))) = U.jO (algebraMap P U.O b) := by
      apply hact.2.2.2.2
      simp only [Subalgebra.coe_algebraMap, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C, map_C, subst_C]
      congr 1
      exact (AlgEquiv.apply_symm_apply h b).symm
    rw [hΦapp, ← hH, RingEquiv.symm_apply_apply, hEV2, (isContractive_evalBounded U e he).2,
      AlgEquiv.apply_symm_apply]
end

end Desingularization.LogResolution.AnalyticFrames.ContractiveFiniteSums

end EquivariantContractivePair

section InducedActionGoodPoint

open MvPowerSeries

universe u
namespace Desingularization.LogResolution.AnalyticFrames.ContractiveFiniteSums
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FramedSeriesSetting k p η j)

lemma supNorm_le_one_of_hasIntegralCoeffs {c : U.O} (hc : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) : Desingularization.NonarchimedeanAnalysis.supNorm (c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ≤ 1 :=
  Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le zero_le_one hc

theorem exists_isGoodPoint_compatible_of_isInducedAction [CompleteSpace P] (hUU : Desingularization.LogResolution.FiberSystems.RingHomUniqueAndDisplaced.{u} p) (h : P ≃ₐ[k] P) (H : U.OO ≃+* U.OO)
    (σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hiso : IsIsometryFixing (η.fieldRange : Set P) h) (hact : U.IsInducedAction h H σ)
    (x : U.AA →+* P) (hx : IsGoodPoint U.K' U.AA x) :
    ∃ x' : U.AA →+* P, IsGoodPoint U.K' U.AA x' ∧
      (∀ g, x' ⟨η g, U.hL g⟩ = h (x ⟨η g, U.hL g⟩)) ∧
      ∀ (y : U.AA) (s : ℕ) (c : Fin s → U.O) (m : Fin s → U.AA),
        (∀ i, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (c i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ∧ ‖(m i : P)‖ ≤ 1) →
        ‖H (U.jA y) - ∑ i, U.jO (c i) * U.jA (m i)‖ < 1 →
        ‖h (x y) - ∑ i, constantCoeff (c i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) * x' (m i)‖ < 1 := by
  obtain ⟨Φ, EV, hΦ1, -, hΦH, -, hEVA, hψ⟩ := exists_equivariant_contractive_pair U hUU h H σ hiso hact x hx
  obtain ⟨r, hr0, hr1, hr⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_lt_one_forall_norm_le (a := fun l : Fin j =>
    (Φ.comp U.jO) ⟨X l, (U.O_eq _).2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X l)⟩) (fun l => norm_map_X_lt_one U.O_eq hψ.2 l)
  have hx'1 : ∀ y : U.AA, ‖Φ (U.jA y)‖ ≤ ‖(y : P)‖ := fun y => (hΦ1 _).trans (norm_ofAdjoinRange U y).le
  refine ⟨Φ.comp U.jA, ⟨hx'1, r, hr1, fun y hy => ?_⟩, fun g => ?_, ?_⟩
  · have hy' : y = ofSubfield U ⟨y, hy⟩ := Subtype.ext rfl
    simp only [RingHom.comp_apply]
    rw [hy', ofAdjoinRange_ofSubfield]
    have h1 := norm_sub_constantCoeff_le_mul_supNorm U.O_eq hψ hr0 hr (U.taylor ⟨y, hy⟩)
    rw [U.constantCoeff_taylor, supNorm_taylor] at h1
    exact h1
  · simp only [RingHom.comp_apply]
    rw [← hact.2.1 g, hΦH, hEVA]
  · intro y s c m hcm hlt
    have eq : h (x y) - ∑ i, constantCoeff (c i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) * (Φ.comp U.jA) (m i) =
        Φ (H (U.jA y) - ∑ i, U.jO (c i) * U.jA (m i)) +
          ∑ i, (Φ (U.jO (c i)) - constantCoeff (c i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) * Φ (U.jA (m i)) := by
      rw [map_sub, hΦH, hEVA, map_sum]
      simp only [map_mul, sub_mul, Finset.sum_sub_distrib, RingHom.comp_apply]
      ring
    rw [eq]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt
      (lt_of_le_of_lt (hΦ1 _) hlt) (lt_of_le_of_lt ?_ hr1))
    refine norm_sum_le_of_forall_le _ _ hr0 fun i _ => ?_
    rw [norm_mul]
    have h1 := norm_sub_constantCoeff_le_mul_supNorm U.O_eq hψ hr0 hr (c i)
    simp only [RingHom.comp_apply] at h1
    calc _ ≤ (r * Desingularization.NonarchimedeanAnalysis.supNorm (c i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) * 1 :=
          mul_le_mul h1 ((hx'1 _).trans (hcm i).2) (norm_nonneg _)
            (mul_nonneg hr0 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _))
      _ ≤ r * 1 * 1 := by
          gcongr
          exact supNorm_le_one_of_hasIntegralCoeffs U (hcm i).1
      _ = r := by ring

theorem norm_map_sub_sum_lt_one_of_isInducedAction [CompleteSpace P] (hUU : Desingularization.LogResolution.FiberSystems.RingHomUniqueAndDisplaced.{u} p) (h : P ≃ₐ[k] P) (H : U.OO ≃+* U.OO)
    (σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hiso : IsIsometryFixing (η.fieldRange : Set P) h) (hact : U.IsInducedAction h H σ) :
    ∀ (y : U.AA) (s : ℕ) (c : Fin s → U.O) (m : Fin s → U.AA),
      (∀ i, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (c i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ∧ ‖(m i : P)‖ ≤ 1) →
      ‖H (U.jA y) - ∑ i, U.jO (c i) * U.jA (m i)‖ < 1 →
      ‖h y - ∑ i, constantCoeff (c i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) * m i‖ < 1 := by
  have hx : IsGoodPoint U.K' U.AA U.AA.subtype :=
    ⟨fun y => le_rfl, 0, zero_lt_one, fun y _ => by simp⟩
  obtain ⟨Φ, EV, hΦ1, hEV1, hΦH, hEVO, hEVA, hψ⟩ := exists_equivariant_contractive_pair U hUU h H σ hiso hact _ hx
  have hEV0 : ∀ c : U.O, EV (U.jO c) = constantCoeff (c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
    have hEVc : IsContractive (O := U.O) (EV.comp U.jO) :=
      ⟨fun f => (hEV1 _).trans (norm_ofBoundedSeries U f).le, fun b => by
        simp only [RingHom.comp_apply]
        rw [hEVO, Subalgebra.coe_algebraMap, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_C]⟩
    intro c
    have := norm_sub_constantCoeff_le_mul_supNorm U.O_eq hEVc le_rfl (fun l => by
      simp only [RingHom.comp_apply]; rw [hEVO]; simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.evalTsum_X, ofSubfield]) c
    rw [zero_mul] at this
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
  have hσO : ∀ i, σ i ∈ U.O := fun i => (U.O_eq _).2 ⟨1, (hact.2.2.1.1 i).1⟩
  have hH : ∀ i, H (U.jO ⟨X i, (U.O_eq _).2 (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X i)⟩) = U.jO ⟨σ i, hσO i⟩ := fun i =>
    hact.2.2.2.2 _ _ (by
      show σ i = subst σ (map (h : P →+* P) (X i))
      rw [map_X, subst_X (hasSubst_of_constantCoeff_zero hact.2.2.2.1)])
  have hz : ∀ i, (Φ.comp U.jO) ⟨σ i, hσO i⟩ = 0 := fun i => by
    simp only [RingHom.comp_apply]
    rw [← hH i, hΦH, hEV0]
    simp
  have hX0 := map_X_eq_zero_of_map_eq_zero U.O_eq hψ σ (fun i => (hact.2.2.1.1 i).1) hact.2.2.2.1 hact.2.2.1.2 hσO hz
  have hΦ0 : ∀ c : U.O, Φ (U.jO c) = constantCoeff (c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
    intro c
    have := norm_sub_constantCoeff_le_mul_supNorm U.O_eq hψ le_rfl (fun l => by rw [hX0 l, norm_zero]) c
    rw [zero_mul] at this
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
  have hEVη : ∀ g, EV (U.jA ⟨η g, U.hL g⟩) = η g := fun g => hEVA _
  have hΦη : ∀ g, Φ (U.jA ⟨η g, U.hL g⟩) = η g := fun g => by
    rw [← hact.2.1 g, hΦH, hEVη]
    exact hiso.2 _ ⟨g, rfl⟩
  have hΦEV : ∀ f, Φ f = EV f := by
    intro f
    by_contra hne
    have hpos : 0 < ‖Φ f - EV f‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    obtain ⟨s, c, g, hfs⟩ := U.dense f _ hpos
    set S := ∑ i, U.jO (c i) * U.jA ⟨η (g i), U.hL _⟩
    have hS : Φ S = EV S := by simp only [S, map_sum, map_mul, hΦ0, hEV0, hΦη, hEVη]
    have e1 : Φ f - EV f = Φ (f - S) + -EV (f - S) := by rw [map_sub, map_sub, hS]; ring
    have hle : ‖Φ f - EV f‖ ≤ ‖f - S‖ := by
      rw [e1]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le (hΦ1 _) (by rw [norm_neg]; exact hEV1 _))
    linarith
  intro y s c m hcm hlt
  have eq : h y - ∑ i, constantCoeff (c i : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) * m i =
      Φ (H (U.jA y) - ∑ i, U.jO (c i) * U.jA (m i)) := by
    rw [map_sub, hΦH, hEVA, map_sum]
    simp only [map_mul, hΦEV, hEV0, hEVA]
    rfl
  rw [eq]
  exact lt_of_le_of_lt (hΦ1 _) hlt

end

end Desingularization.LogResolution.AnalyticFrames.ContractiveFiniteSums

end InducedActionGoodPoint

section GoodPointTransport

universe u
namespace Desingularization.LogResolution.AnalyticFrames

theorem actionTransportsGoodPoints_of_ringHomUniqueAndDisplaced {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hUU : Desingularization.LogResolution.FiberSystems.RingHomUniqueAndDisplaced.{u} p) : ActionTransportsGoodPoints k p := by
  intro K P _ _ _ _ _ _ v η j U _ h H σ hiso hact
  have : CompleteSpace P := GaussPointExtension.completeSpace_of_sphericallyComplete U.big.sph
  refine ⟨ContractiveFiniteSums.norm_map_sub_sum_lt_one_of_isInducedAction U hUU h H σ hiso hact, ?_⟩
  intro x hx
  exact ContractiveFiniteSums.exists_isGoodPoint_compatible_of_isInducedAction U hUU h H σ hiso hact x hx

end Desingularization.LogResolution.AnalyticFrames

end GoodPointTransport
