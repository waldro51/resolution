module

public import Desingularization.LogResolution.AdditivePolynomials.FlowAffinoid
public import Mathlib.Algebra.CharP.Subring

@[expose] public section

section HasseTaylorSubring

universe u
namespace Desingularization.LogResolution.AnalyticFrames.HasseTaylorTransport
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FramedSeriesSetting k p η j) (B : FormalFlowData U)

noncomputable def taylorSeries : U.K' →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P := (U.O.val : U.O →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P).comp U.taylor

noncomputable def flowOfParameter (i : Fin j) : PowerSeries (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :=
  PowerSeries.map (taylorSeries U) (flowSubfield U B (U.u i))

lemma coeff_zero_flowOfParameter (i : Fin j) : PowerSeries.coeff 0 (flowOfParameter U B i) =
    MvPowerSeries.C ((U.u i : U.K') : P) + MvPowerSeries.X i := by
  rw [flowOfParameter, PowerSeries.coeff_map, coeff_zero_flowSubfield]; exact U.taylor_baseCoords i

lemma norm_baseCoords_le_one (i : Fin j) : ‖((U.u i : U.K') : P)‖ ≤ 1 :=
  (U.opb.2 0 (fun _ => ⟨0, (Fact.out : p.Prime).pos⟩)).2 i

lemma norm_coeff_flow_baseCoords_lt_one (i : Fin j) (n : ℕ) (hn : 0 < n) :
    ‖PowerSeries.coeff n (B.ψ (subfieldToAffinoid U (U.u i)))‖ < 1 := by
  by_cases h : subfieldToAffinoid U (U.u i) = 0
  · rw [h, map_zero, map_zero, norm_zero]; exact zero_lt_one
  · exact lt_of_lt_of_le ((B.base _ (U.u i).2 n hn).2 h) (norm_baseCoords_le_one U i)

lemma norm_coeff_flowOfParameter_le_norm_coeff_flow (i : Fin j) (n : ℕ) (I : Fin j →₀ ℕ) :
    ‖MvPowerSeries.coeff I (PowerSeries.coeff n (flowOfParameter U B i))‖ ≤
      ‖PowerSeries.coeff n (B.ψ (subfieldToAffinoid U (U.u i)))‖ := by
  rw [flowOfParameter, PowerSeries.coeff_map, ← coe_coeff_flowSubfield]
  exact U.norm_coeff_taylor_le _ I

lemma norm_coeff_flowOfParameter_le_one (i : Fin j) (n : ℕ) (I : Fin j →₀ ℕ) (_ : 0 < n) :
    ‖MvPowerSeries.coeff I (PowerSeries.coeff n (flowOfParameter U B i))‖ ≤ 1 :=
  (norm_coeff_flowOfParameter_le_norm_coeff_flow U B i n I).trans (((B.mem _ n).2).trans (norm_baseCoords_le_one U i))

lemma exists_lt_one_bound_coeff_flowOfParameter (N : ℕ) : ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ i n I, 0 < n → n ≤ N →
    ‖MvPowerSeries.coeff I (PowerSeries.coeff n (flowOfParameter U B i))‖ ≤ ρ := by
  classical
  let s : Finset (Fin j × ℕ) := Finset.univ ×ˢ Finset.Icc 1 N
  let F : Fin j × ℕ → NNReal := fun x => ‖PowerSeries.coeff x.2 (B.ψ (subfieldToAffinoid U (U.u x.1)))‖₊
  refine ⟨(s.sup F : NNReal), NNReal.coe_nonneg _, ?_, ?_⟩
  · have : s.sup F < 1 := by
      rw [Finset.sup_lt_iff (by simp)]
      intro x hx
      have hx2 : 0 < x.2 := by simp [s] at hx; omega
      have := norm_coeff_flow_baseCoords_lt_one U B x.1 x.2 hx2
      rw [← NNReal.coe_lt_coe]; simpa [F] using this
    exact_mod_cast this
  · intro i n I hn hN
    refine (norm_coeff_flowOfParameter_le_norm_coeff_flow U B i n I).trans ?_
    have hmem : (i, n) ∈ s := by simp [s]; omega
    have := Finset.le_sup (f := F) hmem
    rw [← NNReal.coe_le_coe] at this
    simpa [F] using this

noncomputable def hasseTaylorAtBasePoint : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P →+* PowerSeries (Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :=
  hasseTaylor (flowOfParameter U B) (fun i => ((U.u i : U.K') : P)) (coeff_zero_flowOfParameter U B)

lemma norm_coeff_hasseTaylorAtBasePoint_le (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) {C : ℝ} (hC : 0 ≤ C) (hf : ∀ d, ‖MvPowerSeries.coeff d f‖ ≤ C)
    (n : ℕ) (I : Fin j →₀ ℕ) : ‖MvPowerSeries.coeff I (PowerSeries.coeff n (hasseTaylorAtBasePoint U B f))‖ ≤ C :=
  (norm_coeff_hasseTaylor_le (flowOfParameter U B) _ (coeff_zero_flowOfParameter U B) (norm_coeff_flowOfParameter_le_one U B) zero_le_one le_rfl (N := 0)
    (fun _ _ _ h1 h2 => absurd h2 (by omega)) hC hf n I).1

lemma exists_norm_coeff_hasseTaylorAtBasePoint_lt_one (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) (n : ℕ) (hn : 0 < n) :
    ∃ ρ : ℝ, ρ < 1 ∧ ∀ I, ‖MvPowerSeries.coeff I (PowerSeries.coeff n (hasseTaylorAtBasePoint U B f))‖ ≤ ρ := by
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := exists_lt_one_bound_coeff_flowOfParameter U B n
  refine ⟨1 * ρ, by linarith, fun I => ?_⟩
  exact (norm_coeff_hasseTaylor_le (flowOfParameter U B) _ (coeff_zero_flowOfParameter U B) (norm_coeff_flowOfParameter_le_one U B) hρ0 hρ1.le hρ zero_le_one hf n I).2 hn le_rfl

lemma hasBoundedCoeffs_coeff_hasseTaylorAtBasePoint (f : U.O) (n : ℕ) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (PowerSeries.coeff n (hasseTaylorAtBasePoint U B (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))) := by
  obtain ⟨C, hC⟩ := hasBoundedCoeffs_coe_boundedSeries U f
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  exact ⟨C, fun I => norm_coeff_hasseTaylorAtBasePoint_le U B _ hC0 hC n I⟩

noncomputable def hasseTaylorSubring : U.O →+* PowerSeries U.O :=
  powerSeriesCodRestrict (U.O.val : U.O →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (fun _ _ h => Subtype.ext h) ((hasseTaylorAtBasePoint U B).comp U.O.val)
    (fun f n => ⟨PowerSeries.coeff n (hasseTaylorAtBasePoint U B (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)), (U.O_eq _).2 (hasBoundedCoeffs_coeff_hasseTaylorAtBasePoint U B f n)⟩)
    (fun _ _ => rfl)

lemma coe_coeff_hasseTaylorSubring (f : U.O) (n : ℕ) :
    ((PowerSeries.coeff n (hasseTaylorSubring U B f) : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = PowerSeries.coeff n (hasseTaylorAtBasePoint U B f) := by
  unfold hasseTaylorSubring powerSeriesCodRestrict
  simp only [RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, PowerSeries.coeff_mk]

lemma map_hasseTaylorSubring (f : U.O) :
    PowerSeries.map (U.O.val : U.O →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (hasseTaylorSubring U B f) = hasseTaylorAtBasePoint U B f := by
  ext n : 1; rw [PowerSeries.coeff_map]; exact coe_coeff_hasseTaylorSubring U B f n

lemma coeff_zero_hasseTaylorSubring (f : U.O) : PowerSeries.coeff 0 (hasseTaylorSubring U B f) = f :=
  Subtype.ext (by rw [coe_coeff_hasseTaylorSubring]; exact coeff_zero_hasseTaylor _ _ _ _)

lemma hasseTaylorSubring_algebraMap (a : P) :
    hasseTaylorSubring U B (algebraMap P U.O a) = PowerSeries.C (algebraMap P U.O a) := by
  apply eq_of_map_eq_of_injective (U.O.val : U.O →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (fun _ _ h => Subtype.ext h)
  rw [map_hasseTaylorSubring, PowerSeries.map_C]
  change hasseTaylorAtBasePoint U B ((algebraMap P U.O a : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = _
  rw [coe_algebraMap_boundedSeries]; exact hasseTaylor_C _ _ _ a

lemma supNorm_coeff_hasseTaylorSubring_lt_one (f : U.O) (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (n : ℕ) (hn : 0 < n) :
    Desingularization.NonarchimedeanAnalysis.supNorm ((PowerSeries.coeff n (hasseTaylorSubring U B f) : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) < 1 := by
  obtain ⟨ρ, hρ1, hρ⟩ := exists_norm_coeff_hasseTaylorAtBasePoint_lt_one U B _ hf n hn
  rw [coe_coeff_hasseTaylorSubring]
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans (hρ 0)
  exact lt_of_le_of_lt (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_le hρ0 hρ) hρ1

lemma hasseTaylorSubring_comp_taylor : (hasseTaylorSubring U B).comp U.taylor = (PowerSeries.map U.taylor).comp (flowSubfield U B) := by
  have := charP_powerSeries_boundedSeries U
  refine ringHom_ext_of_pBasis p (R := U.O) U.u U.opb.1 _ _ (fun y => ?_) (fun i => ?_)
  · simp only [RingHom.comp_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      coeff_zero_hasseTaylorSubring, PowerSeries.coeff_map, coeff_zero_flowSubfield]
  · apply eq_of_map_eq_of_injective (U.O.val : U.O →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (fun _ _ h => Subtype.ext h)
    rw [RingHom.comp_apply, RingHom.comp_apply, map_hasseTaylorSubring]
    have e : ∀ F : PowerSeries U.K', PowerSeries.map (U.O.val : U.O →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
        (PowerSeries.map U.taylor F) = PowerSeries.map (taylorSeries U) F := by
      intro F; ext n : 1; simp [taylorSeries]
    rw [e, show ((U.taylor (U.u i) : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = _ from U.taylor_baseCoords i]
    exact hasseTaylor_C_add_X _ _ _ i

end

end Desingularization.LogResolution.AnalyticFrames.HasseTaylorTransport

end HasseTaylorSubring

section TransportedTaylor

universe u
namespace Desingularization.LogResolution.AnalyticFrames.HasseTaylorTransport
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FramedSeriesSetting k p η j) (B : FormalFlowData U) (H : U.OO ≃+* U.OO)
  (hT : ∀ a : U.K', ∃ c : U.O, U.jO c = H (U.jO (U.taylor a)) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = ‖(a : P)‖)

noncomputable def transportedTaylorFun (a : U.K') : U.O := (hT a).choose

lemma ofBoundedSeries_transportedTaylorFun (a : U.K') : U.jO (transportedTaylorFun U H hT a) = H (U.jO (U.taylor a)) := (hT a).choose_spec.1

noncomputable def transportedTaylor : U.K' →+* U.O where
  toFun := transportedTaylorFun U H hT
  map_one' := eq_of_ofBoundedSeries_eq U (by rw [ofBoundedSeries_transportedTaylorFun]; simp)
  map_mul' a b := eq_of_ofBoundedSeries_eq U (by rw [ofBoundedSeries_transportedTaylorFun, map_mul, map_mul, map_mul, map_mul, ofBoundedSeries_transportedTaylorFun, ofBoundedSeries_transportedTaylorFun])
  map_zero' := eq_of_ofBoundedSeries_eq U (by rw [ofBoundedSeries_transportedTaylorFun]; simp)
  map_add' a b := eq_of_ofBoundedSeries_eq U (by rw [ofBoundedSeries_transportedTaylorFun, map_add, map_add, map_add, map_add, ofBoundedSeries_transportedTaylorFun, ofBoundedSeries_transportedTaylorFun])

lemma ofBoundedSeries_transportedTaylor (a : U.K') : U.jO (transportedTaylor U H hT a) = H (U.jO (U.taylor a)) := ofBoundedSeries_transportedTaylorFun U H hT a

lemma supNorm_transportedTaylor (a : U.K') : Desingularization.NonarchimedeanAnalysis.supNorm ((transportedTaylor U H hT a : U.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = ‖(a : P)‖ :=
  (hT a).choose_spec.2

lemma exists_mem_perfectSubfield_pow_eq {x : P} (hx : x ∈ U.P₀) : ∀ N, ∃ μ ∈ U.P₀, μ ^ p ^ N = x := by
  intro N
  induction N with
  | zero => exact ⟨x, hx, by simp⟩
  | succ N ih =>
    obtain ⟨μ, hμ, rfl⟩ := ih
    obtain ⟨ν, hν, rfl⟩ := U.scal.1 μ hμ
    exact ⟨ν, hν, by rw [← pow_mul, pow_succ']⟩

lemma exists_coeffField_pow_eq_of_mem_perfectSubfield {x : P} (hx : x ∈ U.P₀) : ∀ N, ∃ μ : U.K', μ ^ p ^ N = ⟨x, U.le₁ hx⟩ := by
  intro N
  obtain ⟨μ, hμ, e⟩ := exists_mem_perfectSubfield_pow_eq U hx N
  exact ⟨⟨μ, U.le₁ hμ⟩, Subtype.ext (by simpa using e)⟩

lemma map_flowSubfield (a : U.K') : PowerSeries.map U.K'.subtype (flowSubfield U B a) = B.ψ (subfieldToAffinoid U a) := by
  ext n : 1; rw [PowerSeries.coeff_map]; exact coe_coeff_flowSubfield U B a n

lemma flowSubfield_of_mem_perfectSubfield {x : P} (hx : x ∈ U.P₀) :
    flowSubfield U B ⟨x, U.le₁ hx⟩ = PowerSeries.C ⟨x, U.le₁ hx⟩ := by
  have : CharP (PowerSeries P) p := charP_powerSeries
  apply eq_of_map_eq_of_injective U.K'.subtype (fun _ _ h => Subtype.ext h)
  rw [map_flowSubfield, PowerSeries.map_C]
  have e := apply_eq_apply_of_forall_exists_pow_eq p (B.ψ.comp (subfieldToAffinoid U)) (PowerSeries.C.comp U.K'.subtype)
    (fun y => by simp [← PowerSeries.coeff_zero_eq_constantCoeff_apply, B.zero, coe_subfieldToAffinoid])
    ⟨x, U.le₁ hx⟩ (exists_coeffField_pow_eq_of_mem_perfectSubfield U hx)
  simpa using e

variable {h : P ≃ₐ[k] P} {σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}

lemma apply_ofBoundedSeries_algebraMap (hact : U.IsInducedAction h H σ) (x : P) :
    H (U.jO (algebraMap P U.O x)) = U.jO (algebraMap P U.O (h x)) := by
  apply hact.2.2.2.2
  rw [coe_algebraMap_boundedSeries, coe_algebraMap_boundedSeries, MvPowerSeries.map_C, MvPowerSeries.subst_C]
  rfl

lemma transportedTaylor_eq_algebraMap_of_taylor_eq (hact : U.IsInducedAction h H σ) (a : U.K') (ha : U.taylor a = algebraMap P U.O a) :
    transportedTaylor U H hT a = algebraMap P U.O (h a) :=
  eq_of_ofBoundedSeries_eq U (by rw [ofBoundedSeries_transportedTaylor, ha, apply_ofBoundedSeries_algebraMap U H hact])

end

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FramedSeriesSetting k p η j) (B : FormalFlowData U) (H : U.OO ≃+* U.OO)
  (hT : ∀ a : U.K', ∃ c : U.O, U.jO c = H (U.jO (U.taylor a)) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = ‖(a : P)‖)
  {h : P ≃ₐ[k] P} {σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}

lemma rescale_C_eq {R : Type*} [CommRing R] (a c : R) :
    PowerSeries.rescale a (PowerSeries.C c) = PowerSeries.C c := by
  ext n; rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C]; split_ifs with hn <;> simp [hn]

lemma flowSubfield_of_mem_fieldRange (a : U.K') (ha : (a : P) ∈ η.fieldRange) : flowSubfield U B a = PowerSeries.C a := by
  obtain ⟨g, hg⟩ := ha
  apply eq_of_map_eq_of_injective U.K'.subtype (fun _ _ h => Subtype.ext h)
  rw [map_flowSubfield, PowerSeries.map_C]
  have : subfieldToAffinoid U a = ⟨η g, U.hL g⟩ := Subtype.ext (by rw [coe_subfieldToAffinoid]; exact hg.symm)
  rw [this, B.flow_embedding]; exact congrArg PowerSeries.C hg

lemma transportedTaylor_of_mem_fieldRange (hact : U.IsInducedAction h H σ) (a : U.K') (ha : (a : P) ∈ η.fieldRange) :
    transportedTaylor U H hT a = U.taylor a := by
  obtain ⟨g, hg⟩ := ha
  have : subfieldToAffinoid U a = ⟨η g, U.hL g⟩ := Subtype.ext (by rw [coe_subfieldToAffinoid]; exact hg.symm)
  apply eq_of_ofBoundedSeries_eq U
  rw [ofBoundedSeries_transportedTaylor, ← ofAdjoinRange_subfieldToAffinoid, this, hact.2.1 g]

def lambdaSubfield : U.K' := ⟨B.lam, U.le₁ B.lam_mem.1⟩

lemma flowSubfield_pBasis_axisIndex : flowSubfield U B (B.β B.i₀) =
    PowerSeries.C (B.β B.i₀) - PowerSeries.C (lambdaSubfield U B) * PowerSeries.X := by
  apply eq_of_map_eq_of_injective U.K'.subtype (fun _ _ h => Subtype.ext h)
  rw [map_flowSubfield]
  have e : subfieldToAffinoid U (B.β B.i₀) = ⟨η B.s, U.hL B.s⟩ - subfieldToAffinoid U (lambdaSubfield U B) * B.b := by
    apply Subtype.ext
    show (B.β B.i₀ : P) = η B.s - B.lam * (B.b : P)
    linear_combination B.b_eq
  have hl : B.ψ (subfieldToAffinoid U (lambdaSubfield U B)) = PowerSeries.C B.lam := by
    rw [← map_flowSubfield, lambdaSubfield, flowSubfield_of_mem_perfectSubfield U B B.lam_mem.1, PowerSeries.map_C]; rfl
  rw [e, map_sub, map_mul, B.flow_embedding, hl, B.b_mov]
  simp only [map_sub, map_mul, PowerSeries.map_C, PowerSeries.map_X, Subfield.subtype_apply, lambdaSubfield]
  have hb : (B.β B.i₀ : P) = η B.s - B.lam * B.b := by linear_combination B.b_eq
  rw [hb, map_sub, map_mul]; ring

lemma transportedTaylor_pBasis_axisIndex (hact : U.IsInducedAction h H σ)
    (hβ : H (U.jO (U.taylor (B.β B.i₀) - algebraMap P U.O (B.β B.i₀))) =
      U.jO (U.taylor (B.β B.i₀) - algebraMap P U.O (B.β B.i₀))) :
    transportedTaylor U H hT (B.β B.i₀) = U.taylor (B.β B.i₀) - algebraMap P U.O (B.β B.i₀) +
      algebraMap P U.O (h (B.β B.i₀)) := by
  apply eq_of_ofBoundedSeries_eq U
  rw [ofBoundedSeries_transportedTaylor, map_add, ← apply_ofBoundedSeries_algebraMap U H hact, ← hβ, ← map_add, ← map_add, sub_add_cancel]

theorem hasseTaylorSubring_comp_transportedTaylor (hact : U.IsInducedAction h H σ)
    (hβ : H (U.jO (U.taylor (B.β B.i₀) - algebraMap P U.O (B.β B.i₀))) =
      U.jO (U.taylor (B.β B.i₀) - algebraMap P U.O (B.β B.i₀))) :
    (hasseTaylorSubring U B).comp (transportedTaylor U H hT) =
      (PowerSeries.rescale (algebraMap P U.O (B.lam / h B.lam))).comp
        ((PowerSeries.map (transportedTaylor U H hT)).comp (flowSubfield U B)) := by
  have := charP_powerSeries_boundedSeries U
  have hpt := fun a => RingHom.congr_fun (hasseTaylorSubring_comp_taylor U B) a
  simp only [RingHom.comp_apply] at hpt
  refine ringHom_ext_of_pBasis p (R := U.O) B.β (fun y => B.pb y) _ _ (fun y => ?_) (fun i => ?_)
  · simp only [RingHom.comp_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      coeff_zero_hasseTaylorSubring, PowerSeries.coeff_rescale, pow_zero, one_mul, PowerSeries.coeff_map,
      coeff_zero_flowSubfield]
  simp only [RingHom.comp_apply]
  by_cases hi : i = B.i₀
  · subst hi
    have hlt : U.taylor (lambdaSubfield U B) = algebraMap P U.O B.lam := taylor_eq_algebraMap_of_exists_pow_eq U _ (exists_coeffField_pow_eq_of_mem_perfectSubfield U B.lam_mem.1)
    have hl2 : transportedTaylor U H hT (lambdaSubfield U B) = algebraMap P U.O (h B.lam) := transportedTaylor_eq_algebraMap_of_taylor_eq U H hT hact _ hlt
    have hhl : h B.lam ≠ 0 := by
      intro h0; apply B.lam_mem.2; rw [← map_zero h] at h0; exact h.injective h0
    have key : PowerSeries.C (algebraMap P U.O (h B.lam)) *
        PowerSeries.C (algebraMap P U.O (B.lam / h B.lam)) = PowerSeries.C (algebraMap P U.O B.lam) := by
      rw [← map_mul, ← map_mul, mul_div_cancel₀ _ hhl]
    rw [transportedTaylor_pBasis_axisIndex U B H hT hact hβ, map_add, map_sub, hpt, hasseTaylorSubring_algebraMap, hasseTaylorSubring_algebraMap,
      flowSubfield_pBasis_axisIndex]
    simp only [map_sub, map_mul, PowerSeries.map_C, PowerSeries.map_X, rescale_C_eq,
      PowerSeries.rescale_X]
    rw [transportedTaylor_pBasis_axisIndex U B H hT hact hβ, hlt, hl2]
    simp only [map_sub, map_add]
    linear_combination PowerSeries.X * key
  · have hb := B.β_L i hi
    rw [transportedTaylor_of_mem_fieldRange U H hT hact _ hb, hpt, flowSubfield_of_mem_fieldRange U B _ hb, PowerSeries.map_C, PowerSeries.map_C,
      rescale_C_eq, transportedTaylor_of_mem_fieldRange U H hT hact _ hb]

end

end Desingularization.LogResolution.AnalyticFrames.HasseTaylorTransport

end TransportedTaylor

section IntegralCoefficientSubring

universe u
namespace Desingularization.LogResolution.AnalyticFrames.HasseTaylorTransport
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {R : Type*} [NormedCommRing R] [IsUltrametricDist R]

lemma norm_sum_lt_one {ι : Type*} (s : Finset ι) (f : ι → R) (h : ∀ i ∈ s, ‖f i‖ < 1) :
    ‖∑ i ∈ s, f i‖ < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _)
      (max_lt (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

lemma norm_add_lt_one {a b : R} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : ‖a + b‖ < 1 :=
  lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ha hb)

lemma norm_sub_lt_one {a b : R} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : ‖a - b‖ < 1 := by
  rw [sub_eq_add_neg]; exact norm_add_lt_one ha (by rwa [norm_neg])

lemma norm_mul_lt_one_of_lt_of_le {a b : R} (ha : ‖a‖ < 1) (hb : ‖b‖ ≤ 1) : ‖a * b‖ < 1 :=
  lt_of_le_of_lt (norm_mul_le _ _) (by nlinarith [norm_nonneg a, norm_nonneg b])

lemma norm_mul_lt_one_of_le_of_lt {a b : R} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ < 1) : ‖a * b‖ < 1 :=
  lt_of_le_of_lt (norm_mul_le _ _) (by nlinarith [norm_nonneg a, norm_nonneg b])

end

section
variable {P : Type u} [NormedField P] [IsUltrametricDist P] {j : ℕ}

lemma hasIntegralCoeffs_one : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := fun I => by
  classical
  rw [MvPowerSeries.coeff_one]; split_ifs <;> simp

lemma hasIntegralCoeffs_add {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (f + g) := fun I => by
  rw [map_add]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hf I) (hg I))

lemma hasIntegralCoeffs_neg {f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (-f) := fun I => by
  rw [map_neg, norm_neg]; exact hf I

lemma hasIntegralCoeffs_mul {f g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hf : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f) (hg : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (f * g) := fun I => by
  classical
  rw [MvPowerSeries.coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun x _ => ?_
  rw [norm_mul]; exact mul_le_one₀ (hf _) (norm_nonneg _) (hg _)

end

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FramedSeriesSetting k p η j)

def integralSubring : Subring U.O where
  carrier := {f | HasIntegralCoeffs (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)}
  one_mem' := hasIntegralCoeffs_one
  mul_mem' := fun ha hb => hasIntegralCoeffs_mul ha hb
  zero_mem' := fun I => by simp
  add_mem' := fun ha hb => hasIntegralCoeffs_add ha hb
  neg_mem' := fun ha => hasIntegralCoeffs_neg ha

lemma hasIntegralCoeffs_of_supNorm_le_one {f : U.O} (hf : Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ≤ 1) : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) :=
  fun I => (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm (hasBoundedCoeffs_coe_boundedSeries U f) I).trans hf

def frameAffinoid (a : Fin U.M) : U.AA := ⟨U.x a, (U.aff.1 a).1⟩

lemma norm_finsuppProd_pow_le_one {M : ℕ} (x : Fin M → P) (hx : ∀ a, ‖x a‖ ≤ 1) (I : Fin M →₀ ℕ) :
    ‖I.prod fun m e => x m ^ e‖ ≤ 1 := by
  rw [Finsupp.prod, norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
    fun m _ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hx m)

lemma coe_eval₂_subfieldToAffinoid (G : MvPolynomial (Fin U.M) U.K') :
    ((MvPolynomial.eval₂ (subfieldToAffinoid U) (frameAffinoid U) G : U.AA) : P) =
      MvPolynomial.eval₂ U.K'.subtype U.x G := by
  have := MvPolynomial.map_eval₂Hom (subfieldToAffinoid U) (frameAffinoid U) U.AA.subtype G
  simp only [MvPolynomial.coe_eval₂Hom] at this
  rw [← Subring.coe_subtype, this]
  rfl

lemma exists_integral_polynomial_norm_sub_lt_one (y : U.AA) (hy : ‖(y : P)‖ ≤ 1) : ∃ G : MvPolynomial (Fin U.M) U.K',
    (∀ α, ‖((G.coeff α : U.K') : P)‖ ≤ 1) ∧
    ‖(y : P) - (MvPolynomial.eval₂ (subfieldToAffinoid U) (frameAffinoid U) G : U.AA)‖ < 1 := by
  classical
  obtain ⟨c, hr, hc, hev⟩ := U.aff.2.2.2 y y.2
  let t : (Fin U.M →₀ ℕ) → P := fun I => MvPowerSeries.coeff I c * I.prod fun m e => U.x m ^ e
  have hsum : Desingularization.NonarchimedeanAnalysis.evalTsum U.x c = ∑' I, t I := rfl
  by_cases hs : Summable t
  · have hfin := hr (1 / 2) (by norm_num)
    let T := hfin.toFinset
    let G : MvPolynomial (Fin U.M) U.K' :=
      ∑ I ∈ T, MvPolynomial.monomial I ⟨MvPowerSeries.coeff I c, (hc I).1⟩
    refine ⟨G, fun α => ?_, ?_⟩
    · simp only [G, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
      rw [Finset.sum_ite_eq']
      split_ifs
      · exact (hc α).2.trans hy
      · simp
    · rw [coe_eval₂_subfieldToAffinoid]
      have hG : MvPolynomial.eval₂ U.K'.subtype U.x G = ∑ I ∈ T, t I := by
        simp only [G, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_monomial]; rfl
      rw [hG, ← hev, hsum, ← hs.sum_add_tsum_compl (s := T), add_sub_cancel_left]
      refine lt_of_le_of_lt (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_tsum_le_of_forall_norm_le (C := 1 / 2) (by norm_num) fun I => ?_) (by norm_num)
      have hI : (I : Fin U.M →₀ ℕ) ∉ T := I.2
      simp only [T, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_le] at hI
      simp only [t, norm_mul]
      calc _ ≤ 1 / 2 * 1 := mul_le_mul hI.le (norm_finsuppProd_pow_le_one _ (fun a => (U.aff.1 a).2) _)
              (norm_nonneg _) (by norm_num)
        _ = 1 / 2 := mul_one _
  · refine ⟨0, fun α => by simp, ?_⟩
    have : (y : P) = 0 := by rw [← hev, hsum, tsum_eq_zero_of_not_summable hs]
    simp [this]

end

end Desingularization.LogResolution.AnalyticFrames.HasseTaylorTransport

end IntegralCoefficientSubring

section FrameBasis

universe u
namespace Desingularization.LogResolution.AnalyticFrames.HasseTaylorTransport
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FramedSeriesSetting k p η j)

def frameMatrix : Matrix (Fin U.M) (Fin U.M) U.K' := fun a l => ⟨U.A a l, U.A_mem a l⟩

def basisElement (m : Fin U.M) : U.AA := ⟨η (U.h m), U.hL _⟩

lemma frameAffinoid_eq_sum (a : Fin U.M) : frameAffinoid U a = ∑ m, subfieldToAffinoid U (frameMatrix U a m) * basisElement U m := by
  apply Subtype.ext
  simp only [frameAffinoid, U.x_eq a, AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, coe_subfieldToAffinoid, frameMatrix, basisElement]

lemma det_frameMatrix_ne_zero : (frameMatrix U).det ≠ 0 := by
  have hT : (frameMatrix U).BlockTriangular OrderDual.toDual := by
    intro i l hil
    exact Subtype.ext (U.tri i l hil)
  rw [Matrix.det_of_lowerTriangular _ hT, Finset.prod_ne_zero_iff]
  intro a _ h0
  exact (U.diag a).2 (congrArg Subtype.val h0)

lemma basisElement_eq_sum (m : Fin U.M) : basisElement U m = ∑ l, subfieldToAffinoid U ((frameMatrix U)⁻¹ m l) * frameAffinoid U l := by
  have hinv : (frameMatrix U)⁻¹ * frameMatrix U = 1 := Matrix.nonsing_inv_mul _ (Ne.isUnit (det_frameMatrix_ne_zero U))
  apply Subtype.ext
  simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, coe_subfieldToAffinoid]
  simp only [frameAffinoid, U.x_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h1 : ∀ k : Fin U.M, ∑ l, (((frameMatrix U)⁻¹ m l : U.K') : P) * (U.A l k * η (U.h k)) =
      ((((frameMatrix U)⁻¹ * frameMatrix U) m k : U.K') : P) * η (U.h k) := by
    intro k
    rw [Matrix.mul_apply, ← Subfield.coe_subtype, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul]; simp only [Subfield.coe_subtype, frameMatrix]; ring
  simp only [h1, hinv, Matrix.one_apply]
  rw [Finset.sum_eq_single m (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp [basisElement]

lemma coeffs_eq_zero_of_sum_basisElement_eq_zero {D : Fin U.M → U.O} (h : ∑ m, U.jO (D m) * U.jA (basisElement U m) = 0) : D = 0 := by
  set B := (frameMatrix U)⁻¹
  have hinv : B * frameMatrix U = 1 := Matrix.nonsing_inv_mul _ (Ne.isUnit (det_frameMatrix_ne_zero U))
  have h2 : ∑ l, U.jO (∑ m, D m * U.taylor (B m l)) * U.jA (frameAffinoid U l) = 0 := by
    rw [← h]
    simp only [basisElement_eq_sum U, map_sum, map_mul, ofAdjoinRange_subfieldToAffinoid, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  have hz : ∀ l, ∑ m, D m * U.taylor (B m l) = 0 := by
    have := (U.orthO U.M (frameAffinoid U) (fun a => (U.aff.1 a).2) (fun c hc a => U.orth c hc a)
      (fun l => ∑ m, D m * U.taylor (B m l)) 0 le_rfl).1 (by rw [h2, norm_zero])
    intro l
    have hs := le_antisymm (this l) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)
    exact Subtype.ext (by simpa using Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_supNorm_eq_zero (hasBoundedCoeffs_coe_boundedSeries U _) hs)
  funext k
  have e : D k = ∑ l, (∑ m, D m * U.taylor (B m l)) * U.taylor (frameMatrix U l k) := by
    simp only [Finset.sum_mul, mul_assoc, ← map_mul]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, ← map_sum]
    have : ∀ m, ∑ l, B m l * frameMatrix U l k = (1 : Matrix (Fin U.M) (Fin U.M) U.K') m k := by
      intro m; rw [← hinv, Matrix.mul_apply]
    simp only [this, Matrix.one_apply]
    rw [Finset.sum_eq_single k (fun b _ hb => by simp [hb]) (by simp)]
    simp
  rw [e]; simp [hz]

variable (H : U.OO ≃+* U.OO)
  (hT : ∀ a : U.K', ∃ c : U.O, U.jO c = H (U.jO (U.taylor a)) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = ‖(a : P)‖)
  {h : P ≃ₐ[k] P} {σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}

lemma sum_mul_taylor_frameMatrix_eq_transportedTaylor (hact : U.IsInducedAction h H σ) (Θ : Matrix (Fin U.M) (Fin U.M) U.O)
    (hΘ : ∀ a, H (U.jA (frameAffinoid U a)) = ∑ l, U.jO (Θ a l) * U.jA (frameAffinoid U l)) (a m : Fin U.M) :
    ∑ l, Θ a l * U.taylor (frameMatrix U l m) = transportedTaylor U H hT (frameMatrix U a m) := by
  have hfix : ∀ m, H (U.jA (basisElement U m)) = U.jA (basisElement U m) := fun m => hact.2.1 (U.h m)
  have h1 : H (U.jA (frameAffinoid U a)) = ∑ m, U.jO (transportedTaylor U H hT (frameMatrix U a m)) * U.jA (basisElement U m) := by
    rw [frameAffinoid_eq_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_mul, map_mul, ofAdjoinRange_subfieldToAffinoid, hfix, ofBoundedSeries_transportedTaylor]
  have h2 : H (U.jA (frameAffinoid U a)) = ∑ m, U.jO (∑ l, Θ a l * U.taylor (frameMatrix U l m)) * U.jA (basisElement U m) := by
    rw [hΘ]
    simp only [frameAffinoid_eq_sum U, map_sum, map_mul, ofAdjoinRange_subfieldToAffinoid, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  have hD := coeffs_eq_zero_of_sum_basisElement_eq_zero U (D := fun m => transportedTaylor U H hT (frameMatrix U a m) - ∑ l, Θ a l * U.taylor (frameMatrix U l m))
    (by simp only [map_sub, sub_mul, Finset.sum_sub_distrib, ← h1, ← h2, sub_self])
  have := congrFun hD m
  simp only [Pi.zero_apply, sub_eq_zero] at this
  exact this.symm

end

end Desingularization.LogResolution.AnalyticFrames.HasseTaylorTransport

end FrameBasis

section TransportedPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.HasseTaylorTransport
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FramedSeriesSetting k p η j) (B : FormalFlowData U) (H : U.OO ≃+* U.OO)
  (hT : ∀ a : U.K', ∃ c : U.O, U.jO c = H (U.jO (U.taylor a)) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = ‖(a : P)‖)
  (Θ : Matrix (Fin U.M) (Fin U.M) U.O) (hΘint : ∀ a l, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (Θ a l : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))
  (G : MvPolynomial (Fin U.M) U.K') (hG : ∀ α, ‖((G.coeff α : U.K') : P)‖ ≤ 1)

noncomputable def transportedPolynomial : MvPolynomial (Fin U.M) (integralSubring U) :=
  ∑ α ∈ G.support, MvPolynomial.C (⟨transportedTaylor U H hT (G.coeff α),
    hasIntegralCoeffs_of_supNorm_le_one U (by rw [supNorm_transportedTaylor]; exact hG α)⟩ : integralSubring U) *
    α.prod (fun a e => (∑ l, MvPolynomial.C (⟨Θ a l, hΘint a l⟩ : integralSubring U) * MvPolynomial.X l) ^ e)

lemma eval₂_transportedPolynomial {S : Type*} [CommRing S] (φ : U.O →+* S) (v : Fin U.M → S) :
    MvPolynomial.eval₂ (φ.comp (integralSubring U).subtype) v (transportedPolynomial U H hT Θ hΘint G hG) =
      MvPolynomial.eval₂ (φ.comp (transportedTaylor U H hT)) (fun a => ∑ l, φ (Θ a l) * v l) G := by
  conv_rhs => rw [MvPolynomial.as_sum G]
  simp only [transportedPolynomial, MvPolynomial.eval₂_sum, MvPolynomial.eval₂_monomial, MvPolynomial.eval₂_mul,
    MvPolynomial.eval₂_C, Finsupp.prod, MvPolynomial.eval₂_prod, MvPolynomial.eval₂_pow,
    MvPolynomial.eval₂_X, RingHom.comp_apply, Subring.coe_subtype]

noncomputable def hasseTaylorSubringMap : U.O →+* PowerSeries U.OO := (PowerSeries.map U.jO).comp (hasseTaylorSubring U B)

noncomputable def flowAffinoidMap : U.AA →+* PowerSeries U.OO := (PowerSeries.map U.jA).comp (flowAffinoid U B)

lemma flowAffinoidMap_subfieldToAffinoid (z : U.K') : flowAffinoidMap U B (subfieldToAffinoid U z) = hasseTaylorSubringMap U B (U.taylor z) := by
  have hpt := RingHom.congr_fun (hasseTaylorSubring_comp_taylor U B) z
  simp only [RingHom.comp_apply] at hpt
  ext n
  simp only [flowAffinoidMap, hasseTaylorSubringMap, RingHom.comp_apply, PowerSeries.coeff_map, flowAffinoid_subfieldToAffinoid, hpt, ofAdjoinRange_subfieldToAffinoid]

lemma flowAffinoid_basisElement (m : Fin U.M) : flowAffinoid U B (basisElement U m) = PowerSeries.C (basisElement U m) := by
  apply eq_of_map_eq_of_injective U.AA.subtype (fun _ _ h => Subtype.ext h)
  rw [map_flowAffinoid, PowerSeries.map_C, basisElement, B.flow_embedding]; rfl

lemma flowAffinoidMap_basisElement (m : Fin U.M) : flowAffinoidMap U B (basisElement U m) = PowerSeries.C (U.jA (basisElement U m)) := by
  rw [flowAffinoidMap, RingHom.comp_apply, flowAffinoid_basisElement, PowerSeries.map_C]

theorem eval₂_transportedPolynomial_eq_rescale_map_flowAffinoid {h : P ≃ₐ[k] P} {σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hact : U.IsInducedAction h H σ)
    (hβ : H (U.jO (U.taylor (B.β B.i₀) - algebraMap P U.O (B.β B.i₀))) =
      U.jO (U.taylor (B.β B.i₀) - algebraMap P U.O (B.β B.i₀)))
    (hΘ : ∀ a, H (U.jA (frameAffinoid U a)) = ∑ l, U.jO (Θ a l) * U.jA (frameAffinoid U l)) :
    MvPolynomial.eval₂ ((hasseTaylorSubringMap U B).comp (integralSubring U).subtype) (fun a => flowAffinoidMap U B (frameAffinoid U a))
        (transportedPolynomial U H hT Θ hΘint G hG) =
      PowerSeries.rescale (U.jO (algebraMap P U.O (B.lam / h B.lam)))
        (PowerSeries.map ((H : U.OO →+* U.OO).comp U.jA)
          (flowAffinoid U B (MvPolynomial.eval₂ (subfieldToAffinoid U) (frameAffinoid U) G))) := by
  set χO := U.jO (algebraMap P U.O (B.lam / h B.lam))
  set Rc : U.AA →+* PowerSeries U.OO := (PowerSeries.rescale χO).comp
    ((PowerSeries.map ((H : U.OO →+* U.OO).comp U.jA)).comp (flowAffinoid U B)) with hRc
  have hfix : ∀ m, H (U.jA (basisElement U m)) = U.jA (basisElement U m) := fun m => hact.2.1 (U.h m)
  have hpT := fun z => RingHom.congr_fun (hasseTaylorSubring_comp_transportedTaylor U B H hT hact hβ) z
  simp only [RingHom.comp_apply] at hpT
  have hf : (hasseTaylorSubringMap U B).comp (transportedTaylor U H hT) = Rc.comp (subfieldToAffinoid U) := by
    ext z n
    simp only [Rc, hasseTaylorSubringMap, RingHom.comp_apply, PowerSeries.coeff_map, PowerSeries.coeff_rescale, hpT,
      flowAffinoid_subfieldToAffinoid, map_mul, map_pow, ofAdjoinRange_subfieldToAffinoid, RingEquiv.coe_toRingHom, χO, ofBoundedSeries_transportedTaylor]
  have hRe : ∀ m, Rc (basisElement U m) = PowerSeries.C (U.jA (basisElement U m)) := by
    intro m
    simp only [Rc, RingHom.comp_apply, flowAffinoid_basisElement, PowerSeries.map_C, RingEquiv.coe_toRingHom, hfix,
      rescale_C_eq]
  have hv : ∀ a, ∑ l, hasseTaylorSubringMap U B (Θ a l) * flowAffinoidMap U B (frameAffinoid U l) = Rc (frameAffinoid U a) := by
    intro a
    have e1 : Rc (frameAffinoid U a) = ∑ m, hasseTaylorSubringMap U B (transportedTaylor U H hT (frameMatrix U a m)) * PowerSeries.C (U.jA (basisElement U m)) := by
      rw [frameAffinoid_eq_sum, map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [map_mul, hRe, ← RingHom.comp_apply Rc (subfieldToAffinoid U), ← hf, RingHom.comp_apply]
    rw [e1]
    simp only [frameAffinoid_eq_sum U, map_sum, map_mul, flowAffinoidMap_subfieldToAffinoid, flowAffinoidMap_basisElement, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← sum_mul_taylor_frameMatrix_eq_transportedTaylor U H hT hact Θ hΘ a m, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul]; ring
  rw [eval₂_transportedPolynomial]
  change _ = Rc (MvPolynomial.eval₂ (subfieldToAffinoid U) (frameAffinoid U) G)
  rw [MvPolynomial.eval₂_comp_left, ← hf]
  congr 1
  funext a
  exact hv a

end

end Desingularization.LogResolution.AnalyticFrames.HasseTaylorTransport

end TransportedPolynomial

section FrameMonomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.HasseTaylorTransport
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FramedSeriesSetting k p η j) (B : FormalFlowData U)

noncomputable def frameMonomial (β : Fin U.M →₀ ℕ) : U.AA := β.prod fun a e => frameAffinoid U a ^ e

lemma norm_frameMonomial_le_one (β : Fin U.M →₀ ℕ) : ‖((frameMonomial U β : U.AA) : P)‖ ≤ 1 := by
  have h : ((frameMonomial U β : U.AA) : P) = β.prod fun a e => U.x a ^ e := by
    simp [frameMonomial, Finsupp.prod, frameAffinoid]
  rw [h]
  exact norm_finsuppProd_pow_le_one _ (fun a => (U.aff.1 a).2) _

lemma eval₂_eq_sum_frameMonomial {S : Type*} [CommRing S] (φ : U.AA →+* S) (g : integralSubring U →+* S)
    (F : MvPolynomial (Fin U.M) (integralSubring U)) :
    MvPolynomial.eval₂ g (fun a => φ (frameAffinoid U a)) F = ∑ β ∈ F.support, g (F.coeff β) * φ (frameMonomial U β) := by
  rw [MvPolynomial.eval₂_eq]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp [frameMonomial, Finsupp.prod, map_prod, map_pow]

lemma coeff_hasseTaylorSubringMap_mul_flowAffinoidMap (c : U.O) (x : U.AA) (n : ℕ) :
    PowerSeries.coeff n (hasseTaylorSubringMap U B c * flowAffinoidMap U B x) =
      ∑ ab ∈ Finset.HasAntidiagonal.antidiagonal n, U.jO (PowerSeries.coeff ab.1 (hasseTaylorSubring U B c)) *
        U.jA (PowerSeries.coeff ab.2 (flowAffinoid U B x)) := by
  rw [PowerSeries.coeff_mul]
  simp [hasseTaylorSubringMap, flowAffinoidMap, PowerSeries.coeff_map]

lemma norm_coeff_hasseTaylorSubringMap_mul_sub_lt_one (c : U.O) (hc : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) (x : U.AA) (hx : ‖(x : P)‖ ≤ 1) (n : ℕ) :
    ‖PowerSeries.coeff n (hasseTaylorSubringMap U B c * flowAffinoidMap U B x) -
      U.jO c * U.jA (PowerSeries.coeff n (flowAffinoid U B x))‖ < 1 := by
  classical
  have hmem : ((0 : ℕ), n) ∈ Finset.HasAntidiagonal.antidiagonal n :=
    Finset.HasAntidiagonal.mem_antidiagonal.2 (by simp)
  rw [coeff_hasseTaylorSubringMap_mul_flowAffinoidMap, ← Finset.add_sum_erase _ _ hmem,
    coeff_zero_hasseTaylorSubring, add_sub_cancel_left]
  refine norm_sum_lt_one _ _ fun ab hab => ?_
  obtain ⟨hne, hab⟩ := Finset.mem_erase.1 hab
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
  have h1 : 0 < ab.1 := by
    rcases Nat.eq_zero_or_pos ab.1 with h | h
    · exact absurd (Prod.ext h (by simp at hab ⊢; omega)) hne
    · exact h
  refine norm_mul_lt_one_of_lt_of_le ?_ ?_
  · rw [norm_ofBoundedSeries]
    exact supNorm_coeff_hasseTaylorSubring_lt_one U B c hc _ h1
  · rw [norm_ofAdjoinRange, coe_coeff_flowAffinoid]
    exact (B.mem x _).2.trans hx

end

end Desingularization.LogResolution.AnalyticFrames.HasseTaylorTransport

end FrameMonomial

section FlowAffinoidCoefficients

universe u
namespace Desingularization.LogResolution.AnalyticFrames.HasseTaylorTransport
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FramedSeriesSetting k p η j) (B : FormalFlowData U)

lemma coeff_zero_flowAffinoid (y : U.AA) : PowerSeries.coeff 0 (flowAffinoid U B y) = y :=
  Subtype.ext (by rw [coe_coeff_flowAffinoid, B.zero])

lemma flowAffinoid_axisCoordinate : flowAffinoid U B B.b = PowerSeries.C B.b + PowerSeries.X := by
  apply eq_of_map_eq_of_injective U.AA.subtype (fun _ _ h => Subtype.ext h)
  rw [map_flowAffinoid, B.b_mov, map_add, PowerSeries.map_C, PowerSeries.map_X]; rfl

lemma coeff_flowAffinoid_coeff_flowAffinoid (y : U.AA) (l m : ℕ) : PowerSeries.coeff l (flowAffinoid U B (PowerSeries.coeff m (flowAffinoid U B y))) =
    ((l + m).choose l : U.AA) * PowerSeries.coeff (l + m) (flowAffinoid U B y) := by
  apply Subtype.ext
  have e : PowerSeries.coeff m (flowAffinoid U B y) = ⟨PowerSeries.coeff m (B.ψ y), (B.mem y m).1⟩ :=
    Subtype.ext (coe_coeff_flowAffinoid U B y m)
  rw [coe_coeff_flowAffinoid, e, B.iter y l m, MulMemClass.coe_mul, coe_coeff_flowAffinoid]
  simp

lemma sub_truncatedTaylorProjection (q : ℕ) (hq : 0 < q) (x : U.AA) : x - truncatedTaylorProjection (flowAffinoid U B) B.b q x =
    -∑ n ∈ Finset.Ico 1 q, PowerSeries.coeff n (flowAffinoid U B x) * (-B.b) ^ n := by
  rw [truncatedTaylorProjection, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hq, coeff_zero_flowAffinoid]
  ring

lemma norm_truncatedTaylorProjection_le_one (q : ℕ) (x : U.AA) (hx : ‖(x : P)‖ ≤ 1) :
    ‖((truncatedTaylorProjection (flowAffinoid U B) B.b q x : U.AA) : P)‖ ≤ 1 := by
  rw [truncatedTaylorProjection]
  simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, SubmonoidClass.coe_pow]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun n _ => ?_
  rw [norm_mul, norm_pow, coe_coeff_flowAffinoid]
  have hb : ‖((-B.b : U.AA) : P)‖ ≤ 1 := by
    rw [show ((-B.b : U.AA) : P) = -(B.b : P) from rfl, norm_neg]; exact B.b_le
  exact mul_le_one₀ ((B.mem x n).2.trans hx) (pow_nonneg (norm_nonneg _) _)
    (pow_le_one₀ (norm_nonneg _) hb)

lemma coeff_flow_truncatedTaylorProjection_eq_zero (N : ℕ) (x : U.AA) (n : ℕ) (hn0 : 0 < n) (hn : n < p ^ N) :
    PowerSeries.coeff n (B.ψ (truncatedTaylorProjection (flowAffinoid U B) B.b (p ^ N) x)) = 0 := by
  rw [← coe_coeff_flowAffinoid, coeff_apply_truncatedTaylorProjection_eq_zero p (flowAffinoid U B) B.b (flowAffinoid_axisCoordinate U B) (coeff_flowAffinoid_coeff_flowAffinoid U B) N n hn0 hn x]
  rfl

end

end Desingularization.LogResolution.AnalyticFrames.HasseTaylorTransport

end FlowAffinoidCoefficients

section InducedActionApproximation

universe u
namespace Desingularization.LogResolution.AnalyticFrames.HasseTaylorTransport
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FramedSeriesSetting k p η j) (B : FormalFlowData U) (H : U.OO ≃+* U.OO)
  (hT : ∀ a : U.K', ∃ c : U.O, U.jO c = H (U.jO (U.taylor a)) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (c : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = ‖(a : P)‖)
  (Θ : Matrix (Fin U.M) (Fin U.M) U.O) (hΘint : ∀ a l, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (Θ a l : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P))

include hT hΘint in
theorem exists_norm_sub_sum_lt_one_of_isInducedAction {h : P ≃ₐ[k] P} {σ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (hact : U.IsInducedAction h H σ)
    (hiso : IsIsometryFixing (η.fieldRange : Set P) h)
    (hβ : H (U.jO (U.taylor (B.β B.i₀) - algebraMap P U.O (B.β B.i₀))) =
      U.jO (U.taylor (B.β B.i₀) - algebraMap P U.O (B.β B.i₀)))
    (hΘ : ∀ a, H (U.jA (frameAffinoid U a)) = ∑ l, U.jO (Θ a l) * U.jA (frameAffinoid U l)) (N : ℕ) (y : U.AA)
    (hyd : ∀ n, 0 < n → n < p ^ N → PowerSeries.coeff n (B.ψ y) = 0) (hy1 : ‖(y : P)‖ ≤ 1) :
    ∃ (s : Finset (Fin U.M →₀ ℕ)) (c : (Fin U.M →₀ ℕ) → U.O) (m : (Fin U.M →₀ ℕ) → U.AA),
      (∀ β, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (c β : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) ∧
        (∀ n, 0 < n → n < p ^ N → PowerSeries.coeff n (B.ψ (m β)) = 0) ∧ ‖(m β : P)‖ ≤ 1) ∧
      ‖H (U.jA y) - ∑ β ∈ s, U.jO (c β) * U.jA (m β)‖ < 1 := by
  obtain ⟨G, hG, hQ⟩ := exists_integral_polynomial_norm_sub_lt_one U y hy1
  set Q := MvPolynomial.eval₂ (subfieldToAffinoid U) (frameAffinoid U) G with hQdef
  set F := transportedPolynomial U H hT Θ hΘint G hG with hF
  set q := p ^ N with hq
  have hq0 : 0 < q := pow_pos (Fact.out : p.Prime).pos N
  let cf : (Fin U.M →₀ ℕ) → U.O := fun β => (F.coeff β : integralSubring U)
  let mb : (Fin U.M →₀ ℕ) → U.AA := fun β => truncatedTaylorProjection (flowAffinoid U B) B.b q (frameMonomial U β)
  refine ⟨F.support, cf, mb, fun β => ⟨(F.coeff β).2, fun n hn0 hn => coeff_flow_truncatedTaylorProjection_eq_zero U B N _ n hn0 hn,
    norm_truncatedTaylorProjection_le_one U B q _ (norm_frameMonomial_le_one U β)⟩, ?_⟩
  have hΦ := eval₂_transportedPolynomial_eq_rescale_map_flowAffinoid U B H hT Θ hΘint G hG hact hβ hΘ
  set Φ := MvPolynomial.eval₂ ((hasseTaylorSubringMap U B).comp (integralSubring U).subtype) (fun a => flowAffinoidMap U B (frameAffinoid U a)) F with hΦdef
  have hJ1 : Φ = ∑ β ∈ F.support, hasseTaylorSubringMap U B (cf β) * flowAffinoidMap U B (frameMonomial U β) :=
    eval₂_eq_sum_frameMonomial U (flowAffinoidMap U B) ((hasseTaylorSubringMap U B).comp (integralSubring U).subtype) F
  have hJ2 : ∑ β ∈ F.support, U.jO (cf β) * U.jA (frameMonomial U β) = H (U.jA Q) := by
    have e := eval₂_eq_sum_frameMonomial U U.jA (U.jO.comp (integralSubring U).subtype) F
    simp only [RingHom.comp_apply] at e
    rw [show (∑ β ∈ F.support, U.jO (cf β) * U.jA (frameMonomial U β)) =
      MvPolynomial.eval₂ (U.jO.comp (integralSubring U).subtype) (fun a => U.jA (frameAffinoid U a)) F from e.symm, eval₂_transportedPolynomial]
    change _ = ((H : U.OO →+* U.OO).comp U.jA) (MvPolynomial.eval₂ (subfieldToAffinoid U) (frameAffinoid U) G)
    rw [MvPolynomial.eval₂_comp_left]
    congr 1
    · ext z
      simp only [RingHom.comp_apply, ofBoundedSeries_transportedTaylor, ← ofAdjoinRange_subfieldToAffinoid, RingEquiv.coe_toRingHom]
    · funext a
      simp only [Function.comp_apply, RingHom.comp_apply, RingEquiv.coe_toRingHom, hΘ]
  have hχ : ‖U.jO (algebraMap P U.O (B.lam / h B.lam))‖ = 1 := by
    rw [norm_ofBoundedSeries, coe_algebraMap_boundedSeries, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_C, norm_div, hiso.1]
    exact div_self (norm_ne_zero_iff.2 B.lam_mem.2)
  have hY : ∀ n, 0 < n → n < q →
      ‖∑ β ∈ F.support, U.jO (cf β) * U.jA (PowerSeries.coeff n (flowAffinoid U B (frameMonomial U β)))‖ < 1 := by
    intro n hn0 hn
    have h1 : ‖PowerSeries.coeff n Φ -
        ∑ β ∈ F.support, U.jO (cf β) * U.jA (PowerSeries.coeff n (flowAffinoid U B (frameMonomial U β)))‖ < 1 := by
      rw [hJ1, map_sum, ← Finset.sum_sub_distrib]
      exact norm_sum_lt_one _ _ fun β _ =>
        norm_coeff_hasseTaylorSubringMap_mul_sub_lt_one U B (cf β) (F.coeff β).2 (frameMonomial U β) (norm_frameMonomial_le_one U β) n
    have h2 : ‖PowerSeries.coeff n Φ‖ < 1 := by
      rw [hΦ, PowerSeries.coeff_rescale, PowerSeries.coeff_map, RingHom.comp_apply]
      refine norm_mul_lt_one_of_le_of_lt ?_ ?_
      · exact (norm_pow_le' _ hn0).trans (by rw [hχ, one_pow])
      · rw [RingEquiv.coe_toRingHom, hact.1, norm_ofAdjoinRange, coe_coeff_flowAffinoid]
        have : PowerSeries.coeff n (B.ψ Q) = PowerSeries.coeff n (B.ψ (Q - y)) := by
          rw [map_sub, map_sub, hyd n hn0 hn, sub_zero]
        rw [this]
        refine lt_of_le_of_lt (B.mem _ n).2 ?_
        rw [show ((Q - y : U.AA) : P) = (Q : P) - y from rfl, norm_sub_rev]
        exact hQ
    have := norm_sub_lt_one h2 h1
    rwa [sub_sub_cancel] at this
  have hsplit : H (U.jA y) - ∑ β ∈ F.support, U.jO (cf β) * U.jA (mb β) =
      H (U.jA (y - Q)) + (H (U.jA Q) - ∑ β ∈ F.support, U.jO (cf β) * U.jA (frameMonomial U β)) -
      ∑ n ∈ Finset.Ico 1 q, U.jA ((-B.b) ^ n) *
        ∑ β ∈ F.support, U.jO (cf β) * U.jA (PowerSeries.coeff n (flowAffinoid U B (frameMonomial U β))) := by
    have e : ∀ β, U.jA (mb β) = U.jA (frameMonomial U β) +
        ∑ n ∈ Finset.Ico 1 q, U.jA (PowerSeries.coeff n (flowAffinoid U B (frameMonomial U β))) * U.jA ((-B.b) ^ n) := by
      intro β
      change U.jA (truncatedTaylorProjection (flowAffinoid U B) B.b q (frameMonomial U β)) = _
      have := sub_truncatedTaylorProjection U B q hq0 (frameMonomial U β)
      rw [sub_eq_iff_eq_add, neg_add_eq_sub, eq_sub_iff_add_eq] at this
      rw [← this, map_add, map_sum]
      simp only [map_mul]
    simp only [e, mul_add, Finset.sum_add_distrib, Finset.mul_sum, map_sub]
    rw [Finset.sum_comm (s := F.support)]
    ring_nf
    congr 1
    exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun β _ => by ring
  rw [hsplit, ← hJ2, sub_self, add_zero]
  refine norm_sub_lt_one ?_ (norm_sum_lt_one _ _ fun n hn => ?_)
  · rw [hact.1, norm_ofAdjoinRange]
    exact hQ
  · have hn' := Finset.mem_Ico.1 hn
    refine norm_mul_lt_one_of_le_of_lt ?_ (hY n (by omega) hn'.2)
    rw [norm_ofAdjoinRange, SubmonoidClass.coe_pow, norm_pow]
    have hb : ‖((-B.b : U.AA) : P)‖ ≤ 1 := by
      rw [show ((-B.b : U.AA) : P) = -(B.b : P) from rfl, norm_neg]
      exact B.b_le
    exact pow_le_one₀ (norm_nonneg _) hb

end

end Desingularization.LogResolution.AnalyticFrames.HasseTaylorTransport

end InducedActionApproximation

section DerivationKernelStability

universe u
namespace Desingularization.LogResolution.AnalyticFrames
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.AnalyticFrames.HasseTaylorTransport

theorem stabilizesDerivationKernel_of_existsResidueTransitionMatrix {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hU : ExistsResidueTransitionMatrix k p) : StabilizesDerivationKernel k p := by
  intro K P _ _ _ _ _ _ v η j U hv B N CC h H σ hCC hiso hact hβ
  obtain ⟨E, _, red, φ₁, -, -, ⟨ub, -, -, hact'⟩, -⟩ := hU K P v η j U hv
  obtain ⟨φ₂, Θ, -, -, hT, -, hΘint, -, hΘ⟩ := hact' h H σ hiso hact
  intro y hyCC hy1
  have hyd : ∀ n, 0 < n → n < p ^ N → PowerSeries.coeff n (B.ψ y) = 0 := by
    have hm : (y : P) ∈ B.derivationKernel N := by rw [← hCC]; exact hyCC
    obtain ⟨y', hy', hd⟩ := hm
    have : y = y' := Subtype.ext hy'
    subst this
    exact hd
  obtain ⟨s, c, m, hcm, hlt⟩ := exists_norm_sub_sum_lt_one_of_isInducedAction U B H hT Θ hΘint hact hiso hβ hΘ N y hyd hy1
  refine ⟨s.card, fun i => c (s.equivFin.symm i), fun i => m (s.equivFin.symm i),
    fun i => ⟨(hcm _).1, ?_, (hcm _).2.2⟩, ?_⟩
  · rw [← SetLike.mem_coe, hCC]
    exact ⟨_, rfl, (hcm _).2.1⟩
  · have e : ∑ i, U.jO (c (s.equivFin.symm i)) * U.jA (m (s.equivFin.symm i)) =
        ∑ β ∈ s, U.jO (c β) * U.jA (m β) := by
      rw [← Finset.sum_coe_sort s]
      exact s.equivFin.symm.sum_comp (fun x : s => U.jO (c x) * U.jA (m x))
    rw [e]
    exact hlt

end Desingularization.LogResolution.AnalyticFrames

end DerivationKernelStability
