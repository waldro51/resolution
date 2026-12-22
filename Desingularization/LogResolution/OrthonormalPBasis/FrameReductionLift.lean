module

public import Desingularization.LogResolution.OrthonormalPBasis.ScaledUltralimit

@[expose] public section

section AlmostOrthonormalPBasis

open scoped NNReal Topology
open MvPolynomial Filter

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.PivotBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

section
variable {H : ℕ → Type u} [∀ n, NormedField (H n)] [∀ n, IsUltrametricDist (H n)]
  {t : ℕ → ℝ} {U : Ultrafilter ℕ} {K : Type u} [NormedField K] [IsUltrametricDist K]
  {Rg : Subring (∀ n, H n)} {π : Rg →+* K} (p : ℕ) [hp : Fact p.Prime]

lemma rpow_one_div_le_exp_div_mul_rpow_of_le {a μ s τ : ℝ} (ha : 0 ≤ a) (hs : 0 ≤ s) (hτ : 0 < τ)
    (h : a ≤ Real.exp μ * s) : a ^ (1 / τ) ≤ Real.exp (μ / τ) * s ^ (1 / τ) := by
  calc a ^ (1 / τ) ≤ (Real.exp μ * s) ^ (1 / τ) :=
        Real.rpow_le_rpow ha h (by positivity)
    _ = Real.exp (μ / τ) * s ^ (1 / τ) := by
        rw [Real.mul_rpow (Real.exp_pos μ).le hs, ← Real.exp_mul, mul_one_div]

theorem isOrthonormalPBasis_of_isAlmostOrthonormalPBasis (hc : ScaledUltralimitData H t U K Rg π) {ι : Type} [Fintype ι] [DecidableEq ι] (w : ι → Rg)
    (μ : ℕ → ℝ) (hμt : ∀ n, μ n ≤ t n)
    (hμlim : Tendsto (fun n => μ n / t n) U (𝓝 0))
    (hA : ∀ n, IsAlmostOrthonormalPBasis p (fun i => evalRingHom Rg n (w i)) (Real.exp (μ n))) :
    Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun i => π (w i)) := by
  have hev : ∀ n (a : (ι → Fin p) → Rg), evalRingHom Rg n (∑ I, (∏ s, w s ^ (I s : ℕ)) * a I ^ p) =
      ∑ I, (∏ s, evalRingHom Rg n (w s) ^ (I s : ℕ)) * evalRingHom Rg n (a I) ^ p := fun n a => by
    simp only [map_sum, map_mul, map_prod, map_pow]
  have hπ : ∀ (a : (ι → Fin p) → Rg), π (∑ I, (∏ s, w s ^ (I s : ℕ)) * a I ^ p) =
      ∑ I, (∏ s, π (w s) ^ (I s : ℕ)) * π (a I) ^ p := fun a => by
    simp only [map_sum, map_mul, map_prod, map_pow]
  refine ⟨fun y => ?_, fun aK J => ⟨?_, fun s => ?_⟩⟩
  · obtain ⟨x, rfl⟩ := hc.surj y
    obtain ⟨C, hC⟩ := (hc.mem x).1 x.2
    choose a ha using fun n => (hA n).2.1 (evalRingHom Rg n x)
    have hb : ∀ I n, ‖a n I‖ ≤ Real.exp ((1 + |C|) * t n) := by
      intro I n
      have h1 := (hA n).2.2 (a n) I
      rw [← ha n] at h1
      have htn := hc.tpos n
      refine le_of_pow_le_of_one_le (Real.one_le_exp (by positivity)) hp.out.ne_zero (h1.trans ?_)
      calc Real.exp (μ n) * ‖evalRingHom Rg n x‖ ≤ Real.exp (μ n) * Real.exp (C * t n) :=
            mul_le_mul_of_nonneg_left (hC n) (Real.exp_pos _).le
        _ = Real.exp (μ n + C * t n) := (Real.exp_add _ _).symm
        _ ≤ _ := Real.exp_le_exp.2 (by
            have := hμt n
            have : C * t n ≤ |C| * t n := mul_le_mul_of_nonneg_right (le_abs_self C) htn.le
            nlinarith)
    let A : (ι → Fin p) → Rg := fun I => ofBound hc (fun n => a n I) _ (hb I)
    refine ⟨fun I => π (A I), ?_⟩
    have : x = ∑ I, (∏ s, w s ^ (I s : ℕ)) * A I ^ p := ext_evalRingHom fun n => by
      rw [hev, ha n]; rfl
    rw [this, hπ]
  · let A : (ι → Fin p) → Rg := fun I => Function.surjInv hc.surj (aK I)
    have hAK : ∀ I, π (A I) = aK I := fun I => Function.surjInv_eq hc.surj (aK I)
    set S := ∑ I, (∏ s, w s ^ (I s : ℕ)) * A I ^ p with hS
    have hπS : π S = ∑ I, (∏ s, π (w s) ^ (I s : ℕ)) * aK I ^ p := by
      rw [hS, hπ]; simp only [hAK]
    rw [← hπS, ← hAK J, ← norm_pow, ← map_pow]
    have hb : ∀ n, ‖(((A J ^ p : Rg)) : ∀ n, H n) n‖ ^ (1 / t n) ≤
        Real.exp (μ n / t n) * ‖(S : ∀ n, H n) n‖ ^ (1 / t n) := by
      intro n
      refine rpow_one_div_le_exp_div_mul_rpow_of_le (norm_nonneg _) (norm_nonneg _) (hc.tpos n) ?_
      have h1 := (hA n).2.2 (fun I => evalRingHom Rg n (A I)) J
      rw [← hev] at h1
      rw [← evalRingHom_apply, ← evalRingHom_apply, map_pow, norm_pow]
      exact h1
    have hlim2 : Tendsto (fun n => Real.exp (μ n / t n) * ‖(S : ∀ n, H n) n‖ ^ (1 / t n)) U
        (𝓝 (1 * ‖π S‖)) := by
      have he : Tendsto (fun n => Real.exp (μ n / t n)) U (𝓝 1) := by
        have := (Real.continuous_exp.tendsto 0).comp hμlim
        rwa [Real.exp_zero] at this
      exact he.mul (hc.lim S)
    rw [← one_mul ‖π S‖]
    exact le_of_tendsto_of_tendsto (hc.lim _) hlim2 (Eventually.of_forall hb)
  · exact norm_apply_le_of_rpow_le hc.lim _ 1 fun n =>
      Real.rpow_le_one (norm_nonneg _) ((hA n).1 s) (by have := hc.tpos n; positivity)

end

section
variable {H : ℕ → Type u} [∀ n, NormedField (H n)] [∀ n, IsUltrametricDist (H n)]
  {t : ℕ → ℝ} {U : Ultrafilter ℕ} {K : Type u} [NormedField K] [IsUltrametricDist K]
  {Rg : Subring (∀ n, H n)} {π : Rg →+* K} (p : ℕ) [hp : Fact p.Prime]

lemma exists_pow_pow_eq_of_perfect {E : Type u} [Field E] (P : Subfield E) (perf : ∀ x ∈ P, ∃ y ∈ P, y ^ p = x) :
    ∀ (e : ℕ) (x : E), x ∈ P → ∃ y ∈ P, y ^ p ^ e = x := by
  intro e
  induction e with
  | zero => intro x hx; exact ⟨x, hx, by simp⟩
  | succ e ih =>
    intro x hx
    obtain ⟨z, hz, rfl⟩ := ih x hx
    obtain ⟨y, hy, rfl⟩ := perf z hz
    exact ⟨y, hy, by rw [← pow_mul, pow_succ']⟩

theorem exists_norm_eq_and_forall_exists_pow_pow_eq (hc : ScaledUltralimitData H t U K Rg π) {E : Type u} [NormedField E] (T : ∀ n, E →+* H n)
    (hT : ∀ n x, ‖T n x‖ = ‖x‖) (P : Subfield E) (perf : ∀ x ∈ P, ∃ y ∈ P, y ^ p = x)
    (onto : ∀ ρ : ℝ, 0 ≤ ρ → ∃ x ∈ P, ‖x‖ = ρ) :
    ∀ ρ : ℝ, 0 ≤ ρ → ∃ x : K, ‖x‖ = ρ ∧ ∀ e : ℕ, ∃ y, y ^ p ^ e = x := by
  intro ρ hρ
  rcases hρ.eq_or_lt with h0 | hpos
  · subst h0
    exact ⟨0, norm_zero, fun e => ⟨0, zero_pow (pow_ne_zero _ hp.out.ne_zero)⟩⟩
  choose xs hxsP hxs using fun n => onto (ρ ^ t n) (Real.rpow_nonneg hρ _)
  have hbd : ∀ n, ρ ^ t n ≤ Real.exp (|Real.log ρ| * t n) := fun n => by
    rw [Real.rpow_def_of_pos hpos]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_abs_self _) (hc.tpos n).le)
  have hbx : ∀ n, ‖T n (xs n)‖ ≤ Real.exp (|Real.log ρ| * t n) := fun n => by
    rw [hT, hxs]; exact hbd n
  let X : Rg := ofBound hc (fun n => T n (xs n)) _ hbx
  refine ⟨π X, ?_, fun e => ?_⟩
  · refine norm_apply_eq_of_eventually_rpow_eq hc.lim X ρ (Eventually.of_forall fun n => ?_)
    show ‖T n (xs n)‖ ^ (1 / t n) = ρ
    rw [hT, hxs, ← Real.rpow_mul hρ, mul_one_div_cancel (hc.tpos n).ne', Real.rpow_one]
  · choose ys hysP hys using fun n => exists_pow_pow_eq_of_perfect p P perf e (xs n) (hxsP n)
    have hby : ∀ n, ‖T n (ys n)‖ ≤ Real.exp (|Real.log ρ| * t n) := fun n => by
      rw [hT]
      refine le_of_pow_le_of_one_le (k := p ^ e) (Real.one_le_exp (by have := hc.tpos n; positivity))
        (pow_ne_zero _ hp.out.ne_zero) ?_
      rw [← norm_pow, hys n, hxs]; exact hbd n
    let Y : Rg := ofBound hc (fun n => T n (ys n)) _ hby
    refine ⟨π Y, ?_⟩
    rw [← map_pow]
    congr 1
    refine ext_evalRingHom fun n => ?_
    rw [map_pow]
    show T n (ys n) ^ p ^ e = T n (xs n)
    rw [← map_pow, hys n]

lemma norm_proj_eq_exp_one_of_eventually_norm_eq_exp (hc : ScaledUltralimitData H t U K Rg π) (x : Rg)
    (h : ∀ᶠ n in U, ‖(x : ∀ n, H n) n‖ = Real.exp (t n)) : ‖π x‖ = Real.exp 1 :=
  norm_apply_eq_of_eventually_rpow_eq hc.lim x _ (h.mono fun n hn => by
    rw [hn, ← Real.exp_mul, mul_one_div_cancel (hc.tpos n).ne'])

end
end Desingularization.LogResolution.AdditivePolynomials.PivotBasis

end AlmostOrthonormalPBasis

section FrameReductionLift

open scoped NNReal Topology
open MvPolynomial

universe u
namespace Desingularization.LogResolution.AdditivePolynomials.PivotBasis
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

lemma map_smul_eq_apply_smul_map {R S : Type*} [CommRing R] [CommRing S] {σ : Type*} (f : R →+* S) (c : R)
    (P : MvPolynomial σ R) : map f (c • P) = f c • map f P := by
  rw [smul_eq_C_mul, map_mul, map_C, ← smul_eq_C_mul]

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] {m : ℕ}

lemma exists_map_subtype_eq_of_norm_coeff_le_one (G : MvPolynomial (Fin m) E) (h : ∀ α, ‖AddMonoidAlgebra.coeff G α‖ ≤ 1) :
    ∃ Gt : MvPolynomial (Fin m) (normValuationSubring E), map (normValuationSubring E).subtype Gt = G := by
  refine ⟨∑ α ∈ G.support, monomial α ⟨AddMonoidAlgebra.coeff G α, mem_normValuationSubring_iff.2 (h α)⟩, ?_⟩
  rw [map_sum]
  conv_rhs => rw [G.as_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [map_monomial]; rfl

lemma exists_lift_of_isReduction {G : MvPolynomial (Fin m) E} {Gb : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.NormResidueField E)}
    (h : Desingularization.NonarchimedeanAnalysis.IsReduction (G : MvPowerSeries (Fin m) E) Gb) :
    ∃ Gt : MvPolynomial (Fin m) (normValuationSubring E), map (normValuationSubring E).subtype Gt = G ∧
      map (IsLocalRing.residue (normValuationSubring E)) Gt = Gb := by
  choose a ha hb using h
  have hint : ∀ α, ‖AddMonoidAlgebra.coeff G α‖ ≤ 1 := fun α => by
    have := (ha α).symm ▸ mem_normValuationSubring_iff.1 (a α).2
    simpa [MvPolynomial.coeff_coe] using this
  obtain ⟨Gt, hGt⟩ := exists_map_subtype_eq_of_norm_coeff_le_one G hint
  refine ⟨Gt, hGt, ?_⟩
  ext α
  rw [coeff_map, ← hb α]
  congr 1
  apply Subtype.ext
  have := congrArg (AddMonoidAlgebra.coeff · α) hGt
  rw [coeff_map] at this
  rw [ha α, MvPolynomial.coeff_coe, ← this]; rfl

lemma isReduction_map_residue_of_map_subtype_eq {G : MvPolynomial (Fin m) E} {Gt : MvPolynomial (Fin m) (normValuationSubring E)}
    (h : map (normValuationSubring E).subtype Gt = G) :
    Desingularization.NonarchimedeanAnalysis.IsReduction (G : MvPowerSeries (Fin m) E) (map (IsLocalRing.residue (normValuationSubring E)) Gt) := fun α =>
  ⟨Gt.coeff α, by rw [MvPolynomial.coeff_coe, ← h, coeff_map]; rfl, by rw [coeff_map]⟩

theorem spanMap_frameReduction_eq_span {K : Type u} [Field K] (φ : Desingularization.NonarchimedeanAnalysis.NormResidueField E →+* K) (M : Matrix (Fin m) (Fin m) E)
    (I : Set (MvPolynomial (Fin m) E)) {d : ℕ} (G : Fin d → MvPolynomial (Fin m) E)
    (Gt : Fin d → MvPolynomial (Fin m) (normValuationSubring E)) (β : Fin d → Fin m →₀ ℕ)
    (hGt : ∀ s, map (normValuationSubring E).subtype (Gt s) = G s)
    (hGV : ∀ s, linearSubst M (G s) ∈ Submodule.span E I)
    (hGsp : ∀ Q, linearSubst M Q ∈ Submodule.span E I → Q = ∑ s, AddMonoidAlgebra.coeff Q (β s) • G s) :
    spanMap φ (frameReduction M I) = Submodule.span K
      (Set.range fun s => map φ (map (IsLocalRing.residue (normValuationSubring E)) (Gt s))) := by
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨Gb, ⟨G0, hG0, hRed⟩, rfl⟩
    obtain ⟨G0t, hG0t, rfl⟩ := exists_lift_of_isReduction hRed
    have hexp := hGsp G0 hG0
    have hG0t' : G0t = ∑ s, G0t.coeff (β s) • Gt s := by
      apply MvPolynomial.map_injective _ (normValuationSubring E).subtype_injective
      rw [hG0t, map_sum]
      conv_lhs => rw [hexp]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [map_smul_eq_apply_smul_map, hGt, ← hG0t, coeff_map]
    rw [hG0t', map_sum, map_sum]
    refine Submodule.sum_mem _ fun s _ => ?_
    rw [map_smul_eq_apply_smul_map, map_smul_eq_apply_smul_map]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨s, rfl⟩
    exact Submodule.subset_span ⟨_, ⟨G s, hGV s, isReduction_map_residue_of_map_subtype_eq (hGt s)⟩, rfl⟩

end

section
variable {H : ℕ → Type u} [∀ n, NormedField (H n)] [∀ n, IsUltrametricDist (H n)]
  {t : ℕ → ℝ} {U : Ultrafilter ℕ} {K : Type u} [NormedField K] [IsUltrametricDist K]
  {Rg : Subring (∀ n, H n)} {π : Rg →+* K} {E : Type u} [NormedField E] [IsUltrametricDist E]
  {m : ℕ}

lemma mvPolynomial_ext_of_map_evalRingHom {P Q : MvPolynomial (Fin m) Rg} (h : ∀ n, map (evalRingHom Rg n) P = map (evalRingHom Rg n) Q) :
    P = Q := by
  refine MvPolynomial.ext _ _ fun α => ?_
  refine ext_evalRingHom (Rg := Rg) fun n => ?_
  have := congrArg (AddMonoidAlgebra.coeff · α) (h n)
  simpa [coeff_map] using this

lemma map_evalRingHom_map_valuationSubringHom (hc : ScaledUltralimitData H t U K Rg π) (T : ∀ n, E →+* H n) (hT : ∀ n x, ‖T n x‖ = ‖x‖)
    (n : ℕ) (P : MvPolynomial (Fin m) (normValuationSubring E)) :
    map (evalRingHom Rg n) (map (valuationSubringHom hc T hT) P) = map (T n) (map (normValuationSubring E).subtype P) := by
  rw [map_map, map_map]; rfl

lemma map_proj_map_valuationSubringHom (hc : ScaledUltralimitData H t U K Rg π) (T : ∀ n, E →+* H n) (hT : ∀ n x, ‖T n x‖ = ‖x‖)
    (P : MvPolynomial (Fin m) (normValuationSubring E)) :
    map π (map (valuationSubringHom hc T hT) P) = map (residueFieldHom hc T hT) (map (IsLocalRing.residue (normValuationSubring E)) P) := by
  rw [map_map, map_map, residueFieldHom_comp_residue]

theorem linearSubst_map_residueFieldHom_mem_span (hc : ScaledUltralimitData H t U K Rg π) (T₁ T₂ : ∀ n, E →+* H n)
    (hT₁ : ∀ n x, ‖T₁ n x‖ = ‖x‖) (hT₂ : ∀ n x, ‖T₂ n x‖ = ‖x‖)
    (I : Set (MvPolynomial (Fin m) E))
    (hI : ∀ n, ∀ P ∈ I, ∀ α, T₁ n (P.coeff α) = T₂ n (P.coeff α)) (M : Matrix (Fin m) (Fin m) E)
    (hM : IsLowerTriangular M) (hMd : ∀ a, M a a ≠ 0) {d : ℕ}
    (G : Fin d → MvPolynomial (Fin m) E) (Gt : Fin d → MvPolynomial (Fin m) (normValuationSubring E))
    (β : Fin d → Fin m →₀ ℕ) (hGt : ∀ s, map (normValuationSubring E).subtype (Gt s) = G s)
    (hGV : ∀ s, linearSubst M (G s) ∈ Submodule.span E I)
    (hGp : ∀ s s', AddMonoidAlgebra.coeff (G s) (β s') = if s = s' then 1 else 0)
    (hGsp : ∀ Q, linearSubst M Q ∈ Submodule.span E I → Q = ∑ s, AddMonoidAlgebra.coeff Q (β s) • G s)
    (τR : Matrix (Fin m) (Fin m) Rg)
    (hτ : ∀ n, τR.map (evalRingHom Rg n) = M.map (T₁ n) * (M.map (T₂ n))⁻¹) (s : Fin d) :
    linearSubst (τR.map π) (map (residueFieldHom hc T₁ hT₁) (map (IsLocalRing.residue (normValuationSubring E)) (Gt s))) ∈
      Submodule.span K (Set.range fun s' =>
        map (residueFieldHom hc T₂ hT₂) (map (IsLocalRing.residue (normValuationSubring E)) (Gt s'))) := by
  set L₁ := map (valuationSubringHom hc T₁ hT₁) (Gt s)
  have key : linearSubst τR L₁ = ∑ s', AddMonoidAlgebra.coeff (linearSubst τR L₁) (β s') • map (valuationSubringHom hc T₂ hT₂) (Gt s') := by
    refine mvPolynomial_ext_of_map_evalRingHom fun n => ?_
    have e1 : map (evalRingHom Rg n) (linearSubst τR L₁) =
        linearSubst (M.map (T₁ n) * (M.map (T₂ n))⁻¹) (map (T₁ n) (G s)) := by
      rw [map_linearSubst, hτ, map_evalRingHom_map_valuationSubringHom, hGt]
    rw [map_sum]
    simp only [map_smul_eq_apply_smul_map, map_evalRingHom_map_valuationSubringHom, hGt]
    simp only [← coeff_map, e1]
    exact linearSubst_map_mul_inv_eq_sum_coeff_smul (T₁ n) (T₂ n) I (hI n) M hM hMd G β hGV hGp hGsp s
  have := congrArg (map π) key
  rw [map_linearSubst, map_sum] at this
  simp only [map_smul_eq_apply_smul_map, map_proj_map_valuationSubringHom, L₁] at this
  rw [this]
  refine Submodule.sum_mem _ fun s' _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s', rfl⟩)

theorem map_linearSubst_spanMap_eq_spanMap {K : Type u} [Field K] {κ : Type u} [Field κ] (φ₁ φ₂ : κ →+* K)
    (J : Set (MvPolynomial (Fin m) κ)) {d : ℕ} (F₁ F₂ : Fin d → MvPolynomial (Fin m) K)
    (τ τ' : Matrix (Fin m) (Fin m) K) (hττ' : τ' * τ = 1)
    (hJ₁ : spanMap φ₁ J = Submodule.span K (Set.range F₁))
    (hJ₂ : spanMap φ₂ J = Submodule.span K (Set.range F₂))
    (h12 : ∀ s, linearSubst τ (F₁ s) ∈ Submodule.span K (Set.range F₂))
    (h21 : ∀ s, linearSubst τ' (F₂ s) ∈ Submodule.span K (Set.range F₁)) :
    (spanMap φ₁ J).map (linearSubst τ).toLinearMap = spanMap φ₂ J := by
  rw [hJ₁, hJ₂]
  apply le_antisymm
  · refine Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 ?_)
    rintro _ ⟨s, rfl⟩
    exact h12 s
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨s, rfl⟩
    refine ⟨linearSubst τ' (F₂ s), h21 s, ?_⟩
    simp only [AlgHom.toLinearMap_apply]
    rw [linearSubst_linearSubst, hττ', linearSubst_one]

end
end Desingularization.LogResolution.AdditivePolynomials.PivotBasis

end FrameReductionLift
