import Desingularization.LogResolution.AdditivePolynomials.CombinationSupNormMap

section BoundedBaseSeries

open MvPowerSeries Filter Topology
universe u
namespace Desingularization.LogResolution.AnalyticFrames.FrobeniusDecomposition
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {E : Type*} [NormedField E] [IsUltrametricDist E]

lemma norm_eq_of_norm_sub_le {a b : E} {c : ℝ} (hc : c < 1) (h : ‖a - b‖ ≤ c * ‖b‖) : ‖a‖ = ‖b‖ := by
  by_cases hb : b = 0
  · subst hb; simp at h; rw [h]
  have hbp : 0 < ‖b‖ := norm_pos_iff.2 hb
  have hlt : ‖a - b‖ < ‖b‖ := lt_of_le_of_lt h (by nlinarith)
  apply le_antisymm
  · have := IsUltrametricDist.norm_add_le_max (a - b) b
    rw [sub_add_cancel] at this
    exact this.trans (max_le hlt.le le_rfl)
  · have := IsUltrametricDist.norm_add_le_max (b - a) a
    rw [sub_add_cancel, norm_sub_rev] at this
    rcases le_max_iff.1 this with h1 | h1
    · exact absurd h1 (not_le.2 hlt)
    · exact h1

lemma surjective_of_norm_sub_le [CompleteSpace E] (φ : E →+* E) {c : ℝ} (hc0 : 0 ≤ c) (hc : c < 1)
    (h : ∀ x, ‖φ x - x‖ ≤ c * ‖x‖) : Function.Surjective φ := by
  intro y
  let f : E → E := fun x => y + x - φ x
  have hf : ContractingWith ⟨c, hc0⟩ f := by
    refine ⟨by exact_mod_cast hc, LipschitzWith.of_dist_le_mul fun x x' => ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    have e : f x - f x' = -(φ (x - x') - (x - x')) := by simp only [f, map_sub]; ring
    rw [e, norm_neg]
    exact h _
  have hfix := ContractingWith.fixedPoint_isFixedPt (f := f) hf
  refine ⟨ContractingWith.fixedPoint f hf, ?_⟩
  have : y + ContractingWith.fixedPoint f hf - φ (ContractingWith.fixedPoint f hf) =
    ContractingWith.fixedPoint f hf := hfix
  linear_combination -this

lemma eq_zero_of_norm_le_mul_pow {x : E} {A ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (h : ∀ N, ‖x‖ ≤ A * ρ ^ N) : x = 0 := by
  rw [← norm_le_zero_iff]
  have ht : Tendsto (fun k : ℕ => A * ρ ^ k) atTop (𝓝 (A * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul A
  rw [mul_zero] at ht
  exact ge_of_tendsto' ht h
end

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n j : ℕ}
  {t : Fin n → K} {hj : j ≤ n} (Y : DescentLevel p η t j hj .top)

lemma boundedEval_mem_coeffField (f : Y.O) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀) (hf : (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Y.P₀) = baseToAll hj g) : Y.ξ f ∈ Y.Kj := by
  rw [Y.Kj_eq]
  exact (le_sup_right : _ ≤ Y.T.K' ⊔ _) (Subfield.subset_closure ⟨f, g, hf, rfl⟩)

noncomputable def extendBoundedSeries (g : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) Y.P₀) : Y.O := ⟨baseToAll hj g.1, (Y.O_eq _).2 (hasBoundedCoeffs_baseToAll hj g.2)⟩

noncomputable def ofBoundedBaseSeries : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) Y.P₀ →+* Y.Kj where
  toFun g := ⟨Y.ξ (extendBoundedSeries Y g), boundedEval_mem_coeffField Y _ g.1 rfl⟩
  map_one' := by
    apply Subtype.ext
    show Y.ξ (extendBoundedSeries Y 1) = 1
    rw [show extendBoundedSeries Y 1 = 1 from Subtype.ext (baseToAll_one hj), map_one]
  map_mul' a b := by
    apply Subtype.ext
    show Y.ξ (extendBoundedSeries Y (a * b)) = Y.ξ (extendBoundedSeries Y a) * Y.ξ (extendBoundedSeries Y b)
    rw [show extendBoundedSeries Y (a * b) = extendBoundedSeries Y a * extendBoundedSeries Y b from Subtype.ext (baseToAll_mul hj _ _), map_mul]
  map_zero' := by
    apply Subtype.ext
    show Y.ξ (extendBoundedSeries Y 0) = 0
    rw [show extendBoundedSeries Y 0 = 0 from Subtype.ext (baseToAll_zero hj), map_zero]
  map_add' a b := by
    apply Subtype.ext
    show Y.ξ (extendBoundedSeries Y (a + b)) = Y.ξ (extendBoundedSeries Y a) + Y.ξ (extendBoundedSeries Y b)
    rw [show extendBoundedSeries Y (a + b) = extendBoundedSeries Y a + extendBoundedSeries Y b from Subtype.ext (baseToAll_add hj _ _), map_add]

lemma ofBoundedBaseSeries_val (g : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) Y.P₀) : (ofBoundedBaseSeries Y g : P) = Y.ξ (extendBoundedSeries Y g) := rfl

lemma boundedEval_eq_ofBoundedBaseSeries (f : Y.O) (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) (hf : (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n Y.P₀) = baseToAll hj g) :
    Y.ξ f = ofBoundedBaseSeries Y ⟨g, hg⟩ := by
  rw [ofBoundedBaseSeries_val]
  congr 1
  exact Subtype.ext hf

lemma norm_ofBoundedBaseSeries (g : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) Y.P₀) : ‖ofBoundedBaseSeries Y g‖ = Desingularization.NonarchimedeanAnalysis.supNorm g.1 := by
  show ‖Y.ξ (extendBoundedSeries Y g)‖ = _
  rw [Y.ξ_iso]
  exact supNorm_baseToAll hj g.2

end
end Desingularization.LogResolution.AnalyticFrames.FrobeniusDecomposition

end BoundedBaseSeries

section BoundedSeriesComposition

open MvPowerSeries Filter Topology
universe u
namespace Desingularization.LogResolution.AnalyticFrames.FrobeniusDecomposition
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {j : ℕ} {Q : Type u} [NormedField Q] [IsUltrametricDist Q] [CompleteSpace Q]

noncomputable def compRingHom {ρ : ℝ} {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) Q →+* Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) Q where
  toFun g := ⟨Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ g.1, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hτ hρ0 hρ1.le g.2⟩
  map_one' := Subtype.ext (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_one τ)
  map_mul' a b := Subtype.ext (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_mul hτ hρ0 hρ1 a.2 b.2)
  map_zero' := Subtype.ext (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_zero τ)
  map_add' a b := Subtype.ext (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_add hτ hρ0 hρ1 a.2 b.2)

lemma compRingHom_val {ρ : ℝ} {τ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q} (hτ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.IsAdmissibleSubst ρ τ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (g : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) Q) : (compRingHom hτ hρ0 hρ1 g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp τ g.1 := rfl
end

section
variable {j : ℕ} {Q : Type u} [NormedField Q] [IsUltrametricDist Q] {p : ℕ} [hp : Fact p.Prime]
  [CharP Q p] {E : Type*} [NormedField E] [IsUltrametricDist E] [CharP E p]

noncomputable def boundedX (m : Fin j) : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) Q := ⟨X m, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m⟩

theorem ringHom_eq_of_norm_sub_le_mul_supNorm (root : ∀ a : Q, ∃ b : Q, b ^ p = a) (ψ₁ ψ₂ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) Q →+* E)
    (hX : ∀ m, ψ₁ (boundedX m) = ψ₂ (boundedX m)) (hX1 : ∀ m, ‖ψ₁ (boundedX m)‖ ≤ 1) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hbase : ∀ g, ‖ψ₁ g - ψ₂ g‖ ≤ c * Desingularization.NonarchimedeanAnalysis.supNorm g.1) : ψ₁ = ψ₂ := by
  classical
  set mono : (Fin j → ℕ) → Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) Q := fun e => ∏ m, boundedX m ^ e m with hmono
  have hm1 : ∀ e, ψ₁ (mono e) = ψ₂ (mono e) := fun e => by
    simp only [hmono, map_prod, map_pow, hX]
  have hm2 : ∀ e, ‖ψ₁ (mono e)‖ ≤ 1 := fun e => by
    simp only [hmono, map_prod, map_pow, norm_prod, norm_pow]
    exact Finset.prod_le_one (fun m _ => by positivity) fun m _ => pow_le_one₀ (norm_nonneg _) (hX1 m)
  have hmv : ∀ e, (mono e : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) = ∏ m, (X m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) ^ e m := fun e => by
    simp only [hmono, SubmonoidClass.coe_finset_prod, SubmonoidClass.coe_pow]; rfl
  have step : ∀ N : ℕ, ∀ g, ‖ψ₁ g - ψ₂ g‖ ≤ c ^ (p ^ N) * Desingularization.NonarchimedeanAnalysis.supNorm g.1 := by
    intro N
    induction N with
    | zero => intro g; simpa using hbase g
    | succ N ih =>
      intro g
      obtain ⟨h, hg, hco⟩ := exists_frobenius_decomposition root g.1
      have hS := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg g.1
      have hhb : ∀ I, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (h I) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (h I) ^ p ≤ Desingularization.NonarchimedeanAnalysis.supNorm g.1 := fun I =>
        hasBoundedCoeffs_and_supNorm_pow_le_of_pow hS fun K => by
          rcases hco I K with h0 | ⟨K', hK'⟩
          · rw [h0, norm_zero]; exact hS
          · rw [hK']; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm g.2 K'
      set hb : (Fin j → Fin p) → Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) Q := fun I => ⟨h I, (hhb I).1⟩ with hhbdef
      have hgeq : g = ∑ I, mono (fun m => (I m : ℕ)) * hb I ^ p := by
        apply Subtype.ext
        simp only [AddSubmonoidClass.coe_finset_sum, Subalgebra.coe_mul, SubmonoidClass.coe_pow, hmv]
        exact hg
      have e1 : ψ₁ g - ψ₂ g = ∑ I, ψ₁ (mono fun m => (I m : ℕ)) * (ψ₁ (hb I) - ψ₂ (hb I)) ^ p := by
        conv_lhs => rw [hgeq]
        simp only [map_sum, map_mul, map_pow, ← Finset.sum_sub_distrib, sub_pow_char, hm1, mul_sub]
      rw [e1]
      refine norm_sum_le_of_ultrametric _ _ (mul_nonneg (pow_nonneg hc0 _) hS) fun I _ => ?_
      rw [norm_mul, norm_pow]
      have h1 := ih (hb I)
      have h2 := (hhb I).2
      have h3 : ‖ψ₁ (hb I) - ψ₂ (hb I)‖ ^ p ≤ (c ^ p ^ N * Desingularization.NonarchimedeanAnalysis.supNorm (h I)) ^ p :=
        pow_le_pow_left₀ (norm_nonneg _) h1 p
      rw [mul_pow, ← pow_mul, ← pow_succ] at h3
      calc ‖ψ₁ (mono fun m => (I m : ℕ))‖ * ‖ψ₁ (hb I) - ψ₂ (hb I)‖ ^ p
          ≤ 1 * (c ^ p ^ (N + 1) * Desingularization.NonarchimedeanAnalysis.supNorm (h I) ^ p) :=
            mul_le_mul (hm2 _) h3 (by positivity) zero_le_one
        _ ≤ c ^ p ^ (N + 1) * Desingularization.NonarchimedeanAnalysis.supNorm g.1 := by
            rw [one_mul]; exact mul_le_mul_of_nonneg_left h2 (pow_nonneg hc0 _)
  ext g
  rw [← sub_eq_zero]
  refine eq_zero_of_norm_le_mul_pow (A := Desingularization.NonarchimedeanAnalysis.supNorm g.1) hc0 hc1 fun N => ?_
  refine (step N g).trans ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _)
  exact pow_le_pow_of_le_one hc0 hc1.le (Nat.lt_pow_self hp.out.one_lt).le

end
end Desingularization.LogResolution.AnalyticFrames.FrobeniusDecomposition

end BoundedSeriesComposition

section Displacement

open MvPowerSeries Filter Topology
universe u
namespace Desingularization.LogResolution.AnalyticFrames.FrobeniusDecomposition
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [hp : Fact p.Prime] [CharP k p] {η : K →ₐ[k] P} {n j : ℕ}
  {t : Fin n → K} {hj : j ≤ n} (Y : DescentLevel p η t j hj .top)

lemma displacement_nonneg {Q : Type u} [NormedField Q] (δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) : 0 ≤ displacement δ :=
  Real.iSup_nonneg fun _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _

lemma supNorm_sub_X_le_displacement {Q : Type u} [NormedField Q] (δ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Q) (m : Fin j) :
    Desingularization.NonarchimedeanAnalysis.supNorm (δ m - X m) ≤ displacement δ := by
  unfold displacement
  exact le_ciSup (f := fun m => Desingularization.NonarchimedeanAnalysis.supNorm (δ m - X m)) (Set.finite_range _).bddAbove m

theorem exists_ringEquiv_ofBoundedBaseSeries_comp (hUU : FiberSystems.RingHomUniqueAndDisplaced.{u} p) (hTay : FiberSystems.ExistsUniqueTaylorMap.{u} p) (δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀) (hδ : Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism δ₀)
    (hd1 : displacement δ₀ < 1) :
    ∃ d : Y.Kj ≃+* Y.Kj, (∀ (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) (hg' : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ₀ g)),
      d (ofBoundedBaseSeries Y ⟨g, hg⟩) = ofBoundedBaseSeries Y ⟨Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ₀ g, hg'⟩) ∧ (∀ x, ‖d x - x‖ ≤ displacement δ₀ * ‖x‖) := by
  haveI : CompleteSpace Y.P₀ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete Y.big₀.sph
  haveI : CompleteSpace Y.Kj := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete Y.Kj_sph
  haveI : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  haveI : CharP Y.P₀ p := charP_of_injective_algebraMap (algebraMap k Y.P₀).injective p
  haveI : IsAlgClosed Y.P₀ := Y.big₀.ac
  have root : ∀ a : Y.P₀, ∃ b : Y.P₀, b ^ p = a :=
    fun a => IsAlgClosed.exists_pow_nat_eq a hp.out.pos
  set c := displacement δ₀ with hcdef
  have hc0 : 0 ≤ c := displacement_nonneg δ₀
  have hbz : ∀ m, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (δ₀ m - X m) :=
    fun m => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub ⟨1, (hδ.1 m).1⟩ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X m)
  set z : Fin j → Y.Kj := fun m => ofBoundedBaseSeries Y ⟨δ₀ m - X m, hbz m⟩ with hz
  have hzc : ∀ m, ‖z m‖ ≤ c := fun m => by
    rw [hz, norm_ofBoundedBaseSeries]
    exact supNorm_sub_X_le_displacement δ₀ m
  obtain ⟨T, hT, -⟩ := hTay Y.Kj (Fin j) Y.uj Y.opbj
  obtain ⟨φ, hφu, hφc, -⟩ := (hUU Y.Kj (Fin j) Y.uj Y.opbj Y.Kj (RingHom.id _) (fun x => le_rfl)).2
    inferInstance T hT z c hc0 hd1 hzc
  simp only [RingHom.id_apply] at hφu hφc
  have hsurj := surjective_of_norm_sub_le φ hc0 hd1 hφc
  refine ⟨RingEquiv.ofBijective φ ⟨φ.injective, hsurj⟩, ?_, fun x => hφc x⟩
  obtain ⟨ρ, hρ0, hρ1, hA⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hδ
  have hiu : ∀ m, ofBoundedBaseSeries Y (boundedX m) = Y.uj m := fun m => by
    apply Subtype.ext
    rw [ofBoundedBaseSeries_val]
    exact (Y.uj_eq m (extendBoundedSeries Y (boundedX m)) (baseToAll_X hj m)).symm
  have key := ringHom_eq_of_norm_sub_le_mul_supNorm root (φ.comp (ofBoundedBaseSeries Y)) ((ofBoundedBaseSeries Y).comp (compRingHom hA hρ0 hρ1))
    (fun m => by
      simp only [RingHom.comp_apply, hiu, hφu]
      rw [← hiu, hz, ← map_add]
      congr 1
      apply Subtype.ext
      show X m + (δ₀ m - X m) = Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ₀ (X m)
      rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X]; ring)
    (fun m => by
      simp only [RingHom.comp_apply]
      rw [norm_eq_of_norm_sub_le hd1 (hφc _), norm_ofBoundedBaseSeries]
      exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_X m).le)
    hc0 hd1
    (fun g => by
      simp only [RingHom.comp_apply]
      have e : φ (ofBoundedBaseSeries Y g) - ofBoundedBaseSeries Y (compRingHom hA hρ0 hρ1 g) =
          (φ (ofBoundedBaseSeries Y g) - ofBoundedBaseSeries Y g) + -(ofBoundedBaseSeries Y (compRingHom hA hρ0 hρ1 g - g)) := by
        rw [map_sub]; ring
      rw [e]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · rw [← norm_ofBoundedBaseSeries]; exact hφc _
      · rw [norm_neg, norm_ofBoundedBaseSeries]
        exact supNorm_comp_sub_le hρ0 hρ1 hc0 hA (supNorm_sub_X_le_displacement δ₀) g.2)
  intro g hg hg'
  have := congrArg (fun f => f ⟨g, hg⟩) key
  simp only [RingHom.comp_apply] at this
  exact this

end
end Desingularization.LogResolution.AnalyticFrames.FrobeniusDecomposition

end Displacement

section FiberCoefficient

open MvPowerSeries Filter Topology
universe u
namespace Desingularization.LogResolution.AnalyticFrames.FrobeniusDecomposition
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n j : ℕ}
  {t : Fin n → K} {hj : j ≤ n} (Y : DescentLevel p η t j hj .top)

def castToBase (h : Y.S.M) : Y.S₀.M := ⟨(h : K), Y.M_eq ▸ h.2⟩

lemma hasBoundedCoeffs_seriesMap (h : Y.S₀.M) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Y.S₀.Φ h) := ⟨_, fun I => Y.S₀.vc.contr h I⟩

noncomputable def seriesMapBounded (h : Y.S₀.M) : Y.O := ⟨Y.S₀.Φ h, (Y.O_eq _).2 (hasBoundedCoeffs_seriesMap Y h)⟩

lemma boundedEval_seriesMapBounded (h : Y.S₀.M) : Y.ξ (seriesMapBounded Y h) = η h := Y.ξ_L h _ rfl

noncomputable def fiberCoeff {r : ℕ} (h : Fin r → Y.S.M) (s : Fin r) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) : Y.Kj :=
  ofBoundedBaseSeries Y ⟨Desingularization.LogResolution.DeckTransformations.fiberCoeff hj (Y.S₀.Φ (castToBase Y (h s))) I, hasBoundedCoeffs_fiberCoeff hj (hasBoundedCoeffs_seriesMap Y _) I⟩

lemma norm_fiberCoeff_le {r : ℕ} (h : Fin r → Y.S.M) (s : Fin r) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) :
    ‖fiberCoeff Y h s I‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (Y.S₀.Φ (castToBase Y (h s))) := by
  rw [fiberCoeff, norm_ofBoundedBaseSeries]; exact supNorm_fiberCoeff_le hj (hasBoundedCoeffs_seriesMap Y _) I

lemma fiberCoeff_mem_range {r : ℕ} (h : Fin r → Y.S.M) (s : Fin r) (I : Desingularization.NonarchimedeanAnalysis.FrameIndex n j →₀ ℕ) :
    fiberCoeff Y h s I ∈ (ofBoundedBaseSeries Y).range := ⟨_, rfl⟩

theorem norm_sum_mul_eq_combinationSupNorm {r : ℕ} (c : Fin r → Y.Kj) (h : Fin r → Y.S.M) :
    ‖∑ s, (c s : P) * η (h s)‖ = combinationSupNorm (fiberCoeff Y h) c := by
  classical
  set f : Fin r → MvPowerSeries (Desingularization.NonarchimedeanAnalysis.FrameIndex n j) Y.Kj := fun s I => fiberCoeff Y h s I with hf
  have hfb : ∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f s) := fun s => ⟨_, fun I => norm_fiberCoeff_le Y h s I⟩
  have hζf : ∀ s, (Y.ζ ⟨f s, hfb s⟩ : P) = η (h s) := by
    intro s
    rw [Y.ζ_O (seriesMapBounded Y (castToBase Y (h s))) ⟨f s, hfb s⟩ (fun I a ha => by
      show ((fiberCoeff Y h s I : Y.Kj) : P) = _
      rw [fiberCoeff, ofBoundedBaseSeries_val]; congr 1; exact Subtype.ext ha.symm), boundedEval_seriesMapBounded]
    rfl
  have hbS : ∀ S : Finset (Fin r), Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ s ∈ S, C (c s) * f s) := fun S =>
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sum _ _ fun s _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (hfb s)
  have hsum : ∀ (S : Finset (Fin r)) (hb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (∑ s ∈ S, C (c s) * f s)),
      (Y.ζ ⟨_, hb⟩ : P) = ∑ s ∈ S, (c s : P) * η (h s) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro hb
      conv_rhs => rw [Finset.sum_empty]
      have := Y.ζ_C 0 ⟨_, hb⟩ (by simp)
      simpa using this
    | insert a S ha ih =>
      intro hb
      have hCa : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (C (c a) * f a) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (hfb a)
      conv_rhs => rw [Finset.sum_insert ha]
      rw [Y.ζ_add ⟨_, hCa⟩ ⟨_, hbS S⟩ ⟨_, hb⟩ (by simp [Finset.sum_insert ha]), Subfield.coe_add,
        ih (hbS S), Y.ζ_mul ⟨_, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C (c a)⟩ ⟨_, hfb a⟩ ⟨_, hCa⟩ rfl, Subfield.coe_mul,
        Y.ζ_C (c a) ⟨_, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C (c a)⟩ rfl, hζf]
  have hb := hbS Finset.univ
  have hζ := hsum Finset.univ hb
  rw [← hζ]
  show ‖Y.ζ ⟨_, hb⟩‖ = _
  rw [Y.ζ_iso]
  unfold Desingularization.NonarchimedeanAnalysis.supNorm combinationSupNorm
  congr 1; ext I
  rw [map_sum]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [coeff_C_mul]; rfl

theorem norm_sum_ofBoundedBaseSeries_mul_eq_tensorNorm {r : ℕ} (g : Fin r → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀) (hg : ∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (g s)) (h : Fin r → Y.S.M) :
    ‖∑ s, ((ofBoundedBaseSeries Y ⟨g s, hg s⟩ : Y.Kj) : P) * η (h s)‖ = tensorNorm Y.S₀ hj g (fun s => castToBase Y (h s)) := by
  have e : ∑ s, ((ofBoundedBaseSeries Y ⟨g s, hg s⟩ : Y.Kj) : P) * η (h s) =
      Y.ξ (∑ s, extendBoundedSeries Y ⟨g s, hg s⟩ * seriesMapBounded Y (castToBase Y (h s))) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_mul, boundedEval_seriesMapBounded, ofBoundedBaseSeries_val]; rfl
  rw [e, Y.ξ_iso]
  unfold tensorNorm
  congr 1
  rw [AddSubmonoidClass.coe_finsetSum]
  rfl

end
end Desingularization.LogResolution.AnalyticFrames.FrobeniusDecomposition

end FiberCoefficient

section DeckTransformationNorm

open MvPowerSeries Filter Topology
universe u
namespace Desingularization.LogResolution.AnalyticFrames.FrobeniusDecomposition
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations

section
variable {E : Type*} [NormedField E] [IsUltrametricDist E]

lemma map_mem_topologicalClosure_subfieldClosure (e : E ≃+* E) (hiso : ∀ x, ‖e x‖ = ‖x‖) (R : Subring E) (heR : ∀ x ∈ R, e x ∈ R)
    (x : E) (hx : x ∈ (Subfield.closure (R : Set E)).topologicalClosure) :
    e x ∈ (Subfield.closure (R : Set E)).topologicalClosure := by
  have h1 : Subfield.closure (R : Set E) ≤ (Subfield.closure (R : Set E)).comap (e : E →+* E) :=
    Subfield.closure_le.2 fun y hy => Subfield.subset_closure (heR y hy)
  have hc : Continuous e := (AddMonoidHomClass.isometry_of_norm e hiso).continuous
  exact map_mem_closure hc hx fun y hy => h1 hy
end

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n j : ℕ}
  {t : Fin n → K} {hj : j ≤ n} (Y : DescentLevel p η t j hj .top)

theorem norm_sum_ringEquiv_mul_eq_of_isDeckTransformation (δ₀ : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀) (hδ : IsDeckTransformation Y.S₀ hj δ₀) (d : Y.Kj ≃+* Y.Kj)
    (hdι : ∀ (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀) (hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g) (hg' : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ₀ g)),
      d (ofBoundedBaseSeries Y ⟨g, hg⟩) = ofBoundedBaseSeries Y ⟨Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ₀ g, hg'⟩)
    {c₀ : ℝ} (hc1 : c₀ < 1) (hdc : ∀ x, ‖d x - x‖ ≤ c₀ * ‖x‖)
    (r : ℕ) (c : Fin r → Y.Kj) (h : Fin r → Y.S.M) :
    ‖∑ s, (d (c s) : P) * η (h s)‖ = ‖∑ s, (c s : P) * η (h s)‖ := by
  classical
  haveI : CompleteSpace Y.P₀ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete Y.big₀.sph
  haveI : CompleteSpace Y.Kj := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete Y.Kj_sph
  have hiso : ∀ x, ‖d x‖ = ‖x‖ := fun x => norm_eq_of_norm_sub_le hc1 (hdc x)
  have hiso' : ∀ x, ‖d.symm x‖ = ‖x‖ := fun x => by
    rw [← hiso (d.symm x), RingEquiv.apply_symm_apply]
  obtain ⟨σ', hσ', hδσ, -⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_inverse_of_isPolydiscAutomorphism hδ.1
  obtain ⟨ρ1, h10, h11, hA1⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hδ.1
  obtain ⟨ρ2, h20, h21, hA2⟩ := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism hσ'
  have hA1' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le hA1 (le_max_left ρ1 ρ2)
  have hA2' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.isAdmissibleSubst_of_le hA2 (le_max_right ρ1 ρ2)
  have hρ0 : 0 ≤ max ρ1 ρ2 := le_max_of_le_left h10
  have hρ1 : max ρ1 ρ2 < 1 := max_lt h11 h21
  have hbc : ∀ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g → Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ₀ g) := fun g hg =>
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hA1 h10 h11.le hg
  have hbc' : ∀ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j Y.P₀, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g → Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ' g) := fun g hg =>
    Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hA2 h20 h21.le hg
  set R := (ofBoundedBaseSeries Y).range with hR
  have heR : ∀ x ∈ R, d x ∈ R := by
    rintro _ ⟨g, rfl⟩
    exact ⟨⟨_, hbc g.1 g.2⟩, (hdι g.1 g.2 (hbc g.1 g.2)).symm⟩
  have hsymm : ∀ g : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.boundedSeries (Fin j) Y.P₀, d.symm (ofBoundedBaseSeries Y g) = ofBoundedBaseSeries Y ⟨_, hbc' g.1 g.2⟩ := by
    intro g
    rw [RingEquiv.symm_apply_eq, hdι _ (hbc' g.1 g.2) (hbc _ (hbc' g.1 g.2))]
    congr 1
    apply Subtype.ext
    show g.1 = Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ₀ (Desingularization.NonarchimedeanAnalysis.Polydisc.comp σ' g.1)
    rw [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_comp hA1' hA2' hρ0 hρ1 g.2]
    simp only [hδσ]
    exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.comp_X_self g.1).symm
  have heR' : ∀ x ∈ R, d.symm x ∈ R := by
    rintro _ ⟨g, rfl⟩
    rw [hsymm]; exact ⟨_, rfl⟩
  set A := fiberCoeff Y h with hAdef
  set B := ∑ s, Desingularization.NonarchimedeanAnalysis.supNorm (Y.S₀.Φ (castToBase Y (h s))) with hBdef
  have hB : ∀ s I, ‖A s I‖ ≤ B := fun s I =>
    (norm_fiberCoeff_le Y h s I).trans (Finset.single_le_sum (f := fun s => Desingularization.NonarchimedeanAnalysis.supNorm (Y.S₀.Φ (castToBase Y (h s))))
      (fun s _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _) (Finset.mem_univ s))
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun s _ => Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_nonneg _
  have hinvR : ∀ x : Fin r → Y.Kj, (∀ s, x s ∈ R) → combinationSupNorm A (fun s => d (x s)) = combinationSupNorm A x := by
    intro x hx
    choose g hg using hx
    have e1 : x = fun s => ofBoundedBaseSeries Y ⟨(g s).1, (g s).2⟩ := funext fun s => (hg s).symm
    have e2 : (fun s => d (x s)) = fun s => ofBoundedBaseSeries Y ⟨Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ₀ (g s).1, hbc _ (g s).2⟩ :=
      funext fun s => by rw [e1]; exact hdι _ _ _
    rw [e2, e1, ← norm_sum_mul_eq_combinationSupNorm, ← norm_sum_mul_eq_combinationSupNorm, norm_sum_ofBoundedBaseSeries_mul_eq_tensorNorm Y (fun s => Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ₀ (g s).1) (fun s => hbc _ (g s).2) h,
      norm_sum_ofBoundedBaseSeries_mul_eq_tensorNorm Y (fun s => (g s).1) (fun s => (g s).2) h]
    exact hδ.2.2 r (fun s => (g s).1) _ fun s => (g s).2
  have hinvR' : ∀ x : Fin r → Y.Kj, (∀ s, x s ∈ R) → combinationSupNorm A (fun s => d.symm (x s)) = combinationSupNorm A x := by
    intro x hx
    have := hinvR (fun s => d.symm (x s)) fun s => heR' _ (hx s)
    simp only [RingEquiv.apply_symm_apply] at this
    exact this.symm
  set F := (Subfield.closure (R : Set Y.Kj)).topologicalClosure with hF
  have hFc : IsComplete (F : Set Y.Kj) := (Subfield.isClosed_topologicalClosure _).isComplete
  have hAF : ∀ s I, A s I ∈ F := fun s I =>
    Subfield.le_topologicalClosure _ (Subfield.subset_closure (fiberCoeff_mem_range Y h s I))
  have h1 := combinationSupNorm_map_le hB F hFc d hiso (map_mem_topologicalClosure_subfieldClosure d hiso R heR) hAF
    (fun x hx => combinationSupNorm_map_of_mem_closure hB hB0 d hiso R hinvR x hx) c
  have h2 := combinationSupNorm_map_le hB F hFc d.symm hiso' (map_mem_topologicalClosure_subfieldClosure d.symm hiso' R heR') hAF
    (fun x hx => combinationSupNorm_map_of_mem_closure hB hB0 d.symm hiso' R hinvR' x hx) (fun s => d (c s))
  simp only [RingEquiv.symm_apply_apply] at h2
  rw [norm_sum_mul_eq_combinationSupNorm, norm_sum_mul_eq_combinationSupNorm]
  exact le_antisymm h1 h2

end
end Desingularization.LogResolution.AnalyticFrames.FrobeniusDecomposition

end DeckTransformationNorm

section DeckExtension

universe u
namespace Desingularization.LogResolution.AnalyticFrames
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.AnalyticFrames.FrobeniusDecomposition

theorem existsDeckExtensionToLevelField {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hUU : FiberSystems.RingHomUniqueAndDisplaced.{u} p) (hTay : FiberSystems.ExistsUniqueTaylorMap.{u} p) : ExistsDeckExtensionToLevelField k p := by
  intro K P _ _ _ _ _ v G η n t s e' j hj _ _ _ Y hsF heF hkap hDF δ₀ hδ
  obtain ⟨d, hdι, hdc⟩ := exists_ringEquiv_ofBoundedBaseSeries_comp Y hUU hTay δ₀ hδ.1 (hDF.disp δ₀ hδ)
  refine ⟨d, ⟨?_, fun x => hdc x, fun r c h => norm_sum_ringEquiv_mul_eq_of_isDeckTransformation Y δ₀ hδ d hdι (hDF.disp δ₀ hδ) hdc r c h⟩⟩
  intro f f' g x hf hf' hx
  have hg : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g := hasBoundedCoeffs_of_baseToAll hj (by rw [← hf]; exact (Y.O_eq _).1 f.2)
  obtain ⟨ρ, hρ0, hρ1, hA⟩ :=
    @PolydiscSeriesComposition.exists_isAdmissibleSubst_of_isPolydiscAutomorphism _ _ _ _ (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete Y.big₀.sph) _ hδ.1
  have hg' : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (Desingularization.NonarchimedeanAnalysis.Polydisc.comp δ₀ g) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_comp hA hρ0 hρ1.le hg
  have hx' : x = ofBoundedBaseSeries Y ⟨g, hg⟩ := Subtype.ext (by rw [hx]; exact boundedEval_eq_ofBoundedBaseSeries Y f g hg hf)
  rw [hx', hdι g hg hg']
  exact (boundedEval_eq_ofBoundedBaseSeries Y f' _ hg' hf').symm

end Desingularization.LogResolution.AnalyticFrames

end DeckExtension
