module

public import Desingularization.LogResolution.UniformizationStates.SeparableStabilization
public import Desingularization.LogResolution.UniformizationStates.ArcsOfLargeResidueField
public import Desingularization.LogResolution.UniformizationStates.FractionFieldAbsoluteValue
public import Desingularization.LogResolution.IsometricExtensions.FiberSystem
public import Mathlib.Algebra.MvPolynomial.Cardinal
public import Desingularization.LogResolution.UniformizationStates.RadicalApproximation
public import Desingularization.LogResolution.UniformizationStates.PBasisStabilization

@[expose] public section

section UncountableResidueTranscendence

open Filter Topology

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.TaylorExpansion

section
variable {k P : Type u} [Field k] [NormedField P] [IsUltrametricDist P] [Algebra k P]

theorem norm_eval_le_sum (a y : ℕ → P) (hy : ∀ j, ‖y j‖ = ‖a j‖) (F : MvPolynomial ℕ P) :
    ‖MvPolynomial.eval y F‖ ≤
      ∑ d ∈ F.support, ‖F.coeff d‖ * ∏ i ∈ d.support, ‖a i‖ ^ d i := by
  rw [MvPolynomial.eval_eq]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
  rw [norm_mul, norm_prod]
  simp [norm_pow, hy]

theorem exists_tendsto_norm_eval_ultrafilter (U : Ultrafilter ℕ) (H : ℕ → P ≃ₐ[k] P) (hH : ∀ n x, ‖H n x‖ = ‖x‖) (a : ℕ → P)
    (F : MvPolynomial ℕ P) : ∃ L : ℝ,
      Tendsto (fun n => ‖MvPolynomial.eval (fun j => H n (a j)) F‖) (U : Filter ℕ) (𝓝 L) := by
  set B := ∑ d ∈ F.support, ‖F.coeff d‖ * ∏ i ∈ d.support, ‖a i‖ ^ d i
  have hc : IsCompact (Set.Icc (0 : ℝ) B) := isCompact_Icc
  obtain ⟨L, -, hL⟩ := hc.ultrafilter_le_nhds (U.map fun n => ‖MvPolynomial.eval (fun j => H n (a j)) F‖)
    (by
      rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
      exact univ_mem' fun n => ⟨norm_nonneg _, norm_eval_le_sum a _ (fun j => hH n (a j)) F⟩)
  exact ⟨L, by rw [Ultrafilter.coe_map] at hL; exact hL⟩

end

section
variable {k P : Type u} [Field k] [NormedField P] [IsUltrametricDist P] [Algebra k P]

theorem eval_map_algEquiv_of_map_coeff_eq (H : P ≃ₐ[k] P) (a : ℕ → P) (F : MvPolynomial ℕ P) (hfix : ∀ I, H (F.coeff I) = F.coeff I) :
    MvPolynomial.eval (fun j => H (a j)) F = H (MvPolynomial.eval a F) := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [map_mul, map_prod, hfix]
  simp [map_pow]

end
end Desingularization.LogResolution.AlgClosedValuedFields.TaylorExpansion

end UncountableResidueTranscendence

section LargeResidueFieldIsometry

section CardinalityIsometry

open Cardinal
universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.IsometryFixing
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

theorem mk_fractionRing_le_max_alephZero {D K : Type u} [CommRing D] [IsDomain D] [Field K] [Algebra D K]
    [IsFractionRing D K] : #K ≤ max #D ℵ₀ := by
  have hs : Function.Surjective (fun q : D × D => algebraMap D K q.1 / algebraMap D K q.2) := by
    intro z
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := D) z
    exact ⟨(a, b), rfl⟩
  refine (mk_le_of_surjective hs).trans ?_
  rw [mk_prod, lift_id]
  exact (mul_le_max _ _).trans (by simp)

theorem mk_quotient_le {R : Type u} [CommRing R] (I : Ideal R) : #(R ⧸ I) ≤ #R :=
  mk_le_of_surjective Ideal.Quotient.mk_surjective

theorem mk_mvPolynomial_nat_le_max_alephZero {R : Type u} [CommRing R] : #(MvPolynomial ℕ R) ≤ max #R ℵ₀ := by
  have := MvPolynomial.cardinalMk_le_max_lift (σ := ℕ) (R := R)
  simpa using this

section
variable {k P : Type u} [Field k] [NormedField P] [IsUltrametricDist P] [Algebra k P]

theorem exists_isometry_ringEquiv_of_norm_eq (hX : Desingularization.LogResolution.FiberSystems.IsometryExtends.{u}) (hBig : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) {D : Type u} [CommRing D] [IsDomain D]
    (gA gY : D →+* P) (hA : Function.Injective gA) (hgn : ∀ d, ‖gY d‖ = ‖gA d‖)
    (h0 : ℵ₀ < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P)) (hD : #D < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P)) :
    ∃ g : P ≃+* P, (∀ x, ‖g x‖ = ‖x‖) ∧ ∀ d, g (gA d) = gY d := by
  have hY : Function.Injective gY := by
    apply (injective_iff_map_eq_zero gY).2
    intro d hd
    have := hgn d
    rw [hd, norm_zero, eq_comm, norm_eq_zero] at this
    exact hA (this.trans (map_zero gA).symm)
  let K := FractionRing D
  let lA : K →+* P := IsFractionRing.lift hA
  let lY : K →+* P := IsFractionRing.lift hY
  have hln : ∀ q, ‖lY q‖ = ‖lA q‖ := fun q => by
    obtain ⟨d1, d2, -, rfl⟩ := IsFractionRing.div_surjective (A := D) q
    simp only [map_div₀, lA, lY, IsFractionRing.lift_algebraMap, norm_div, hgn]
  let S := lA.fieldRange
  let e := lA.rangeRestrictFieldEquiv
  let σ : S →+* P := lY.comp e.symm.toRingHom
  have hσ : ∀ s : S, ‖σ s‖ = ‖(s : P)‖ := fun s => by
    simp only [σ, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, hln]
    rw [RingHom.rangeRestrictFieldEquiv_apply_symm_apply]
  have hS : #S < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P) := by
    rw [← mk_congr e.toEquiv]
    exact lt_of_le_of_lt mk_fractionRing_le_max_alephZero (max_lt hD h0)
  obtain ⟨g, hgi, hgσ⟩ := hX P ⟨hBig.ac, hBig.sph, hBig.onto⟩ S σ hσ (Or.inl ⟨h0, hS⟩)
  refine ⟨g, hgi, fun d => ?_⟩
  have hmem : gA d ∈ S := ⟨algebraMap D K d, IsFractionRing.lift_algebraMap hA d⟩
  have := hgσ ⟨gA d, hmem⟩
  simp only at this
  rw [this]
  simp only [σ, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
  have he : e.symm ⟨gA d, hmem⟩ = algebraMap D K d := by
    apply (RingHom.injective lA)
    rw [RingHom.rangeRestrictFieldEquiv_apply_symm_apply]
    exact (IsFractionRing.lift_algebraMap hA d).symm
  rw [he]
  exact IsFractionRing.lift_algebraMap hY d

theorem exists_isIsometryFixing_of_norm_eval_eq (hX : Desingularization.LogResolution.FiberSystems.IsometryExtends.{u}) (hBig : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (M : IntermediateField k P)
    (a y : ℕ → P) (h0 : ℵ₀ < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P)) (hM : #M < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P))
    (hy : ∀ F : MvPolynomial ℕ P, (∀ I, F.coeff I ∈ M) →
      ‖MvPolynomial.eval y F‖ = ‖MvPolynomial.eval a F‖) :
    ∃ h : P ≃ₐ[k] P, IsIsometryFixing (M : Set P) h ∧ ∀ j, h (a j) = y j := by
  classical
  let ψ : MvPolynomial ℕ M →+* MvPolynomial ℕ P := MvPolynomial.map (algebraMap M P)
  have hψc : ∀ (F : MvPolynomial ℕ M) I, (ψ F).coeff I ∈ M := fun F I => by
    simp only [ψ, MvPolynomial.coeff_map]; exact (F.coeff I).2
  let evA : MvPolynomial ℕ M →+* P := (MvPolynomial.eval a).comp ψ
  let evY : MvPolynomial ℕ M →+* P := (MvPolynomial.eval y).comp ψ
  have hn : ∀ F, ‖evY F‖ = ‖evA F‖ := fun F => hy (ψ F) (hψc F)
  haveI : (RingHom.ker evA).IsPrime := RingHom.ker_isPrime evA
  have hIY : ∀ F ∈ RingHom.ker evA, evY F = 0 := fun F hF => by
    rw [RingHom.mem_ker] at hF; rw [← norm_eq_zero, hn, norm_eq_zero]; exact hF
  let gA : MvPolynomial ℕ M ⧸ RingHom.ker evA →+* P :=
    Ideal.Quotient.lift (RingHom.ker evA) evA (fun F hF => hF)
  let gY : MvPolynomial ℕ M ⧸ RingHom.ker evA →+* P := Ideal.Quotient.lift _ evY hIY
  have hgn : ∀ d, ‖gY d‖ = ‖gA d‖ := fun d => by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective d
    exact hn r
  have hinj : Function.Injective gA := by
    apply (injective_iff_map_eq_zero gA).2
    intro d hd
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective d
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact hd
  have hD : #(MvPolynomial ℕ M ⧸ RingHom.ker evA) < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P) :=
    lt_of_le_of_lt (mk_quotient_le _) (lt_of_le_of_lt mk_mvPolynomial_nat_le_max_alephZero (max_lt hM h0))
  obtain ⟨g, hgi, key⟩ := exists_isometry_ringEquiv_of_norm_eq hX hBig gA gY hinj hgn h0 hD
  have key' : ∀ r, g (evA r) = evY r := fun r => key (Ideal.Quotient.mk _ r)
  have hM' : ∀ m ∈ M, g m = m := fun m hm => by
    have := key' (MvPolynomial.C ⟨m, hm⟩)
    simpa [evA, evY, ψ] using this
  let h : P ≃ₐ[k] P := AlgEquiv.ofCommutes (e := g) (fun c => hM' _ (M.algebraMap_mem c))
  refine ⟨h, ⟨fun x => hgi x, fun x hx => hM' x hx⟩, fun j => ?_⟩
  show g (a j) = y j
  have := key' (MvPolynomial.X j)
  simpa [evA, evY, ψ] using this

end
end Desingularization.LogResolution.AlgClosedValuedFields.IsometryFixing

end CardinalityIsometry

section MultiplicativeNormRealization

open Cardinal Filter Topology
universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.IsometryFixing
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.TowerConnectedness

section
variable {k P : Type u} [Field k] [NormedField P] [IsUltrametricDist P] [Algebra k P]

theorem coeff_C_mem (M' : IntermediateField k P) {c : P} (hc : c ∈ M') (I : ℕ →₀ ℕ) :
    (MvPolynomial.C c : MvPolynomial ℕ P).coeff I ∈ M' := by
  classical
  rw [MvPolynomial.coeff_C]
  split_ifs
  · exact hc
  · exact zero_mem _

theorem exists_norm_eval_eq_of_map_mul_of_map_add_le (hE : Desingularization.LogResolution.FiberSystems.SmallExtensionEmbeds.{u}) (hBig : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) (M' : IntermediateField k P)
    (h0 : ℵ₀ < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P)) (hM' : #M' < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P)) (Φ : MvPolynomial ℕ P → ℝ)
    (h1 : ∀ x ∈ M', Φ (MvPolynomial.C x) = ‖x‖)
    (h2 : ∀ F G : MvPolynomial ℕ P, (∀ I, F.coeff I ∈ M') → (∀ I, G.coeff I ∈ M') →
      Φ (F * G) = Φ F * Φ G ∧ Φ (F + G) ≤ max (Φ F) (Φ G))
    (h3 : ∀ F, 0 ≤ Φ F) :
    ∃ y : ℕ → P, ∀ F : MvPolynomial ℕ P, (∀ I, F.coeff I ∈ M') →
      ‖MvPolynomial.eval y F‖ = Φ F := by
  classical
  let ψ : MvPolynomial ℕ M' →+* MvPolynomial ℕ P := MvPolynomial.map (algebraMap M' P)
  have hψc : ∀ (F : MvPolynomial ℕ M') I, (ψ F).coeff I ∈ M' := fun F I => by
    simp only [ψ, MvPolynomial.coeff_map]; exact (F.coeff I).2
  have hψC : ∀ c : M', ψ (MvPolynomial.C c) = MvPolynomial.C (c : P) := fun c => by
    simp [ψ]
  let x : MvPolynomial ℕ M' → ℝ := fun F => Φ (ψ F)
  have hC1 : Φ (MvPolynomial.C (-1 : P)) = 1 := by
    rw [h1 _ (neg_mem (one_mem _)), norm_neg, norm_one]
  have hx : IsMultiplicativeUltrametricSeminorm x := {
    mul := fun a b => by simp only [x, map_mul]; exact (h2 _ _ (hψc a) (hψc b)).1
    add := fun a b => by simp only [x, map_add]; exact (h2 _ _ (hψc a) (hψc b)).2
    one := by
      simp only [x, map_one]
      rw [← MvPolynomial.C_1, h1 _ (one_mem _), norm_one]
    zero := by
      simp only [x, map_zero]
      rw [← MvPolynomial.C_0, h1 _ (zero_mem _), norm_zero]
    nonneg := fun a => h3 _
    neg := fun a => by
      simp only [x, map_neg]
      rw [neg_eq_neg_one_mul, ← MvPolynomial.C_1, ← map_neg,
        (h2 _ _ (coeff_C_mem M' (neg_mem (one_mem _))) (hψc a)).1, hC1, one_mul] }
  haveI := instIsPrimeKerIdeal x hx
  letI : NormedField (FractionRing (MvPolynomial ℕ M' ⧸ kerIdeal x hx)) := instNormedFieldFractionField hx
  haveI : IsUltrametricDist (FractionRing (MvPolynomial ℕ M' ⧸ kerIdeal x hx)) := instIsUltrametricDistFractionField hx
  let j : M' →+* FractionRing (MvPolynomial ℕ M' ⧸ kerIdeal x hx) := (toResidueField hx).comp MvPolynomial.C
  have hj : ∀ c : M', ‖j c‖ = ‖c‖ := fun c => by
    simp only [j, RingHom.comp_apply, norm_toResidueField, x, hψC]
    exact h1 _ c.2
  have hcard : #(FractionRing (MvPolynomial ℕ M' ⧸ kerIdeal x hx)) < #(Desingularization.NonarchimedeanAnalysis.NormResidueField P) :=
    lt_of_le_of_lt (mk_fractionRing_le_max_alephZero (D := MvPolynomial ℕ M' ⧸ kerIdeal x hx))
      (max_lt (lt_of_le_of_lt (mk_quotient_le _)
        (lt_of_le_of_lt mk_mvPolynomial_nat_le_max_alephZero (max_lt hM' h0))) h0)
  obtain ⟨ι, hι, hιj⟩ := hE P ⟨hBig.ac, hBig.sph, hBig.onto⟩ M'
    (FractionRing (MvPolynomial ℕ M' ⧸ kerIdeal x hx)) (algebraMap M' P) j (fun _ => rfl) hj h0 hcard
  refine ⟨fun n => ι (toResidueField hx (MvPolynomial.X n)), fun F hF => ?_⟩
  have hcomp : ι.comp (toResidueField hx) =
      (MvPolynomial.eval fun n => ι (toResidueField hx (MvPolynomial.X n))).comp ψ := by
    refine MvPolynomial.ringHom_ext (fun c => ?_) (fun n => ?_)
    · have := hιj c
      simp only [j, RingHom.comp_apply] at this
      simp [this, ψ]
    · simp [ψ]
  obtain ⟨F', rfl⟩ : F ∈ Set.range ψ := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨I, -, rfl⟩ := (MvPolynomial.mem_coeffs_iff).1 hc
    exact ⟨⟨_, hF I⟩, rfl⟩
  have := congrArg (fun f => f F') hcomp
  simp only [RingHom.comp_apply] at this
  rw [← this, hι, norm_toResidueField]

end
end Desingularization.LogResolution.AlgClosedValuedFields.IsometryFixing

end MultiplicativeNormRealization

section LargeResidueFieldIsometry

open Cardinal Filter Topology
universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.IsometryFixing
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.TaylorExpansion

section
variable {k P : Type u} [Field k] [NormedField P] [IsUltrametricDist P] [Algebra k P]

theorem exists_isIsometryFixing_tendsto_of_hasLargeResidueField (hE : Desingularization.LogResolution.FiberSystems.SmallExtensionEmbeds.{u}) (hX : Desingularization.LogResolution.FiberSystems.IsometryExtends.{u}) (hBig : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P)
    (M : IntermediateField k P) (A : Set P) (hMA : (M : Set P) ⊆ A) (hSA : HasLargeResidueField A) (a : ℕ → P)
    (ha : ∀ j, a j ∈ IntermediateField.adjoin k A) (U : Ultrafilter ℕ) (H : ℕ → P ≃ₐ[k] P)
    (hH : ∀ n, IsIsometryFixing (M : Set P) (H n)) : ∃ h : P ≃ₐ[k] P, IsIsometryFixing (M : Set P) h ∧
      ∀ j, Tendsto (fun n => ‖H n (a j) - a j‖) (U : Filter ℕ) (𝓝 ‖h (a j) - a j‖) := by
  obtain ⟨h0, hA⟩ := hSA
  have hMle : Cardinal.mk M ≤ Cardinal.mk A := Cardinal.mk_le_mk_of_subset hMA
  have hkM : Cardinal.mk k ≤ Cardinal.mk M :=
    Cardinal.mk_le_of_injective (algebraMap k M).injective
  have hM : Cardinal.mk M < Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField P) := lt_of_le_of_lt hMle hA
  have hM' : Cardinal.mk (IntermediateField.adjoin k A) < Cardinal.mk (Desingularization.NonarchimedeanAnalysis.NormResidueField P) :=
    lt_of_le_of_lt (IntermediateField.cardinalMk_adjoin_le k A)
      (max_lt (max_lt (lt_of_le_of_lt (hkM.trans hMle) hA) hA) h0)
  have hHn : ∀ n x, ‖H n x‖ = ‖x‖ := fun n => (hH n).1
  choose Φ hΦ using exists_tendsto_norm_eval_ultrafilter U H hHn a
  have hMad : ∀ x ∈ M, x ∈ IntermediateField.adjoin k A := fun x hx =>
    IntermediateField.subset_adjoin k A (hMA hx)
  obtain ⟨y, hy⟩ := exists_norm_eval_eq_of_map_mul_of_map_add_le hE hBig (IntermediateField.adjoin k A) h0 hM' Φ
    (fun x _ => tendsto_nhds_unique (hΦ _) (by simpa using tendsto_const_nhds))
    (fun F G _ _ => ⟨tendsto_nhds_unique (hΦ (F * G)) (by simpa [map_mul, norm_mul] using (hΦ F).mul (hΦ G)),
      le_of_tendsto_of_tendsto' (hΦ (F + G)) ((hΦ F).max (hΦ G)) fun n => by
        simpa [map_add] using IsUltrametricDist.norm_add_le_max _ _⟩)
    (fun F => ge_of_tendsto' (hΦ F) fun n => norm_nonneg _)
  obtain ⟨h, hhM, hha⟩ := exists_isIsometryFixing_of_norm_eval_eq hX hBig M a y h0 hM (fun F hF => by
    rw [hy F (fun I => hMad _ (hF I))]
    refine tendsto_nhds_unique (hΦ F) ?_
    have : (fun n => ‖MvPolynomial.eval (fun j => H n (a j)) F‖) = fun _ => ‖MvPolynomial.eval a F‖ := by
      funext n; rw [eval_map_algEquiv_of_map_coeff_eq (H n) a F (fun I => (hH n).2 _ (hF I)), hHn]
    rw [this]; exact tendsto_const_nhds)
  refine ⟨h, hhM, fun j => ?_⟩
  have hF : ∀ I, (MvPolynomial.X j - MvPolynomial.C (a j) : MvPolynomial ℕ P).coeff I ∈
      IntermediateField.adjoin k A := by
    intro I
    classical
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_X', MvPolynomial.coeff_C]
    refine sub_mem ?_ ?_ <;> split_ifs
    exacts [one_mem _, zero_mem _, ha j, zero_mem _]
  have e1 := hy _ hF
  simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C] at e1
  rw [hha j, e1]
  have e2 := hΦ (MvPolynomial.X j - MvPolynomial.C (a j))
  simp only [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C] at e2
  exact e2

end
end Desingularization.LogResolution.AlgClosedValuedFields.IsometryFixing

end LargeResidueFieldIsometry

end LargeResidueFieldIsometry

section PBasisNonvanishing

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields

theorem ne_zero_of_isPBasis {K : Type u} [Field K] {n : ℕ} {τ : Fin n → K} (hτ : IsPBasis τ) (hq : 1 < ringExpChar K)
    (i : Fin n) : τ i ≠ 0 := by
  classical
  intro h0
  obtain ⟨a, -, hu⟩ := hτ 0
  let e : Fin n → Fin (ringExpChar K) := fun j => if j = i then ⟨1, hq⟩ else ⟨0, by omega⟩
  have hpos : ringExpChar K ≠ 0 := by omega
  have he : (∏ j, τ j ^ ((e j : Fin (ringExpChar K)) : ℕ)) = 0 := by
    rw [Finset.prod_eq_zero (Finset.mem_univ i)]
    simp [e, h0]
  have h1 : (0 : K) = ∑ I, (∏ j, τ j ^ (I j : ℕ)) * (fun I => if I = e then (1 : K) else 0) I ^ ringExpChar K := by
    rw [Finset.sum_eq_single e]
    · simp [he]
    · intro b _ hb
      simp [hb, zero_pow hpos]
    · intro h
      exact absurd (Finset.mem_univ e) h
  have h2 : (0 : K) = ∑ I : Fin n → Fin (ringExpChar K), (∏ j, τ j ^ (I j : ℕ)) *
      (fun _ => (0 : K)) I ^ ringExpChar K := by
    simp [zero_pow hpos]
  have := congrFun ((hu _ h1).trans (hu _ h2).symm) e
  simp at this

end Desingularization.LogResolution.AlgClosedValuedFields

end PBasisNonvanishing

open Filter Topology
open scoped NNReal

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields

open Desingularization.LogResolution.AlgClosedValuedFields.TaylorExpansion in
theorem uniformStabilityOfCardinality_of_taylorMapBound {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hExistsAlmostOrthogonalPBasis : ExistsOrthoPBasisOfThick k p) (hTay : TaylorMapBound k p) (hE : Desingularization.LogResolution.FiberSystems.SmallExtensionEmbeds.{u}) (hX : Desingularization.LogResolution.FiberSystems.IsometryExtends.{u}) : UniformStabilityOfCardinality k := by
  intro K _ _ v hValuedFunctionField hThick P _ _ _ hBig η φ Λ M hη hArc hηM hBigO hStab
  by_contra hcon
  push Not at hcon
  choose H hHM hHns using fun n : ℕ => hcon (1 - 1 / ((n : ℝ) + 1)) (by
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith)
  have hc_r : ∀ r : ℕ, (1 : ℝ≥0) < 1 + 1 / ((r : ℝ≥0) + 1) := fun r => by
    have : (0 : ℝ≥0) < 1 / ((r : ℝ≥0) + 1) := by positivity
    exact lt_add_of_pos_right 1 this
  choose N τ hτO hτS using fun r : ℕ => hExistsAlmostOrthogonalPBasis K v hValuedFunctionField.2.1 hThick _ (hc_r r)
  choose T hTc hT hTb using fun r : ℕ => hTay K (N r) (τ r) (hτS r)
  let cf : K × ℕ → P := fun x => PowerSeries.coeff x.2 (φ x.1)
  let a : ℕ → P := fun j =>
    if hi : (Nat.unpair (Nat.unpair j).2).1 < N (Nat.unpair j).1 then
      cf (τ (Nat.unpair j).1 ⟨_, hi⟩, (Nat.unpair (Nat.unpair j).2).2) else 0
  have ha_idx : ∀ r (i : Fin (N r)) m,
      a (Nat.pair r (Nat.pair i m)) = PowerSeries.coeff m (φ (τ r i)) := by
    intro r i m
    have key : ∀ r' (hr : r' = r) (hi : (i : ℕ) < N r'), τ r' ⟨i, hi⟩ = τ r i := by
      rintro _ rfl hi; rfl
    simp [a, cf, Nat.unpair_pair, i.2]
    rw [key _ (by simp)]
  set A : Set P := (M : Set P) ∪ Set.range cf
  have ha : ∀ j, a j ∈ IntermediateField.adjoin k A := by
    intro j
    simp only [a]
    split_ifs
    · exact IntermediateField.subset_adjoin k A (Or.inr ⟨_, rfl⟩)
    · exact zero_mem _
  let U : Ultrafilter ℕ := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨h, hhM, hlim⟩ := IsometryFixing.exists_isIsometryFixing_tendsto_of_hasLargeResidueField hE hX hBig M A Set.subset_union_left hBigO a ha U H hHM
  obtain ⟨c0, hc0, hst⟩ := hStab h hhM
  set c' : ℝ := (max c0 0 + 1) / 2 with hc'def
  have hc'pos : 0 < c' := by have := le_max_right c0 0; rw [hc'def]; linarith
  have hc0c' : c0 < c' := by have := le_max_left c0 0; have := max_lt hc0 zero_lt_one; rw [hc'def]; linarith
  have hc'1 : c' < 1 := by have := max_lt hc0 zero_lt_one; rw [hc'def]; linarith
  obtain ⟨r, hr⟩ := exists_nat_gt (3 / (1 - c'))
  set ε : ℝ := 1 / ((r : ℝ) + 1) with hεdef
  have hεpos : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := by
    rw [hεdef, div_le_one (by positivity)]; linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  have hε3 : 3 * ε < 1 - c' := by
    have h1 : 3 / (1 - c') < (r : ℝ) + 1 := by linarith
    rw [div_lt_iff₀ (by linarith)] at h1
    have h2 : ε * ((r : ℝ) + 1) = 1 := by rw [hεdef]; field_simp
    nlinarith
  set c1 : ℝ := 1 + ε with hc1def
  have hq : c1 ^ 2 * c' < 1 := by
    have : c1 ^ 2 ≤ 1 + 3 * ε := by rw [hc1def]; nlinarith
    nlinarith
  obtain ⟨n1, hn1⟩ := exists_nat_gt (1 / (1 - c1 ^ 2 * c'))
  have hτne : ∀ i, 0 < ‖η (τ r i)‖ := fun i => by
    rw [norm_pos_iff]
    intro h0
    have hK : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
    exact ne_zero_of_isPBasis (hτS r) (by rw [ringExpChar.eq K p]; exact (Fact.out : p.Prime).one_lt) i
      (η.toRingHom.injective (by simpa using h0))
  obtain ⟨m0, hm0⟩ := eventually_atTop.1 (eventually_all.2 fun i =>
    (hArc.conv (τ r i)).eventually (gt_mem_nhds (mul_pos hc'pos (hτne i))))
  have hU1 : ∀ᶠ n in (U : Filter ℕ), ∀ i : Fin (N r), ∀ m : Fin m0,
      ‖H n (a (Nat.pair r (Nat.pair i m))) - a (Nat.pair r (Nat.pair i m))‖ <
        c' * ‖η (τ r i)‖ / Λ ^ (m : ℕ) := by
    refine eventually_all.2 fun i => eventually_all.2 fun m => ?_
    refine (hlim _).eventually_lt_const ?_
    rw [lt_div_iff₀ (pow_pos hArc.pos _), ha_idx]
    exact lt_of_le_of_lt (hst (τ r i) m) (mul_lt_mul_of_pos_right hc0c' (hτne i))
  have hU2 : ∀ᶠ n in (U : Filter ℕ), n1 ≤ n := Ultrafilter.of_le _ (eventually_ge_atTop n1)
  obtain ⟨n, hn, hnn⟩ := (hU1.and hU2).exists
  have hG : ∀ x m, ‖PowerSeries.coeff m (φ x)‖ * Λ ^ m ≤ ‖η x‖ := by
    intro x m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [hArc.const]
    by_cases hx : x = 0
    · simp [hx]
    · exact (hArc.coeff_mul_pow_degree_lt x hx m hm).le
  have hTay' : ∀ g (I : Fin (N r) →₀ ℕ), ‖η (MvPowerSeries.coeff I (T r g))‖ * ∏ i, ‖η (τ r i)‖ ^ I i ≤
      c1 ^ (2 * I.degree) * ‖η g‖ := by
    intro g I
    have := NNReal.coe_le_coe.2 (hTb r v _ (hc_r r).le (hτO r) g I)
    push_cast at this
    simpa [hη, hc1def, hεdef] using this
  have hd : ∀ i m, ‖H n (PowerSeries.coeff m (φ (τ r i))) - PowerSeries.coeff m (φ (τ r i))‖ * Λ ^ m ≤
      c' * ‖η (τ r i)‖ := by
    intro i m
    by_cases hm : m < m0
    · have := hn i ⟨m, hm⟩
      rw [ha_idx, lt_div_iff₀ (pow_pos hArc.pos _)] at this
      exact this.le
    · push Not at hm
      have h1 := hm0 m hm i
      have h2 : ‖H n (PowerSeries.coeff m (φ (τ r i))) - PowerSeries.coeff m (φ (τ r i))‖ ≤
          ‖PowerSeries.coeff m (φ (τ r i))‖ := by
        have h3 := IsUltrametricDist.norm_add_le_max (H n (PowerSeries.coeff m (φ (τ r i))))
          (-PowerSeries.coeff m (φ (τ r i)))
        rw [← sub_eq_add_neg, norm_neg, (hHM n).1, max_self] at h3
        exact h3
      exact (mul_le_mul_of_nonneg_right h2 (pow_pos hArc.pos m).le).trans h1.le
  have hS := isStabilizedWithin_of_isPBasis (p := p) η φ Λ hArc.pos hArc.const hG (T r) (τ r) (hτS r) (hTc r) (hT r) c1 c'
    hc'pos.le (by positivity) hq.le hTay' (H n) (fun g => (hHM n).2 _ (hηM g)) hd
  apply hHns n
  intro g m
  refine (hS g m).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have h1 : 1 / (1 - c1 ^ 2 * c') < (n : ℝ) + 1 := by
    have : (n1 : ℝ) ≤ n := by exact_mod_cast hnn
    linarith
  rw [div_lt_iff₀ (by linarith)] at h1
  have h2 : 1 / ((n : ℝ) + 1) < 1 - c1 ^ 2 * c' := by
    rw [div_lt_iff₀ (by positivity)]; linarith
  linarith

open Desingularization.LogResolution.AlgClosedValuedFields.FrobeniusPowerImage in
theorem polyActOfArcDatumCardinality_of_isometryExtends {k : Type u} [Field k] [Desingularization.PerfectBaseField k] {p : ℕ} [Fact p.Prime] [CharP k p]
    (hExistsAlmostOrthogonalPBasis : ExistsOrthoPBasisOfThick k p) (hTay : TaylorMapBound k p) (hArc : PolyActOfNearArc k) (hAx : AlmostInvariantNearPerfectClosure k p)
    (hE : Desingularization.LogResolution.FiberSystems.SmallExtensionEmbeds.{u}) (hX : Desingularization.LogResolution.FiberSystems.IsometryExtends.{u}) : PolyActOfArcDatumCardinality k p := by
  have hU := uniformStabilityOfCardinality_of_taylorMapBound hExistsAlmostOrthogonalPBasis hTay hE hX
  intro K _ _ v hV hT hPre
  obtain ⟨P, _, _, _, _, _, η, φ, Λ, F, N, a, hBig, hiso, hArcη, hNN, hG, hηF, hFN, hpw, hTranslateInvariant,
    hRows, hBO, hStab⟩ := hPre
  obtain ⟨c0, hc0, hunif⟩ :=
    hU K v hV hT P hBig η φ Λ F hiso hArcη (fun g => hηF ⟨g, rfl⟩) hBO hStab
  obtain ⟨c2, hc2, hrows⟩ := hRows
  refine hArc K v hV hT P hBig η φ Λ hiso hArcη ?_ hNN hG
  obtain ⟨c3, hc13, hc3⟩ := exists_between (max_lt hc0 hc2)
  obtain ⟨c4, hc34, hc4⟩ := exists_between hc3
  refine ⟨c4, hc4, fun g m hm => ?_⟩
  by_cases hg : g = 0
  · exact ⟨0, ⟨0, map_zero η⟩, by simp [hg]⟩
  have hΛ : 0 < Λ ^ m := pow_pos hArcη.pos m
  have hηg : 0 < ‖η g‖ := norm_pos_iff.2 ((map_ne_zero η).2 hg)
  set τ := PowerSeries.coeff m (φ g) with hτ
  set s := ‖η g‖ / Λ ^ m with hs
  have hs0 : 0 < s := div_pos hηg hΛ
  have hc0' : c0 < c3 := lt_of_le_of_lt (le_max_left _ _) hc13
  have hc2' : c2 < c3 := lt_of_le_of_lt (le_max_right _ _) hc13
  obtain ⟨α, e, hαF, hα⟩ := hAx P hBig F τ (c0 * s) (c3 * s)
    (mul_lt_mul_of_pos_right hc0' hs0) (fun h hh => by
      have := hunif h hh g m
      rw [hs, mul_div_assoc', le_div_iff₀ hΛ]
      exact this)
  obtain ⟨y, hy, hyτ⟩ := hrows g m hm
  have hyτ' : ‖τ - y‖ ≤ c3 * s := by
    rw [hs, mul_div_assoc', le_div_iff₀ hΛ]
    nlinarith
  have hαy : ‖α - y‖ ≤ c3 * s := by
    refine (norm_sub_le_max_norm_sub α τ y).trans (max_le ?_ hyτ')
    rw [norm_sub_rev]; exact hα
  obtain ⟨x, hx, hαx⟩ := tensorDistEq P η.fieldRange.toSubfield F.toSubfield N a
    (fun z hz => hηF hz) hFN hpw hTranslateInvariant α y e (c3 * s) (c4 * s) hαF hy hαy
    (mul_lt_mul_of_pos_right hc34 hs0)
  refine ⟨x, ?_, ?_⟩
  · obtain ⟨z, hz⟩ := (AlgHom.mem_fieldRange).1 hx
    exact ⟨z, hz⟩
  · have h1 : ‖τ - x‖ ≤ c4 * s :=
      (norm_sub_le_max_norm_sub τ α x).trans (max_le (hα.trans (by nlinarith)) hαx)
    rw [hs, mul_div_assoc', le_div_iff₀ hΛ] at h1
    exact h1

end Desingularization.LogResolution.AlgClosedValuedFields
