module

public import Desingularization.LogResolution.UniformizationStates.UncountableResidueTranscendence
public import Desingularization.LogResolution.UniformizationStates.ArcsOfLargeResidueField
public import Desingularization.LogResolution.UniformizationStates.FractionFieldAbsoluteValue
public import Desingularization.LogResolution.IsometricExtensions.FiberSystem
public import Mathlib.Algebra.MvPolynomial.Cardinal

@[expose] public section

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
    rw [injective_iff_map_eq_zero]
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
    rw [injective_iff_map_eq_zero]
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
  let h : P ≃ₐ[k] P := AlgEquiv.ofRingEquiv (f := g) (fun c => hM' _ (M.algebraMap_mem c))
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
