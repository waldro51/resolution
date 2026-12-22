module

public import Desingularization.LogResolution.IsometricExtensions.SubstitutionOrder
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Topology.Algebra.Module.FiniteDimension

@[expose] public section

section BoundedSeriesEmbedding

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.PartialDerivativeLeibniz

section
variable {p : ℕ} {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P] (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P)

lemma embedding_injective : Function.Injective G.ψ := by
  refine (injective_iff_map_eq_zero G.ψ).2 fun f hf => ?_
  have h1 := G.iso f
  rw [hf, norm_zero] at h1
  exact Subtype.ext (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_supNorm_eq_zero ((G.O_eq _).1 f.2) h1.symm)

lemma hasBoundedCoeffs_coe (f : G.O) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := (G.O_eq _).1 f.2

instance instIsDomainO : IsDomain G.O := Function.Injective.isDomain G.ψ (embedding_injective G)

theorem exists_ringHom_norm_eq_extends (s : G.O →+* G.O) (hs : ∀ f, Desingularization.NonarchimedeanAnalysis.supNorm (s f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)) :
    ∃ σ : G.E →+* G.E, (∀ x, ‖σ x‖ = ‖x‖) ∧ ∀ f, σ (G.ψ f) = G.ψ (s f) := by
  have hinj := embedding_injective G
  have hinjβ : Function.Injective (G.ψ.comp s) := by
    refine (injective_iff_map_eq_zero _).2 fun f hf => ?_
    have h1 := G.iso (s f)
    rw [show G.ψ (s f) = (G.ψ.comp s) f from rfl, hf, norm_zero, hs] at h1
    exact Subtype.ext (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.eq_zero_of_supNorm_eq_zero (hasBoundedCoeffs_coe G f) h1.symm)
  let R := G.O
  let α : FractionRing R →+* G.E := IsFractionRing.lift hinj
  let β : FractionRing R →+* G.E := IsFractionRing.lift hinjβ
  have hα : ∀ f, α (algebraMap R _ f) = G.ψ f := IsFractionRing.lift_algebraMap hinj
  have hβ : ∀ f, β (algebraMap R _ f) = G.ψ (s f) := IsFractionRing.lift_algebraMap hinjβ
  have hαβ : ∀ z, ‖β z‖ = ‖α z‖ := fun z => by
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := R) z
    rw [map_div₀, map_div₀, hα, hα, hβ, hβ, norm_div, norm_div, G.iso, G.iso, G.iso, G.iso, hs, hs]
  let e : FractionRing R ≃+* α.fieldRange :=
    RingEquiv.ofBijective α.rangeRestrictField α.rangeRestrictField_bijective
  let σ : α.fieldRange →+* G.E := β.comp e.symm.toRingHom
  have hσ : ∀ z, σ (e z) = β z := fun z => congrArg β (e.symm_apply_apply z)
  have hσn : ∀ x, ‖σ x‖ = ‖(x : G.E)‖ := fun x => by
    obtain ⟨z, rfl⟩ := e.surjective x
    rw [hσ, hαβ]
    rfl
  have hu : UniformContinuous σ := (AddMonoidHomClass.isometry_of_norm σ hσn).uniformContinuous
  have hi : IsUniformInducing α.fieldRange.subtype := isUniformEmbedding_subtype_val.isUniformInducing
  have hd : DenseRange α.fieldRange.subtype := by
    rw [Metric.denseRange_iff]
    intro x r hr
    obtain ⟨a, b, hab⟩ := G.dense x r hr
    refine ⟨e (algebraMap R _ a / algebraMap R _ b), ?_⟩
    have he : α.fieldRange.subtype (e (algebraMap R _ a / algebraMap R _ b)) = G.ψ a / G.ψ b := by
      show α (algebraMap R _ a / algebraMap R _ b) = _
      rw [map_div₀, hα, hα]
    rw [he, dist_eq_norm]
    exact hab
  let J : G.E →+* G.E := IsDenseInducing.extendRingHom hi hd hu
  have hJ : ∀ x : α.fieldRange, J x = σ x := fun x =>
    (hi.isDenseInducing hd).extend_eq hu.continuous x
  have hc : Continuous J := (uniformContinuous_uniformly_extend hi hd hu).continuous
  have h1 : ∀ f, J (G.ψ f) = G.ψ (s f) := fun f => by
    have := hJ (e (algebraMap R _ f))
    rw [hσ, hβ] at this
    rw [← this]
    congr 1
    show G.ψ f = α (algebraMap R _ f)
    rw [hα]
  refine ⟨J, fun x => ?_, h1⟩
  refine hd.induction_on (p := fun x => ‖J x‖ = ‖x‖) x
    (isClosed_eq hc.norm continuous_norm) fun y => ?_
  exact (congrArg norm (hJ y)).trans (hσn y)

end

section
variable {p : ℕ} [hp : Fact p.Prime] {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
  [CharP P p] (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P)

noncomputable def constantToField (c : P) : G.E := G.ψ (algebraMap P G.O c)

lemma charP_field : CharP G.E p :=
  charP_of_injective_ringHom (f := G.ψ.comp (algebraMap P G.O)) (RingHom.injective _) p

lemma norm_embedding_coordinate_le_one (m : Fin j) : ‖G.ψ (G.u m)‖ ≤ 1 :=
  (G.opb.2 (fun _ => 0) (fun _ => ⟨0, hp.out.pos⟩)).2 m

lemma constantCoeff_taylor (x : G.E) : constantCoeff (G.taylor x) = x := G.constantCoeff_taylor x

lemma taylor_constantToField [PerfectRing P p] (c : P) : G.taylor (constantToField G c) = C (constantToField G c) := by
  have := charP_field G
  have := charP_mvPowerSeries (j := j) (E := G.E) (p := p)
  ext J
  obtain ⟨N, hN⟩ : ∃ N, J.degree < p ^ N := ⟨J.degree, Nat.lt_pow_self hp.out.one_lt⟩
  set d : P := (iterateFrobeniusEquiv P p N).symm c
  have hd : c = d ^ p ^ N := by
    have := (iterateFrobeniusEquiv P p N).apply_symm_apply c
    rw [iterateFrobeniusEquiv_apply, iterateFrobenius_def] at this
    exact this.symm
  have hc : constantToField G c = constantToField G d ^ p ^ N := by simp only [constantToField, hd, map_pow]
  have hs : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.HasOrderAtLeast 1 (G.taylor (constantToField G d) - C (constantToField G d)) := by
    rw [hasOrderAtLeast_one_iff, map_sub, constantCoeff_taylor, constantCoeff_C, sub_self]
  have h2 : G.taylor (constantToField G c) = (G.taylor (constantToField G d) - C (constantToField G d)) ^ p ^ N + C (constantToField G c) := by
    rw [hc, map_pow, map_pow, ← add_pow_char_pow, sub_add_cancel]
  rw [h2, map_add, (hs.pow (p ^ N)) J (by omega), zero_add]

variable {G}

noncomputable def substRingHom {W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h0 : ∀ m, constantCoeff (W m) = 0)
    (hb : ∀ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g → Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst W g)) : G.O →+* G.O where
  toFun f := ⟨subst W (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P), (G.O_eq _).2 (hb _ (hasBoundedCoeffs_coe G f))⟩
  map_one' := Subtype.ext (by
    show subst W ((1 : G.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 1
    rw [OneMemClass.coe_one, ← coe_substAlgHom (hasSubst_of_constantCoeff_zero h0), map_one])
  map_mul' f g := Subtype.ext (by
    show subst W (((f * g : G.O)) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = subst W (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) * subst W (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    rw [MulMemClass.coe_mul, ← coe_substAlgHom (hasSubst_of_constantCoeff_zero h0), map_mul])
  map_zero' := Subtype.ext (by
    show subst W ((0 : G.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = 0
    rw [ZeroMemClass.coe_zero, ← coe_substAlgHom (hasSubst_of_constantCoeff_zero h0), map_zero])
  map_add' f g := Subtype.ext (by
    show subst W (((f + g : G.O)) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = subst W (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) + subst W (g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P)
    rw [AddMemClass.coe_add, ← coe_substAlgHom (hasSubst_of_constantCoeff_zero h0), map_add])

theorem exists_ringHom_norm_eq_of_subst {W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} (h0 : ∀ m, constantCoeff (W m) = 0)
    (hb : ∀ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g → Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst W g) ∧ Desingularization.NonarchimedeanAnalysis.supNorm (subst W g) = Desingularization.NonarchimedeanAnalysis.supNorm g) :
    ∃ σ : G.E →+* G.E, (∀ x, ‖σ x‖ = ‖x‖) ∧
      ∀ f f' : G.O, (f' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = subst W (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) → σ (G.ψ f) = G.ψ f' := by
  obtain ⟨σ, hσ, h1⟩ := exists_ringHom_norm_eq_extends G (substRingHom (G := G) h0 fun g hg => (hb g hg).1)
    fun f => (hb _ (hasBoundedCoeffs_coe G f)).2
  refine ⟨σ, hσ, fun f f' hf => ?_⟩
  rw [h1]; congr 1; exact Subtype.ext hf.symm

theorem taylor_map_eq_subst (σ : G.E →+* G.E) (x : G.E) :
    G.taylor (σ x) = subst (fun m => G.taylor (σ (G.ψ (G.u m))) - C (σ (G.ψ (G.u m))))
      (map σ (G.taylor x)) := by
  have := charP_field G
  set W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E := fun m => G.taylor (σ (G.ψ (G.u m))) - C (σ (G.ψ (G.u m)))
  have hW0 : ∀ m, constantCoeff (W m) = 0 := fun m => by
    simp only [W, map_sub, constantCoeff_taylor, constantCoeff_C, sub_self]
  have ha := hasSubst_of_constantCoeff_zero hW0
  let φ₂ : G.E →+* Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E :=
    (MvPowerSeries.substAlgHom ha : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E →ₐ[G.E] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j G.E).toRingHom.comp ((map σ).comp G.taylor)
  have hφ₂ : ∀ y, φ₂ y = subst W (map σ (G.taylor y)) := fun y => by
    show MvPowerSeries.substAlgHom ha _ = _; rw [coe_substAlgHom]; rfl
  have := ringHom_ext_of_isOrthonormalPBasis G.opb (G.taylor.comp σ) φ₂ (fun y => by
      rw [hφ₂, constantCoeff_subst_of_constantCoeff_eq_zero hW0]
      simp only [RingHom.comp_apply, constantCoeff_taylor, constantCoeff_map])
    (fun m => by
      rw [hφ₂, G.taylor_coordinate, map_add, map_C, map_X, ← coe_substAlgHom ha, map_add,
        coe_substAlgHom, subst_X ha, MvPowerSeries.subst_C]
      simp only [W, RingHom.comp_apply]; ring)
  rw [← hφ₂, ← this]; rfl

end

end Desingularization.LogResolution.FiberSystems.PartialDerivativeLeibniz

end BoundedSeriesEmbedding

section PowerApproximation

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.PartialDerivativeLeibniz

section
variable {p : ℕ} [hp : Fact p.Prime] {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
  {G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P}

lemma coe_algebraMap_boundedSubalgebra (a : P) : ((algebraMap P G.O a : G.O) : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = C a := by
  simp [Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C]

lemma norm_constantToField (a : P) : ‖constantToField G a‖ = ‖a‖ := by
  rw [constantToField, G.iso, coe_algebraMap_boundedSubalgebra]
  exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_C a

variable {W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P}

lemma apply_constantToField {σ : G.E →+* G.E}
    (hσ2 : ∀ f f' : G.O, (f' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = subst W (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) → σ (G.ψ f) = G.ψ f') (a : P) :
    σ (constantToField G a) = constantToField G a :=
  hσ2 _ _ (by rw [coe_algebraMap_boundedSubalgebra, MvPowerSeries.subst_C])

lemma exists_approx_pow_embedding_of_subst {σ : G.E →+* G.E}
    (hb : ∀ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g → Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst W g))
    (hσ2 : ∀ f f' : G.O, (f' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = subst W (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) → σ (G.ψ f) = G.ψ f')
    (hon : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) {q : ℕ} (hq : 0 < q) {c : ℝ}
    (hrad : ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f → ∃ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g ∧ Desingularization.NonarchimedeanAnalysis.supNorm (f ^ q - subst W g) ≤ c)
    (f : G.O) : ∃ s ∈ σ.fieldRange, ‖G.ψ f ^ q - s‖ ≤ c * ‖G.ψ f‖ ^ q := by
  by_cases hf : f = 0
  · refine ⟨0, zero_mem _, ?_⟩
    simp [hf, zero_pow hq.ne']
  have hfb := hasBoundedCoeffs_coe G f
  have hpos : 0 < Desingularization.NonarchimedeanAnalysis.supNorm (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.supNorm_pos hfb (fun h => hf (Subtype.ext h))
  obtain ⟨l, hl⟩ := hon _ hpos.le
  have hl0 : l ≠ 0 := fun h => by rw [h, norm_zero] at hl; exact hpos.ne' hl.symm
  set f1 : G.O := algebraMap P G.O l⁻¹ * f
  have hf1 : Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (f1 : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := fun I => by
    simp only [f1, MulMemClass.coe_mul, coe_algebraMap_boundedSubalgebra, coeff_C_mul, norm_mul, norm_inv, hl]
    rw [inv_mul_le_iff₀ hpos, mul_one]; exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.norm_coeff_le_supNorm hfb I
  obtain ⟨g, hgi, hgc⟩ := hrad _ hf1
  have hgb : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g := ⟨1, hgi⟩
  let gO : G.O := ⟨g, (G.O_eq _).2 hgb⟩
  let sO : G.O := ⟨subst W g, (G.O_eq _).2 (hb g hgb)⟩
  have hs : σ (G.ψ gO) = G.ψ sO := hσ2 _ _ rfl
  have hff : f = algebraMap P G.O l * f1 := by
    simp only [f1, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hl0, map_one, one_mul]
  refine ⟨σ (G.ψ gO * constantToField G l ^ q), ⟨_, rfl⟩, ?_⟩
  have hcst := apply_constantToField hσ2 l
  have : G.ψ f ^ q - σ (G.ψ gO * constantToField G l ^ q) = constantToField G l ^ q * G.ψ (f1 ^ q - sO) := by
    rw [map_mul, map_pow, hcst, hs, map_sub, map_pow, hff, map_mul]
    simp only [constantToField]; ring
  rw [this, norm_mul, norm_pow, norm_constantToField, G.iso, hl, G.iso, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  simpa [sO] using hgc

end

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E]

lemma norm_eq_of_norm_sub_lt {x y : E} (h : ‖x - y‖ < ‖x‖) : ‖y‖ = ‖x‖ := by
  have h1 : ‖y‖ ≤ max ‖x‖ ‖x - y‖ := by
    have := IsUltrametricDist.norm_add_le_max x (-(x - y))
    rwa [norm_neg, show x + -(x - y) = y by ring] at this
  have h2 : ‖x‖ ≤ max ‖y‖ ‖x - y‖ := by
    have := IsUltrametricDist.norm_add_le_max y (x - y); simpa using this
  rcases le_total ‖y‖ ‖x - y‖ with h3 | h3
  · rw [max_eq_right h3] at h2; linarith
  · rw [max_eq_left h3] at h2; rw [max_eq_left h.le] at h1; linarith

variable {K : Subfield E} {q : ℕ} {c : ℝ}

lemma exists_approx_pow_div (hq : 0 < q) (hc0 : 0 ≤ c) (hc : c < 1) {A B : E} (hB : B ≠ 0)
    (hA : ∃ s ∈ K, ‖A ^ q - s‖ ≤ c * ‖A‖ ^ q) (hB' : ∃ s ∈ K, ‖B ^ q - s‖ ≤ c * ‖B‖ ^ q) :
    ∃ s ∈ K, ‖(A / B) ^ q - s‖ ≤ c * ‖A / B‖ ^ q := by
  obtain ⟨sA, hsA, hA⟩ := hA
  obtain ⟨sB, hsB, hB'⟩ := hB'
  have hBq : 0 < ‖B‖ ^ q := pow_pos (norm_pos_iff.2 hB) q
  have hsBn : ‖sB‖ = ‖B‖ ^ q := by
    rw [← norm_pow]; refine norm_eq_of_norm_sub_lt ?_
    rw [norm_pow]; exact lt_of_le_of_lt hB' (by nlinarith)
  have hsB0 : sB ≠ 0 := fun h => by rw [h, norm_zero] at hsBn; linarith
  refine ⟨sA / sB, div_mem hsA hsB, ?_⟩
  have : (A / B) ^ q - sA / sB = (A ^ q * (sB - B ^ q) + B ^ q * (A ^ q - sA)) / (B ^ q * sB) := by
    rw [div_pow, div_sub_div _ _ (pow_ne_zero q hB) hsB0]; congr 1; ring
  rw [this, norm_div, norm_mul, hsBn, norm_pow B, norm_div, div_pow]
  rw [div_le_iff₀ (by positivity)]
  calc ‖A ^ q * (sB - B ^ q) + B ^ q * (A ^ q - sA)‖
      ≤ max ‖A ^ q * (sB - B ^ q)‖ ‖B ^ q * (A ^ q - sA)‖ := IsUltrametricDist.norm_add_le_max _ _
    _ ≤ c * ‖A‖ ^ q * ‖B‖ ^ q := by
        refine max_le ?_ ?_
        · rw [norm_mul, norm_pow, norm_sub_rev]
          calc ‖A‖ ^ q * ‖B ^ q - sB‖ ≤ ‖A‖ ^ q * (c * ‖B‖ ^ q) :=
                mul_le_mul_of_nonneg_left hB' (by positivity)
            _ = c * ‖A‖ ^ q * ‖B‖ ^ q := by ring
        · rw [norm_mul, norm_pow]
          calc ‖B‖ ^ q * ‖A ^ q - sA‖ ≤ ‖B‖ ^ q * (c * ‖A‖ ^ q) :=
                mul_le_mul_of_nonneg_left hA (by positivity)
            _ = c * ‖A‖ ^ q * ‖B‖ ^ q := by ring
    _ = c * (‖A‖ ^ q / ‖B‖ ^ q) * (‖B‖ ^ q * ‖B‖ ^ q) := by field_simp

lemma exists_approx_pow_mul_char {p : ℕ} [Fact p.Prime] [CharP E p] (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (h : ∀ z : E, ∃ s ∈ K, ‖z ^ q - s‖ ≤ c * ‖z‖ ^ q) (z : E) :
    ∃ s ∈ K, ‖z ^ (q * p) - s‖ ≤ c * ‖z‖ ^ (q * p) := by
  obtain ⟨s, hs, h1⟩ := h z
  refine ⟨s ^ p, pow_mem hs p, ?_⟩
  rw [pow_mul, ← sub_pow_char, norm_pow, pow_mul]
  calc ‖z ^ q - s‖ ^ p ≤ (c * ‖z‖ ^ q) ^ p := pow_le_pow_left₀ (norm_nonneg _) h1 p
    _ = c ^ p * (‖z‖ ^ q) ^ p := mul_pow _ _ _
    _ ≤ c * (‖z‖ ^ q) ^ p := mul_le_mul_of_nonneg_right
        (pow_le_of_le_one hc0 hc1 (Fact.out : p.Prime).ne_zero) (by positivity)

end

section
variable {p : ℕ} [hp : Fact p.Prime] {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
  [CharP P p] {G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P}

lemma exists_approx_pow_of_forall_boundedSubalgebra {K : Subfield G.E} (N : ℕ) {c : ℝ} (hc1 : c < 1) (hc2 : 1 / 2 ≤ c)
    (h : ∀ f : G.O, ∃ s ∈ K, ‖G.ψ f ^ p ^ N - s‖ ≤ c * ‖G.ψ f‖ ^ p ^ N) (z : G.E) :
    ∃ s ∈ K, ‖z ^ p ^ N - s‖ ≤ c * ‖z‖ ^ p ^ N := by
  have := charP_field G
  have hq : 0 < p ^ N := pow_pos hp.out.pos N
  by_cases hz : z = 0
  · exact ⟨0, zero_mem _, by simp [hz, zero_pow hq.ne']⟩
  have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz
  obtain ⟨a, b, hab⟩ := G.dense z (‖z‖ / 2) (by positivity)
  set w := G.ψ a / G.ψ b
  have hw : ‖w‖ = ‖z‖ := norm_eq_of_norm_sub_lt (lt_of_lt_of_le hab (by linarith))
  have hb : G.ψ b ≠ 0 := fun h0 => by
    rw [show w = 0 by simp [w, h0], norm_zero] at hw; linarith
  obtain ⟨s, hs, h1⟩ := exists_approx_pow_div hq (by linarith) hc1 hb (h a) (h b)
  refine ⟨s, hs, ?_⟩
  have h2 : ‖z ^ p ^ N - w ^ p ^ N‖ ≤ c * ‖z‖ ^ p ^ N := by
    rw [← sub_pow_char_pow, norm_pow]
    calc ‖z - w‖ ^ p ^ N ≤ (‖z‖ / 2) ^ p ^ N := pow_le_pow_left₀ (norm_nonneg _) hab.le _
      _ = (1 / 2) ^ p ^ N * ‖z‖ ^ p ^ N := by rw [div_pow, one_div_pow]; ring
      _ ≤ c * ‖z‖ ^ p ^ N := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact le_trans (pow_le_of_le_one (by norm_num) (by norm_num) hq.ne') hc2
  rw [hw] at h1
  calc ‖z ^ p ^ N - s‖ = ‖(z ^ p ^ N - w ^ p ^ N) + (w ^ p ^ N - s)‖ := by ring_nf
    _ ≤ max _ _ := IsUltrametricDist.norm_add_le_max _ _
    _ ≤ c * ‖z‖ ^ p ^ N := max_le h2 h1

theorem eq_top_of_exists_approx_pow {K F : Subfield G.E} (hKF : K ≤ F) (hu : ∀ m, G.ψ (G.u m) ∈ F)
    (hF : IsClosed (F : Set G.E)) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (e : ℕ)
    (hrad : ∀ z : G.E, ∃ s ∈ K, ‖z ^ p ^ (e + 1) - s‖ ≤ c * ‖z‖ ^ p ^ (e + 1)) : F = ⊤ := by
  have := charP_field G
  have happ : ∀ x, ∃ y ∈ F, ‖x - y‖ ≤ c * ‖x‖ := by
    intro x
    have hON := TaylorLevelComponents.isPowOrthonormalBasis_boxBasis_pow_succ (p := p) G.opb e
    obtain ⟨a, ha⟩ := hON.span x
    choose s hsK hs using fun I => hrad (a I)
    have hbas : ∀ I, TaylorLevelComponents.boxBasis (fun m => G.ψ (G.u m)) (p ^ (e + 1)) I ∈ F := fun I => by
      unfold TaylorLevelComponents.boxBasis TaylorLevelComponents.monomial
      exact prod_mem fun m _ => pow_mem (hu m) _
    refine ⟨∑ I, TaylorLevelComponents.boxBasis (fun m => G.ψ (G.u m)) (p ^ (e + 1)) I * s I,
      sum_mem fun I _ => mul_mem (hbas I) (hKF (hsK I)), ?_⟩
    have hx : x - ∑ I, TaylorLevelComponents.boxBasis (fun m => G.ψ (G.u m)) (p ^ (e + 1)) I * s I =
        ∑ I, TaylorLevelComponents.boxBasis (fun m => G.ψ (G.u m)) (p ^ (e + 1)) I * (a I ^ p ^ (e + 1) - s I) := by
      conv_lhs => rw [ha]
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun I _ => by ring
    rw [hx]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun I _ => ?_
    rw [norm_mul]
    have ho := hON.orth a I
    rw [← ha] at ho
    calc _ ≤ 1 * (c * ‖a I‖ ^ p ^ (e + 1)) :=
          mul_le_mul (hON.le1 I) (hs I) (norm_nonneg _) zero_le_one
      _ ≤ c * ‖x‖ := by rw [one_mul]; exact mul_le_mul_of_nonneg_left ho hc0.le
  ext x
  simp only [Subfield.mem_top, iff_true]
  by_contra hx
  have hne : (F : Set G.E).Nonempty := ⟨0, F.zero_mem⟩
  have hd := (hF.notMem_iff_infDist_pos hne).1 hx
  have hlt : Metric.infDist x F < Metric.infDist x F / c := by
    rw [lt_div_iff₀ hc0]; nlinarith
  obtain ⟨y, hyF, hy⟩ := (Metric.infDist_lt_iff hne).1 hlt
  obtain ⟨y', hy'F, hy'⟩ := happ (x - y)
  have h1 : Metric.infDist x F ≤ dist x (y + y') :=
    Metric.infDist_le_dist_of_mem (add_mem hyF hy'F)
  rw [dist_eq_norm, show x - (y + y') = x - y - y' by ring] at h1
  rw [dist_eq_norm] at hy
  have : c * ‖x - y‖ < Metric.infDist x F := by
    calc c * ‖x - y‖ < c * (Metric.infDist x F / c) := mul_lt_mul_of_pos_left hy hc0
      _ = Metric.infDist x F := by field_simp
  linarith

end

end Desingularization.LogResolution.FiberSystems.PartialDerivativeLeibniz

end PowerApproximation

section PartialDerivation

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.PartialDerivativeLeibniz

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] {p : ℕ} [hp : Fact p.Prime] [CharP E p]

lemma norm_natCast_eq_one {i : ℕ} (h0 : 0 < i) (hi : i < p) : ‖(i : E)‖ = 1 := by
  have hcop : Nat.Coprime i p :=
    (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp.out).2 fun h => by
      exact absurd (Nat.le_of_dvd h0 h) (by omega)))
  have hb := Nat.gcd_eq_gcd_ab i p
  rw [hcop] at hb
  have h1 : ((i.gcdA p : ℤ) : E) * (i : E) = 1 := by
    have := congrArg (fun z : ℤ => (z : E)) hb
    simp only [Nat.cast_one, Int.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      CharP.cast_eq_zero] at this
    linear_combination -this
  have ha := IsUltrametricDist.norm_intCast_le_one E (i.gcdA p)
  have hn := IsUltrametricDist.norm_natCast_le_one E i
  have := congrArg norm h1
  rw [norm_mul, norm_one] at this
  by_contra hne
  have hlt : ‖(i : E)‖ < 1 := lt_of_le_of_ne hn hne
  nlinarith [norm_nonneg ((i.gcdA p : ℤ) : E), norm_nonneg (i : E)]

variable {K : Subfield E} {δ : E →+ E} {u : E} {r : ℝ}

lemma apply_pow_succ_of_leibniz (hδm : ∀ x y, δ (x * y) = x * δ y + y * δ x) (hu : δ u = 1) (i : ℕ) :
    δ (u ^ (i + 1)) = ((i + 1 : ℕ) : E) * u ^ i := by
  induction i with
  | zero => simp [hu]
  | succ i ih => rw [pow_succ, hδm, ih, hu]; push_cast; ring

lemma apply_one_eq_zero_of_leibniz (hδm : ∀ x y, δ (x * y) = x * δ y + y * δ x) : δ 1 = 0 := by
  have := hδm 1 1; simp at this; exact this

theorem coeff_eq_zero_of_sum_mul_pow_eq_zero_of_leibniz (hδm : ∀ x y, δ (x * y) = x * δ y + y * δ x) (hu : δ u = 1)
    (hK : ∀ s ∈ K, δ s ∈ K) (hr : ∀ s ∈ K, ‖δ s‖ ≤ r * ‖s‖) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hu1 : ‖u‖ ≤ 1) : ∀ n, n ≤ p → ∀ d : ℕ → E, (∀ i, d i ∈ K) →
      ∑ i ∈ Finset.range n, d i * u ^ i = 0 → ∀ i < n, d i = 0 := by
  intro n
  induction n with
  | zero => intro _ _ _ _ i hi; omega
  | succ n ih =>
    intro hn d hd hsum
    suffices hdn : d n = 0 by
      rw [Finset.sum_range_succ, hdn, zero_mul, add_zero] at hsum
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
      · exact ih (by omega) d hd hsum i h
      · rw [h]; exact hdn
    by_contra hdn
    set e : ℕ → E := fun i => d i / d n
    have he : ∀ i, e i ∈ K := fun i => div_mem (hd i) (hd n)
    have hen : e n = 1 := div_self hdn
    have hsum' : ∑ i ∈ Finset.range (n + 1), e i * u ^ i = 0 := by
      have : ∑ i ∈ Finset.range (n + 1), e i * u ^ i =
          (∑ i ∈ Finset.range (n + 1), d i * u ^ i) / d n := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by simp only [e]; ring
      rw [this, hsum, zero_div]
    have hder : ∑ i ∈ Finset.range n, (δ (e i) + ((i + 1 : ℕ) : E) * e (i + 1)) * u ^ i = 0 := by
      have h1 := congrArg δ hsum'
      rw [map_sum, map_zero] at h1
      have h2 : ∀ i, δ (e i * u ^ i) = δ (e i) * u ^ i + e i * δ (u ^ i) := fun i => by
        rw [hδm]; ring
      simp only [h2, Finset.sum_add_distrib] at h1
      rw [Finset.sum_range_succ, hen, apply_one_eq_zero_of_leibniz hδm, zero_mul, add_zero,
        Finset.sum_range_succ' (fun i => e i * δ (u ^ i)), pow_zero, apply_one_eq_zero_of_leibniz hδm, mul_zero,
        add_zero] at h1
      simp only [apply_pow_succ_of_leibniz hδm hu] at h1
      rw [← h1, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hcoef := ih (by omega) (fun i => δ (e i) + ((i + 1 : ℕ) : E) * e (i + 1))
      (fun i => add_mem (hK _ (he i)) (mul_mem (natCast_mem K _) (he _))) hder
    have hchain : ∀ i ≤ n, ‖e i‖ ≤ r ^ i * ‖e 0‖ := by
      intro i
      induction i with
      | zero => intro _; simp
      | succ i ihi =>
        intro hi
        have h1 := hcoef i (by omega)
        have h2 : ((i + 1 : ℕ) : E) * e (i + 1) = - δ (e i) := by linear_combination h1
        have h3 : ‖e (i + 1)‖ = ‖δ (e i)‖ := by
          have := congrArg norm h2
          rwa [norm_mul, norm_natCast_eq_one (by omega) (by omega), one_mul, norm_neg] at this
        rw [h3, pow_succ]
        calc ‖δ (e i)‖ ≤ r * ‖e i‖ := hr _ (he i)
          _ ≤ r * (r ^ i * ‖e 0‖) := mul_le_mul_of_nonneg_left (ihi (by omega)) hr0
          _ = r ^ i * r * ‖e 0‖ := by ring
    have h0eq : e 0 = -∑ i ∈ Finset.range n, e (i + 1) * u ^ (i + 1) := by
      rw [Finset.sum_range_succ'] at hsum'
      simp only [pow_zero, mul_one] at hsum'
      linear_combination hsum'
    have hle : ‖e 0‖ ≤ r * ‖e 0‖ := by
      conv_lhs => rw [h0eq, norm_neg]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [norm_mul, norm_pow]
      calc ‖e (i + 1)‖ * ‖u‖ ^ (i + 1) ≤ r ^ (i + 1) * ‖e 0‖ * 1 :=
            mul_le_mul (hchain _ (by omega)) (pow_le_one₀ (norm_nonneg _) hu1) (by positivity)
              (by positivity)
        _ ≤ r * ‖e 0‖ := by
            rw [mul_one]
            exact mul_le_mul_of_nonneg_right (by
              calc r ^ (i + 1) ≤ r ^ 1 := pow_le_pow_of_le_one hr0 hr1.le (by omega)
                _ = r := pow_one r) (norm_nonneg _)
    have he0 : e 0 = 0 := by
      have : ‖e 0‖ = 0 := by nlinarith [norm_nonneg (e 0)]
      exact norm_eq_zero.1 this
    have := hchain n le_rfl
    rw [hen, he0, norm_zero, mul_zero, norm_one] at this
    linarith

end

section
variable {p : ℕ} [hp : Fact p.Prime] {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
  [CharP P p] {G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P}

lemma coeff_single_one_mul {R : Type u} [CommRing R] (a : Fin j) (f g : MvPowerSeries (Fin j) R) :
    coeff (Finsupp.single a 1) (f * g) =
      constantCoeff f * coeff (Finsupp.single a 1) g + coeff (Finsupp.single a 1) f * constantCoeff g := by
  classical
  rw [coeff_mul, Finsupp.antidiagonal_single]
  simp [Finset.Nat.antidiagonal_succ, coeff_zero_eq_constantCoeff_apply]

variable (G) in
noncomputable def partialDeriv (a : Fin j) : G.E →+ G.E where
  toFun x := coeff (Finsupp.single a 1) (G.taylor x)
  map_zero' := by simp
  map_add' x y := by simp

lemma partialDeriv_apply (a : Fin j) (x : G.E) : partialDeriv G a x = coeff (Finsupp.single a 1) (G.taylor x) := rfl

lemma partialDeriv_mul (a : Fin j) (x y : G.E) : partialDeriv G a (x * y) = x * partialDeriv G a y + y * partialDeriv G a x := by
  simp only [partialDeriv_apply, map_mul, coeff_single_one_mul, constantCoeff_taylor]; ring

lemma partialDeriv_embedding_coordinate (a : Fin j) : partialDeriv G a (G.ψ (G.u a)) = 1 := by
  rw [partialDeriv_apply, G.taylor_coordinate, map_add, coeff_C, if_neg (Finsupp.single_ne_zero.2 one_ne_zero), zero_add,
    coeff_X, if_pos rfl]

lemma norm_partialDeriv_le (a : Fin j) (x : G.E) : ‖partialDeriv G a x‖ ≤ ‖x‖ := G.norm_coeff_taylor_le x _

lemma constantCoeff_artinSchreierSubst (a : Fin j) {R : Type u} [NormedField R] (π : R) (m : Fin j) :
    constantCoeff (artinSchreierSubst p a π m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j R) = 0 := by
  unfold artinSchreierSubst
  split_ifs
  · simp [hp.out.ne_zero]
  · simp

lemma coeff_single_one_artinSchreierSubst (a b : Fin j) {R : Type u} [NormedField R] (π : R) :
    coeff (Finsupp.single a 1) (artinSchreierSubst p a π b : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j R) = if b = a then -(π ^ (p - 1)) else 0 := by
  classical
  unfold artinSchreierSubst
  split_ifs with h
  · subst h
    rw [map_sub, X_pow_eq, coeff_monomial, if_neg, coeff_C_mul, coeff_X, if_pos rfl]
    · ring
    · intro h2
      have := congrArg (fun f => f b) h2
      simp at this
      exact hp.out.one_lt.ne this
  · rw [coeff_X, if_neg]
    intro h2
    exact h (Finsupp.single_left_injective one_ne_zero h2.symm)

end

end Desingularization.LogResolution.FiberSystems.PartialDerivativeLeibniz

end PartialDerivation

section IsometricSubstMap

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.FiberSystems.PartialDerivativeLeibniz

variable {p : ℕ} [hp : Fact p.Prime] {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
  [CharP P p] {G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P}

variable (G) in
def IsIsometricSubstMap (W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) (σ : G.E →+* G.E) : Prop :=
  (∀ x, ‖σ x‖ = ‖x‖) ∧ ∀ f f' : G.O, (f' : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = subst W (f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) → σ (G.ψ f) = G.ψ f'

section
variable {a : Fin j} {π : P} {σ : G.E →+* G.E}

lemma hasBoundedCoeffs_artinSchreierSubst (m : Fin j) : Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (artinSchreierSubst p a π m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) := by
  unfold artinSchreierSubst
  split_ifs
  · exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_sub (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_pow (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _) _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_mul (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _))
  · exact Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_X _

lemma map_coordinate_of_artinSchreierSubst (hσ : IsIsometricSubstMap G (artinSchreierSubst p a π) σ) (b : Fin j) :
    σ (G.ψ (G.u b)) = if b = a then G.ψ (G.u a) ^ p - constantToField G π ^ (p - 1) * G.ψ (G.u a)
      else G.ψ (G.u b) := by
  have h0 := constantCoeff_artinSchreierSubst (p := p) a π
  have h := hσ.2 (G.u b) ⟨artinSchreierSubst p a π b, (G.O_eq _).2 (hasBoundedCoeffs_artinSchreierSubst b)⟩
    (by rw [G.u_eq, subst_X (hasSubst_of_constantCoeff_zero h0)])
  rw [h]
  split_ifs with hb
  · subst hb
    have : (⟨artinSchreierSubst p b π b, (G.O_eq _).2 (hasBoundedCoeffs_artinSchreierSubst b)⟩ : G.O) =
        G.u b ^ p - algebraMap P G.O (π ^ (p - 1)) * G.u b := by
      apply Subtype.ext
      simp [artinSchreierSubst, G.u_eq, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C]
    rw [this, map_sub, map_mul, map_pow]
    simp only [constantToField, map_pow]
  · congr 1
    apply Subtype.ext
    simp [artinSchreierSubst, hb, G.u_eq]

lemma taylor_map_coordinate_sub_C_of_artinSchreierSubst [PerfectRing P p] (hσ : IsIsometricSubstMap G (artinSchreierSubst p a π) σ) (b : Fin j) :
    G.taylor (σ (G.ψ (G.u b))) - C (σ (G.ψ (G.u b))) = artinSchreierSubst p a (constantToField G π) b := by
  have := charP_field G
  have := charP_mvPowerSeries (j := j) (E := G.E) (p := p)
  rw [map_coordinate_of_artinSchreierSubst hσ b]
  unfold artinSchreierSubst
  split_ifs with hb
  · subst hb
    rw [map_sub, map_mul, map_pow, map_pow, taylor_constantToField, G.taylor_coordinate, add_pow_char]
    simp only [map_sub, map_mul, map_pow]
    ring
  · rw [G.taylor_coordinate]
    ring

lemma partialDeriv_map_of_artinSchreierSubst [PerfectRing P p] (hσ : IsIsometricSubstMap G (artinSchreierSubst p a π) σ) (y : G.E) :
    partialDeriv G a (σ y) = σ (partialDeriv G a y) * -(constantToField G π ^ (p - 1)) := by
  classical
  rw [partialDeriv_apply, taylor_map_eq_subst σ y, coeff_single_one_subst]
  · simp only [taylor_map_coordinate_sub_C_of_artinSchreierSubst hσ, coeff_single_one_artinSchreierSubst, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, coeff_map, partialDeriv_apply]
  · intro m
    rw [taylor_map_coordinate_sub_C_of_artinSchreierSubst hσ]
    exact constantCoeff_artinSchreierSubst a _ m

lemma coeff_eq_zero_of_sum_mul_pow_coordinate_eq_zero [PerfectRing P p] (hσ : IsIsometricSubstMap G (artinSchreierSubst p a π) σ) (hπ : ‖π‖ < 1) :
    ∀ n, n ≤ p → ∀ d : ℕ → G.E, (∀ i, d i ∈ σ.fieldRange) →
      ∑ i ∈ Finset.range n, d i * G.ψ (G.u a) ^ i = 0 → ∀ i < n, d i = 0 := by
  have := charP_field G
  have hcst : σ (constantToField G π) = constantToField G π := apply_constantToField hσ.2 π
  have hp1 : p - 1 ≠ 0 := by
    have := hp.out.two_le
    omega
  refine coeff_eq_zero_of_sum_mul_pow_eq_zero_of_leibniz (δ := partialDeriv G a) (r := ‖π‖ ^ (p - 1)) (partialDeriv_mul a) (partialDeriv_embedding_coordinate a) ?_ ?_ (by positivity)
    (pow_lt_one₀ (norm_nonneg _) hπ hp1) (norm_embedding_coordinate_le_one G a)
  · rintro s ⟨y, rfl⟩
    rw [partialDeriv_map_of_artinSchreierSubst hσ]
    exact ⟨partialDeriv G a y * -(constantToField G π ^ (p - 1)), by rw [map_mul, map_neg, map_pow, hcst]⟩
  · rintro s ⟨y, rfl⟩
    rw [partialDeriv_map_of_artinSchreierSubst hσ, norm_mul, norm_neg, norm_pow, norm_constantToField, hσ.1, hσ.1, mul_comm]
    exact mul_le_mul_of_nonneg_left (norm_partialDeriv_le a y) (by positivity)

end

end Desingularization.LogResolution.FiberSystems.PartialDerivativeLeibniz

end IsometricSubstMap

open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Polynomial

universe u
namespace Desingularization.LogResolution.FiberSystems.PartialDerivativeLeibniz

section
variable {Kb : Type u} [NormedField Kb]

noncomputable abbrev subfieldNontriviallyNormedField (Kc : Subfield Kb) (h : ∃ x ∈ Kc, 1 < ‖x‖) : NontriviallyNormedField Kc where
  __ := SubfieldClass.toNormedField Kc
  non_trivial := by obtain ⟨x, hx, h1⟩ := h; exact ⟨⟨x, hx⟩, h1⟩

instance instContinuousSMulSubfield (Kc : Subfield Kb) : ContinuousSMul Kc Kb :=
  ⟨(continuous_subtype_val.comp continuous_fst).mul continuous_snd⟩

theorem isClosed_of_finiteDimensional [CompleteSpace Kb] (Kc : Subfield Kb) (hc : IsClosed (Kc : Set Kb))
    (h : ∃ x ∈ Kc, 1 < ‖x‖) (W : Submodule Kc Kb) [FiniteDimensional Kc W] :
    IsClosed (W : Set Kb) := by
  refine @Submodule.closed_of_finiteDimensional Kc Kb (subfieldNontriviallyNormedField Kc h) ?_ _ _ _ _ _ _ W ?_
  · letI := subfieldNontriviallyNormedField Kc h
    have hi : Isometry (Subtype.val : Kc → Kb) := Isometry.of_dist_eq fun x y => rfl
    rw [completeSpace_iff_isComplete_range hi.isUniformInducing]
    rw [Subtype.range_coe]
    exact hc.isComplete
  · assumption

theorem isClosed_adjoin_of_isIntegral [CompleteSpace Kb] (Kc : Subfield Kb) (hc : IsClosed (Kc : Set Kb))
    (h : ∃ x ∈ Kc, 1 < ‖x‖) {θ : Kb} (hθ : IsIntegral Kc θ) :
    IsClosed ((IntermediateField.adjoin Kc {θ}).toSubfield : Set Kb) := by
  haveI : FiniteDimensional Kc (IntermediateField.adjoin Kc {θ}) :=
    IntermediateField.adjoin.finiteDimensional hθ
  haveI : FiniteDimensional Kc (IntermediateField.adjoin Kc {θ}).toSubalgebra.toSubmodule := this
  exact isClosed_of_finiteDimensional Kc hc h (IntermediateField.adjoin Kc {θ}).toSubalgebra.toSubmodule

end

variable {p : ℕ} [hp : Fact p.Prime] {j : ℕ} {P : Type u} [NormedField P] [IsUltrametricDist P]
  [CharP P p] {G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P}

section
variable {W : Fin j → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P} {σ : G.E →+* G.E}

lemma isClosed_fieldRange (hσ : IsIsometricSubstMap G W σ) : IsClosed (σ.fieldRange : Set G.E) := by
  rw [RingHom.coe_fieldRange]
  exact (AddMonoidHomClass.isometry_of_norm σ hσ.1).isUniformInducing.isComplete_range.isClosed

lemma exists_mem_fieldRange_one_lt_norm (hσ : IsIsometricSubstMap G W σ) (hon : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r) :
    ∃ x ∈ σ.fieldRange, 1 < ‖x‖ := by
  obtain ⟨l, hl⟩ := hon 2 (by norm_num)
  exact ⟨constantToField G l, ⟨constantToField G l, apply_constantToField hσ.2 l⟩, by rw [norm_constantToField, hl]; norm_num⟩

lemma exists_approx_prime_pow_succ_fieldRange (hσ : IsIsometricSubstMap G W σ) (hb : ∀ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g → Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst W g))
    (hon : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r)
    (hrad : ∃ (e : ℕ) (c : ℝ), c < 1 ∧ ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f → ∃ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g ∧
      Desingularization.NonarchimedeanAnalysis.supNorm (f ^ p ^ e - subst W g) ≤ c) :
    ∃ (e : ℕ) (c : ℝ), 0 < c ∧ c < 1 ∧ ∀ z : G.E, ∃ s ∈ σ.fieldRange,
      ‖z ^ p ^ (e + 1) - s‖ ≤ c * ‖z‖ ^ p ^ (e + 1) := by
  obtain ⟨e, c, hc, hrad⟩ := hrad
  set c' := max c (1 / 2)
  have hc'1 : c' < 1 := max_lt hc (by norm_num)
  have hc'2 : 1 / 2 ≤ c' := le_max_right _ _
  have hO : ∀ f : G.O, ∃ s ∈ σ.fieldRange, ‖G.ψ f ^ p ^ e - s‖ ≤ c' * ‖G.ψ f‖ ^ p ^ e := by
    intro f
    obtain ⟨s, hs, h1⟩ := exists_approx_pow_embedding_of_subst hb hσ.2 hon (pow_pos hp.out.pos e) hrad f
    exact ⟨s, hs, h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩
  refine ⟨e, c', by linarith, hc'1, fun z => ?_⟩
  have := charP_field G
  have h2 := exists_approx_pow_mul_char (K := σ.fieldRange) (q := p ^ e) (by linarith) hc'1.le
    (exists_approx_pow_of_forall_boundedSubalgebra e hc'1 hc'2 hO) z
  rwa [← pow_succ] at h2

lemma eq_top_of_fieldRange_le_of_isClosed (hσ : IsIsometricSubstMap G W σ) (hb : ∀ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g → Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (subst W g))
    (hon : ∀ r : ℝ, 0 ≤ r → ∃ a : P, ‖a‖ = r)
    (hrad : ∃ (e : ℕ) (c : ℝ), c < 1 ∧ ∀ f : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs f → ∃ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs g ∧
      Desingularization.NonarchimedeanAnalysis.supNorm (f ^ p ^ e - subst W g) ≤ c)
    {F : Subfield G.E} (hKF : σ.fieldRange ≤ F) (hu : ∀ m, G.ψ (G.u m) ∈ F)
    (hF : IsClosed (F : Set G.E)) : F = ⊤ := by
  obtain ⟨e, c, hc0, hc1, h⟩ := exists_approx_prime_pow_succ_fieldRange hσ hb hon hrad
  exact eq_top_of_exists_approx_pow hKF hu hF hc0 hc1 e h

end

end Desingularization.LogResolution.FiberSystems.PartialDerivativeLeibniz
