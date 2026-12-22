module

public import Desingularization.HahnEmbedding.GaussPointIsometry
public import Desingularization.HahnEmbedding.ResidueAutomorphism
public import Mathlib.Algebra.Category.Grp.Injective

@[expose] public section

section CoefficientTwist

open Set

namespace Desingularization.AbsorbingWords.GaussPointIsometries
open Desingularization.AbsorbingWords.AlgebraicClosureMatroid Desingularization.AbsorbingWords.FixingPairSubgroups Desingularization.AbsorbingWords.HahnSeriesApproximation

variable {k K κ : Type*} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k κ]

def twistByCoeff (c : ℝ → κ) (x : RealHahnSeries κ) : RealHahnSeries κ :=
  RealHahnSeries.mk (fun γ => c γ * x.coeff γ) (x.isWF_support_coeff.mono fun γ hγ e => hγ (by simp [e]))

theorem twistByCoeff_coeff (c : ℝ → κ) (x : RealHahnSeries κ) (γ : ℝ) : (twistByCoeff c x).coeff γ = c γ * x.coeff γ := rfl

theorem twistByCoeff_mul {c : ℝ → κ} (hc : ∀ a b, c (a + b) = c a * c b) (h : ∀ a, c a ≠ 0)
    (x y : RealHahnSeries κ) : twistByCoeff c (x * y) = twistByCoeff c x * twistByCoeff c y := by
  refine RealHahnSeries.ext fun γ => ?_
  have hs : ∀ x : RealHahnSeries κ, (twistByCoeff c x).toHahnSeries.support = x.toHahnSeries.support := fun x => by
    ext δ
    change c δ * x.coeff δ ≠ 0 ↔ x.coeff δ ≠ 0
    simp [h]
  have h1 := HahnSeries.coeff_mul (x := x.toHahnSeries) (y := y.toHahnSeries) (a := γ)
  have h2 := HahnSeries.coeff_mul (x := (twistByCoeff c x).toHahnSeries) (y := (twistByCoeff c y).toHahnSeries) (a := γ)
  change c γ * (x.toHahnSeries * y.toHahnSeries).coeff γ = ((twistByCoeff c x).toHahnSeries * (twistByCoeff c y).toHahnSeries).coeff γ
  rw [h1, h2, Finset.mul_sum]
  refine Finset.sum_congr (by congr 1 <;> simp [hs]) fun ij hij => ?_
  have h3 : ij.1 + ij.2 = γ := (Finset.mem_antidiagonal.1 hij).2.2
  change _ = (c ij.1 * x.toHahnSeries.coeff ij.1) * (c ij.2 * y.toHahnSeries.coeff ij.2)
  rw [← h3, hc]
  ring

theorem exists_isometricAut_coeff_eq_mul {c : ℝ → κ} (h0 : c 0 = 1) (hc : ∀ a b, c (a + b) = c a * c b) :
    ∃ g : isometricAut k (RealHahnSeries κ), ∀ x γ, ((g : RealHahnSeries κ ≃ₐ[k] RealHahnSeries κ) x).coeff γ = c γ * x.coeff γ := by
  have h1 : ∀ a, c (-a) * c a = 1 := fun a => by rw [← hc, neg_add_cancel, h0]
  have h : ∀ a, c a ≠ 0 := fun a => right_ne_zero_of_mul_eq_one (h1 a)
  let e : RealHahnSeries κ ≃ₐ[k] RealHahnSeries κ := AlgEquiv.ofCommutes
    { toFun := twistByCoeff c
      invFun := twistByCoeff fun γ => c (-γ)
      left_inv := fun x => RealHahnSeries.ext fun γ => by
        rw [twistByCoeff_coeff, twistByCoeff_coeff, ← mul_assoc, h1, one_mul]
      right_inv := fun x => RealHahnSeries.ext fun γ => by
        rw [twistByCoeff_coeff, twistByCoeff_coeff, ← mul_assoc, mul_comm (c γ), h1, one_mul]
      map_mul' := twistByCoeff_mul hc h
      map_add' := fun x y => RealHahnSeries.ext fun γ => by simp only [twistByCoeff_coeff, RealHahnSeries.coeff_add, mul_add] }
    fun a => RealHahnSeries.ext fun γ => by
      change (twistByCoeff c (algebraMap k (RealHahnSeries κ) a)).coeff γ = _
      rw [twistByCoeff_coeff, RealHahnSeries.algebraMap_eq_C]
      by_cases hγ : γ = 0
      · rw [hγ, h0, one_mul]
      · rw [RealHahnSeries.coeff_C_of_ne_zero hγ, mul_zero]
  refine ⟨⟨e, fun x => le_antisymm (RealHahnSeries.norm_le_norm_of_support_subset fun γ hγ => ?_)
    (RealHahnSeries.norm_le_norm_of_support_subset fun γ hγ => ?_)⟩, fun _ _ => rfl⟩
  · change c γ * x.coeff γ = 0
    rw [hγ, mul_zero]
  · exact (mul_eq_zero.1 hγ).resolve_left (h γ)

theorem exists_multiplicative_map_real_comp_eq [IsAlgClosed κ] {A : Type*} [CommGroup A] (φ : Additive A →+ ℝ)
    (ψ : A →* κˣ) (h : ∀ a, φ (Additive.ofMul a) = 0 → ψ a = 1) :
    ∃ c : ℝ → κ, c 0 = 1 ∧ (∀ a b, c (a + b) = c a * c b) ∧
      ∀ a, c (φ (Additive.ofMul a)) = ψ a := by
  let : DivisibleBy (Additive κˣ) ℕ := divisibleByOfSMulRightSurj _ _ fun {n} hn x => by
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (x.toMul : κ) (Nat.pos_of_ne_zero hn)
    have hz0 : z ≠ 0 := by
      rintro rfl
      rw [zero_pow hn] at hz
      exact x.toMul.ne_zero hz.symm
    exact ⟨Additive.ofMul (Units.mk0 z hz0), Additive.toMul.injective (Units.ext (by simpa using hz))⟩
  let : DivisibleBy (Additive κˣ) ℤ := AddGroup.divisibleByIntOfDivisibleByNat _
  obtain ⟨χ, hχ⟩ := (Module.Baer.of_divisible (Additive κˣ)).extension_property_addMonoidHom
    (QuotientAddGroup.kerLift φ) (QuotientAddGroup.kerLift_injective φ)
    (QuotientAddGroup.lift φ.ker ψ.toAdditive fun a ha => congrArg Additive.ofMul (h a.toMul ha))
  refine ⟨fun γ => ((χ γ).toMul : κˣ), by simp, fun a b => by simp, fun a => ?_⟩
  have := DFunLike.congr_fun hχ (QuotientAddGroup.mk (Additive.ofMul a))
  exact congrArg (fun z : Additive κˣ => ((z.toMul : κˣ) : κ)) this

theorem order_eq_of_norm_eq {x y : RealHahnSeries κ} (hx : x ≠ 0) (h : ‖y‖ = ‖x‖) : y.order = x.order := by
  have hy : y ≠ 0 := by
    rintro rfl
    exact hx (by simpa using h.symm)
  rw [RealHahnSeries.norm_of_ne_zero hx, RealHahnSeries.norm_of_ne_zero hy] at h
  exact neg_injective (Real.exp_injective h)

theorem coeff_order_mul {x y : RealHahnSeries κ} (hx : x ≠ 0) (hy : y ≠ 0) :
    (x * y).coeff (x * y).order = x.coeff x.order * y.coeff y.order := by
  rw [RealHahnSeries.order_mul hx hy]
  have := HahnSeries.coeff_mul_order_add_order x.toHahnSeries y.toHahnSeries
  rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq] at this
  exact this

noncomputable def leadingCoeffHom (Q : K →ₐ[k] RealHahnSeries κ) : Kˣ →* κˣ :=
  MonoidHom.mk' (fun f => Units.mk0 ((Q f).coeff (Q f).order) (RealHahnSeries.coeff_order_ne_zero (by simp)))
    fun f g => Units.ext (by
      simp only [Units.val_mul, map_mul, Units.val_mk0]
      exact coeff_order_mul (by simp) (by simp))

theorem exists_residueAut_eq_one_sameGraded_comp [IsAlgClosed κ] {P Q : K →ₐ[k] RealHahnSeries κ} (hn : ∀ f, ‖Q f‖ = ‖P f‖)
    (hr : ∀ f, ‖P f‖ ≤ 1 → (Q f).coeff 0 = (P f).coeff 0) :
    ∃ g : isometricAut k (RealHahnSeries κ), residueAut g = 1 ∧
      SameGraded (((g : RealHahnSeries κ ≃ₐ[k] RealHahnSeries κ) : RealHahnSeries κ →ₐ[k] RealHahnSeries κ).comp P) Q := by
  let φ : Additive Kˣ →+ ℝ := AddMonoidHom.mk' (fun f => (P (f.toMul : Kˣ)).order) fun f g => by
    simp only [toMul_add, Units.val_mul, map_mul]
    exact RealHahnSeries.order_mul (by simp) (by simp)
  have ho : ∀ f : Kˣ, (Q f).order = (P f).order := fun f => order_eq_of_norm_eq (by simp) (hn f)
  obtain ⟨c, h0, hc, h⟩ := exists_multiplicative_map_real_comp_eq φ (leadingCoeffHom Q / leadingCoeffHom P) fun f hf => by
    have h1 : (P f).order = 0 := hf
    rw [MonoidHom.div_apply, div_eq_one]
    refine Units.ext ?_
    change (Q f).coeff (Q f).order = (P f).coeff (P f).order
    rw [ho, h1]
    exact hr f (by rw [RealHahnSeries.norm_of_ne_zero (by simp), h1]; simp)
  obtain ⟨g, hg⟩ := exists_isometricAut_coeff_eq_mul (k := k) h0 hc
  refine ⟨g, AlgEquiv.ext fun a => by rw [residueAut_apply, hg, h0, one_mul, RealHahnSeries.coeff_C_zero]; rfl,
    fun f hf => ?_⟩
  change ‖Q f - (g : RealHahnSeries κ ≃ₐ[k] RealHahnSeries κ) (P f)‖ < ‖(g : RealHahnSeries κ ≃ₐ[k] RealHahnSeries κ) (P f)‖
  have hP : P f ≠ 0 := by simpa using hf
  rw [isometricAut.norm_apply, RealHahnSeries.norm_of_ne_zero hP, RealHahnSeries.norm_lt_exp_neg_iff]
  intro δ hδ
  have h2 : (Q f).order = (P f).order := ho (Units.mk0 f hf)
  rw [RealHahnSeries.coeff_sub, hg]
  rcases hδ.lt_or_eq with hδ | rfl
  · rw [RealHahnSeries.coeff_eq_zero_of_lt_order hδ, RealHahnSeries.coeff_eq_zero_of_lt_order (h2 ▸ hδ), mul_zero, sub_zero]
  · have h3 := h (Units.mk0 f hf)
    rw [MonoidHom.div_apply, Units.val_div_eq_div_val] at h3
    change c (P f).order = (Q f).coeff (Q f).order / (P f).coeff (P f).order at h3
    rw [h3, div_mul_cancel₀ _ (RealHahnSeries.coeff_order_ne_zero hP), h2, sub_self]

theorem exists_grTrivialAut_smul_embeddingClass_eq [IsAlgClosed κ] {P Q : K →ₐ[k] RealHahnSeries κ} (h : SameGraded P Q) :
    ∃ g : isometricAut k (RealHahnSeries κ), (g : RealHahnSeries κ ≃ₐ[k] RealHahnSeries κ) ∈ grTrivialAut k (RealHahnSeries κ) ∧ g • embeddingClass P = embeddingClass Q := by
  have : IsAlgClosed (RealHahnSeries κ) := hahnSeriesIsAlgClosed κ
  obtain ⟨g, h1, h2⟩ := exists_grTrivialAut_smul_basePoint_eq (hahnSeriesSphericallyComplete κ) (P := P) ⟨embeddingClass Q, embeddingClass_mem_sameGradedClasses_iff.2 h⟩
  exact ⟨g, h1, congrArg Subtype.val h2⟩

theorem exists_isometricAut_smul_embeddingClass_eq [IsAlgClosed κ] {P Q : K →ₐ[k] RealHahnSeries κ} (hn : ∀ f, ‖Q f‖ = ‖P f‖)
    (τ : κ ≃ₐ[k] κ) (hr : ∀ f, ‖P f‖ ≤ 1 → (Q f).coeff 0 = τ ((P f).coeff 0)) :
    ∃ g : isometricAut k (RealHahnSeries κ), g • embeddingClass P = embeddingClass Q ∧ residueAut g = τ := by
  obtain ⟨g, h1, h2⟩ := exists_residueAut_eq_one_sameGraded_comp
    (P := ((RealHahnSeries.coeffAutHom k τ : RealHahnSeries κ ≃ₐ[k] RealHahnSeries κ) : RealHahnSeries κ →ₐ[k] RealHahnSeries κ).comp P) (Q := Q)
    (fun f => (hn f).trans (isometricAut.norm_apply (RealHahnSeries.coeffAutHom k τ) (P f)).symm)
    (fun f hf => hr f ((isometricAut.norm_apply (RealHahnSeries.coeffAutHom k τ) (P f)).symm.trans_le hf))
  obtain ⟨u, h3, h4⟩ := exists_grTrivialAut_smul_embeddingClass_eq h2
  refine ⟨u * (g * RealHahnSeries.coeffAutHom k τ), by rw [mul_smul, mul_smul]; exact h4, ?_⟩
  rw [map_mul, map_mul, residueAut_eq_one_of_mem_grTrivialAut h3, h1, one_mul, one_mul]
  exact AlgEquiv.ext (residueAut_coeffAutHom τ)

end Desingularization.AbsorbingWords.GaussPointIsometries

end CoefficientTwist

open Set

open MvPolynomial

namespace Desingularization.AbsorbingWords.GaussPointIsometries
open Desingularization.AbsorbingWords.HahnSeriesApproximation Desingularization.AbsorbingWords.AlgebraicClosureMatroid

variable {k K κ : Type*} [Field k] [Field K] [Field κ] [Algebra k K] [Algebra k κ] {N : ℕ}

theorem coeff_zero_eval₂ {Q : K →ₐ[k] RealHahnSeries κ} {a : Fin N → RealHahnSeries κ} (ha : ∀ j, ‖a j‖ ≤ 1)
    {f : MvPolynomial (Fin N) K} (hf : ∀ m, ‖Q (f.coeff m)‖ ≤ 1) :
    (eval₂ (Q : K →+* RealHahnSeries κ) a f).coeff 0 =
      ∑ m ∈ f.support, (Q (f.coeff m)).coeff 0 * ∏ i, (a i).coeff 0 ^ m i := by
  have h := congrArg residue (show (⟨eval₂ (Q : K →+* RealHahnSeries κ) a f, norm_eval₂_le_of_norm_coeff_le ha zero_le_one hf⟩ : valuationRing κ) =
      ∑ m ∈ f.support, (⟨Q (f.coeff m), hf m⟩ : valuationRing κ) * ∏ i, (⟨a i, ha i⟩ : valuationRing κ) ^ m i from
    Subtype.ext (by simp [eval₂_eq_sum_coeff_mul_prod]))
  simp only [map_sum, map_mul, map_prod, map_pow] at h
  exact h

theorem aeval_sum_monomial {L : IntermediateField k κ} (x : Fin N → κ) (s : Finset (Fin N →₀ ℕ))
    (c : (Fin N →₀ ℕ) → L) :
    aeval x (∑ m ∈ s, monomial m (c m) : MvPolynomial (Fin N) L) =
      ∑ m ∈ s, (c m : κ) * ∏ i, x i ^ m i := by
  simp [aeval_monomial, Finsupp.prod_fintype]

theorem isGaussPoint_of_algebraicIndependent {Q : K →ₐ[k] RealHahnSeries κ} {a : Fin N → RealHahnSeries κ} (ha : ∀ j, ‖a j‖ ≤ 1)
    (h : AlgebraicIndependent (residueIntermediateField Q) fun j => (a j).coeff 0) : IsGaussPoint Q a := by
  classical
  refine ⟨ha, fun f m' => ?_⟩
  by_cases hf : f = 0
  · simp [hf]
  obtain ⟨m, hm, hmax⟩ := exists_coeff_ne_zero_norm_max Q hf
  refine (hmax m').trans ?_
  have hp : 0 < ‖Q (f.coeff m)‖ := by simpa using hm
  set g := C (f.coeff m)⁻¹ * f with hg
  have h1 : ∀ n, ‖Q (g.coeff n)‖ ≤ 1 := fun n => by
    rw [hg, coeff_C_mul, map_mul, map_inv₀, norm_mul, norm_inv]
    exact inv_mul_le_one_of_le₀ (hmax n) hp.le
  have h2 : g.coeff m = 1 := by rw [hg, coeff_C_mul, inv_mul_cancel₀ hm]
  have h3 : 1 ≤ ‖eval₂ (Q : K →+* RealHahnSeries κ) a g‖ := by
    by_contra hlt
    have h4 := (coeff_zero_eq_zero_iff_norm_lt_one (not_le.1 hlt).le).2 (not_le.1 hlt)
    rw [coeff_zero_eval₂ ha h1] at h4
    have h5 := algebraicIndependent_iff.1 h
      (∑ n ∈ g.support, monomial n (⟨(Q (g.coeff n)).coeff 0, _, h1 n, rfl⟩ : residueIntermediateField Q))
      ((aeval_sum_monomial _ _ _).trans h4)
    have h6 := congrArg (AddMonoidAlgebra.coeff · m) h5
    simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq', mem_support_iff,
      AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h6
    rw [if_pos (by rw [h2]; exact one_ne_zero)] at h6
    have h7 : (Q (g.coeff m)).coeff 0 = 0 := congrArg Subtype.val h6
    rw [h2, map_one, coeff_zero_one] at h7
    exact one_ne_zero h7
  rw [hg, eval₂_mul, eval₂_C, norm_mul, map_inv₀, norm_inv] at h3
  exact (mul_one _).symm.trans_le ((le_inv_mul_iff₀ hp).1 h3)

theorem algebraicIndependent_of_isGaussPoint {Q : K →ₐ[k] RealHahnSeries κ} {a : Fin N → RealHahnSeries κ} (h : IsGaussPoint Q a) :
    AlgebraicIndependent (residueIntermediateField Q) fun j => (a j).coeff 0 := by
  classical
  refine algebraicIndependent_iff.2 fun p hp => ?_
  choose l hl1 hl2 using fun x : residueIntermediateField Q => mem_residueIntermediateField_iff.1 x.2
  set g : MvPolynomial (Fin N) K := ∑ m ∈ p.support, monomial m (l (p.coeff m)) with hg
  have h1 : ∀ m, g.coeff m = if m ∈ p.support then l (p.coeff m) else 0 := fun m => by
    simp only [hg, coeff_sum, coeff_monomial, Finset.sum_ite_eq']
  have h2 : ∀ m, ‖Q (g.coeff m)‖ ≤ 1 := fun m => by
    rw [h1]
    split_ifs
    exacts [hl1 _, by simp]
  have h3 : ∀ m, (Q (g.coeff m)).coeff 0 = p.coeff m := fun m => by
    rw [h1]
    split_ifs with hm
    · exact (hl2 _).symm
    · simp [notMem_support_iff.1 hm]
  have h4 : (eval₂ (Q : K →+* RealHahnSeries κ) a g).coeff 0 = 0 := by
    rw [coeff_zero_eval₂ h.1 h2, ← hp]
    conv_rhs => rw [p.as_sum, aeval_sum_monomial]
    simp only [h3]
    refine Finset.sum_subset (fun m hm => ?_) fun m hm hm' => ?_
    · by_contra h0
      exact mem_support_iff.1 hm (by rw [h1, if_neg h0])
    · rw [← h3, notMem_support_iff.1 hm']
      simp
  have h5 := (coeff_zero_eq_zero_iff_norm_lt_one (norm_eval₂_le_of_norm_coeff_le h.1 zero_le_one h2)).1 h4
  ext m
  rw [← h3, (coeff_zero_eq_zero_iff_norm_lt_one (h2 m)).2 ((h.2 g m).trans_lt h5)]
  simp

variable {E : Type*} [NormedField E] [Algebra k E] {v : AbsoluteValue K ℝ}

noncomputable def phiOrSymm (T : GaussFamily k E v N) (b : Bool) : E ≃ₐ[k] E := if b then T.Φ else T.Φ.symm

theorem norm_phiOrSymm (T : GaussFamily k E v N) (b : Bool) (x : E) : ‖phiOrSymm T b x‖ = ‖x‖ := by
  cases b
  · change ‖T.Φ.symm x‖ = _
    rw [← T.norm_Φ, AlgEquiv.apply_symm_apply]
  · exact T.norm_Φ x

theorem phiOrSymm_point (T : GaussFamily k E v N) (b : Bool) (i : Fin N) : phiOrSymm T b (T.a i) = T.a i := by
  cases b
  · exact T.Φ.symm_apply_eq.2 (T.Φ_a i).symm
  · exact T.Φ_a i

theorem phiOrSymm_phiOrSymm_not (T : GaussFamily k E v N) (b : Bool) (x : E) : phiOrSymm T b (phiOrSymm T (!b) x) = x := by
  cases b
  · exact T.Φ.symm_apply_apply x
  · exact T.Φ.apply_symm_apply x

variable {T : GaussFamily k E v N} {b : Bool} {a' : Fin N → RealHahnSeries κ} {Q Q' : K →ₐ[k] RealHahnSeries κ}

theorem mem_pointsOver_of_isTransformedEmbedding (h : T.IsTransformedEmbedding b a' Q Q') : Q' ∈ pointsOver k κ v := fun f => by
  obtain ⟨j, h1, -, -, h4⟩ := h
  rw [h4, h1]
  exact (norm_phiOrSymm T b _).trans (T.norm_ι f)

theorem isTransformedEmbedding_symm (h : T.IsTransformedEmbedding b a' Q Q') : T.IsTransformedEmbedding (!b) a' Q' Q := by
  obtain ⟨j, h1, h2, h3, h4⟩ := h
  refine ⟨j.comp (phiOrSymm T b : E →ₐ[k] E), fun x => (h1 _).trans (norm_phiOrSymm T b x),
    fun f => (h4 f).symm, fun i => (congrArg j (phiOrSymm_point T b i)).trans (h3 i), fun f => ?_⟩
  exact ((congrArg j (phiOrSymm_phiOrSymm_not T b _)).trans (h2 f)).symm

theorem isGaussPoint_of_isTransformedEmbedding (h : T.IsTransformedEmbedding b a' Q Q') : IsGaussPoint Q a' := by
  obtain ⟨j, h1, h2, h3, -⟩ := h
  have := isGaussPoint_comp_of_isometry h1 T.gauss
  rwa [show j.comp T.ι = Q from AlgHom.ext h2, funext h3] at this

theorem isTransformedEmbedding_comp_isometricAut (h : T.IsTransformedEmbedding b a' Q Q') (g : isometricAut k (RealHahnSeries κ)) :
    T.IsTransformedEmbedding b (fun i => (g : RealHahnSeries κ ≃ₐ[k] RealHahnSeries κ) (a' i))
      (((g : RealHahnSeries κ ≃ₐ[k] RealHahnSeries κ) : RealHahnSeries κ →ₐ[k] RealHahnSeries κ).comp Q)
      (((g : RealHahnSeries κ ≃ₐ[k] RealHahnSeries κ) : RealHahnSeries κ →ₐ[k] RealHahnSeries κ).comp Q') := by
  obtain ⟨j, h1, h2, h3, h4⟩ := h
  exact ⟨((g : RealHahnSeries κ ≃ₐ[k] RealHahnSeries κ) : RealHahnSeries κ →ₐ[k] RealHahnSeries κ).comp j,
    fun x => (isometricAut.norm_apply g (j x)).trans (h1 x), fun f => congrArg g.1 (h2 f),
    fun i => congrArg g.1 (h3 i), fun f => congrArg g.1 (h4 f)⟩

theorem exists_isTransformedEmbedding [IsUltrametricDist E] (T : GaussFamily k E v N) (b : Bool) (hQ : Q ∈ pointsOver k κ v)
    (h : IsGaussPoint Q a') : ∃ Q', T.IsTransformedEmbedding b a' Q Q' := by
  obtain ⟨j, h1, h2, h3⟩ := exists_isometry_extension_of_isGaussPoint T hQ h
  exact ⟨j.comp ((phiOrSymm T b : E →ₐ[k] E).comp T.ι), j, h1, h2, h3, fun _ => rfl⟩

theorem isNear_of_isTransformedEmbedding {a'' : Fin N → RealHahnSeries κ} {P P' : K →ₐ[k] RealHahnSeries κ} (h : T.IsTransformedEmbedding b a' Q Q')
    (h' : T.IsTransformedEmbedding b a'' P P') (hn : IsNear Q P) (ha : ∀ i, (a'' i).coeff 0 = (a' i).coeff 0) :
    IsNear Q' P' := by
  have g1 := (isGaussPoint_of_isTransformedEmbedding h).1
  have g2 := (isGaussPoint_of_isTransformedEmbedding h').1
  obtain ⟨j, h1, h2, h3, h4⟩ := h
  obtain ⟨j', h1', h2', h3', h4'⟩ := h'
  obtain ⟨θ, hθ, hn⟩ := hn
  have hlt : ‖a'' - a'‖ < 1 := (pi_norm_lt_iff one_pos).2 fun i => norm_sub_lt_one_of_coeff_zero_eq (g2 i) (g1 i) (ha i)
  refine ⟨max θ ‖a'' - a'‖, max_lt hθ hlt, fun f => ?_⟩
  rw [h4, h4', h1]
  refine norm_sub_apply_le_of_isometry T h1 h1' (le_max_of_le_right (norm_nonneg _)) (fun f => ?_) (fun i => ?_) _
  · rw [← h1 (T.ι f), h2, h2']
    exact (hn f).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  · rw [h3, h3']
    exact le_max_of_le_right (norm_le_pi_norm (a'' - a') i)

theorem residueIntermediateField_le_of_isTransformedEmbedding [IsUltrametricDist E] (h : T.IsTransformedEmbedding b a' Q Q') :
    residueIntermediateField Q' ≤ residueIntermediateField Q ⊔ IntermediateField.adjoin k (range fun i => (a' i).coeff 0) := by
  have g1 := (isGaussPoint_of_isTransformedEmbedding h).1
  obtain ⟨j, h1, h2, h3, h4⟩ := h
  rintro _ ⟨f, hf, rfl⟩
  rw [h4] at hf ⊢
  generalize (if b then T.Φ else T.Φ.symm) (T.ι f) = x at hf
  rcases hf.lt_or_eq with hx | hx
  · rw [(coeff_zero_eq_zero_iff_norm_lt_one hf).2 hx]
    exact zero_mem _
  obtain ⟨p, q, hp, hq, hq1, hd⟩ := exists_mvPolynomial_approx_of_norm_eq_one T ((h1 x).symm.trans hx)
  have e : ∀ p, j (eval₂ (T.ι : K →+* E) T.a p) = eval₂ (Q : K →+* RealHahnSeries κ) a' p := fun p => by
    rw [map_eval₂, show j.comp T.ι = Q from AlgHom.ext h2, funext h3]
  rw [← h1, map_sub, map_mul, e, e] at hd
  rw [← h1, e] at hq1
  have hm : ∀ p : MvPolynomial (Fin N) K, (∀ m, ‖T.ι (p.coeff m)‖ ≤ 1) →
      (eval₂ (Q : K →+* RealHahnSeries κ) a' p).coeff 0 ∈
        residueIntermediateField Q ⊔ IntermediateField.adjoin k (range fun i => (a' i).coeff 0) := fun p hp => by
    have hp' : ∀ m, ‖Q (p.coeff m)‖ ≤ 1 := fun m => by rw [← h2, h1]; exact hp m
    rw [coeff_zero_eval₂ g1 hp']
    refine sum_mem fun m _ => mul_mem ((le_sup_left : residueIntermediateField Q ≤ _) ⟨_, hp' m, rfl⟩)
      (prod_mem fun i _ => pow_mem ?_ _)
    exact (le_sup_right : _ ≤ residueIntermediateField Q ⊔ _) (IntermediateField.subset_adjoin k _ ⟨i, rfl⟩)
  have h5 := coeff_zero_eq_of_norm_sub_lt_one hd
  rw [coeff_zero_mul hf hq1.le] at h5
  rw [eq_div_of_mul_eq (fun h0 => ((coeff_zero_eq_zero_iff_norm_lt_one hq1.le).1 h0).ne hq1) h5]
  exact div_mem (hm p hp) (hm q hq)

end Desingularization.AbsorbingWords.GaussPointIsometries
