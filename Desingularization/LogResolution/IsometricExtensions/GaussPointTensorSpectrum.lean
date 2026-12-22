module

public import Desingularization.LogResolution.IsometricExtensions.GaussPointTowerLevels
public import Desingularization.CompleteValuedFields.AmalgamationDefs
public import Mathlib.Analysis.Normed.Field.WithAbs
public import Mathlib.RingTheory.Valuation.ExtendToLocalization
public import Mathlib.RingTheory.Valuation.Quotient
public import Mathlib.Data.Finsupp.MonomialOrder

@[expose] public section

section FractionFieldValuation

open scoped NNReal TensorProduct

universe u
namespace Desingularization.LogResolution.FiberSystems.GaussNorm

section
variable {A : Type u} [CommRing A] (v : Valuation A ℝ≥0)

lemma nonZeroDivisors_le_primeCompl_supp_onQuot : nonZeroDivisors (A ⧸ v.supp) ≤ (v.onQuot (le_refl v.supp)).supp.primeCompl := by
  intro s hs hs'
  have h0 : s ∈ (v.onQuot (le_refl v.supp)).supp := hs'
  rw [Valuation.supp_quot_supp] at h0
  exact nonZeroDivisors.ne_zero hs (by simpa using h0)

noncomputable def fractionValuation : Valuation (FractionRing (A ⧸ v.supp)) ℝ≥0 :=
  (v.onQuot (le_refl v.supp)).extendToLocalization (nonZeroDivisors_le_primeCompl_supp_onQuot v) (FractionRing (A ⧸ v.supp))

noncomputable def fractionAbsoluteValue : AbsoluteValue (FractionRing (A ⧸ v.supp)) ℝ :=
  { toFun := fun x => (fractionValuation v x : ℝ)
    map_mul' := fun x y => by simp
    nonneg' := fun x => (fractionValuation v x).2
    eq_zero' := fun x => by
      rw [NNReal.coe_eq_zero]
      exact Valuation.zero_iff (fractionValuation v)
    add_le' := fun x y => by
      have := (fractionValuation v).map_add x y
      have h1 : ((fractionValuation v (x + y) : ℝ≥0) : ℝ) ≤ ((max (fractionValuation v x) (fractionValuation v y) : ℝ≥0) : ℝ) := by
        exact_mod_cast this
      rw [NNReal.coe_max] at h1
      exact h1.trans (max_le_add_of_nonneg (fractionValuation v x).2 (fractionValuation v y).2) }

lemma fractionAbsoluteValue_apply (x : FractionRing (A ⧸ v.supp)) : fractionAbsoluteValue v x = (fractionValuation v x : ℝ) := rfl

lemma fractionAbsoluteValue_add_le_max (x y : FractionRing (A ⧸ v.supp)) : fractionAbsoluteValue v (x + y) ≤ max (fractionAbsoluteValue v x) (fractionAbsoluteValue v y) := by
  rw [fractionAbsoluteValue_apply, fractionAbsoluteValue_apply, fractionAbsoluteValue_apply]
  have := (fractionValuation v).map_add x y
  have h1 : ((fractionValuation v (x + y) : ℝ≥0) : ℝ) ≤ ((max (fractionValuation v x) (fractionValuation v y) : ℝ≥0) : ℝ) := by
    exact_mod_cast this
  rwa [NNReal.coe_max] at h1

lemma fractionValuation_algebraMap_mk (a : A) :
    fractionValuation v (algebraMap (A ⧸ v.supp) (FractionRing (A ⧸ v.supp)) (Ideal.Quotient.mk _ a)) = v a := by
  unfold fractionValuation
  rw [Valuation.extendToLocalization_apply_map_apply]
  rfl

lemma fractionValuation_fraction_eq_mul_inv (a : A ⧸ v.supp) (s : nonZeroDivisors (A ⧸ v.supp)) :
    fractionValuation v (IsLocalization.mk' (FractionRing (A ⧸ v.supp)) a s) =
      (v.onQuot (le_refl v.supp)) a * ((v.onQuot (le_refl v.supp)) s)⁻¹ := by
  unfold fractionValuation
  rw [Valuation.extendToLocalization_mk']

abbrev normedFractionField := WithAbs (fractionAbsoluteValue v)

noncomputable def toNormedFractionField : A →+* normedFractionField v :=
  (WithAbs.equiv (fractionAbsoluteValue v)).symm.toRingHom.comp
    ((algebraMap (A ⧸ v.supp) (FractionRing (A ⧸ v.supp))).comp (Ideal.Quotient.mk _))

lemma norm_toNormedFractionField (a : A) : ‖toNormedFractionField v a‖ = v a := by
  have : ‖toNormedFractionField v a‖ = fractionAbsoluteValue v (algebraMap (A ⧸ v.supp) (FractionRing (A ⧸ v.supp))
      (Ideal.Quotient.mk _ a)) := rfl
  rw [this, fractionAbsoluteValue_apply, fractionValuation_algebraMap_mk]

instance instIsUltrametricDistNormedFractionField : IsUltrametricDist (normedFractionField v) := by
  apply IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
  intro x y
  exact fractionAbsoluteValue_add_le_max v (WithAbs.ofAbs x) (WithAbs.ofAbs y)

lemma onQuot_mk (a : A) : v.onQuot (le_refl v.supp) (Ideal.Quotient.mk _ a) = v a := rfl

theorem exists_isIsometric_lift {H : Type u} [NormedField H] (h : A →+* H) (hh : ∀ a, ‖h a‖ = v a) :
    ∃ φ : normedFractionField v →+* H, IsIsometric φ ∧ φ.comp (toNormedFractionField v) = h := by
  have hsupp : ∀ a ∈ v.supp, h a = 0 := by
    intro a ha
    rw [Valuation.mem_supp_iff] at ha
    have : ‖h a‖ = 0 := by rw [hh, ha]; rfl
    exact norm_eq_zero.1 this
  let h₁ : A ⧸ v.supp →+* H := Ideal.Quotient.lift v.supp h hsupp
  have hn1 : ∀ d, ‖h₁ d‖ = v.onQuot (le_refl v.supp) d := by
    intro d
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective d
    rw [Ideal.Quotient.lift_mk, onQuot_mk, hh]
  have inj : Function.Injective h₁ := by
    rw [injective_iff_map_eq_zero]
    intro d hd
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective d
    rw [Ideal.Quotient.eq_zero_iff_mem, Valuation.mem_supp_iff]
    have : ‖h₁ (Ideal.Quotient.mk _ a)‖ = 0 := by rw [hd, norm_zero]
    rw [hn1, onQuot_mk] at this
    exact_mod_cast this
  let h₂ : FractionRing (A ⧸ v.supp) →+* H := IsFractionRing.lift inj
  refine ⟨h₂.comp (WithAbs.equiv (fractionAbsoluteValue v)).toRingHom, ?_, ?_⟩
  · intro x
    obtain ⟨⟨a, s⟩, hy⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (A ⧸ v.supp))
      (WithAbs.ofAbs x)
    have e1 : ‖x‖ = fractionAbsoluteValue v (WithAbs.ofAbs x) := rfl
    have e2 : (h₂.comp (WithAbs.equiv (fractionAbsoluteValue v)).toRingHom) x = h₂ (WithAbs.ofAbs x) := rfl
    rw [e1, e2, ← hy, fractionAbsoluteValue_apply, fractionValuation_fraction_eq_mul_inv, IsFractionRing.lift_mk', norm_div, hn1, hn1]
    push_cast
    rw [div_eq_mul_inv]
  · ext a
    show h₂ (algebraMap (A ⧸ v.supp) (FractionRing (A ⧸ v.supp)) (Ideal.Quotient.mk _ a)) = h a
    rw [IsFractionRing.lift_algebraMap]
    rfl

end

section
variable {C N N' : Type u} [Field C] [NormedField N] [NormedField N'] [Algebra C N] [Algebra C N']

lemma nonneg_of_mem_tensorSpectrum {z : N ⊗[C] N' → ℝ} (hz : z ∈ Desingularization.LogResolution.AlgClosedValuedFields.tensorSpectrum C N N') (t : N ⊗[C] N') : 0 ≤ z t := by
  obtain ⟨hm, ha, ht⟩ := hz
  have h1 : z ((-1 : N) ⊗ₜ (1 : N')) = 1 := by rw [ht]; simp
  have hn : -t = ((-1 : N) ⊗ₜ (1 : N')) * t := by
    rw [TensorProduct.neg_tmul, ← Algebra.TensorProduct.one_def, neg_one_mul]
  have h0 : z 0 = 0 := by
    have := ht 0 0
    rw [TensorProduct.zero_tmul] at this
    rw [this]; simp
  have := ha t (-t)
  rw [add_neg_cancel, h0, hn, hm, h1, one_mul, max_self] at this
  exact this

noncomputable def tensorSpectrumValuation {z : N ⊗[C] N' → ℝ} (hz : z ∈ Desingularization.LogResolution.AlgClosedValuedFields.tensorSpectrum C N N') :
    Valuation (N ⊗[C] N') ℝ≥0 where
  toFun t := ⟨z t, nonneg_of_mem_tensorSpectrum hz t⟩
  map_zero' := NNReal.eq (by
    show z 0 = 0
    have := hz.2.2 0 0
    rw [TensorProduct.zero_tmul] at this
    simp [this])
  map_one' := NNReal.eq (by
    show z 1 = 1
    have := hz.2.2 1 1
    rw [← Algebra.TensorProduct.one_def] at this
    simp [this])
  map_mul' a b := NNReal.eq (by show z (a * b) = z a * z b; exact hz.1 a b)
  map_add_le_max' a b := by
    rcases le_total (z a) (z b) with h | h
    · exact le_max_of_le_right (NNReal.coe_le_coe.1
        (show z (a + b) ≤ z b from (hz.2.1 a b).trans (max_le h le_rfl)))
    · exact le_max_of_le_left (NNReal.coe_le_coe.1
        (show z (a + b) ≤ z a from (hz.2.1 a b).trans (max_le le_rfl h)))

end
end Desingularization.LogResolution.FiberSystems.GaussNorm

end FractionFieldValuation

section GaussNorm

open scoped NNReal

universe u
namespace Desingularization.LogResolution.FiberSystems.GaussNorm

section
variable {j : ℕ} {S : Type u} [NormedField S] [IsUltrametricDist S] (l : ℝ≥0)

noncomputable def weightedCoeffNorm (F : MvPolynomial (Fin j) S) (I : Fin j →₀ ℕ) : ℝ≥0 :=
  ‖F.coeff I‖₊ * l ^ I.degree

noncomputable def gaussNorm (F : MvPolynomial (Fin j) S) : ℝ≥0 := F.support.sup (weightedCoeffNorm l F)

lemma weightedCoeffNorm_le_gaussNorm (F : MvPolynomial (Fin j) S) (I : Fin j →₀ ℕ) : weightedCoeffNorm l F I ≤ gaussNorm l F := by
  by_cases h : I ∈ F.support
  · exact Finset.le_sup (f := weightedCoeffNorm l F) h
  · rw [MvPolynomial.notMem_support_iff] at h
    simp [weightedCoeffNorm, h]

lemma gaussNorm_le_of_forall_weightedCoeffNorm_le (F : MvPolynomial (Fin j) S) (C : ℝ≥0) (h : ∀ I, weightedCoeffNorm l F I ≤ C) : gaussNorm l F ≤ C :=
  Finset.sup_le fun I _ => h I

lemma gaussNorm_zero : gaussNorm l (0 : MvPolynomial (Fin j) S) = 0 := by simp [gaussNorm]

lemma gaussNorm_one : gaussNorm l (1 : MvPolynomial (Fin j) S) = 1 := by
  apply le_antisymm
  · apply gaussNorm_le_of_forall_weightedCoeffNorm_le
    intro I
    rw [weightedCoeffNorm, MvPolynomial.coeff_one]
    split_ifs with h
    · subst h; simp
    · simp
  · have := weightedCoeffNorm_le_gaussNorm l (1 : MvPolynomial (Fin j) S) 0
    simpa [weightedCoeffNorm] using this

lemma gaussNorm_add_le_max (F G : MvPolynomial (Fin j) S) : gaussNorm l (F + G) ≤ max (gaussNorm l F) (gaussNorm l G) := by
  apply gaussNorm_le_of_forall_weightedCoeffNorm_le
  intro I
  rw [weightedCoeffNorm, MvPolynomial.coeff_add]
  calc ‖F.coeff I + G.coeff I‖₊ * l ^ I.degree
      ≤ max ‖F.coeff I‖₊ ‖G.coeff I‖₊ * l ^ I.degree :=
        mul_le_mul_left (IsUltrametricDist.nnnorm_add_le_max _ _) _
    _ = max (weightedCoeffNorm l F I) (weightedCoeffNorm l G I) := by rw [weightedCoeffNorm, weightedCoeffNorm]; exact max_mul_of_nonneg _ _ (by positivity)
    _ ≤ max (gaussNorm l F) (gaussNorm l G) := max_le_max (weightedCoeffNorm_le_gaussNorm l F I) (weightedCoeffNorm_le_gaussNorm l G I)

lemma gaussNorm_mul_le (F G : MvPolynomial (Fin j) S) : gaussNorm l (F * G) ≤ gaussNorm l F * gaussNorm l G := by
  apply gaussNorm_le_of_forall_weightedCoeffNorm_le
  intro n
  rw [weightedCoeffNorm, MvPolynomial.coeff_mul]
  have hne : (Finset.HasAntidiagonal.antidiagonal n).Nonempty := ⟨(n, 0), by simp⟩
  obtain ⟨x, hx, hxe⟩ := Finset.exists_mem_eq_sup (Finset.HasAntidiagonal.antidiagonal n) hne
    (fun x => ‖F.coeff x.1 * G.coeff x.2‖₊)
  have h1 := Finset.nnnorm_sum_le_sup_nnnorm (Finset.HasAntidiagonal.antidiagonal n)
    (fun x => F.coeff x.1 * G.coeff x.2)
  rw [hxe] at h1
  replace hx := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
  calc ‖∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, F.coeff x.1 * G.coeff x.2‖₊ * l ^ n.degree
      ≤ ‖F.coeff x.1 * G.coeff x.2‖₊ * l ^ n.degree := mul_le_mul_left h1 _
    _ = weightedCoeffNorm l F x.1 * weightedCoeffNorm l G x.2 := by
        rw [weightedCoeffNorm, weightedCoeffNorm, ← hx, map_add, pow_add, nnnorm_mul]; ring
    _ ≤ gaussNorm l F * gaussNorm l G := mul_le_mul' (weightedCoeffNorm_le_gaussNorm l F _) (weightedCoeffNorm_le_gaussNorm l G _)

lemma gaussNorm_pos {F : MvPolynomial (Fin j) S} (hl : 0 < l) (hF : F ≠ 0) : 0 < gaussNorm l F := by
  obtain ⟨I, hI⟩ := (MvPolynomial.support_nonempty).2 hF
  refine lt_of_lt_of_le ?_ (weightedCoeffNorm_le_gaussNorm l F I)
  rw [MvPolynomial.mem_support_iff] at hI
  exact mul_pos (nnnorm_pos.2 hI) (pow_pos hl _)

lemma mem_support_of_weightedCoeffNorm_pos {F : MvPolynomial (Fin j) S} {I : Fin j →₀ ℕ} (h : 0 < weightedCoeffNorm l F I) : I ∈ F.support := by
  rw [MvPolynomial.mem_support_iff]
  intro h0
  simp [weightedCoeffNorm, h0] at h

lemma exists_weightedCoeffNorm_eq_gaussNorm_lex_max (hl : 0 < l) {F : MvPolynomial (Fin j) S} (hF : F ≠ 0) :
    ∃ I₀, weightedCoeffNorm l F I₀ = gaussNorm l F ∧ ∀ I, weightedCoeffNorm l F I = gaussNorm l F →
      (MonomialOrder.lex : MonomialOrder (Fin j)).toSyn I ≤
        (MonomialOrder.lex : MonomialOrder (Fin j)).toSyn I₀ := by
  classical
  have hne : (F.support.filter (fun I => weightedCoeffNorm l F I = gaussNorm l F)).Nonempty := by
    obtain ⟨I, hI, he⟩ := Finset.exists_mem_eq_sup F.support ((MvPolynomial.support_nonempty).2 hF) (weightedCoeffNorm l F)
    exact ⟨I, Finset.mem_filter.2 ⟨hI, he.symm⟩⟩
  obtain ⟨I₀, h0, hmax⟩ := Finset.exists_max_image _
    (fun I => (MonomialOrder.lex : MonomialOrder (Fin j)).toSyn I) hne
  refine ⟨I₀, (Finset.mem_filter.1 h0).2, fun I hI => hmax I (Finset.mem_filter.2 ⟨mem_support_of_weightedCoeffNorm_pos l ?_, hI⟩)⟩
  rw [hI]; exact gaussNorm_pos l hl hF

lemma mul_gaussNorm_le_gaussNorm_mul (hl : 0 < l) (F G : MvPolynomial (Fin j) S) : gaussNorm l F * gaussNorm l G ≤ gaussNorm l (F * G) := by
  classical
  by_cases hF : F = 0
  · simp [hF, gaussNorm_zero]
  by_cases hG : G = 0
  · simp [hG, gaussNorm_zero]
  obtain ⟨I₀, hI₀, hImax⟩ := exists_weightedCoeffNorm_eq_gaussNorm_lex_max l hl hF
  obtain ⟨J₀, hJ₀, hJmax⟩ := exists_weightedCoeffNorm_eq_gaussNorm_lex_max l hl hG
  set m : MonomialOrder (Fin j) := MonomialOrder.lex
  have pF := gaussNorm_pos l hl hF
  have pG := gaussNorm_pos l hl hG
  set n := I₀ + J₀ with hn
  set f := fun x : (Fin j →₀ ℕ) × (Fin j →₀ ℕ) => F.coeff x.1 * G.coeff x.2 with hf
  have hmem : (I₀, J₀) ∈ Finset.HasAntidiagonal.antidiagonal n :=
    Finset.HasAntidiagonal.mem_antidiagonal.2 rfl
  have hWeightedNormMul : weightedCoeffNorm l F I₀ * weightedCoeffNorm l G J₀ = ‖f (I₀, J₀)‖₊ * l ^ n.degree := by
    simp only [hf, weightedCoeffNorm, hn, map_add, pow_add, nnnorm_mul]; ring
  have hlt : ∀ x ∈ (Finset.HasAntidiagonal.antidiagonal n).erase (I₀, J₀),
      ‖f x‖₊ < ‖f (I₀, J₀)‖₊ := by
    intro x hx
    obtain ⟨hne, hx⟩ := Finset.mem_erase.1 hx
    replace hx := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    have e : ‖f x‖₊ * l ^ n.degree = weightedCoeffNorm l F x.1 * weightedCoeffNorm l G x.2 := by
      simp only [hf, weightedCoeffNorm, ← hx, map_add, pow_add, nnnorm_mul]; ring
    refine lt_of_mul_lt_mul_right (a := l ^ n.degree) ?_ bot_le
    rw [e, ← hWeightedNormMul, hI₀, hJ₀]
    by_contra hge
    rw [not_lt] at hge
    have h1 : weightedCoeffNorm l F x.1 = gaussNorm l F := by
      by_contra h1
      have h1' : weightedCoeffNorm l F x.1 < gaussNorm l F := lt_of_le_of_ne (weightedCoeffNorm_le_gaussNorm l F _) h1
      have : weightedCoeffNorm l F x.1 * weightedCoeffNorm l G x.2 < gaussNorm l F * gaussNorm l G :=
        calc weightedCoeffNorm l F x.1 * weightedCoeffNorm l G x.2 ≤ weightedCoeffNorm l F x.1 * gaussNorm l G := by gcongr; exact weightedCoeffNorm_le_gaussNorm l G _
          _ < gaussNorm l F * gaussNorm l G := mul_lt_mul_of_pos_right h1' pG
      exact absurd hge (not_le.2 this)
    have h2 : weightedCoeffNorm l G x.2 = gaussNorm l G := by
      by_contra h2
      have h2' : weightedCoeffNorm l G x.2 < gaussNorm l G := lt_of_le_of_ne (weightedCoeffNorm_le_gaussNorm l G _) h2
      have : weightedCoeffNorm l F x.1 * weightedCoeffNorm l G x.2 < gaussNorm l F * gaussNorm l G :=
        calc weightedCoeffNorm l F x.1 * weightedCoeffNorm l G x.2 ≤ gaussNorm l F * weightedCoeffNorm l G x.2 := by gcongr; exact weightedCoeffNorm_le_gaussNorm l F _
          _ < gaussNorm l F * gaussNorm l G := mul_lt_mul_of_pos_left h2' pF
      exact absurd hge (not_le.2 this)
    have a1 := hImax x.1 h1
    have a2 := hJmax x.2 h2
    have hs : m.toSyn x.1 + m.toSyn x.2 = m.toSyn I₀ + m.toSyn J₀ := by
      rw [← map_add, ← map_add, hx]
    have e1 : m.toSyn x.1 = m.toSyn I₀ := by
      by_contra h
      have := add_lt_add_of_lt_of_le (lt_of_le_of_ne a1 h) a2
      rw [hs] at this
      exact lt_irrefl _ this
    have e1' : x.1 = I₀ := m.toSyn.injective e1
    have e2' : x.2 = J₀ := by
      have h3 := hx
      rw [hn, e1'] at h3
      exact add_left_cancel h3
    exact hne (Prod.ext e1' e2')
  have hpos : (⊥ : ℝ≥0) < ‖f (I₀, J₀)‖₊ := by
    rw [bot_eq_zero]
    apply nnnorm_pos.2
    apply mul_ne_zero
    · exact MvPolynomial.mem_support_iff.1 (mem_support_of_weightedCoeffNorm_pos l (by rw [hI₀]; exact pF))
    · exact MvPolynomial.mem_support_iff.1 (mem_support_of_weightedCoeffNorm_pos l (by rw [hJ₀]; exact pG))
  have hrest : ‖∑ x ∈ (Finset.HasAntidiagonal.antidiagonal n).erase (I₀, J₀), f x‖₊ <
      ‖f (I₀, J₀)‖₊ :=
    lt_of_le_of_lt (Finset.nnnorm_sum_le_sup_nnnorm _ _) ((Finset.sup_lt_iff hpos).2 hlt)
  have hc : ‖(F * G).coeff n‖₊ = ‖f (I₀, J₀)‖₊ := by
    rw [MvPolynomial.coeff_mul]
    change ‖∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, f x‖₊ = _
    rw [← Finset.add_sum_erase _ _ hmem,
      IsUltrametricDist.nnnorm_add_eq_max_of_nnnorm_ne_nnnorm (ne_of_gt hrest), max_eq_left hrest.le]
  calc gaussNorm l F * gaussNorm l G = weightedCoeffNorm l (F * G) n := by rw [← hI₀, ← hJ₀, hWeightedNormMul, weightedCoeffNorm, hc]
    _ ≤ gaussNorm l (F * G) := weightedCoeffNorm_le_gaussNorm l _ n

noncomputable def gaussValuation (hl : 0 < l) : Valuation (MvPolynomial (Fin j) S) ℝ≥0 where
  toFun := gaussNorm l
  map_zero' := gaussNorm_zero l
  map_one' := gaussNorm_one l
  map_mul' F G := le_antisymm (gaussNorm_mul_le l F G) (mul_gaussNorm_le_gaussNorm_mul l hl F G)
  map_add_le_max' := gaussNorm_add_le_max l

end
end Desingularization.LogResolution.FiberSystems.GaussNorm

end GaussNorm

section GaussPointTensorSpectrum

open scoped NNReal TensorProduct

universe u
namespace Desingularization.LogResolution.FiberSystems.GaussNorm

section
variable {j : ℕ} {S : Type u} [NormedField S] [IsUltrametricDist S] (l : ℝ≥0)

lemma gaussNorm_C (s : S) : gaussNorm l (MvPolynomial.C s : MvPolynomial (Fin j) S) = ‖s‖₊ := by
  apply le_antisymm
  · apply gaussNorm_le_of_forall_weightedCoeffNorm_le
    intro I
    rw [weightedCoeffNorm, MvPolynomial.coeff_C]
    split_ifs with h
    · subst h; simp
    · simp
  · have := weightedCoeffNorm_le_gaussNorm l (MvPolynomial.C s : MvPolynomial (Fin j) S) 0
    simpa [weightedCoeffNorm] using this

lemma gaussNorm_X (m : Fin j) : gaussNorm l (MvPolynomial.X m : MvPolynomial (Fin j) S) = l := by
  apply le_antisymm
  · apply gaussNorm_le_of_forall_weightedCoeffNorm_le
    intro I
    rw [weightedCoeffNorm, MvPolynomial.coeff_X']
    split_ifs with h
    · subst h; simp
    · simp
  · have := weightedCoeffNorm_le_gaussNorm l (MvPolynomial.X m : MvPolynomial (Fin j) S) (Finsupp.single m 1)
    simpa [weightedCoeffNorm] using this

end

section
variable {E : Type u} [NormedField E]

lemma tmul_one_eq_one_tmul_of_mem (Kh : Subfield E) {a : E} (ha : a ∈ Kh) :
    a ⊗ₜ[Kh] (1 : E) = (1 : E) ⊗ₜ[Kh] a := by
  have h := TensorProduct.smul_tmul (R := Kh) (⟨a, ha⟩ : Kh) (1 : E) (1 : E)
  simp only [Algebra.smul_def, mul_one] at h
  exact h

theorem exists_isGaussPoint_realizing_tensorSpectrum (hAmb : Desingularization.NonarchimedeanAnalysis.ExistsIsometricCompleteAlgClosed.{u}) (Kh : Subfield E) (j : ℕ) {l : ℝ} (hl : 0 < l)
    {z : E ⊗[Kh] E → ℝ} (hz : z ∈ Desingularization.LogResolution.AlgClosedValuedFields.tensorSpectrum Kh E E) :
    ∃ (H : Type u) (_ : NormedField H) (_ : IsUltrametricDist H) (_ : CompleteSpace H)
      (_ : IsAlgClosed H) (Om : Subfield H) (ι₁ ι₂ : E →+* H) (x : Fin j → H),
      IsAlgClosed Om ∧ IsClosed (Om : Set H) ∧ (IsIsometric ι₁ ∧ IsIsometric ι₂) ∧ (∀ a, ι₁ a ∈ Om ∧ ι₂ a ∈ Om) ∧
      (∀ a ∈ Kh, ι₁ a = ι₂ a) ∧
      (∀ (n : ℕ) (a b : Fin n → E), z (∑ i, a i ⊗ₜ b i) = ‖∑ i, ι₁ (a i) * ι₂ (b i)‖) ∧
      IsGaussPoint Om l x := by
  classical
  obtain ⟨S, iS, uS, cS, aS, f0, hf0⟩ := hAmb (normedFractionField (tensorSpectrumValuation hz))
  set lN : ℝ≥0 := ⟨l, hl.le⟩ with hlN_def
  have hlN : 0 < lN := hl
  obtain ⟨H, iH, uH, cH, aH, f1, hf1⟩ := hAmb (normedFractionField (gaussValuation (j := j) (S := S) lN hlN))
  set Ψ1 : MvPolynomial (Fin j) S →+* H := f1.comp (toNormedFractionField (gaussValuation (j := j) (S := S) lN hlN)) with hΨ1_def
  have hΨ1 : ∀ F, ‖Ψ1 F‖ = gaussNorm lN F := fun F => by
    simp only [Ψ1, RingHom.comp_apply, hf1, norm_toNormedFractionField]; rfl
  set φ : S →+* H := Ψ1.comp MvPolynomial.C with hφ_def
  have hφ : ∀ s, ‖φ s‖ = ‖s‖ := fun s => by
    simp only [φ, RingHom.comp_apply, hΨ1, gaussNorm_C]; rfl
  set Ψ0 : E ⊗[Kh] E →+* H := φ.comp (f0.comp (toNormedFractionField (tensorSpectrumValuation hz))) with hΨ0_def
  have hΨ0 : ∀ t, ‖Ψ0 t‖ = z t := fun t => by
    simp only [Ψ0, RingHom.comp_apply, hφ, hf0, norm_toNormedFractionField]; rfl
  refine ⟨H, iH, uH, cH, aH, φ.fieldRange, Ψ0.comp Algebra.TensorProduct.includeLeftRingHom,
    Ψ0.comp (Algebra.TensorProduct.includeRight : E →ₐ[Kh] E ⊗[Kh] E).toRingHom,
    fun m => Ψ1 (MvPolynomial.X m), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact IsAlgClosed.of_ringEquiv S _ φ.rangeRestrictFieldEquiv
  · have hiso : Isometry φ := AddMonoidHomClass.isometry_of_norm φ hφ
    rw [RingHom.coe_fieldRange]
    exact hiso.isUniformInducing.isComplete_range.isClosed
  · constructor
    · intro a
      simp [hΨ0, hz.2.2]
    · intro a
      simp [hΨ0, hz.2.2]
  · intro a
    exact ⟨RingHom.mem_fieldRange.2 ⟨_, rfl⟩, RingHom.mem_fieldRange.2 ⟨_, rfl⟩⟩
  · intro a ha
    simp only [RingHom.comp_apply, Algebra.TensorProduct.includeLeftRingHom_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply]
    rw [tmul_one_eq_one_tmul_of_mem Kh ha]
  · intro n a b
    rw [← hΨ0, map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    simp only [RingHom.comp_apply, Algebra.TensorProduct.includeLeftRingHom_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Algebra.TensorProduct.includeRight_apply, ← map_mul,
      Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  · refine ⟨fun m => by rw [hΨ1, gaussNorm_X]; rfl, ?_⟩
    intro F hF I
    choose c hc using fun I => RingHom.mem_fieldRange.1 (hF I)
    set F₀ : MvPolynomial (Fin j) S := ∑ I ∈ F.support, MvPolynomial.monomial I (c I) with hF₀
    have hev : Ψ1 F₀ = MvPolynomial.eval (fun m => Ψ1 (MvPolynomial.X m)) F := by
      have h1 : Ψ1 = MvPolynomial.eval₂Hom φ (fun m => Ψ1 (MvPolynomial.X m)) := by
        apply MvPolynomial.ringHom_ext
        · intro s; simp [φ]
        · intro m; simp
      conv_rhs => rw [MvPolynomial.as_sum F]
      rw [h1, hF₀, map_sum, map_sum]
      apply Finset.sum_congr rfl
      intro I _
      rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial, MvPolynomial.eval_monomial, hc]
      simp only [MvPolynomial.eval₂_X]
    by_cases hI : I ∈ F.support
    · have hcoeff : F₀.coeff I = c I := by
        simp [F₀, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, hI]
      have h2 := weightedCoeffNorm_le_gaussNorm lN F₀ I
      rw [weightedCoeffNorm, hcoeff] at h2
      rw [← hev, hΨ1, ← hc I, hφ]
      have h3 := NNReal.coe_le_coe.2 h2
      push_cast at h3
      exact h3
    · rw [MvPolynomial.notMem_support_iff.1 hI, norm_zero, zero_mul]
      exact norm_nonneg _

end

end Desingularization.LogResolution.FiberSystems.GaussNorm

end GaussPointTensorSpectrum
