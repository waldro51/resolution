module

public import Desingularization.LogResolution.UniformizationStates.TensorSpectrum

@[expose] public section

section MultiplicativeUltrametricSeminorm

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.TowerConnectedness
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {R : Type u} [CommRing R]

structure IsMultiplicativeUltrametricSeminorm (x : R → ℝ) : Prop where
  mul : ∀ a b, x (a * b) = x a * x b
  add : ∀ a b, x (a + b) ≤ max (x a) (x b)
  one : x 1 = 1
  zero : x 0 = 0
  nonneg : ∀ a, 0 ≤ x a
  neg : ∀ a, x (-a) = x a

theorem IsMultiplicativeUltrametricSeminorm.le_max_apply_sub {x : R → ℝ} (hx : IsMultiplicativeUltrametricSeminorm x) (a b : R) : x a ≤ max (x b) (x (a - b)) := by
  have h := hx.add b (a - b)
  rwa [add_sub_cancel] at h

theorem IsMultiplicativeUltrametricSeminorm.eq_of_apply_sub_eq_zero {x : R → ℝ} (hx : IsMultiplicativeUltrametricSeminorm x) {a b : R} (h : x (a - b) = 0) : x a = x b := by
  have h1 := hx.le_max_apply_sub a b
  have h2 := hx.le_max_apply_sub b a
  rw [← neg_sub, hx.neg, h] at h2
  rw [h] at h1
  exact le_antisymm (h1.trans (max_le le_rfl (hx.nonneg b)))
    (h2.trans (max_le le_rfl (hx.nonneg a)))

def kerIdeal (x : R → ℝ) (hx : IsMultiplicativeUltrametricSeminorm x) : Ideal R where
  carrier := {r | x r = 0}
  add_mem' := by
    intro a b ha hb
    exact le_antisymm ((hx.add a b).trans (by simp only [Set.mem_setOf_eq] at ha hb; simp [ha, hb]))
      (hx.nonneg _)
  zero_mem' := hx.zero
  smul_mem' := by
    intro c a ha
    simp only [Set.mem_setOf_eq] at ha ⊢
    rw [smul_eq_mul, hx.mul, ha, mul_zero]

theorem mem_kerIdeal {x : R → ℝ} {hx : IsMultiplicativeUltrametricSeminorm x} {r : R} : r ∈ kerIdeal x hx ↔ x r = 0 := Iff.rfl

instance instIsPrimeKerIdeal (x : R → ℝ) (hx : IsMultiplicativeUltrametricSeminorm x) : (kerIdeal x hx).IsPrime where
  ne_top' := by
    intro h
    have : (1 : R) ∈ kerIdeal x hx := h ▸ Submodule.mem_top
    rw [mem_kerIdeal, hx.one] at this
    exact one_ne_zero this
  mem_or_mem' := by
    intro a b h
    rw [mem_kerIdeal, hx.mul] at h
    rcases mul_eq_zero.1 h with h | h
    · exact Or.inl h
    · exact Or.inr h

variable (x : R → ℝ) (hx : IsMultiplicativeUltrametricSeminorm x)

noncomputable def valueOnQuotient : R ⧸ kerIdeal x hx → ℝ := fun d => x (Function.surjInv Ideal.Quotient.mk_surjective d)

variable {x}

theorem valueOnQuotient_mk (r : R) : valueOnQuotient x hx (Ideal.Quotient.mk _ r) = x r := by
  unfold valueOnQuotient
  apply hx.eq_of_apply_sub_eq_zero
  have h := Function.surjInv_eq (f := Ideal.Quotient.mk (kerIdeal x hx)) Ideal.Quotient.mk_surjective
    (Ideal.Quotient.mk _ r)
  rw [Ideal.Quotient.eq] at h
  exact h

theorem valueOnQuotient_mul (a b : R ⧸ kerIdeal x hx) : valueOnQuotient x hx (a * b) = valueOnQuotient x hx a * valueOnQuotient x hx b := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← map_mul, valueOnQuotient_mk, valueOnQuotient_mk, valueOnQuotient_mk, hx.mul]

theorem valueOnQuotient_add_le (a b : R ⧸ kerIdeal x hx) :
    valueOnQuotient x hx (a + b) ≤ max (valueOnQuotient x hx a) (valueOnQuotient x hx b) := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← map_add, valueOnQuotient_mk, valueOnQuotient_mk, valueOnQuotient_mk]
  exact hx.add a b

theorem valueOnQuotient_nonneg (a : R ⧸ kerIdeal x hx) : 0 ≤ valueOnQuotient x hx a := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [valueOnQuotient_mk]
  exact hx.nonneg a

theorem valueOnQuotient_eq_zero (a : R ⧸ kerIdeal x hx) : valueOnQuotient x hx a = 0 ↔ a = 0 := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  rw [valueOnQuotient_mk, Ideal.Quotient.eq_zero_iff_mem, mem_kerIdeal]

theorem valueOnQuotient_pos {a : R ⧸ kerIdeal x hx} (h : a ≠ 0) : 0 < valueOnQuotient x hx a :=
  lt_of_le_of_ne (valueOnQuotient_nonneg hx a) (Ne.symm ((valueOnQuotient_eq_zero hx a).not.2 h))

end
end Desingularization.LogResolution.AlgClosedValuedFields.TowerConnectedness

end MultiplicativeUltrametricSeminorm

universe u
namespace Desingularization.LogResolution.AlgClosedValuedFields.TowerConnectedness
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis

section
variable {R : Type u} [CommRing R] {x : R → ℝ} (hx : IsMultiplicativeUltrametricSeminorm x)

noncomputable def fractionFieldValue (q : FractionRing (R ⧸ kerIdeal x hx)) : ℝ :=
  valueOnQuotient x hx (Classical.choose (IsFractionRing.div_surjective (A := R ⧸ kerIdeal x hx) q)) /
    valueOnQuotient x hx (Classical.choose (Classical.choose_spec
      (IsFractionRing.div_surjective (A := R ⧸ kerIdeal x hx) q)))

theorem fractionFieldValue_algebraMap_div (a b : R ⧸ kerIdeal x hx) (hb : b ≠ 0) :
    fractionFieldValue hx (algebraMap (R ⧸ kerIdeal x hx) (FractionRing (R ⧸ kerIdeal x hx)) a /
      algebraMap (R ⧸ kerIdeal x hx) (FractionRing (R ⧸ kerIdeal x hx)) b) =
      valueOnQuotient x hx a / valueOnQuotient x hx b := by
  unfold fractionFieldValue
  set q := algebraMap (R ⧸ kerIdeal x hx) (FractionRing (R ⧸ kerIdeal x hx)) a /
    algebraMap (R ⧸ kerIdeal x hx) (FractionRing (R ⧸ kerIdeal x hx)) b
  obtain ⟨hb', hq⟩ := Classical.choose_spec (Classical.choose_spec
    (IsFractionRing.div_surjective (A := R ⧸ kerIdeal x hx) q))
  set a' := Classical.choose (IsFractionRing.div_surjective (A := R ⧸ kerIdeal x hx) q)
  set b' := Classical.choose (Classical.choose_spec
    (IsFractionRing.div_surjective (A := R ⧸ kerIdeal x hx) q))
  have hb'0 : b' ≠ 0 := nonZeroDivisors.ne_zero hb'
  have inj := IsFractionRing.injective (R ⧸ kerIdeal x hx) (FractionRing (R ⧸ kerIdeal x hx))
  have hB : algebraMap (R ⧸ kerIdeal x hx) (FractionRing (R ⧸ kerIdeal x hx)) b ≠ 0 :=
    fun h => hb (inj (h.trans (map_zero _).symm))
  have hB' : algebraMap (R ⧸ kerIdeal x hx) (FractionRing (R ⧸ kerIdeal x hx)) b' ≠ 0 :=
    fun h => hb'0 (inj (h.trans (map_zero _).symm))
  have e : a' * b = a * b' := by
    apply inj
    rw [map_mul, map_mul]
    have := hq
    rw [div_eq_div_iff hB' hB] at this
    exact this
  have h1 := congrArg (valueOnQuotient x hx) e
  rw [valueOnQuotient_mul, valueOnQuotient_mul] at h1
  rw [div_eq_div_iff (valueOnQuotient_pos hx hb'0).ne' (valueOnQuotient_pos hx hb).ne']
  exact h1

theorem exists_eq_algebraMap_div (q : FractionRing (R ⧸ kerIdeal x hx)) :
    ∃ a b : R ⧸ kerIdeal x hx, b ≠ 0 ∧
      q = algebraMap (R ⧸ kerIdeal x hx) (FractionRing (R ⧸ kerIdeal x hx)) a /
        algebraMap (R ⧸ kerIdeal x hx) (FractionRing (R ⧸ kerIdeal x hx)) b := by
  obtain ⟨a, b, hb, h⟩ := IsFractionRing.div_surjective (A := R ⧸ kerIdeal x hx) q
  exact ⟨a, b, nonZeroDivisors.ne_zero hb, h.symm⟩

theorem fractionFieldValue_mul (q r : FractionRing (R ⧸ kerIdeal x hx)) : fractionFieldValue hx (q * r) = fractionFieldValue hx q * fractionFieldValue hx r := by
  obtain ⟨a, b, hb, rfl⟩ := exists_eq_algebraMap_div hx q
  obtain ⟨c, d, hd, rfl⟩ := exists_eq_algebraMap_div hx r
  rw [div_mul_div_comm, ← map_mul, ← map_mul, fractionFieldValue_algebraMap_div hx _ _ (mul_ne_zero hb hd), fractionFieldValue_algebraMap_div hx _ _ hb,
    fractionFieldValue_algebraMap_div hx _ _ hd, valueOnQuotient_mul, valueOnQuotient_mul, div_mul_div_comm]

theorem fractionFieldValue_add_le (q r : FractionRing (R ⧸ kerIdeal x hx)) :
    fractionFieldValue hx (q + r) ≤ max (fractionFieldValue hx q) (fractionFieldValue hx r) := by
  obtain ⟨a, b, hb, rfl⟩ := exists_eq_algebraMap_div hx q
  obtain ⟨c, d, hd, rfl⟩ := exists_eq_algebraMap_div hx r
  have inj := IsFractionRing.injective (R ⧸ kerIdeal x hx) (FractionRing (R ⧸ kerIdeal x hx))
  have hB : algebraMap (R ⧸ kerIdeal x hx) (FractionRing (R ⧸ kerIdeal x hx)) b ≠ 0 :=
    fun h => hb (inj (h.trans (map_zero _).symm))
  have hD : algebraMap (R ⧸ kerIdeal x hx) (FractionRing (R ⧸ kerIdeal x hx)) d ≠ 0 :=
    fun h => hd (inj (h.trans (map_zero _).symm))
  rw [div_add_div _ _ hB hD, ← map_mul, ← map_mul, ← map_mul, ← map_add,
    fractionFieldValue_algebraMap_div hx _ _ (mul_ne_zero hb hd), fractionFieldValue_algebraMap_div hx _ _ hb, fractionFieldValue_algebraMap_div hx _ _ hd]
  have pb := valueOnQuotient_pos hx hb
  have pd := valueOnQuotient_pos hx hd
  rw [valueOnQuotient_mul, div_le_iff₀ (mul_pos pb pd)]
  refine (valueOnQuotient_add_le hx _ _).trans ?_
  rw [valueOnQuotient_mul, valueOnQuotient_mul, max_mul_of_nonneg _ _ (mul_pos pb pd).le]
  refine max_le_max (le_of_eq ?_) (le_of_eq ?_)
  · field_simp
  · field_simp

theorem fractionFieldValue_nonneg (q : FractionRing (R ⧸ kerIdeal x hx)) : 0 ≤ fractionFieldValue hx q := by
  obtain ⟨a, b, hb, rfl⟩ := exists_eq_algebraMap_div hx q
  rw [fractionFieldValue_algebraMap_div hx _ _ hb]
  exact div_nonneg (valueOnQuotient_nonneg hx a) (valueOnQuotient_nonneg hx b)

theorem fractionFieldValue_eq_zero (q : FractionRing (R ⧸ kerIdeal x hx)) : fractionFieldValue hx q = 0 ↔ q = 0 := by
  obtain ⟨a, b, hb, rfl⟩ := exists_eq_algebraMap_div hx q
  have inj := IsFractionRing.injective (R ⧸ kerIdeal x hx) (FractionRing (R ⧸ kerIdeal x hx))
  have hB : algebraMap (R ⧸ kerIdeal x hx) (FractionRing (R ⧸ kerIdeal x hx)) b ≠ 0 :=
    fun h => hb (inj (h.trans (map_zero _).symm))
  rw [fractionFieldValue_algebraMap_div hx _ _ hb, div_eq_zero_iff, div_eq_zero_iff, valueOnQuotient_eq_zero, valueOnQuotient_eq_zero]
  constructor
  · rintro (h | h)
    · rw [h, map_zero]; exact Or.inl rfl
    · exact absurd h hb
  · rintro (h | h)
    · exact Or.inl (inj (h.trans (map_zero _).symm))
    · exact absurd h hB

noncomputable def fractionFieldAbsoluteValue : AbsoluteValue (FractionRing (R ⧸ kerIdeal x hx)) ℝ where
  toFun := fractionFieldValue hx
  map_mul' := fractionFieldValue_mul hx
  nonneg' := fractionFieldValue_nonneg hx
  eq_zero' := fractionFieldValue_eq_zero hx
  add_le' q r := (fractionFieldValue_add_le hx q r).trans (max_le_add_of_nonneg (fractionFieldValue_nonneg hx q) (fractionFieldValue_nonneg hx r))

noncomputable instance instNormedFieldFractionField : NormedField (FractionRing (R ⧸ kerIdeal x hx)) :=
  (fractionFieldAbsoluteValue hx).toNormedField

theorem norm_eq_fractionFieldValue (q : FractionRing (R ⧸ kerIdeal x hx)) : ‖q‖ = fractionFieldValue hx q := rfl

instance instIsUltrametricDistFractionField : IsUltrametricDist (FractionRing (R ⧸ kerIdeal x hx)) :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm (fun q r => fractionFieldValue_add_le hx q r)

noncomputable def toResidueField : R →+* FractionRing (R ⧸ kerIdeal x hx) :=
  (algebraMap (R ⧸ kerIdeal x hx) (FractionRing (R ⧸ kerIdeal x hx))).comp (Ideal.Quotient.mk _)

theorem norm_toResidueField (r : R) : ‖toResidueField hx r‖ = x r := by
  have : toResidueField hx r = algebraMap (R ⧸ kerIdeal x hx) (FractionRing (R ⧸ kerIdeal x hx))
      (Ideal.Quotient.mk _ r) / algebraMap (R ⧸ kerIdeal x hx) (FractionRing (R ⧸ kerIdeal x hx)) 1 := by
    rw [map_one, div_one]; rfl
  rw [this, norm_eq_fractionFieldValue, fractionFieldValue_algebraMap_div hx _ _ one_ne_zero, valueOnQuotient_mk, ← map_one (Ideal.Quotient.mk (kerIdeal x hx)),
    valueOnQuotient_mk, hx.one, div_one]

theorem exists_eq_toResidueField_div (q : FractionRing (R ⧸ kerIdeal x hx)) :
    ∃ a b : R, x b ≠ 0 ∧ q = toResidueField hx a / toResidueField hx b := by
  obtain ⟨a, b, hb, rfl⟩ := exists_eq_algebraMap_div hx q
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  refine ⟨a, b, ?_, rfl⟩
  rw [← valueOnQuotient_mk hx]
  exact (valueOnQuotient_pos hx hb).ne'

end
end Desingularization.LogResolution.AlgClosedValuedFields.TowerConnectedness
