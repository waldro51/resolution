module

public import Desingularization.LogResolution.IsometricExtensions.UnipotentInvariants
public import Desingularization.LogResolution.UniformizationStates.WeightedCoeffSize

@[expose] public section

section MonicInvariantDegree

universe u
namespace Desingularization.LogResolution.FiberSystems.UnipotentInvariants

open Polynomial

section
variable {κ A : Type*} [Field κ] [CommRing A] [IsDomain A] [Algebra κ A] {γ : A →ₐ[κ] A[X]}

theorem natCast_ne_zero_of_not_dvd (p : ℕ) [CharP κ p] {c : ℕ} (hc : ¬ p ∣ c) : (c : A) ≠ 0 := by
  rw [← map_natCast (algebraMap κ A)]
  intro h
  exact hc ((CharP.cast_eq_zero_iff κ p c).1 ((map_eq_zero_iff _ (algebraMap κ A).injective).1 h))

theorem natDegree_apply_coeff_le_and_coeff_eq (hH : ∀ f l n, (γ ((γ f).coeff n)).coeff l = ((l + n).choose l : A) * (γ f).coeff (l + n))
    (f : A) {l : ℕ} (hl : l ≤ (γ f).natDegree) :
    (γ ((γ f).coeff l)).natDegree ≤ (γ f).natDegree - l ∧
      (γ ((γ f).coeff l)).coeff ((γ f).natDegree - l) = (((γ f).natDegree).choose l : A) * (γ f).leadingCoeff := by
  constructor
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro j hj
    rw [hH, coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
  · rw [hH, Nat.sub_add_cancel hl, Nat.choose_symm hl]; rfl

theorem natDegree_apply_coeff_eq_of_not_dvd_choose (p : ℕ) [CharP κ p]
    (h0 : ∀ f, (γ f).coeff 0 = f)
    (hH : ∀ f l n, (γ ((γ f).coeff n)).coeff l = ((l + n).choose l : A) * (γ f).coeff (l + n))
    (f : A) (hf : f ≠ 0) {l : ℕ} (hl : l ≤ (γ f).natDegree) (hc : ¬ p ∣ ((γ f).natDegree).choose l) :
    (γ ((γ f).coeff l)).natDegree = (γ f).natDegree - l := by
  obtain ⟨h1, h2⟩ := natDegree_apply_coeff_le_and_coeff_eq hH f hl
  refine le_antisymm h1 (le_natDegree_of_ne_zero ?_)
  rw [h2]
  refine mul_ne_zero (natCast_ne_zero_of_not_dvd (κ := κ) (A := A) p hc) (leadingCoeff_ne_zero.2 fun h => hf ?_)
  rw [← h0 f, h, coeff_zero]

theorem apply_coeff_eq_C_of_natDegree_le (h0 : ∀ f, (γ f).coeff 0 = f)
    (hH : ∀ f l n, (γ ((γ f).coeff n)).coeff l = ((l + n).choose l : A) * (γ f).coeff (l + n))
    (f : A) {d : ℕ} (hd : (γ f).natDegree ≤ d) : γ ((γ f).coeff d) = C ((γ f).coeff d) := by
  ext j
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [h0, coeff_C_zero]
  · rw [hH, coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, coeff_C, if_neg (by omega)]

end

section
variable {κ A : Type u} [Field κ] [CommRing A] [IsDomain A] [Algebra κ A] {γ : A →ₐ[κ] A[X]}

theorem not_dvd_of_modEq {p a b : ℕ} (h : a ≡ b [MOD p]) (hb : ¬ p ∣ b) : ¬ p ∣ a :=
  fun hd => hb ((Nat.ModEq.dvd_iff h (dvd_refl p)).1 hd)

theorem dvd_natDegree_of_minimal (p : ℕ) [hp : Fact p.Prime] [CharP κ p]
    (h0 : ∀ f, (γ f).coeff 0 = f)
    (hH : ∀ f l n, (γ ((γ f).coeff n)).coeff l = ((l + n).choose l : A) * (γ f).coeff (l + n))
    (q : ℕ) (hq : 0 < q) (hqf : ∃ f, (γ f).natDegree = q)
    (hmin : ∀ d, 0 < d → d < q → ∀ f, (γ f).natDegree ≠ d) : ∀ f, q ∣ (γ f).natDegree := by
  obtain ⟨f₀, hf₀⟩ := hqf
  have hf₀0 : f₀ ≠ 0 := by rintro rfl; simp at hf₀; omega
  obtain ⟨e, r, hr, hqr⟩ := Nat.exists_eq_pow_mul_and_not_dvd hq.ne' p hp.out.one_lt.ne'
  have hr1 : r = 1 := by
    by_contra hne
    have hr0 : r ≠ 0 := by rintro rfl; simp at hqr; omega
    have hpe : 0 < p ^ e := pow_pos hp.out.pos e
    have hlt : p ^ e < q := by rw [hqr]; exact lt_mul_of_one_lt_right hpe (by omega)
    have hc : ¬ p ∣ q.choose (p ^ e) := by
      rw [hqr]; exact not_dvd_of_modEq (Desingularization.LogResolution.AlgClosedValuedFields.WeierstrassDivision.choose_prime_pow_mul_modEq e r) hr
    have := natDegree_apply_coeff_eq_of_not_dvd_choose p h0 hH f₀ hf₀0 (l := p ^ e) (by omega) (by rw [hf₀]; exact hc)
    rw [hf₀] at this
    exact hmin (q - p ^ e) (by omega) (by omega) _ this
  rw [hr1, mul_one] at hqr
  intro f
  by_cases hf : f = 0
  · subst hf; simp
  set d := (γ f).natDegree with hd
  by_contra hndvd
  have hrd : d % q ≠ 0 := fun h => hndvd (Nat.dvd_of_mod_eq_zero h)
  have hdq := Nat.div_add_mod d q
  have hrlt : d % q < q := Nat.mod_lt _ hq
  have hc : ¬ p ∣ d.choose (q * (d / q)) := by
    have h := Desingularization.LogResolution.AlgClosedValuedFields.WeierstrassDivision.choose_prime_pow_mul_add_modEq_one (p := p) e (d / q) (d % q) (by rw [← hqr]; exact hrlt)
    rw [← hqr, hdq] at h
    exact not_dvd_of_modEq h (Nat.Prime.not_dvd_one hp.out)
  have hle : q * (d / q) ≤ d := Nat.mul_div_le d q
  have := natDegree_apply_coeff_eq_of_not_dvd_choose p h0 hH f hf hle hc
  exact hmin (d % q) (by omega) hrlt _ (by rw [this]; omega)

theorem exists_apply_monic_natDegree_eq (h0 : ∀ f, (γ f).coeff 0 = f) (hH : ∀ f l n, (γ ((γ f).coeff n)).coeff l = ((l + n).choose l : A) * (γ f).coeff (l + n))
    (Γ' : Subgroup (A ≃ₐ[κ] A)) (hcomm : ∀ g ∈ Γ', ∀ f n, (γ (g f)).coeff n = g ((γ f).coeff n))
    (o : A →ₐ[κ] κ) (hd : HasDenseOrbit Γ' o) {F : ℕ → Submodule κ A} (hF : IsUnipotentFiltration Γ' F)
    (q : ℕ) (hq : 0 < q) (hqf : ∃ f, (γ f).natDegree = q) : ∃ S, (γ S).Monic ∧ (γ S).natDegree = q := by
  let I : Submodule κ A :=
    { carrier := {x | ∃ f, (γ f).natDegree ≤ q ∧ (γ f).coeff q = x}
      add_mem' := by
        rintro _ _ ⟨f, hf, rfl⟩ ⟨f', hf', rfl⟩
        exact ⟨f + f', by rw [map_add]; exact (natDegree_add_le _ _).trans (max_le hf hf'),
          by rw [map_add, coeff_add]⟩
      zero_mem' := ⟨0, by simp, by simp⟩
      smul_mem' := by
        rintro c _ ⟨f, hf, rfl⟩
        exact ⟨c • f, by rw [map_smul]; exact (natDegree_smul_le _ _).trans hf, by rw [map_smul, Polynomial.coeff_smul]⟩ }
  have hmap : ∀ g ∈ Γ', ∀ f, γ (g f) = (γ f).map (g : A →+* A) := fun g hg f => by
    ext n; rw [coeff_map, hcomm g hg]; rfl
  have hI : ∀ g ∈ Γ', ∀ x ∈ I, g x ∈ I := by
    rintro g hg _ ⟨f, hf, rfl⟩
    refine ⟨g f, ?_, by rw [hcomm g hg]⟩
    rw [hmap g hg, natDegree_map_eq_of_injective (f := (g : A →+* A)) (fun x y h => g.injective h)]; exact hf
  obtain ⟨f₀, hf₀⟩ := hqf
  have hne : ∃ x ∈ I, x ≠ 0 := by
    refine ⟨(γ f₀).coeff q, ⟨f₀, hf₀.le, rfl⟩, ?_⟩
    rw [← hf₀]
    exact leadingCoeff_ne_zero.2 (by rintro h; rw [h, natDegree_zero] at hf₀; omega)
  obtain ⟨u, ⟨f₁, hf₁, rfl⟩, hu0, hfix⟩ := exists_ne_zero_invariant_of_isUnipotentFiltration hF I hI hne
  set u := (γ f₁).coeff q
  have hconst : u = algebraMap κ A (o u) := by
    rw [← sub_eq_zero]
    refine hd _ fun g hg => ?_
    rw [map_sub, AlgEquiv.commutes, hfix g hg, map_sub, AlgHom.commutes, Algebra.algebraMap_self,
      RingHom.id_apply, sub_self]
  have hc0 : o u ≠ 0 := fun h => hu0 (by rw [hconst, h, map_zero])
  refine ⟨(o u)⁻¹ • f₁, ?_⟩
  have hcq : (γ ((o u)⁻¹ • f₁)).coeff q = 1 := by
    rw [map_smul, Polynomial.coeff_smul, Algebra.smul_def]
    show algebraMap κ A (o u)⁻¹ * u = 1
    rw [hconst, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, ← map_mul,
      inv_mul_cancel₀ hc0, map_one]
  have hdeg : (γ ((o u)⁻¹ • f₁)).natDegree = q := by
    refine le_antisymm ?_ (le_natDegree_of_ne_zero (by rw [hcq]; exact one_ne_zero))
    rw [map_smul]; exact (natDegree_smul_le _ _).trans hf₁
  refine ⟨?_, hdeg⟩
  rw [Monic, leadingCoeff, hdeg, hcq]

end

end Desingularization.LogResolution.FiberSystems.UnipotentInvariants

end MonicInvariantDegree

section InvariantSubalgebra

universe u
namespace Desingularization.LogResolution.FiberSystems.UnipotentInvariants

open Polynomial

section
variable {κ A : Type u} [Field κ] [CommRing A] [IsDomain A] [Algebra κ A] {γ : A →ₐ[κ] A[X]}

noncomputable def invariants (γ : A →ₐ[κ] A[X]) : Subalgebra κ A := AlgHom.equalizer γ (IsScalarTower.toAlgHom κ A A[X])

theorem mem_invariants_iff {x : A} : x ∈ invariants γ ↔ γ x = C x := by
  rw [invariants, AlgHom.mem_equalizer]; rfl

theorem natDegree_lt_of_coeff_eq_zero {P : A[X]} {d : ℕ} (hd : 0 < d) (hle : P.natDegree ≤ d) (hc : P.coeff d = 0) :
    P.natDegree < d := by
  refine lt_of_le_of_ne hle fun h => ?_
  have hlead : P.leadingCoeff = 0 := by rw [leadingCoeff, h, hc]
  rw [leadingCoeff_eq_zero] at hlead
  rw [hlead, natDegree_zero] at h
  omega

theorem mem_of_invariants_subset_of_mem (h0 : ∀ f, (γ f).coeff 0 = f)
    (hH : ∀ f l n, (γ ((γ f).coeff n)).coeff l = ((l + n).choose l : A) * (γ f).coeff (l + n))
    {S : A} {q : ℕ} (hq : 0 < q) (hS : (γ S).Monic) (hSd : (γ S).natDegree = q)
    (hdvd : ∀ f, q ∣ (γ f).natDegree) (T : Subalgebra κ A) (hT : (invariants γ : Set A) ⊆ T) (hST : S ∈ T) :
    ∀ f, f ∈ T := by
  intro f
  induction h : (γ f).natDegree using Nat.strong_induction_on generalizing f with
  | _ d ih =>
    rcases Nat.eq_zero_or_pos d with hd0 | hdpos
    · refine hT (mem_invariants_iff.2 ?_)
      rw [eq_C_of_natDegree_eq_zero (h.trans hd0), h0]
    obtain ⟨k, hk⟩ := hdvd f
    rw [h] at hk
    set c := (γ f).coeff d
    have hc : c ∈ invariants γ := mem_invariants_iff.2 (apply_coeff_eq_C_of_natDegree_le h0 hH f h.le)
    have hpow : ((γ S) ^ k).natDegree = d := by rw [hS.natDegree_pow, hSd, hk, mul_comm]
    have hpowc : ((γ S) ^ k).coeff d = 1 := by
      have hl := (hS.pow k).leadingCoeff
      rwa [leadingCoeff, hpow] at hl
    have hγ : γ (f - c * S ^ k) = γ f - C c * (γ S) ^ k := by
      rw [map_sub, map_mul, map_pow, mem_invariants_iff.1 hc]
    have hlt : (γ (f - c * S ^ k)).natDegree < d := by
      refine natDegree_lt_of_coeff_eq_zero hdpos ?_ ?_
      · rw [hγ]
        refine (natDegree_sub_le _ _).trans (max_le h.le ?_)
        exact (natDegree_C_mul_le _ _).trans hpow.le
      · rw [hγ, coeff_sub, coeff_C_mul, hpowc, mul_one, sub_self]
    have hmem := ih _ hlt (f - c * S ^ k) rfl
    have e : f = (f - c * S ^ k) + c * S ^ k := by ring
    rw [e]
    exact add_mem hmem (mul_mem (hT hc) (pow_mem hST k))

theorem apply_aeval_eq_comp {S : A} (P : (invariants γ)[X]) :
    γ (aeval S P) = (P.map (invariants γ).val.toRingHom).comp (γ S) := by
  rw [aeval_def, show γ (eval₂ (algebraMap (invariants γ) A) S P) = (γ : A →+* A[X]) (eval₂ (algebraMap (invariants γ) A) S P) from rfl,
    hom_eval₂, comp, eval₂_map]
  congr 1
  refine RingHom.ext fun c => ?_
  exact mem_invariants_iff.1 c.2

theorem eq_zero_of_aeval_eq_zero_of_monic {S : A} (hS : (γ S).Monic) (hSd : 0 < (γ S).natDegree) (P : (invariants γ)[X])
    (hP : aeval S P = 0) : P = 0 := by
  by_contra hP0
  have hm : P.map (invariants γ).val.toRingHom ≠ 0 :=
    (Polynomial.map_ne_zero_iff (f := (invariants γ).val.toRingHom) Subtype.val_injective).2 hP0
  have hlc := leadingCoeff_comp (p := P.map (invariants γ).val.toRingHom) (q := γ S) hSd.ne'
  rw [hS.leadingCoeff, one_pow, mul_one] at hlc
  have hne : γ (aeval S P) ≠ 0 := by
    rw [apply_aeval_eq_comp]
    intro hz
    rw [hz, leadingCoeff_zero] at hlc
    exact leadingCoeff_ne_zero.2 hm hlc.symm
  exact hne (by rw [hP, map_zero])

end

end Desingularization.LogResolution.FiberSystems.UnipotentInvariants

end InvariantSubalgebra

section RestrictionToInvariants

universe u
namespace Desingularization.LogResolution.FiberSystems.UnipotentInvariants

open Polynomial

section
variable {κ A : Type u} [Field κ] [CommRing A] [IsDomain A] [Algebra κ A] {γ : A →ₐ[κ] A[X]}

theorem finiteType_invariants [hft : Algebra.FiniteType κ A] (h0 : ∀ f, (γ f).coeff 0 = f)
    (hH : ∀ f l n, (γ ((γ f).coeff n)).coeff l = ((l + n).choose l : A) * (γ f).coeff (l + n))
    {S : A} {q : ℕ} (hq : 0 < q) (hS : (γ S).Monic) (hSd : (γ S).natDegree = q)
    (hdvd : ∀ f, q ∣ (γ f).natDegree) : Algebra.FiniteType κ (invariants γ) := by
  let φ : (invariants γ)[X] →ₐ[invariants γ] A := Polynomial.aeval S
  have hinj : Function.Injective φ := (injective_iff_map_eq_zero φ).2 fun P hP =>
    eq_zero_of_aeval_eq_zero_of_monic hS (by omega) P hP
  have hsurj : Function.Surjective φ := by
    intro f
    have := mem_of_invariants_subset_of_mem h0 hH hq hS hSd hdvd (φ.range.restrictScalars κ)
      (fun c hc => ⟨C ⟨c, hc⟩, by simp [φ]⟩) ⟨X, by simp [φ]⟩ f
    exact this
  let e := AlgEquiv.ofBijective φ ⟨hinj, hsurj⟩
  let r : A →ₐ[κ] invariants γ := ((Polynomial.aeval (0 : invariants γ)).restrictScalars κ).comp
    ((e.symm : A →ₐ[invariants γ] (invariants γ)[X]).restrictScalars κ)
  have hr : Function.Surjective r := by
    intro c
    refine ⟨(c : A), ?_⟩
    have hc : e.symm (c : A) = C c := by
      rw [AlgEquiv.symm_apply_eq]
      show (c : A) = aeval S (C c)
      rw [aeval_C]; rfl
    simp [r, hc]
  exact Algebra.FiniteType.of_surjective r hr

variable (Γ' : Subgroup (A ≃ₐ[κ] A))

theorem apply_mem_invariants (hcomm : ∀ g ∈ Γ', ∀ f n, (γ (g f)).coeff n = g ((γ f).coeff n)) {g : A ≃ₐ[κ] A}
    (hg : g ∈ Γ') {x : A} (hx : x ∈ invariants γ) : g x ∈ invariants γ := by
  rw [mem_invariants_iff] at hx ⊢
  ext n
  rw [hcomm g hg, hx, coeff_C, coeff_C]
  split_ifs <;> simp

noncomputable def restrictInvariants (hcomm : ∀ g ∈ Γ', ∀ f n, (γ (g f)).coeff n = g ((γ f).coeff n)) (g : A ≃ₐ[κ] A)
    (hg : g ∈ Γ') : invariants γ ≃ₐ[κ] invariants γ :=
  AlgEquiv.ofAlgHom (((g : A →ₐ[κ] A).comp (invariants γ).val).codRestrict _ fun x => apply_mem_invariants Γ' hcomm hg x.2)
    ((((g⁻¹ : A ≃ₐ[κ] A) : A →ₐ[κ] A).comp (invariants γ).val).codRestrict _
      fun x => apply_mem_invariants Γ' hcomm (Γ'.inv_mem hg) x.2)
    (AlgHom.ext fun x => Subtype.ext (g.apply_symm_apply (x : A)))
    (AlgHom.ext fun x => Subtype.ext (g.symm_apply_apply (x : A)))

theorem coe_restrictInvariants_apply (hcomm : ∀ g ∈ Γ', ∀ f n, (γ (g f)).coeff n = g ((γ f).coeff n)) (g : A ≃ₐ[κ] A)
    (hg : g ∈ Γ') (x : invariants γ) : (restrictInvariants Γ' hcomm g hg x : A) = g x := rfl

def restrictedGroup (γ : A →ₐ[κ] A[X]) : Subgroup (invariants γ ≃ₐ[κ] invariants γ) where
  carrier := {e | ∃ g ∈ Γ', ∀ x : invariants γ, (e x : A) = g x}
  mul_mem' := by
    rintro e1 e2 ⟨g1, hg1, h1⟩ ⟨g2, hg2, h2⟩
    refine ⟨g1 * g2, Γ'.mul_mem hg1 hg2, fun x => ?_⟩
    rw [AlgEquiv.mul_apply, h1, h2, AlgEquiv.mul_apply]
  one_mem' := ⟨1, Γ'.one_mem, fun x => rfl⟩
  inv_mem' := by
    rintro e ⟨g, hg, h⟩
    refine ⟨g⁻¹, Γ'.inv_mem hg, fun x => ?_⟩
    apply g.injective
    rw [← h (e⁻¹ x), AlgEquiv.aut_inv, AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply,
      AlgEquiv.apply_symm_apply]

theorem isUnipotentFiltration_comap_invariants (hcomm : ∀ g ∈ Γ', ∀ f n, (γ (g f)).coeff n = g ((γ f).coeff n))
    {F : ℕ → Submodule κ A} (hF : IsUnipotentFiltration Γ' F) :
    IsUnipotentFiltration (restrictedGroup Γ' γ) fun w => (F w).comap (invariants γ).val.toLinearMap := by
  obtain ⟨h0, hmono, hfd, hexh, hlow⟩ := hF
  refine ⟨?_, fun a b h => Submodule.comap_mono (hmono h), fun w => ?_, fun x => ?_, ?_⟩
  · show (F 0).comap _ = ⊥
    rw [h0, Submodule.comap_bot]
    exact LinearMap.ker_eq_bot.2 Subtype.val_injective
  · let L : (F w).comap (invariants γ).val.toLinearMap →ₗ[κ] F w :=
      (invariants γ).val.toLinearMap.restrict fun x hx => hx
    have : FiniteDimensional κ (F w) := hfd w
    refine FiniteDimensional.of_injective L fun x y hxy => ?_
    apply Subtype.ext; apply Subtype.ext
    have hv := congrArg Subtype.val hxy
    exact hv
  · obtain ⟨w, hw⟩ := hexh (x : A); exact ⟨w, hw⟩
  · rintro e ⟨g, hg, he⟩ w x hx
    show ((e x - x : invariants γ) : A) ∈ F w
    rw [Subalgebra.coe_sub, he]
    exact hlow g hg w x hx

theorem hasDenseOrbit_restrictedGroup (hcomm : ∀ g ∈ Γ', ∀ f n, (γ (g f)).coeff n = g ((γ f).coeff n)) (o : A →ₐ[κ] κ)
    (hd : HasDenseOrbit Γ' o) : HasDenseOrbit (restrictedGroup Γ' γ) (o.comp (invariants γ).val) := by
  intro f hf
  have h : (f : A) = 0 := hd f fun g hg => by
    have := hf (restrictInvariants Γ' hcomm g hg) ⟨g, hg, fun x => rfl⟩
    simpa [coe_restrictInvariants_apply] using this
  exact Subtype.ext h

end

end Desingularization.LogResolution.FiberSystems.UnipotentInvariants

end RestrictionToInvariants

section AlgebraicIndependentGenerators

universe u
namespace Desingularization.LogResolution.FiberSystems.UnipotentInvariants

open Polynomial

section
variable {κ A : Type u} [Field κ] [CommRing A] [IsDomain A] [Algebra κ A] {γ : A →ₐ[κ] A[X]}

theorem algebraicIndependent_cons {S : A} (htr : ∀ P : (invariants γ)[X], aeval S P = 0 → P = 0) {m : ℕ} {x₀ : Fin m → invariants γ}
    (hx : AlgebraicIndependent κ x₀) :
    AlgebraicIndependent κ (fun i : Fin (m + 1) => (finSuccEquiv m i).elim S fun j => (x₀ j : A)) := by
  have hx' : AlgebraicIndependent κ (fun j => (x₀ j : A)) :=
    hx.map' (f := (invariants γ).val) Subtype.val_injective
  have hle : Algebra.adjoin κ (Set.range fun j => (x₀ j : A)) ≤ invariants γ :=
    Algebra.adjoin_le (by rintro _ ⟨j, rfl⟩; exact (x₀ j).2)
  have htrans : Transcendental (Algebra.adjoin κ (Set.range fun j => (x₀ j : A))) S := by
    rintro ⟨P, hP0, hP⟩
    apply hP0
    have hinj : Function.Injective (Subalgebra.inclusion hle) := Subalgebra.inclusion_injective hle
    have hc : (algebraMap (invariants γ) A).comp (Subalgebra.inclusion hle).toRingHom =
        algebraMap (Algebra.adjoin κ (Set.range fun j => (x₀ j : A))) A := RingHom.ext fun c => rfl
    have h1 := htr (P.map (Subalgebra.inclusion hle).toRingHom) (by
      rw [aeval_def, eval₂_map, hc]; rw [aeval_def] at hP; exact hP)
    exact (Polynomial.map_eq_zero_iff (f := (Subalgebra.inclusion hle).toRingHom) hinj).1 h1
  exact ((hx'.option_iff_transcendental S).2 htrans).comp _ (finSuccEquiv m).injective

theorem adjoin_cons_eq_top (h0 : ∀ f, (γ f).coeff 0 = f)
    (hH : ∀ f l n, (γ ((γ f).coeff n)).coeff l = ((l + n).choose l : A) * (γ f).coeff (l + n))
    {S : A} {q : ℕ} (hq : 0 < q) (hS : (γ S).Monic) (hSd : (γ S).natDegree = q)
    (hdvd : ∀ f, q ∣ (γ f).natDegree) {m : ℕ} {x₀ : Fin m → invariants γ}
    (hgen : Algebra.adjoin κ (Set.range x₀) = ⊤) :
    Algebra.adjoin κ (Set.range fun i : Fin (m + 1) => (finSuccEquiv m i).elim S fun j => (x₀ j : A)) = ⊤ := by
  refine eq_top_iff.2 fun f _ => mem_of_invariants_subset_of_mem h0 hH hq hS hSd hdvd _ ?_ ?_ f
  · intro c hc
    have : (⟨c, hc⟩ : invariants γ) ∈ Algebra.adjoin κ (Set.range x₀) := by rw [hgen]; trivial
    have h2 : c ∈ (Algebra.adjoin κ (Set.range x₀)).map (invariants γ).val := Subalgebra.mem_map.2 ⟨_, this, rfl⟩
    rw [AlgHom.map_adjoin] at h2
    refine Algebra.adjoin_mono ?_ h2
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    exact ⟨j.succ, by simp⟩
  · exact Algebra.subset_adjoin ⟨0, by simp⟩

end

section
variable {p : ℕ} [Fact p.Prime]

theorem exists_algebraicIndependent_adjoin_eq_top_of_surjective {κ A : Type u} [Field κ] [CommRing A] [IsDomain A] [Algebra κ A]
    (hs : Function.Surjective (algebraMap κ A)) :
    ∃ (m : ℕ) (x : Fin m → A), AlgebraicIndependent κ x ∧ Algebra.adjoin κ (Set.range x) = ⊤ :=
  ⟨0, Fin.elim0, algebraicIndependent_empty_type, eq_top_iff.2 fun y _ => by
    obtain ⟨c, rfl⟩ := hs y; exact Subalgebra.algebraMap_mem _ c⟩

theorem exists_coaction_invariants_of_infinite (hC : ExistsCentralAdditiveGroup.{u} p) {κ A : Type u} [Field κ] [IsAlgClosed κ] [CharP κ p] [CommRing A]
    [IsDomain A] [Algebra κ A] [Algebra.FiniteType κ A] (Γ : Subgroup (A ≃ₐ[κ] A)) (o : A →ₐ[κ] κ)
    {F : ℕ → Submodule κ A} (hF : IsUnipotentFiltration Γ F) (hd : HasDenseOrbit Γ o) (hinf : (Γ : Set (A ≃ₐ[κ] A)).Infinite) :
    ∃ (γ : A →ₐ[κ] A[X]) (S : A) (Γ' : Subgroup (A ≃ₐ[κ] A)) (F' : ℕ → Submodule κ (invariants γ)),
      Algebra.FiniteType κ (invariants γ) ∧ IsUnipotentFiltration (restrictedGroup Γ' γ) F' ∧ HasDenseOrbit (restrictedGroup Γ' γ) (o.comp (invariants γ).val) ∧
      (∀ m (x₀ : Fin m → invariants γ), AlgebraicIndependent κ x₀ →
        AlgebraicIndependent κ (fun i : Fin (m + 1) => (finSuccEquiv m i).elim S fun j => (x₀ j : A))) ∧
      (∀ m (x₀ : Fin m → invariants γ), Algebra.adjoin κ (Set.range x₀) = ⊤ →
        Algebra.adjoin κ (Set.range fun i : Fin (m + 1) => (finSuccEquiv m i).elim S fun j => (x₀ j : A)) = ⊤) := by
  classical
  obtain ⟨N, a, hgen, hflag⟩ := exists_flag_generators_of_isUnipotentFiltration hF
  obtain ⟨Γ', γ, hle, hfi, h0, hH, hnt, hcomm⟩ := hC κ A Γ N a hgen hflag hinf
  have hd' : HasDenseOrbit Γ' o := hasDenseOrbit_of_le_of_finiteIndex o hd hle
  have hF' : IsUnipotentFiltration Γ' F := ⟨hF.1, hF.2.1, hF.2.2.1, hF.2.2.2.1, fun g hg => hF.2.2.2.2 g (hle hg)⟩
  have hex : ∃ d, 0 < d ∧ ∃ f, (γ f).natDegree = d := by
    obtain ⟨f, n, hn, hne⟩ := hnt
    exact ⟨_, lt_of_lt_of_le hn (le_natDegree_of_ne_zero hne), f, rfl⟩
  obtain ⟨hq, hqf⟩ := Nat.find_spec hex
  have hmin : ∀ d, 0 < d → d < Nat.find hex → ∀ f, (γ f).natDegree ≠ d :=
    fun d hd hdq f hf => Nat.find_min hex hdq ⟨hd, f, hf⟩
  have hdvd := dvd_natDegree_of_minimal (κ := κ) p h0 hH _ hq hqf hmin
  obtain ⟨S, hS, hSd⟩ := exists_apply_monic_natDegree_eq h0 hH Γ' hcomm o hd' hF' _ hq hqf
  exact ⟨γ, S, Γ', _, finiteType_invariants h0 hH hq hS hSd hdvd, isUnipotentFiltration_comap_invariants Γ' hcomm hF', hasDenseOrbit_restrictedGroup Γ' hcomm o hd',
    fun m x₀ hx => algebraicIndependent_cons (fun P hP => eq_zero_of_aeval_eq_zero_of_monic hS (by omega) P hP) hx,
    fun m x₀ hg => adjoin_cons_eq_top h0 hH hq hS hSd hdvd hg⟩

theorem exists_algebraicIndependent_adjoin_eq_top_of_le (hC : ExistsCentralAdditiveGroup.{u} p) (d : ℕ) :
    ∀ (κ A : Type u) [Field κ] [IsAlgClosed κ] [CharP κ p] [CommRing A] [IsDomain A] [Algebra κ A]
      [Algebra.FiniteType κ A] (Γ : Subgroup (A ≃ₐ[κ] A)) (o : A →ₐ[κ] κ) (F : ℕ → Submodule κ A),
      IsUnipotentFiltration Γ F → HasDenseOrbit Γ o → (∀ m (x : Fin m → A), AlgebraicIndependent κ x → m ≤ d) →
      ∃ (m : ℕ) (x : Fin m → A), AlgebraicIndependent κ x ∧ Algebra.adjoin κ (Set.range x) = ⊤ := by
  induction d with
  | zero =>
    intro κ A _ _ _ _ _ _ _ Γ o F hF hd hb
    by_cases hfin : (Γ : Set (A ≃ₐ[κ] A)).Finite
    · exact exists_algebraicIndependent_adjoin_eq_top_of_surjective (surjective_algebraMap_of_hasDenseOrbit_of_finite Γ o hd hfin)
    · obtain ⟨γ, S, Γ', F', -, -, -, hext, -⟩ := exists_coaction_invariants_of_infinite hC Γ o hF hd hfin
      have := hb 1 _ (hext 0 Fin.elim0 algebraicIndependent_empty_type)
      omega
  | succ d ih =>
    intro κ A _ _ _ _ _ _ _ Γ o F hF hd hb
    by_cases hfin : (Γ : Set (A ≃ₐ[κ] A)).Finite
    · exact exists_algebraicIndependent_adjoin_eq_top_of_surjective (surjective_algebraMap_of_hasDenseOrbit_of_finite Γ o hd hfin)
    · obtain ⟨γ, S, Γ', F', hft, hF0, hd0, hext, hextg⟩ := exists_coaction_invariants_of_infinite hC Γ o hF hd hfin
      obtain ⟨m, x₀, hx₀, hg₀⟩ := ih κ (invariants γ) (restrictedGroup Γ' γ) (o.comp (invariants γ).val) F' hF0 hd0
        (fun m x hx => by have := hb _ _ (hext m x hx); omega)
      exact ⟨m + 1, _, hext m x₀ hx₀, hextg m x₀ hg₀⟩

theorem unipotentDenseOrbitIsPolynomial_of_existsCentralAdditiveGroup (hC : ExistsCentralAdditiveGroup.{u} p) : UnipotentDenseOrbitIsPolynomial.{u} p := by
  intro κ A _ _ _ _ _ _ Γ N a o hgen hflag hd
  classical
  have : Algebra.FiniteType κ A :=
    ⟨⟨Finset.univ.image a, by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, hgen]⟩⟩
  exact exists_algebraicIndependent_adjoin_eq_top_of_le hC N κ A Γ o (weightSpan a) (isUnipotentFiltration_weightSpan hgen hflag) hd fun m x hx => card_le_of_algebraicIndependent_of_adjoin_eq_top a hgen hx

end

end Desingularization.LogResolution.FiberSystems.UnipotentInvariants

end AlgebraicIndependentGenerators

section UnipotentDenseOrbit

universe u
namespace Desingularization.LogResolution.FiberSystems

theorem existsCentralAdditiveGroup_of_existsOneParameterSubgroup {p : ℕ} (hU : Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames.ExistsOneParameterSubgroupOfInfiniteUnitriangular.{u} p) : ExistsCentralAdditiveGroup.{u} p :=
  Desingularization.LogResolution.FiberSystems.UnipotentInvariants.existsCentralAdditiveGroup_of_existsOneParameterSubgroup hU

theorem unipotentDenseOrbitIsPolynomial_of_existsCentralAdditiveGroup {p : ℕ} [Fact p.Prime] (hC : ExistsCentralAdditiveGroup.{u} p) : UnipotentDenseOrbitIsPolynomial.{u} p :=
  Desingularization.LogResolution.FiberSystems.UnipotentInvariants.unipotentDenseOrbitIsPolynomial_of_existsCentralAdditiveGroup hC

end Desingularization.LogResolution.FiberSystems

end UnipotentDenseOrbit
