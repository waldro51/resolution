module

public import Desingularization.BoundedPowerSeries.CoordinateFunctions
public import Desingularization.LogResolution.UniformizationStates.ArcSetting
public import Mathlib.RingTheory.PowerSeries.Trunc

@[expose] public section

section AdditiveSpan

open Module Submodule

universe u

namespace Desingularization.LogResolution.AnalyticFrames.AdditiveSpan

noncomputable section
variable {E : Type u} {Rg : Type u} [Field E] [CommRing Rg] [Algebra E Rg] (p : ℕ) [Fact p.Prime]
  [CharP Rg p] {N : ℕ} (z : Fin N → Rg)

def additiveSpan : Submodule E Rg := span E (Set.range fun q : Fin N × ℕ => z q.1 ^ p ^ q.2)

theorem exists_mem_powSpanFiltration_of_mem_additiveSpan {x : Rg} (hx : x ∈ additiveSpan (E := E) p z) : ∃ e, x ∈ Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.powSpanFiltration (E := E) p z e := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨i, n⟩, rfl⟩ := hx
    exact ⟨n + 1, Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.pow_pow_mem_powSpanFiltration p z (Nat.lt_succ_self n) i⟩
  | zero => exact ⟨0, zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨max a b, add_mem (Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.powSpanFiltration_mono p z (le_max_left a b) ha) (Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.powSpanFiltration_mono p z (le_max_right a b) hb)⟩
  | smul c x _ hx =>
    obtain ⟨a, ha⟩ := hx
    exact ⟨a, smul_mem _ _ ha⟩

theorem pow_mem_additiveSpan {x : Rg} (hx : x ∈ additiveSpan (E := E) p z) : x ^ p ∈ additiveSpan (E := E) p z := by
  have := Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.pow_mem_span_image_pow p hx
  refine span_le.2 ?_ this
  rintro _ ⟨_, ⟨⟨i, n⟩, rfl⟩, rfl⟩
  exact subset_span ⟨(i, n + 1), by simp only; rw [← pow_mul, ← pow_succ]⟩

omit [CharP Rg p] in
theorem map_additivePolyEval {R S : Type u} [CommRing R] [CommRing S] [Algebra E R] [Algebra E S] (φ : R →ₐ[E] S)
    (χ : Fin N → Polynomial E) (w : Fin N → R) :
    φ (Desingularization.LogResolution.AlgClosedValuedFields.additivePolyEval p χ w) = Desingularization.LogResolution.AlgClosedValuedFields.additivePolyEval p χ (fun i => φ (w i)) := by
  simp only [Desingularization.LogResolution.AlgClosedValuedFields.additivePolyEval, map_sum, Polynomial.sum, map_mul, map_pow, AlgHom.commutes]

theorem exists_additivePolyEval_eq_of_mem_additiveSpan {x : Rg} (hx : x ∈ additiveSpan (E := E) p z) :
    ∃ χ : Fin N → Polynomial E, x = Desingularization.LogResolution.AlgClosedValuedFields.additivePolyEval p χ z := by
  classical
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨i, n⟩, rfl⟩ := hx
    refine ⟨Pi.single i (Polynomial.X ^ n), ?_⟩
    simp only [Desingularization.LogResolution.AlgClosedValuedFields.additivePolyEval]
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, Polynomial.sum_zero_index])
      (by simp)]
    rw [Pi.single_eq_same, ← Polynomial.monomial_one_right_eq_X_pow, Polynomial.sum_monomial_index]
    · simp
    · simp
  | zero => exact ⟨0, by simp [Desingularization.LogResolution.AlgClosedValuedFields.additivePolyEval]⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    refine ⟨a + b, ?_⟩
    simp only [Desingularization.LogResolution.AlgClosedValuedFields.additivePolyEval, Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.sum_add_index] <;> simp [add_mul]
  | smul c x _ hx =>
    obtain ⟨a, rfl⟩ := hx
    refine ⟨c • a, ?_⟩
    simp only [Desingularization.LogResolution.AlgClosedValuedFields.additivePolyEval, Pi.smul_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.sum_smul_index]
    · simp only [Polynomial.sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [map_mul, Algebra.smul_def, mul_assoc]
    · simp

omit [CharP Rg p] in
theorem sum_pow_mul_div_pow_mod_eq : ∀ (J a : ℕ), a < p ^ J → ∑ j ∈ Finset.range J, p ^ j * (a / p ^ j % p) = a := by
  have hp := (Fact.out : p.Prime).pos
  intro J
  induction J with
  | zero => intro a ha; simp at ha; simp [ha]
  | succ J ih =>
    intro a ha
    rw [Finset.sum_range_succ']
    have h1 : ∀ j ∈ Finset.range J, p ^ (j + 1) * (a / p ^ (j + 1) % p) = p * (p ^ j * (a / p / p ^ j % p)) := by
      intro j _
      rw [pow_succ', Nat.div_div_eq_div_mul, mul_assoc]
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, ih (a / p) (by
      rw [Nat.div_lt_iff_lt_mul hp, ← pow_succ]; exact ha)]
    simp only [pow_zero, Nat.div_one, one_mul]
    exact Nat.div_add_mod a p

def powPFamily {m : ℕ} (χ : Fin m → Rg) (J : ℕ) (i : Fin (m * J)) : Rg :=
  χ (finProdFinEquiv.symm i).1 ^ p ^ ((finProdFinEquiv.symm i).2 : ℕ)

omit [CharP Rg p] in
theorem eq_zero_of_aeval_eq_zero_of_linearIndependent {m : ℕ} (χ : Fin m → Rg) (hpbw : ∀ J, LinearIndependent E (Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.truncMonomial p (powPFamily p χ J)))
    (q : MvPolynomial (Fin m) E) (hq : MvPolynomial.aeval χ q = 0) : q = 0 := by
  classical
  have hp1 := (Fact.out : p.Prime).one_lt
  have hp := (Fact.out : p.Prime).pos
  set B := q.support.sup fun a => ∑ l, a l with hB
  set J := B + 1 with hJ
  have hbd : ∀ a ∈ q.support, ∀ l, a l < p ^ J := by
    intro a ha l
    have h1 : a l ≤ ∑ l, a l := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
    have h2 : ∑ l, a l ≤ B := Finset.le_sup (f := fun a => ∑ l, a l) ha
    have h3 : J < p ^ J := Nat.lt_pow_self hp1
    omega
  let kd : (Fin m →₀ ℕ) → (Fin (m * J) → Fin p) := fun a i =>
    ⟨a (finProdFinEquiv.symm i).1 / p ^ ((finProdFinEquiv.symm i).2 : ℕ) % p, Nat.mod_lt _ hp⟩
  have hmon : ∀ a ∈ q.support, Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.truncMonomial p (powPFamily p χ J) (kd a) = ∏ l, χ l ^ a l := by
    intro a ha
    simp only [Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.truncMonomial, powPFamily, kd]
    rw [← Fintype.prod_equiv finProdFinEquiv (fun x : Fin m × Fin J => (χ x.1 ^ p ^ (x.2 : ℕ)) ^
      (a x.1 / p ^ (x.2 : ℕ) % p)) _ (fun x => by simp)]
    rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun l _ => ?_
    simp_rw [← pow_mul]
    rw [Finset.prod_pow_eq_pow_sum, Fin.sum_univ_eq_sum_range (fun j => p ^ j * (a l / p ^ j % p)) J,
      sum_pow_mul_div_pow_mod_eq p J (a l) (hbd a ha l)]
  have hinj : Function.Injective fun a : q.support => kd a := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ h
    ext l
    have hd : ∀ j : Fin J, a l / p ^ (j : ℕ) % p = b l / p ^ (j : ℕ) % p := by
      intro j
      have := congrFun h (finProdFinEquiv (l, j))
      simp only [kd, Equiv.symm_apply_apply, Fin.mk.injEq] at this
      exact this
    rw [← sum_pow_mul_div_pow_mod_eq p J (a l) (hbd a ha l), ← sum_pow_mul_div_pow_mod_eq p J (b l) (hbd b hb l)]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hd ⟨j, Finset.mem_range.1 hj⟩]
  have hli := (hpbw J).comp _ hinj
  have hsum : ∑ a : q.support, AddMonoidAlgebra.coeff q a • Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.truncMonomial p (powPFamily p χ J) (kd a) = 0 := by
    rw [← hq, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.sum_coe_sort q.support
      (fun a => AddMonoidAlgebra.coeff q a • Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.truncMonomial p (powPFamily p χ J) (kd a))]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [hmon a ha, Algebra.smul_def]
  have hc := Fintype.linearIndependent_iff.1 hli _ hsum
  rw [← MvPolynomial.support_eq_empty, Finset.eq_empty_iff_forall_notMem]
  intro a ha
  exact (MvPolynomial.mem_support_iff.1 ha) (hc ⟨a, ha⟩)

end
end Desingularization.LogResolution.AnalyticFrames.AdditiveSpan

end AdditiveSpan

section TruncatedShiftPolynomial

namespace Desingularization.LogResolution.AnalyticFrames.AdditiveSpan

noncomputable section
open MvPolynomial
variable {E : Type*} [Field E] (p : ℕ) [Fact p.Prime]

def exponentFinsupp {r : ℕ} (k : Fin r → Fin p) : Fin r →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun j => (k j : ℕ))

theorem exponentFinsupp_injective {r : ℕ} : Function.Injective (exponentFinsupp p (r := r)) := by
  intro k k' h
  funext j
  have := congrArg (fun s => s j) h
  simp only [exponentFinsupp, Finsupp.equivFunOnFinite_symm_apply_apply] at this
  exact Fin.ext this

theorem eq_zero_of_aeval_eq_zero_of_linearIndependent_truncMonomial {S : Type*} [CommRing S] [Algebra E S] {r : ℕ} (β : Fin r → S)
    (hβ : LinearIndependent E (Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.truncMonomial p β)) (Q : MvPolynomial (Fin r) E)
    (hQ : ∀ s ∈ Q.support, ∀ i, s i < p) (h0 : aeval β Q = 0) : Q = 0 := by
  classical
  let kt : (Fin r →₀ ℕ) → (Fin r → Fin p) := fun s i => ⟨s i % p, Nat.mod_lt _ (Fact.out : p.Prime).pos⟩
  have hinj : Function.Injective fun s : Q.support => kt s := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ h
    apply Subtype.ext
    ext i
    have := congrFun h i
    simp only [kt, Fin.mk.injEq] at this
    rwa [Nat.mod_eq_of_lt (hQ a ha i), Nat.mod_eq_of_lt (hQ b hb i)] at this
  have hmon : ∀ s ∈ Q.support, Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.truncMonomial p β (kt s) = ∏ i, β i ^ s i := by
    intro s hs
    simp only [Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.truncMonomial, kt]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Nat.mod_eq_of_lt (hQ s hs i)]
  have hli := hβ.comp _ hinj
  have hsum : ∑ s : Q.support, AddMonoidAlgebra.coeff Q s • Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.truncMonomial p β (kt s) = 0 := by
    rw [← h0, aeval_def, eval₂_eq', Finset.sum_coe_sort Q.support (fun s => AddMonoidAlgebra.coeff Q s • Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.truncMonomial p β (kt s))]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [hmon s hs, Algebra.smul_def]
  have hc := Fintype.linearIndependent_iff.1 hli _ hsum
  rw [← support_eq_empty, Finset.eq_empty_iff_forall_notMem]
  intro s hs
  exact (mem_support_iff.1 hs) (hc ⟨s, hs⟩)

def truncatedShiftPoly {r : ℕ} (b : Fin r → E) (a : (Fin r → Fin p) → E) : MvPolynomial (Fin r) E :=
  ∑ k, C (a k) * ∏ j, (C (b j) + X j) ^ (k j : ℕ)

theorem degreeOf_truncatedShiftPoly_le {r : ℕ} (b : Fin r → E) (a : (Fin r → Fin p) → E) (i : Fin r) :
    degreeOf i (truncatedShiftPoly p b a) ≤ p - 1 := by
  classical
  unfold truncatedShiftPoly
  refine (degreeOf_sum_le i _ _).trans (Finset.sup_le fun k _ => ?_)
  refine (degreeOf_C_mul_le _ i _).trans ((degreeOf_prod_le i _ _).trans ?_)
  have h1 : ∀ j, degreeOf i ((C (b j) + X j) ^ (k j : ℕ)) ≤ if i = j then (k j : ℕ) else 0 := by
    intro j
    refine (degreeOf_pow_le i _ _).trans ?_
    have h2 : degreeOf i (C (b j) + X j : MvPolynomial (Fin r) E) ≤ if i = j then 1 else 0 := by
      refine (degreeOf_add_le i _ _).trans ?_
      rw [degreeOf_C, degreeOf_X]
      simp
    split_ifs with h
    · rw [if_pos h] at h2
      calc (k j : ℕ) * degreeOf i (C (b j) + X j : MvPolynomial (Fin r) E) ≤ (k j : ℕ) * 1 :=
            Nat.mul_le_mul_left _ h2
        _ = _ := mul_one _
    · rw [if_neg h] at h2
      rw [Nat.le_zero.1 h2, mul_zero]
  calc ∑ j, degreeOf i ((C (b j) + X j) ^ (k j : ℕ)) ≤ ∑ j, (if i = j then (k j : ℕ) else 0) :=
        Finset.sum_le_sum fun j _ => h1 j
    _ = k i := by rw [Finset.sum_ite_eq]; simp
    _ ≤ p - 1 := by have := (k i).2; omega

theorem lt_of_mem_support_truncatedShiftPoly_sub_C {r : ℕ} (b : Fin r → E) (a : (Fin r → Fin p) → E) (c0 : E) :
    ∀ s ∈ (truncatedShiftPoly p b a - C c0).support, ∀ i, s i < p := by
  intro s hs i
  have h1 := monomial_le_degreeOf i hs
  have h2 := degreeOf_sub_le i (truncatedShiftPoly p b a) (C c0)
  rw [degreeOf_C] at h2
  have h3 := degreeOf_truncatedShiftPoly_le p b a i
  have hp := (Fact.out : p.Prime).pos
  omega

theorem coeff_eq_zero_of_truncatedShiftPoly_eq_C {r : ℕ} (b : Fin r → E) (a : (Fin r → Fin p) → E) (c0 : E) (h : truncatedShiftPoly p b a = C c0)
    (k : Fin r → Fin p) (hk : k ≠ 0) : a k = 0 := by
  classical
  let σ : Fin r → MvPolynomial (Fin r) E := fun j => X j - C (b j)
  have h1 : aeval σ (truncatedShiftPoly p b a) = ∑ k', C (a k') * monomial (exponentFinsupp p k') 1 := by
    simp only [truncatedShiftPoly, map_sum, map_mul, map_prod, map_pow, map_add, aeval_C, aeval_X, σ, algebraMap_eq,
      add_sub_cancel]
    refine Finset.sum_congr rfl fun k' _ => ?_
    congr 1
    rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), C_1, one_mul]
    simp [exponentFinsupp]
  have h2 : AddMonoidAlgebra.coeff (aeval σ (truncatedShiftPoly p b a)) (exponentFinsupp p k) = a k := by
    rw [h1, coeff_sum]
    simp only [coeff_C_mul, coeff_monomial]
    rw [Finset.sum_eq_single k (fun k' _ hk' => by rw [if_neg (fun h => hk' (exponentFinsupp_injective p h)), mul_zero])
      (by simp)]
    simp
  have h3 : AddMonoidAlgebra.coeff (aeval σ (C c0 : MvPolynomial (Fin r) E)) (exponentFinsupp p k) = 0 := by
    rw [aeval_C, algebraMap_eq, coeff_C, if_neg]
    intro h0
    apply hk
    apply exponentFinsupp_injective p
    rw [← h0]
    ext j
    simp [exponentFinsupp]
  rw [← h2, h, h3]

end
end Desingularization.LogResolution.AnalyticFrames.AdditiveSpan

end TruncatedShiftPolynomial

section AdditiveSpanVanishing

universe u

namespace Desingularization.LogResolution.AnalyticFrames.AdditiveSpan

noncomputable section
open MvPolynomial Module Submodule

section
variable {E : Type u} [Field E] (p : ℕ) [Fact p.Prime] [CharP E p] {N : ℕ} (G : AddSubgroup (Fin N → E))

def coordFun : Fin N → (G → E) := fun i g => (g : Fin N → E) i

theorem aeval_pi_apply {X : Type*} {r : ℕ} (w : Fin r → X → E) (Q : MvPolynomial (Fin r) E) (x : X) :
    (aeval (R := E) w Q : X → E) x = MvPolynomial.eval (fun j => w j x) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf => simp [hf]

theorem aeval_coordFun_apply (f : MvPolynomial (Fin N) E) (g : G) : (aeval (coordFun G) f) g = eval (g : Fin N → E) f := by
  rw [aeval_pi_apply]; rfl

theorem apply_add_of_mem_additiveSpan_coordFun {x : G → E} (hx : x ∈ additiveSpan (E := E) p (coordFun G)) (g h : G) : x (g + h) = x g + x h := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨i, n⟩, rfl⟩ := hx
    simp only [Pi.pow_apply, coordFun, AddSubgroup.coe_add, Pi.add_apply]
    exact add_pow_char_pow (R := E) _ _ p n
  | zero => simp
  | add x y _ _ hx hy => simp only [Pi.add_apply, hx, hy]; ring
  | smul c x _ hx => simp only [Pi.smul_apply, hx, smul_add]

theorem apply_zero_of_mem_additiveSpan_coordFun {x : G → E} (hx : x ∈ additiveSpan (E := E) p (coordFun G)) : x 0 = 0 := by
  have := apply_add_of_mem_additiveSpan_coordFun p G hx 0 0
  simp only [add_zero] at this
  exact left_eq_add.1 this

def restrictAddMonoidHom {x : G → E} (hx : x ∈ additiveSpan (E := E) p (coordFun G)) (H : AddSubgroup (Fin N → E)) (hH : H ≤ G) :
    H →+ E where
  toFun e := x ⟨e, hH e.2⟩
  map_zero' := by
    have := apply_zero_of_mem_additiveSpan_coordFun p G hx
    exact this
  map_add' a b := by
    have := apply_add_of_mem_additiveSpan_coordFun p G hx ⟨a, hH a.2⟩ ⟨b, hH b.2⟩
    exact this

def pointsSpanHom (F : Finset G) : (F → ZMod p) →+ (Fin N → E) where
  toFun t := ∑ i : F, ZMod.castHom (dvd_refl p) E (t i) • ((i : G) : Fin N → E)
  map_zero' := by simp
  map_add' a b := by simp only [Pi.add_apply, map_add, add_smul, Finset.sum_add_distrib]

theorem pointsSpanHom_mem (F : Finset G) (t : F → ZMod p) : pointsSpanHom p G F t ∈ G := by
  refine sum_mem fun i _ => ?_
  rw [ZMod.castHom_apply, ← ZMod.natCast_val, Nat.cast_smul_eq_nsmul]
  exact AddSubgroup.nsmul_mem _ (i : G).2 _

theorem mem_range_pointsSpanHom (F : Finset G) (g : G) (hg : g ∈ F) :
    (g : Fin N → E) ∈ (pointsSpanHom p G F).range := by
  classical
  refine ⟨Pi.single ⟨g, hg⟩ 1, ?_⟩
  change ∑ i : F, ZMod.castHom (dvd_refl p) E (Pi.single (M := fun _ : F => ZMod p) ⟨g, hg⟩ 1 i) •
    ((i : G) : Fin N → E) = g
  rw [Finset.sum_eq_single ⟨g, hg⟩ (fun b _ hb => by rw [Pi.single_eq_of_ne hb, map_zero, zero_smul])
    (by simp)]
  simp

def vanishingOn (G₁ : AddSubgroup (Fin N → E)) : Submodule E (G → E) where
  carrier := {x | ∀ g : G, (g : Fin N → E) ∈ G₁ → x g = 0}
  add_mem' ha hb g hg := by simp [ha g hg, hb g hg]
  zero_mem' g _ := rfl
  smul_mem' c x hx g hg := by simp [hx g hg]

def restrictToSubgroup (G₁ : AddSubgroup (Fin N → E)) (h1G : G₁ ≤ G) : (G → E) →ₗ[E] (G₁ → E) :=
  LinearMap.pi fun e => (LinearMap.proj (⟨e.1, h1G e.2⟩ : G) : (G → E) →ₗ[E] E)

theorem restrictToSubgroup_apply (G₁ : AddSubgroup (Fin N → E)) (h1G : G₁ ≤ G) (x : G → E) (e : G₁) :
    restrictToSubgroup G G₁ h1G x e = x ⟨e.1, h1G e.2⟩ := rfl

theorem mem_vanishingOn_iff (G₁ : AddSubgroup (Fin N → E)) (h1G : G₁ ≤ G) (x : G → E) :
    x ∈ vanishingOn G G₁ ↔ restrictToSubgroup G G₁ h1G x = 0 := by
  constructor
  · intro h; funext e; exact h _ e.2
  · intro h g hg; have := congrFun h ⟨g.1, hg⟩; simpa [restrictToSubgroup_apply] using this

include p in
theorem exists_range_coord_infinite (hG : (G : Set (Fin N → E)).Infinite) :
    ∃ i, (Set.range fun g : G => (g : Fin N → E) i).Infinite := by
  by_contra h
  push Not at h
  apply hG
  refine (Set.Finite.pi (t := fun i => Set.range fun g : G => (g : Fin N → E) i) fun i =>
    h i).subset ?_
  intro x hx i _
  exact ⟨⟨x, hx⟩, rfl⟩

theorem exists_ne_zero_mem_additiveSpan_vanishingOn (hG : (G : Set (Fin N → E)).Infinite) (G₁ : AddSubgroup (Fin N → E))
    (h1G : G₁ ≤ G) (h1 : (G₁ : Set (Fin N → E)).Finite) :
    ∃ y ∈ additiveSpan (E := E) p (coordFun G), y ∈ vanishingOn G G₁ ∧ y ≠ 0 := by
  classical
  obtain ⟨i, hi⟩ := exists_range_coord_infinite p G hG
  have : Fintype G₁ := h1.fintype
  set K := Fintype.card G₁
  let w : Fin (K + 1) → (G → E) := fun n => coordFun G i ^ p ^ (n : ℕ)
  have hw : LinearIndependent E w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc n
    let Qp : Polynomial E := ∑ n', Polynomial.C (c n') * Polynomial.X ^ p ^ (n' : ℕ)
    have hroot : ∀ g : G, Qp.IsRoot ((g : Fin N → E) i) := by
      intro g
      have := congrFun hc g
      simp only [Finset.sum_apply, Pi.smul_apply, w, Pi.pow_apply, coordFun, smul_eq_mul, Pi.zero_apply] at this
      simp [Qp, Polynomial.eval_finsetSum, this]
    have hQ : Qp = 0 := Polynomial.eq_zero_of_infinite_isRoot Qp
      (hi.mono (by rintro _ ⟨g, rfl⟩; exact hroot g))
    have := congrArg (fun P => AddMonoidAlgebra.coeff P (p ^ (n : ℕ))) hQ
    simp only [Qp, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at this
    rw [Finset.sum_eq_single n (fun b _ hb => by
      rw [if_neg]; intro h; exact hb (Fin.ext (Nat.pow_right_injective (Fact.out : p.Prime).two_le h).symm))
      (by simp)] at this
    simpa using this
  let S := Submodule.span E (Set.range w)
  have hSA : S ≤ additiveSpan (E := E) p (coordFun G) :=
    span_le.2 (by rintro _ ⟨n, rfl⟩; exact subset_span ⟨(i, n), rfl⟩)
  let ρ : S →ₗ[E] (G₁ → E) := (restrictToSubgroup G G₁ h1G).comp S.subtype
  have : FiniteDimensional E S := FiniteDimensional.span_of_finite E (Set.finite_range w)
  have hdim : finrank E (G₁ → E) < finrank E S := by
    rw [Module.finrank_fintype_fun_eq_card, finrank_span_eq_card hw, Fintype.card_fin]
    omega
  obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff _).1 (LinearMap.ker_ne_bot_of_finrank_lt (f := ρ) hdim)
  refine ⟨y.1, hSA y.2, (mem_vanishingOn_iff G G₁ h1G _).2 (by have := LinearMap.mem_ker.1 hy; exact this),
    fun h => hy0 (Subtype.ext h)⟩

theorem exists_additiveSpan_le_vanishingOn_sup_span (G₁ : AddSubgroup (Fin N → E)) (h1G : G₁ ≤ G) (h1 : (G₁ : Set (Fin N → E)).Finite) :
    ∃ (r : ℕ) (β : Fin r → (G → E)), (∀ j, β j ∈ additiveSpan (E := E) p (coordFun G)) ∧
      additiveSpan (E := E) p (coordFun G) ≤ (additiveSpan p (coordFun G) ⊓ vanishingOn G G₁) ⊔ span E (Set.range β) ∧
      LinearIndependent E (fun j => restrictToSubgroup G G₁ h1G (β j)) := by
  classical
  have : Fintype G₁ := h1.fintype
  let ρ : additiveSpan (E := E) p (coordFun G) →ₗ[E] (G₁ → E) := (restrictToSubgroup G G₁ h1G).comp (additiveSpan p (coordFun G)).subtype
  let R := LinearMap.range ρ
  let bR := Module.finBasis E R
  have hpre : ∀ j, ∃ a : additiveSpan (E := E) p (coordFun G), ρ a = (bR j : G₁ → E) := fun j => (bR j).2
  choose pre hpre using hpre
  refine ⟨finrank E R, fun j => (pre j).1, fun j => (pre j).2, ?_, ?_⟩
  · intro a ha
    let c := bR.repr ⟨ρ ⟨a, ha⟩, LinearMap.mem_range_self _ _⟩
    have hsum := bR.sum_repr ⟨ρ ⟨a, ha⟩, LinearMap.mem_range_self _ _⟩
    have hu : a - ∑ j, c j • (pre j).1 ∈ additiveSpan (E := E) p (coordFun G) ⊓ vanishingOn G G₁ := by
      refine mem_inf.2 ⟨sub_mem ha (sum_mem fun j _ => smul_mem _ _ (pre j).2), ?_⟩
      rw [mem_vanishingOn_iff G G₁ h1G, map_sub, map_sum]
      have h2 := congrArg Subtype.val hsum
      simp only [Submodule.coe_sum, Submodule.coe_smul] at h2
      have h3 : ∀ j, restrictToSubgroup G G₁ h1G (c j • (pre j).1) = c j • (bR j : G₁ → E) := by
        intro j; rw [map_smul, ← hpre j]; rfl
      simp only [h3]
      rw [h2]
      exact sub_self _
    have : a = (a - ∑ j, c j • (pre j).1) + ∑ j, c j • (pre j).1 := by abel
    rw [this]
    exact add_mem (mem_sup_left hu)
      (mem_sup_right (sum_mem fun j _ => smul_mem _ _ (subset_span ⟨j, rfl⟩)))
  · rw [Fintype.linearIndependent_iff]
    intro c hc
    have h1 : ∑ j, c j • bR j = 0 := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero]
      rw [← hc]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hpre j]; rfl
    exact Fintype.linearIndependent_iff.1 bR.linearIndependent c h1

end
end
end Desingularization.LogResolution.AnalyticFrames.AdditiveSpan

end AdditiveSpanVanishing

section TruncatedMonomialInvariance

universe u

namespace Desingularization.LogResolution.AnalyticFrames.AdditiveSpan

noncomputable section
open MvPolynomial Module Submodule

section
variable {E : Type u} [Field E] (p : ℕ) [Fact p.Prime] [CharP E p] {N : ℕ} (G : AddSubgroup (Fin N → E))

theorem pow_pow_mem_additiveSpan_coordFun {x : G → E} (hx : x ∈ additiveSpan (E := E) p (coordFun G)) (j : ℕ) :
    x ^ p ^ j ∈ additiveSpan (E := E) p (coordFun G) := by
  induction j with
  | zero => simpa using hx
  | succ j ih => rw [pow_succ, pow_mul]; exact pow_mem_additiveSpan p (coordFun G) ih

theorem apply_add_eq_of_mem_adjoin_vanishingOn (G₁ : AddSubgroup (Fin N → E)) {m : ℕ} (χ : Fin m → (G → E))
    (hχ : ∀ l, χ l ∈ additiveSpan (E := E) p (coordFun G) ⊓ vanishingOn G G₁) {y : G → E}
    (hy : y ∈ Algebra.adjoin E (Set.range χ)) (g e : G) (he : (e : Fin N → E) ∈ G₁) : y (g + e) = y g := by
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    rw [apply_add_of_mem_additiveSpan_coordFun p G (mem_inf.1 (hχ l)).1, (mem_inf.1 (hχ l)).2 e he, add_zero]
  | algebraMap c => rfl
  | add a b _ _ ha hb => simp only [Pi.add_apply, ha, hb]
  | mul a b _ _ ha hb => simp only [Pi.mul_apply, ha, hb]

theorem eq_zero_of_sum_mul_truncMonomial_invariant (G₁ : AddSubgroup (Fin N → E)) (h1G : G₁ ≤ G) {m : ℕ} (χ : Fin m → (G → E))
    (hχ : ∀ l, χ l ∈ additiveSpan (E := E) p (coordFun G) ⊓ vanishingOn G G₁) {r : ℕ} (β : Fin r → (G → E))
    (hβA : ∀ j, β j ∈ additiveSpan (E := E) p (coordFun G))
    (hβli : LinearIndependent E (fun j => restrictToSubgroup G G₁ h1G (β j)))
    (x : (Fin r → Fin p) → (G → E)) (hx : ∀ k, x k ∈ Algebra.adjoin E (Set.range χ)) (Ft : G → E)
    (hFt : Ft = ∑ k, x k * Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.truncMonomial p β k)
    (hinv : ∀ g e : G, (e : Fin N → E) ∈ G₁ → Ft (g + e) = Ft g) : ∀ k, k ≠ 0 → x k = 0 := by
  classical
  intro k hk
  funext g
  let βh : Fin r → (G₁ →+ E) := fun j => restrictAddMonoidHom p G (hβA j) G₁ h1G
  have hβh : (fun j => ⇑(βh j)) = fun j => restrictToSubgroup G G₁ h1G (β j) := rfl
  have hpbw := Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.linearIndependent_truncMonomial_addMonoidHom p βh (by rw [hβh]; exact hβli)
  let a : (Fin r → Fin p) → E := fun k => x k g
  let b : Fin r → E := fun j => β j g
  have hQ : aeval (fun j => ⇑(βh j)) (truncatedShiftPoly p b a - C (Ft g)) = 0 := by
    funext e
    rw [aeval_pi_apply]
    have h2 : ∀ k', x k' (g + ⟨e.1, h1G e.2⟩) = x k' g := fun k' => apply_add_eq_of_mem_adjoin_vanishingOn p G G₁ χ hχ (hx k') g _ e.2
    have h3 : ∀ j, β j (g + ⟨e.1, h1G e.2⟩) = β j g + βh j e := fun j => apply_add_of_mem_additiveSpan_coordFun p G (hβA j) g _
    have h1 : ∑ k', x k' g * ∏ j, (β j g + βh j e) ^ (k' j : ℕ) = Ft g := by
      rw [← hinv g ⟨e.1, h1G e.2⟩ e.2, hFt]
      simp only [Finset.sum_apply, Pi.mul_apply]
      refine Finset.sum_congr rfl fun k' _ => ?_
      rw [h2 k']
      congr 1
      simp only [Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.truncMonomial, Finset.prod_apply, Pi.pow_apply]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [h3 j]
    simp only [truncatedShiftPoly, map_sub, eval_sum, eval_mul, eval_C, eval_prod, eval_pow, eval_add, eval_X, Pi.zero_apply]
    rw [← h1]
    simp only [a, b, sub_self]
  have hQ0 := eq_zero_of_aeval_eq_zero_of_linearIndependent_truncMonomial p _ hpbw _ (lt_of_mem_support_truncatedShiftPoly_sub_C p b a (Ft g)) hQ
  exact coeff_eq_zero_of_truncatedShiftPoly_eq_C p b a (Ft g) (sub_eq_zero.1 hQ0) k hk

end
end
end Desingularization.LogResolution.AnalyticFrames.AdditiveSpan

end TruncatedMonomialInvariance

section AdditivePolynomialFactorization

universe u

namespace Desingularization.LogResolution.AnalyticFrames.AdditiveSpan

noncomputable section
open MvPolynomial Module Submodule

theorem exists_additivePoly_factorization_of_infinite_addSubgroup (p : ℕ) [Fact p.Prime] {E : Type u} [Field E] [CharP E p] {N : ℕ}
    (G : AddSubgroup (Fin N → E)) (hG : (G : Set (Fin N → E)).Infinite) :
    ∃ G₀ : AddSubgroup (Fin N → E), G₀ ≤ G ∧ (G₀ : Set (Fin N → E)).Finite ∧
    ∀ G₁ : AddSubgroup (Fin N → E), G₀ ≤ G₁ → G₁ ≤ G → (G₁ : Set (Fin N → E)).Finite →
      ∃ (m : ℕ) (χ : Fin m → Fin N → Polynomial E), 0 < m ∧
        (∀ l, ∀ z ∈ G₁, Desingularization.LogResolution.AlgClosedValuedFields.additivePolyEval p (χ l) z = 0) ∧
        ∀ f : MvPolynomial (Fin N) E, (∀ z ∈ G, ∀ e ∈ G₁, eval (z + e) f = eval z f) →
          ∃! f' : MvPolynomial (Fin m) E, ∀ z ∈ G,
            eval z f = eval (fun l => Desingularization.LogResolution.AlgClosedValuedFields.additivePolyEval p (χ l) z) f' := by
  classical
  obtain ⟨n, hn⟩ := Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.exists_forall_ge_gradedFinrank_eq (E := E) p (coordFun G)
  obtain ⟨F, hF⟩ := Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.exists_finset_of_forall_apply_eq_zero (X := G) (V := Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.powSpanFiltration (E := E) p (coordFun G) (n + 1))
    (fun g => (LinearMap.proj g : (G → E) →ₗ[E] E).comp (Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.powSpanFiltration (E := E) p (coordFun G) (n + 1)).subtype)
    (fun x hx => Subtype.ext (funext hx))
  refine ⟨(pointsSpanHom p G F).range, ?_, ?_, ?_⟩
  · rintro _ ⟨t, rfl⟩; exact pointsSpanHom_mem p G F t
  · rw [AddMonoidHom.coe_range]; exact Set.finite_range _
  intro G₁ h01 h1G h1fin
  have hUF : ∀ x ∈ additiveSpan (E := E) p (coordFun G) ⊓ vanishingOn G G₁, x ^ p ∈ additiveSpan (E := E) p (coordFun G) ⊓ vanishingOn G G₁ :=
    fun x hx => mem_inf.2 ⟨pow_mem_additiveSpan p (coordFun G) (mem_inf.1 hx).1, fun g hg => by
      simp [(mem_inf.1 hx).2 g hg, zero_pow (Fact.out : p.Prime).ne_zero]⟩
  have hUL : ∀ x ∈ additiveSpan (E := E) p (coordFun G) ⊓ vanishingOn G G₁, ∃ e, x ∈ Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.powSpanFiltration (E := E) p (coordFun G) e :=
    fun x hx => exists_mem_powSpanFiltration_of_mem_additiveSpan p (coordFun G) (mem_inf.1 hx).1
  have hU0 : (additiveSpan (E := E) p (coordFun G) ⊓ vanishingOn G G₁) ⊓ Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.powSpanFiltration p (coordFun G) (n + 1) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    obtain ⟨hxU, hxL⟩ := mem_inf.1 hx
    have := hF ⟨x, hxL⟩ (fun g hg => (mem_inf.1 hxU).2 g (h01 (mem_range_pointsSpanHom p G F g hg)))
    exact (mem_bot E).2 (congrArg Subtype.val this)
  obtain ⟨m, χ, hχU, hχli, hUspan⟩ := Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.exists_basis_pow_pow p (coordFun G) _ hUF hn hU0 hUL
  have hχA : ∀ l, χ l ∈ additiveSpan (E := E) p (coordFun G) := fun l => (mem_inf.1 (hχU l)).1
  choose χp hχp using fun l => exists_additivePolyEval_eq_of_mem_additiveSpan p (coordFun G) (hχA l)
  have hχval : ∀ l (g : G), χ l g = Desingularization.LogResolution.AlgClosedValuedFields.additivePolyEval p (χp l) (g : Fin N → E) := by
    intro l g
    rw [hχp l]
    exact map_additivePolyEval p (Pi.evalAlgHom E (fun _ : G => E) g) (χp l) (coordFun G)
  refine ⟨m, χp, ?_, ?_, ?_⟩
  · by_contra hm
    obtain ⟨y, hyA, hyV, hy0⟩ := exists_ne_zero_mem_additiveSpan_vanishingOn p G hG G₁ h1G h1fin
    have := hUspan (mem_inf.2 ⟨hyA, hyV⟩)
    have hm0 : m = 0 := by omega
    subst hm0
    rw [Set.range_eq_empty, span_empty] at this
    exact hy0 ((mem_bot E).1 this)
  · intro l e he
    have := (mem_inf.1 (hχU l)).2 ⟨e, h1G he⟩ he
    rw [hχval] at this
    exact this
  intro f hf
  obtain ⟨r, β, hβA, hAβ, hβli⟩ := exists_additiveSpan_le_vanishingOn_sup_span p G G₁ h1G h1fin
  have hUP : additiveSpan (E := E) p (coordFun G) ⊓ vanishingOn G G₁ ≤ Subalgebra.toSubmodule (Algebra.adjoin E (Set.range χ)) :=
    hUspan.trans (span_le.2 (by
      rintro _ ⟨q, rfl⟩
      exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_range_self q.1)) _))
  have hAPβ : ∀ a ∈ additiveSpan (E := E) p (coordFun G),
      a ∈ Subalgebra.toSubmodule (Algebra.adjoin E (Set.range χ)) ⊔ span E (Set.range β) :=
    fun a ha => sup_le_sup_right hUP _ (hAβ ha)
  have hβp : ∀ j, β j ^ p ∈ Subalgebra.toSubmodule (Algebra.adjoin E (Set.range χ)) ⊔ span E (Set.range β) :=
    fun j => hAPβ _ (pow_mem_additiveSpan p (coordFun G) (hβA j))
  have hFt : aeval (coordFun G) f ∈ Algebra.adjoin E (((Algebra.adjoin E (Set.range χ)) : Set (G → E)) ∪ Set.range β) := by
    have h1 : Algebra.adjoin E (Set.range (coordFun G)) ≤
        Algebra.adjoin E (((Algebra.adjoin E (Set.range χ)) : Set (G → E)) ∪ Set.range β) := by
      apply Algebra.adjoin_le
      rintro _ ⟨i, rfl⟩
      have hzi : coordFun G i ∈ additiveSpan (E := E) p (coordFun G) := subset_span ⟨(i, 0), by simp⟩
      obtain ⟨y, hy, w, hw, hyw⟩ := mem_sup.1 (hAPβ _ hzi)
      rw [← hyw]
      refine add_mem (Algebra.subset_adjoin (Or.inl hy)) ?_
      have hw' : w ∈ Subalgebra.toSubmodule (Algebra.adjoin E (Set.range β)) :=
        (Algebra.span_le_adjoin E _) hw
      exact Algebra.adjoin_mono Set.subset_union_right hw'
    apply h1
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨f, rfl⟩
  obtain ⟨x, hxP, hxF⟩ := Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.exists_sum_mul_truncMonomial_of_mem p _ β (Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.mem_spanMulTruncMonomial_of_mem_adjoin p _ β hβp hFt)
  have hinv : ∀ g e : G, (e : Fin N → E) ∈ G₁ → aeval (coordFun G) f (g + e) = aeval (coordFun G) f g := by
    intro g e he
    rw [aeval_coordFun_apply, aeval_coordFun_apply]
    exact hf _ g.2 _ he
  have hx0 := eq_zero_of_sum_mul_truncMonomial_invariant p G G₁ h1G χ hχU β hβA hβli x hxP _ hxF hinv
  have hF0 : aeval (coordFun G) f = x 0 := by
    rw [hxF, Finset.sum_eq_single 0 (fun k _ hk => by rw [hx0 k hk, zero_mul]) (by simp)]
    simp [Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.truncMonomial]
  obtain ⟨f', hf'⟩ : ∃ f', aeval χ f' = x 0 := by
    have := hxP 0
    rw [Algebra.adjoin_range_eq_range_aeval] at this
    exact this
  have hval : ∀ (q : MvPolynomial (Fin m) E) (g : G),
      (aeval χ q) g = eval (fun l => Desingularization.LogResolution.AlgClosedValuedFields.additivePolyEval p (χp l) (g : Fin N → E)) q := by
    intro q g
    rw [aeval_pi_apply]
    simp only [hχval]
  have hEvalEqAdditivePolyEval : ∀ g : G, eval (g : Fin N → E) f = eval (fun l => Desingularization.LogResolution.AlgClosedValuedFields.additivePolyEval p (χp l) (g : Fin N → E)) f' := by
    intro g
    have h1 := congrFun hF0 g
    rw [aeval_coordFun_apply] at h1
    rw [h1, ← hf', hval]
  refine ⟨f', fun w hw => hEvalEqAdditivePolyEval ⟨w, hw⟩, fun f'' hf'' => ?_⟩
  have hpbw : ∀ J, LinearIndependent E (Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.truncMonomial p (powPFamily p χ J)) := by
    intro J
    have hA : ∀ i, powPFamily p χ J i ∈ additiveSpan (E := E) p (coordFun G) := fun i => pow_pow_mem_additiveSpan_coordFun p G (hχA _) _
    let α : Fin (m * J) → (G →+ E) := fun i => restrictAddMonoidHom p G (hA i) G le_rfl
    have hα : (fun i => ⇑(α i)) = powPFamily p χ J := rfl
    have hind : LinearIndependent E (powPFamily p χ J) := by
      have := hχli.comp (fun i : Fin (m * J) => ((finProdFinEquiv.symm i).1, ((finProdFinEquiv.symm i).2 : ℕ)))
        (by
          intro i i' h
          simp only [Prod.mk.injEq] at h
          apply finProdFinEquiv.symm.injective
          exact Prod.ext h.1 (Fin.ext h.2))
      exact this
    have := Desingularization.PolydiscAutomorphisms.FrobeniusFiltration.linearIndependent_truncMonomial_addMonoidHom p α (by rw [hα]; exact hind)
    rw [hα] at this
    exact this
  have h2 : aeval χ (f'' - f') = 0 := by
    funext g
    rw [map_sub, Pi.sub_apply, hval, hval, ← hf'' g.1 g.2, hEvalEqAdditivePolyEval g, sub_self]
    rfl
  exact sub_eq_zero.1 (eq_zero_of_aeval_eq_zero_of_linearIndependent p χ hpbw _ h2)

end
end Desingularization.LogResolution.AnalyticFrames.AdditiveSpan

end AdditivePolynomialFactorization

universe u

namespace Desingularization.LogResolution.AnalyticFrames.AdditiveSpan

noncomputable section
open PowerSeries Module Submodule

section
variable {E : Type u} [Field E] (p : ℕ) [Fact p.Prime] [CharP E p]

theorem charP_powerSeries : CharP E⟦X⟧ p :=
  charP_of_injective_algebraMap (R := E) (A := E⟦X⟧) (fun a b h => by
    rw [PowerSeries.algebraMap_apply, PowerSeries.algebraMap_apply] at h
    simpa using C_injective h) p

attribute [local instance] charP_powerSeries

theorem coeff_pow_prime_pow (f : E⟦X⟧) (n k : ℕ) :
    coeff k (f ^ p ^ n) = if p ^ n ∣ k then coeff (k / p ^ n) f ^ p ^ n else 0 := by
  have hpn : 0 < p ^ n := pow_pos (Fact.out : p.Prime).pos n
  rw [← coeff_coe_trunc_of_lt (Nat.lt_succ_self k), ← trunc_trunc_pow, coeff_coe_trunc_of_lt (Nat.lt_succ_self k),
    ← Polynomial.coe_pow, Polynomial.coeff_coe, ← Polynomial.map_iterateFrobenius_expand, Polynomial.coeff_map,
    Polynomial.coeff_expand hpn]
  split_ifs with h
  · rw [iterateFrobenius_def, coeff_trunc, if_pos]
    calc k / p ^ n ≤ k := Nat.div_le_self _ _
      _ < k + 1 := Nat.lt_succ_self k
  · simp

def xPowPPowSubalgebra (M : ℕ) : Subalgebra E E⟦X⟧ where
  carrier := {x | ∀ k, coeff k x ≠ 0 → p ^ M ∣ k}
  mul_mem' {x y} hx hy k hk := by
    rw [coeff_mul] at hk
    obtain ⟨⟨i, j⟩, hij, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    rw [← hij]
    exact dvd_add (hx i (left_ne_zero_of_mul hne)) (hy j (right_ne_zero_of_mul hne))
  add_mem' {x y} hx hy k hk := by
    rw [map_add] at hk
    by_cases h : coeff k x = 0
    · rw [h, zero_add] at hk; exact hy k hk
    · exact hx k h
  algebraMap_mem' c k hk := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, coeff_one] at hk
    split_ifs at hk with h
    · rw [h]; exact dvd_zero _
    · simp at hk

theorem pow_pow_mem_xPowPPowSubalgebra (f : E⟦X⟧) (M : ℕ) : f ^ p ^ M ∈ xPowPPowSubalgebra (E := E) p M := by
  intro k hk
  rw [coeff_pow_prime_pow] at hk
  split_ifs at hk with h
  · exact h
  · exact absurd rfl hk

def IsAdditiveSeries (f : E⟦X⟧) : Prop := ∀ n, coeff n f ≠ 0 → ∃ e, n = p ^ e

theorem isAdditiveSeries_pow_pow {f : E⟦X⟧} (hf : IsAdditiveSeries p f) (n : ℕ) : IsAdditiveSeries p (f ^ p ^ n) := by
  intro k hk
  rw [coeff_pow_prime_pow] at hk
  split_ifs at hk with h
  · obtain ⟨e, he⟩ := hf _ (fun h0 => hk (by rw [h0, zero_pow (pow_pos (Fact.out : p.Prime).pos n).ne']))
    obtain ⟨c, rfl⟩ := h
    refine ⟨n + e, ?_⟩
    rw [Nat.mul_div_cancel_left _ (pow_pos (Fact.out : p.Prime).pos n)] at he
    rw [he, pow_add]
  · exact absurd rfl hk

theorem isAdditiveSeries_of_mem_additiveSpan {N : ℕ} (ψ : Fin N → E⟦X⟧) (hψ : ∀ i, IsAdditiveSeries p (ψ i)) {x : E⟦X⟧}
    (hx : x ∈ additiveSpan (E := E) p ψ) : IsAdditiveSeries p x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨i, n⟩, rfl⟩ := hx
    exact isAdditiveSeries_pow_pow p (hψ i) n
  | zero => intro n hn; simp at hn
  | add x y _ _ hx hy =>
    intro n hn
    rw [map_add] at hn
    by_cases h : coeff n x = 0
    · rw [h, zero_add] at hn; exact hy n hn
    · exact hx n h
  | smul c x _ hx =>
    intro n hn
    rw [map_smul, smul_eq_mul] at hn
    exact hx n (right_ne_zero_of_mul hn)

theorem coeff_zero_eq_zero_of_isAdditiveSeries {f : E⟦X⟧} (hf : IsAdditiveSeries p f) : coeff 0 f = 0 := by
  by_contra h
  obtain ⟨e, he⟩ := hf 0 h
  exact (pow_pos (Fact.out : p.Prime).pos e).ne' he.symm

end
end
end Desingularization.LogResolution.AnalyticFrames.AdditiveSpan
